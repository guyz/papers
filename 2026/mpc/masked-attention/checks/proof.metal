#include <metal_stdlib>
using namespace metal;
typedef uint4 F;
struct Pair { F n,d; };
constant uint hiMask=0x7fffffff;
inline F add(F a,F b) {
    uint4 s=a+b, c=uint4(s<a);
    uint4 t=s+uint4(0,c.x,c.y,c.z);
    uint4 u=uint4(t<s);
    uint4 v=t+uint4(0,0,u.y,u.z);
    v.w+=uint(v.z<t.z);
    uint x=v.w>>31;
    v.w&=hiMask;
    v.x+=x;
    v.y+=uint(v.x<x);
    v.z+=uint((v.y|v.x)==0 && x);
    v.w+=uint((v.z|v.y|v.x)==0 && x);
    // Allow a redundant representation of zero inside the GPU.
    return v;
}
inline F sub(F a,F b){return add(a,b^uint4(~0u,~0u,~0u,hiMask));}
inline uint mac(uint a,uint b,uint c,thread uint &carry){
    ulong sum=ulong(a)*b+c+carry;
    carry=uint(sum>>32);return uint(sum);
}
inline F mul(F a,F b){
    uint k=0;
    uint t0=mac(a.x,b.x,0,k);
    uint t1=mac(a.x,b.y,0,k);
    uint t2=mac(a.x,b.z,0,k);
    uint t3=mac(a.x,b.w,0,k);
    uint t4=k;k=0;
    t1=mac(a.y,b.x,t1,k);
    t2=mac(a.y,b.y,t2,k);
    t3=mac(a.y,b.z,t3,k);
    t4=mac(a.y,b.w,t4,k);
    uint t5=k;k=0;
    t2=mac(a.z,b.x,t2,k);
    t3=mac(a.z,b.y,t3,k);
    t4=mac(a.z,b.z,t4,k);
    t5=mac(a.z,b.w,t5,k);
    uint t6=k;k=0;
    t3=mac(a.w,b.x,t3,k);
    t4=mac(a.w,b.y,t4,k);
    t5=mac(a.w,b.z,t5,k);
    t6=mac(a.w,b.w,t6,k);
    return add(F(t0,t1,t2,t3&hiMask),(F(t3,t4,t5,t6)>>31)|(F(t4,t5,t6,k)<<1));
}
inline Pair combine(Pair a,Pair b){
    return {add(mul(a.n,b.d),mul(a.d,b.n)),mul(a.d,b.d)};
}
inline Pair delta(Pair a,Pair b){return {sub(a.n,b.n),sub(a.d,b.d)};}
inline F mixGate(Pair a,Pair b,F lambda){
    return add(mul(add(a.n,mul(lambda,a.d)),b.d),mul(a.d,b.n));
}

struct Origin { F r;uint bits,n,full; };
inline F weight(device const F *proj,uint i,constant Origin &o){
    uint x=i>>o.bits,j=i&(o.n-1);
    if(o.full)return j>x?F(0):mul(proj[x],proj[o.n+j]);
    return mul(proj[j<x?x:o.n-1-x],proj[o.n+(j<x?j+1:o.n-1-j)]);
}
inline Pair leaf(device const uint* gaps,device const F* proj,constant Origin &o,uint i){
    return {weight(proj,i,o),sub(o.r,F(gaps[i],0,0,0))};
}
// The four limbs of a weight can be added independently. Each wrap adds
// one to the next limb. The fifth limb counts multiples of 2^128.
kernel void histogram(device const uint *gaps,device const F *proj,constant Origin &o,
                      device atomic_uint *out,uint i [[thread_position_in_grid]]){
    if(o.full && (i&(o.n-1))>(i>>o.bits))return;
    F v=weight(proj,i,o);
    uint k=5*gaps[i],carry=0;
    #pragma unroll
    for(uint j=0;j<4;j++){
        uint y=v[j]+carry;
        uint old=atomic_fetch_add_explicit(out+k+j,y,memory_order_relaxed);
        carry=uint((old+y<old)||(y<v[j]));
    }
    if(carry)atomic_fetch_add_explicit(out+k+4,1,memory_order_relaxed);
}
kernel void first_join(device const uint *gaps,device Pair *out,constant Origin &o,
       device const F *proj,uint i [[thread_position_in_grid]]){
    out[i]=combine(leaf(gaps,proj,o,2*i),leaf(gaps,proj,o,2*i+1));
}
kernel void next_join(device const Pair *in,device Pair *out,uint x [[thread_position_in_grid]]){
    out[x]=combine(in[2*x],in[2*x+1]);
}
struct Params { F lambda,prev;uint count,shift,mask,mode; };
inline Pair sum32(Pair v){
    #pragma unroll
    for(ushort k=16;k;k>>=1) {
        v.n=add(v.n,simd_shuffle_down(v.n,k));
        v.d=add(v.d,simd_shuffle_down(v.d,k));
    }
    return v;
}
inline Pair atIndex(device Pair *row,device const uint *gaps,device const F *proj,
                           constant Origin &o,constant Params &p,uint i){
    if(p.mode==1)return leaf(gaps,proj,o,i);
    uint k=i+4*p.count;
    Pair a=p.mode==2?leaf(gaps,proj,o,i):row[i];
    Pair b=p.mode==2?leaf(gaps,proj,o,k):row[k];
    Pair v={add(a.n,mul(p.prev,sub(b.n,a.n))),add(a.d,mul(p.prev,sub(b.d,a.d)))};
    row[i]=v;
    return v;
}
kernel void coeff(device Pair *row,device Pair *out,
        device const F *hi,device const F *lo,constant Params &p,
        device const uint *gaps, device const F *proj, constant Origin &o,
        uint x [[thread_position_in_grid]],uint stride [[threads_per_grid]],
        uint lane [[thread_index_in_simdgroup]],uint g [[simdgroup_index_in_threadgroup]],
        uint gid [[threadgroup_position_in_grid]],uint gs [[simdgroups_per_threadgroup]]){
    Pair s={F(0),F(0)};
    for(uint i=x;i<p.count;i+=stride){
        Pair a,b,c,d;
        if(p.mode){
            a=atIndex(row,gaps,proj,o,p,2*i);b=atIndex(row,gaps,proj,o,p,2*i+1);
            c=atIndex(row,gaps,proj,o,p,2*(i+p.count));d=atIndex(row,gaps,proj,o,p,2*(i+p.count)+1);
        }else{
            a=row[2*i];b=row[2*i+1];c=row[2*(i+p.count)];d=row[2*(i+p.count)+1];
        }
        F eq=mul(hi[i>>p.shift],lo[i&p.mask]);
        s.n=add(s.n,mul(eq,mixGate(a,b,p.lambda)));
        s.d=add(s.d,mul(eq,mixGate(delta(c,a),delta(d,b),p.lambda)));
    }
    threadgroup Pair partial[32];
    s=sum32(s);
    if(!lane)partial[g]=s;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    if(!g){
        Pair v=lane<gs?partial[lane]:Pair{F(0),F(0)};
        v=sum32(v);
        if(!lane)out[gid]=v;
    }
}
kernel void arithmetic(device const Pair *a,device Pair *out,uint x [[thread_position_in_grid]]){
    F b=a[x].n,c=a[x].d;
    out[2*x]={add(b,c),sub(b,c)};
    out[2*x+1]={mul(b,c),mul(c,c)};
}
// The score array holds one contiguous rectangle for each band of 32 queries.
// All arithmetic in the matrix units is exact for the bounded integer inputs.
#include <metal_simdgroup_matrix>
typedef simdgroup_half8x8 HalfMat;
typedef simdgroup_float8x8 FloatMat;
inline uint band(uint i){return (i*(i+1)/2)*1024;}
kernel void score_tiles(device const half *q,device const half *k,device float *score,
                     uint g [[simdgroup_index_in_threadgroup]],uint b [[threadgroup_position_in_grid]]){
    uint y=uint((sqrt(float(8*b+1))-1)*0.5f);
    if(y*(y+1)/2>b)y--;
    if((y+1)*(y+2)/2<=b)y++;
    uint x=b-y*(y+1)/2;
    uint r=(g>>1)*16,c=x*32+16*(g&1),stride=(y+1)*32;
    FloatMat d[4];
    #pragma unroll
    for(uint t=0;t<4;t++)d[t]=make_filled_simdgroup_matrix<float,8,8>(0.0f);
    for(uint t=0;t<256;t+=8){
        HalfMat a[2],h[2];
        #pragma unroll
        for(uint j=0;j<2;j++){
            simdgroup_load(a[j],q+(32*y+r+8*j)*256+t,256);
            simdgroup_load(h[j],k+(c+8*j)*256+t,256,ulong2(0),true);
        }
        #pragma unroll
        for(uint j=0;j<4;j++)simdgroup_multiply_accumulate(d[j],a[j>>1],h[j&1],d[j]);
    }
    #pragma unroll
    for(uint j=0;j<4;j++)simdgroup_store(d[j],score+band(y)+(r+8*(j>>1))*stride+c+8*(j&1),stride);
}
struct Stats { int hi,lo;ulong den; };
inline ulong sumwide(ulong v){
    uint a=simd_sum(uint(v)&65535),b=simd_sum(uint(v>>16));
    return ulong(a)+(ulong(b)<<16);
}
kernel void estimate(device const float *score,device const uint *tab,device Stats *out,constant uint &end,
              uint i [[threadgroup_position_in_grid]],uint x [[thread_index_in_threadgroup]],
              uint g [[simdgroup_index_in_threadgroup]],uint lane [[thread_index_in_simdgroup]]){
    device const float *row=score+band(i/32)+(i%32)*(i/32+1)*32;
    int hi=-8388608,lo=8388608;
    for(uint j=x;j<=i;j+=128){int v=int(row[j]);hi=max(hi,v);lo=min(lo,v);}
    threadgroup Stats s[4];
    hi=simd_max(hi);lo=simd_min(lo);
    if(!lane){s[g].hi=hi;s[g].lo=lo;}
    threadgroup_barrier(mem_flags::mem_threadgroup);
    hi=max(max(s[0].hi,s[1].hi),max(s[2].hi,s[3].hi));
    lo=min(min(s[0].lo,s[1].lo),min(s[2].lo,s[3].lo));
    ulong sum=0;
    for(uint j=x;j<=i;j+=128)sum+=tab[min(end,uint(hi-int(row[j])))];
    sum=sumwide(sum);
    if(!lane)s[g].den=sum;
    threadgroup_barrier(mem_flags::mem_threadgroup);
    if(x==0)out[i]={hi,lo,s[0].den+s[1].den+s[2].den+s[3].den};
}
kernel void apply_weights(device float *score,device const uint *tab,device const int *centers,
            device int *gaps,device int *side,device Stats *out,constant uint &end,constant uint &full,
            uint n [[threadgroups_per_grid]],uint i [[threadgroup_position_in_grid]],
            uint x [[thread_index_in_threadgroup]],uint g [[simdgroup_index_in_threadgroup]],
            uint lane [[thread_index_in_simdgroup]]){
    uint stride=(i/32+1)*32;
    device float *row=score+band(i/32)+(i%32)*stride;
    int limit=0;
    ulong sum=0;
    for(uint j=x;j<stride;j+=128){
        uint w=0;
        if(j<=i){
            int t=centers[i]-int(row[j]);
            if(full){gaps[i*n+j]=t;limit=max(limit,t);}
            else if(i<n/2 && !j)side[i]=t;
            else{
                gaps[i<n/2?i*n+j-1:(n-1-i)*n+(n-1-j)]=t;
                limit=max(limit,t);
            }
            w=tab[min(end,uint(t))];
        }
        row[j]=as_type<float>(w);sum+=w;
    }
    limit=simd_max(limit);sum=sumwide(sum);
    threadgroup Stats s[4];
    if(!lane){s[g].den=sum;s[g].hi=limit;}
    threadgroup_barrier(mem_flags::mem_threadgroup);
    if(x==0){
        out[i].hi=max(max(s[0].hi,s[1].hi),max(s[2].hi,s[3].hi));
        out[i].den=s[0].den+s[1].den+s[2].den+s[3].den;
    }
}
// Represent each integer weight by three base-1024 digits. At most 128 keys
// contribute to any FP32 partial dot product before it is widened to long.
inline float2 pairval(FloatMat a){return float2(a.thread_elements()[0],a.thread_elements()[1]);}
kernel void weighted_values(device const float *weights,device const half *v,device float *out,
     uint g [[simdgroup_index_in_threadgroup]],uint b [[threadgroup_position_in_grid]]){
    uint by=b/8,bx=b%8,r=16*(g>>1),c=bx*32+16*(g&1),width=(by+1)*32;
    long2 total[4]={long2(0),long2(0),long2(0),long2(0)};
    for(uint first=0;first<width;first+=128){
        FloatMat d[12];
        #pragma unroll
        for(uint l=0;l<12;l++)d[l]=make_filled_simdgroup_matrix<float,8,8>(0.0f);
        uint last=min(first+128,width);
        for(uint t=first;t<last;t+=8){
            HalfMat h[2];
            simdgroup_load(h[0],v+t*256+c,256);
            simdgroup_load(h[1],v+t*256+c+8,256);
            #pragma unroll
            for(uint a=0;a<2;a++){
                FloatMat z;
                simdgroup_load(z,weights+band(by)+(r+8*a)*width+t,width);
                uint2 digits=as_type<uint2>(pairval(z));
                #pragma unroll
                for(uint l=0;l<3;l++){
                    HalfMat u;
                    half2 data_u=half2(l==2?digits>>20:(digits>>(l*10))&1023);u.thread_elements()[0]=data_u.x;u.thread_elements()[1]=data_u.y;
                    #pragma unroll
                    for(uint k=0;k<2;k++){
                        uint pos=l*4+2*a+k;
                        simdgroup_multiply_accumulate(d[pos],u,h[k],d[pos]);
                    }
                }
            }
        }
        #pragma unroll
        for(uint j=0;j<4;j++){
            total[j]+=long2(int2(pairval(d[j])))+
                long2(int2(pairval(d[4+j])))*1024+
                long2(int2(pairval(d[8+j])))*1048576;
        }
    }
    #pragma unroll
    for(uint j=0;j<4;j++){
        FloatMat a,h;
        float2 data_a=as_type<float2>(uint2(ulong2(total[j])));a.thread_elements()[0]=data_a.x;a.thread_elements()[1]=data_a.y;
        float2 data_h=as_type<float2>(uint2(ulong2(total[j])>>32));h.thread_elements()[0]=data_h.x;h.thread_elements()[1]=data_h.y;
        device float *dest=out+(by*32+r+8*(j>>1))*512+c+8*(j&1);
        simdgroup_store(a,dest,512);simdgroup_store(h,dest+256,512);
    }
}
