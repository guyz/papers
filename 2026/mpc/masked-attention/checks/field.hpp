#pragma once
#include <openssl/sha.h>
#include <openssl/evp.h>
#include <cstring>
#include <algorithm>
#include <array>
#include <vector>
#include <cstdint>
#include <stdexcept>
#include <cassert>

namespace lookup {
using P=__uint128_t;
using Wide=__int128_t;
using L=uint64_t;
constexpr P MOD=(P(1)<<127)-1;
using Vec=std::vector<P>;
using Buf=std::vector<uint8_t>;
using Digest=std::array<uint8_t,32>;
static_assert(__BYTE_ORDER__==__ORDER_LITTLE_ENDIAN__);
inline void need(bool ok){if(!ok)throw std::runtime_error("invalid transcript");}
inline P red(P x){return x>=MOD?x-MOD:x;}
inline P plus(P a,P b){return red(a+b);}
inline P diff(P a,P b){return a>=b?a-b:a+MOD-b;}
inline P scalar(Wide x){return x>=0?P(x):MOD+P(x);}
inline P times(P a,P b){
    // The cross term fits in 128 bits because each high limb is at most 63 bits.
    L x=L(a),y=L(b),z=a>>64,w=b>>64;
    P ll=P(x)*y,mid=P(x)*w+P(z)*y,hh=P(z)*w;
    P t=plus(red(ll),hh+hh);
    P u=plus(mid>>63,(mid&((P(1)<<63)-1))<<64);
    return plus(t,u);
}
inline P interp(P a,P b,P t){return plus(a,times(diff(b,a),t));}
inline P inverse(P a){
    need(a!=0);
    P v=a;
    for(int i=125;i>=0;--i){v=times(v,v);if(i!=1)v=times(v,a);}
    return v;
}
inline P eqbit(P x,P t){return interp(diff(1,x),x,t);}
// For up to 2048 small signed coefficients, or 256 values below 2^52.
struct SmallDot{
    Wide lo=0,hi=0;
    inline void put(P v,int64_t m){lo+=Wide(L(v))*m;hi+=Wide(L(v>>64))*m;}
    inline P value()const{return plus(scalar(lo),times(scalar(hi),P(1)<<64));}
};
struct Pair{P n,d;};
struct Children{Pair a,b;};
inline Pair join(Pair a,Pair b){
    return {plus(times(a.n,b.d),times(b.n,a.d)),times(a.d,b.d)};
}
inline P mix(Pair a,P u){return plus(a.n,times(u,a.d));}
inline Pair line(Pair a,Pair b,P u){return {interp(a.n,b.n,u),interp(a.d,b.d,u)};}
inline Pair delta(Pair a,Pair b){return {diff(a.n,b.n),diff(a.d,b.d)};}
inline P cross(Pair a,Pair b){return plus(times(a.n,b.d),times(a.d,b.n));}
inline P cross(Children c){return cross(c.a,c.b);}
inline void raw(Buf& v,const void* p,size_t n){
    auto q=static_cast<const uint8_t*>(p);v.insert(v.end(),q,q+n);
}
template<typename T> void put(Buf& v,T x){raw(v,&x,sizeof(x));}
struct Reader{
    const Buf& b;
    size_t i=0;
    template<typename T> T take(){
        need(i<=b.size() && b.size()-i>=sizeof(T));
        T v;memcpy(&v,b.data()+i,sizeof(T));i+=sizeof(T);return v;
    }
    P fp(){P a=take<P>();need(a<MOD);return a;}
    void end()const{need(i==b.size());}
};
inline Digest digest(const Buf& v,uint8_t domain){
    EVP_MD_CTX* c=EVP_MD_CTX_new();need(c);
    Digest d;
    need(EVP_DigestInit_ex(c,EVP_sha256(),nullptr)==1);
    need(EVP_DigestUpdate(c,&domain,1)==1);
    need(EVP_DigestUpdate(c,v.data(),v.size())==1);
    need(EVP_DigestFinal_ex(c,d.data(),nullptr)==1);
    EVP_MD_CTX_free(c);return d;
}
// The prefix contains the canonical statement and claim digests. The byte
// buffer then grows with every response. Challenges are never read from a proof.
struct Transcript {
    EVP_MD_CTX* ctx=EVP_MD_CTX_new();
    EVP_MD_CTX* tmp=EVP_MD_CTX_new();
    uint32_t seq=0;
    void append(const void* data,size_t n){need(EVP_DigestUpdate(ctx,data,n)==1);}
    Transcript(Digest input,Digest claim,uint32_t mode){
#ifdef ROUNDED_OUTPUT
        const char label[]="MW-attention-row-energy-v1";
#else
        const char label[]="MW-attention-LogUp-v2";
#endif
        need(ctx&&tmp&&EVP_DigestInit_ex(ctx,EVP_sha256(),nullptr)==1);
        append(label,sizeof(label));append(&mode,4);bind(input);bind(claim);
    }
    ~Transcript(){EVP_MD_CTX_free(tmp);EVP_MD_CTX_free(ctx);}
    Transcript(const Transcript&)=delete;
    Transcript& operator=(const Transcript&)=delete;
    void bind(Digest d){append(d.data(),d.size());}
    void absorb(P x){append(&x,16);}
    P draw(uint32_t tag,P exclusion=0){
        ++seq;append(&seq,4);append(&tag,4);
        for(uint32_t trial=0;;++trial){
            Digest d;
            need(EVP_MD_CTX_copy_ex(tmp,ctx)==1);
            need(EVP_DigestUpdate(tmp,&trial,4)==1);
            need(EVP_DigestFinal_ex(tmp,d.data(),nullptr)==1);
            P x;memcpy(&x,d.data(),16);x&=MOD;
            if(x>=exclusion && x<MOD-exclusion){absorb(x);return x;}
        }
    }
};
inline P private_point(){
    P x;
    do{arc4random_buf(&x,sizeof(x));x&=MOD;}while(x<(1<<24)||x>=MOD-(1<<24));
    return x;
}
}
