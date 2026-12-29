#pragma once
#include "field.hpp"
#include <fstream>
#include <cmath>
#include <chrono>
#include <gmpxx.h>
#define ACCELERATE_NEW_LAPACK
#include <Accelerate/Accelerate.h>
#include <dispatch/dispatch.h>
#include <atomic>
#ifndef LOG_N
#define LOG_N 11
#endif
static_assert(LOG_N>=11&&LOG_N<=14);
constexpr int N=1<<LOG_N,D=256,H=D+1,BLOCK=128;
using U=std::uint64_t;
using W=__uint128_t;
using Z=mpz_class;
using V=std::vector<U>;
using Real=std::vector<double>;
using Floats=std::vector<float>;
using lookup::need;

// Fixtures also contain parameters for the earlier polynomial protocol.
// Discard those fields. No center, score or sum from the file is trusted.
struct Input{
    int n;
    std::vector<int> q,k,v;
    explicit Input(const char* file){
        std::ifstream f(file,std::ios::binary);int d;
        std::string name(file);
        if(name.size()>=4&&name.substr(name.size()-4)==".bin"){
            n=N;
            std::vector<int8_t> source(3*N*D);
            need(bool(f.read(reinterpret_cast<char*>(source.data()),source.size())));
            need(f.peek()==std::ifstream::traits_type::eof());
            q.assign(source.begin(),source.begin()+N*D);
            k.assign(source.begin()+N*D,source.begin()+2*N*D);
            v.resize(N*H);
            for(int i=0;i<N;++i){
                v[i*H]=1;
                for(int l=0;l<D;++l)v[i*H+1+l]=source[(2*N+i)*D+l];
            }
            return;
        }
        need(bool(f>>n>>d)&&n==N&&d==D);
        std::string skip;
        for(int i=0;i<8+33+N;++i)need(bool(f>>skip));
        q.resize(N*D);k.resize(N*D);v.resize(N*H);
        for(auto* a:{&q,&k})for(int& x:*a)need(bool(f>>x)&&x>=-127&&x<=127);
        for(int i=0;i<N;++i){
            v[i*H]=1;
            for(int j=1;j<H;++j){
                int& x=v[i*H+j];need(bool(f>>x)&&x>=-127&&x<=127);
            }
        }
    }
};
template<class Fun> double time_ms(Fun task){
    auto t=std::chrono::steady_clock::now();task();
    return std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now()-t).count();
}
constexpr size_t WORKERS=8;
template<class Task> void split_jobs(size_t n,Task body,size_t chunk=16384){
    size_t nt=std::min(WORKERS,(n+chunk-1)/chunk);
    if(nt<=1){body(0,n,0);return;}
    struct Shared{size_t n,t;Task& cb;} share{n,nt,body};
    dispatch_apply_f(nt,dispatch_get_global_queue(QOS_CLASS_USER_INITIATED,0),&share,
        [](void* arg,size_t k){
            auto& s=*static_cast<Shared*>(arg);
            s.cb(s.n*k/s.t,s.n*(k+1)/s.t,k);
        });
}
static Z nearest(const Z& a,const Z& b){
    Z q,r;mpz_fdiv_qr(q.get_mpz_t(),r.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());
    if(2*r>b || (2*r==b && mpz_odd_p(q.get_mpz_t())))q+=1;
    return q;
}
template<int Bits> V rounded_table(double step){
    static_assert((Bits>=27&&Bits<=30)||Bits==34);
    assert(step>=std::ldexp(1.,-16)&&step<=1./128);
    mpq_class x(step),v=1,s=1;
    for(int k=1;k<=10;++k){v*=(-x);v/=k;s+=v;}
    s*=Z(1)<<63;
    U r=nearest(s.get_num(),s.get_den()).get_ui();
    size_t end=mpq_class(mpq_class(26)/x).get_d();
    while(mpq_class(end)*x<26)++end;
    assert(end<=(1<<21));
    U state=U(1)<<63;V tab(end+1);
    for(size_t k=0;k<end;++k){
        tab[k]=(state+(U(1)<<(62-Bits)))>>(63-Bits);
        state=(W(state)*r+(U(1)<<62))>>63;
    }
    return tab;
}
struct Public{
    Floats q,k;
    Real v;
    Public(const Input& a):q(a.q.begin(),a.q.end()),k(a.k.begin(),a.k.end()),v(N*D){
        for(int i=0;i<N;++i)for(int j=0;j<D;++j)v[i*D+j]=a.v[i*H+j+1];
    }
};
inline std::atomic<unsigned long> score_calls{};
inline void scores(const Public& pub,int base,float* out){
    ++score_calls;
    cblas_sgemm(CblasRowMajor,CblasNoTrans,CblasTrans,BLOCK,base+BLOCK,D,
        1,pub.q.data()+base*D,D,pub.k.data(),D,0,out,base+BLOCK);
}
