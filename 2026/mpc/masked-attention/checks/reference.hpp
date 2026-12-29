#pragma once
#include "common.hpp"
inline U weight_row(float* row,int n,const V& tab,U* weights){
    float best=row[0];for(int j=1;j<n;++j)best=std::max(best,row[j]);
    U den=0;
    for(int j=0;j<n;++j){
        size_t id=(int)(best-row[j]);
        U u=tab[std::min(id,tab.size()-1)];weights[j]=u;den+=u;
    }
    return den;
}
// The local baselines use the same public data, tile assignment and thread limit.
template<typename T> void direct(const Public& pub,double step,std::vector<T>& out,const std::vector<T>& vals){
    split_jobs(N/BLOCK,[&](size_t lo,size_t hi,size_t){
        Floats dot(BLOCK*N);std::vector<T> a(BLOCK*N);
        for(int b=int(lo)*BLOCK;b<int(hi)*BLOCK;b+=BLOCK){
            int size=b+BLOCK;scores(pub,b,dot.data());
            for(int i=0;i<BLOCK;++i){
                float* z=dot.data()+size*i;
                T* w=a.data()+size*i;int count=i+b+1;
                T mx=*std::max_element(z,z+count);
                for(int j=0;j<count;++j)w[j]=(z[j]-mx)*T(step);
                if constexpr(std::is_same_v<T,double>)vvexp(w,w,&count);
                else vvexpf(w,w,&count);
                T sum=0;for(int j=0;j<count;++j)sum+=w[j];
                for(int j=0;j<count;++j)w[j]/=sum;
                std::fill(w+count,w+size,0);
            }
            if constexpr(std::is_same_v<T,double>)
                cblas_dgemm(CblasRowMajor,CblasNoTrans,CblasNoTrans,BLOCK,D,size,
                         1,a.data(),size,vals.data(),D,0,out.data()+b*D,D);
            else cblas_sgemm(CblasRowMajor,CblasNoTrans,CblasNoTrans,BLOCK,D,size,
                         1,a.data(),size,vals.data(),D,0,out.data()+b*D,D);
        }
    },1);
}
template<typename T> void direct_lookup(const Public& pub,const V& tab,const std::vector<T>& vals,std::vector<T>& out){
    split_jobs(N/BLOCK,[&](size_t lo,size_t hi,size_t){
        Floats dot(BLOCK*N);std::vector<T> A(BLOCK*N);U w[N];
        for(size_t idx=lo;idx<hi;++idx){
            int b=BLOCK*int(idx%2 ? N/BLOCK-1-idx/2 : idx/2),size=b+BLOCK;
            scores(pub,b,dot.data());
            for(int i=0;i<BLOCK;++i){
                int len=i+b+1;
                U den=weight_row(dot.data()+i*size,len,tab,w);
                T factor=1./T(den);auto p=A.data()+i*size;
                for(int j=0;j<len;++j)p[j]=T(w[j])*factor;
                std::fill(p+len,p+size,0.f);
            }
            if constexpr(std::is_same_v<T,double>)
                cblas_dgemm(CblasRowMajor,CblasNoTrans,CblasNoTrans,BLOCK,D,size,
                    1,A.data(),size,vals.data(),D,0,out.data()+b*D,D);
            else cblas_sgemm(CblasRowMajor,CblasNoTrans,CblasNoTrans,BLOCK,D,size,
                1,A.data(),size,vals.data(),D,0,out.data()+b*D,D);
        }
    },1);
}
