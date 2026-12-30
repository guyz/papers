// Check the actual rows against the integer computation and a blocked double reference.
#define CORE_ONLY
#include "attention.cpp"
#include "reference.hpp"
int main(int argc,char **argv){
    need(argc==3||argc==4);
    Input x(argv[1]);
    double step=std::stod(argv[2]);PublicData data(x,step);
    Answer real,recv;ProverOnly hidden;
    answer_table(data,real,hidden);
    Answer fixed=real;
    Vec residue;
    Buf packet=encode_answer(fixed,residue);
    decode_answer(data,packet,recv);
    need(recv.sums==fixed.sums&&recv.energy==fixed.energy&&recv.centers==fixed.centers&&recv.side==fixed.side);
    double worst=0.,numerr=0.,cert=0.;
    Real reference(N*D);direct(data.pub,step,reference,data.pub.v);
    std::vector<int32_t> code(N*D);
    using I=__int128_t;
    for(int i=0;i<N;++i){
        auto raw=real.row(i),out=recv.row(i);
        int64_t den=raw[0];int64_t s=(den*21-1295400LL*(i+1))/80000;
        need(out[0]==den&&s>0);
        P observed=0;
        for(int j=1;j<=D;++j){
            auto diff=raw[j]-out[j];
            need(std::abs(diff)*2<=s && out[j]%s==0);
            need(residue[i*D+j-1]==scalar(diff));
            observed+=P(I(diff)*diff);
            code[i*D+j-1]=int32_t(out[j]/s);
            worst=std::max(worst,std::abs(double(out[j])/den-reference[i*D+j-1]));
            numerr=std::max(numerr,std::abs(double(raw[j])/den-reference[i*D+j-1]));
        }
        need(observed==recv.energy[i]&&observed<=64*P(s)*s);
        cert=std::max(cert,(std::sqrt(double(observed))+129.54*(i+1))/den);
    }
    need(worst<=cert+1e-11&&cert<=.002100001);
    printf("N=%d packet=%zu coords=%d rounded_max_error=%.12g raw_max_error=%.12g max_row_bound=%.12g\n",
            N,packet.size(),N*D,worst,numerr,cert);
    if(argc==4){
        std::ofstream out(argv[3],std::ios::binary);
        out.write((const char*)code.data(),code.size()*4);
    }
}
