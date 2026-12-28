// Exact attention over each request's cached keys, in binary64, and the bound
// Close of Lachesis/Kernels/FA4SplitContext/Spec.lean.
#pragma once
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <vector>
#include <omp.h>

namespace split {
constexpr int H=16, W=192, D=128;
constexpr uint32_t scaleBits=0x3e47c895;
inline float asFloat(uint32_t w) { float x; std::memcpy(&x,&w,4); return x; }
inline float value(uint16_t b) { return asFloat(uint32_t(b)<<16); }
// To nearest even. Callers stay far inside bf16's normal range.
inline uint16_t save(double x) {
    if(x==0) return 0;
    int shift=7-std::ilogb(x);
    float y=float(std::ldexp(std::nearbyint(std::ldexp(x,shift)),-shift));
    uint32_t w; std::memcpy(&w,&y,4);
    return uint16_t(w>>16);
}
const double a=asFloat(scaleBits);

struct Random {
    uint64_t s;
    double operator()() { // uniform in [-1,1)
        uint64_t z=(s+=0x9e3779b97f4a7c15ull);
        z=(z^(z>>30))*0xbf58476d1ce4e5b9ull; z=(z^(z>>27))*0x94d049bb133111ebull; z^=z>>31;
        return double(int64_t(z))*0x1p-63;
    }
};

struct Shape {
    std::vector<int> q,k;                 // lengths of each request
    int B() const { return q.size(); }
    static std::vector<int> sums(const std::vector<int> &n) {
        std::vector<int> c{0};
        for(int x:n) c.push_back(c.back()+x);
        return c;
    }
    std::vector<int> cq() const { return sums(q); }
    std::vector<int> ck() const { return sums(k); }
    int Q() const { return cq().back(); }
    int K() const { return ck().back(); }
    int qmax() const { return *std::max_element(q.begin(),q.end()); }
    int kmax() const { return *std::max_element(k.begin(),k.end()); }
    int tiles() const { return B()*((qmax()+255)/256); }
    int splits() const { return 148/(16*tiles()); }
    int grid() const { return std::min(148,16*splits()*((Q()+255*B())/256)); }
    int combineGrid() const { return (16*Q()+7*B())/8; }
    int slots() const { return std::max((Q()/128+2*B()+1)*16*splits(),296)+8; }
    bool admitted() const {
        return 1<=B() && tiles()<=4 && qmax()>128 && kmax()>=8065 && K()<=65536 &&
            *std::min_element(q.begin(),q.end())>0 && *std::min_element(k.begin(),k.end())>0;
    }
    // Pieces that the scheduler should choose.
    std::vector<int> live() const {
        int work=0;
        for(int b=0;b<B();++b) work+=(q[b]+127)/128*((k[b]+63)/64);
        float margin=std::max(1.1f,std::fmaf(148.f,1/128.f,0.001f));
        int target=std::max(1,int(margin*float(work)*16.f/148.f));
        std::vector<int> d;
        for(int n:k) d.push_back(std::max(1,std::min(splits(),((n+63)/64+target-1)/target)));
        return d;
    }
};

struct Inputs {
    std::vector<uint16_t> q,k,v;          // v is the projection, its unused half NaN
    Inputs(const Shape &c,uint64_t seed) {
        q.resize(size_t(c.Q())*H*W); k.resize(size_t(c.K())*H*W);
        v.assign(size_t(c.K())*H*256,0x7fc0);
        // Row scales make both flat and peaked weights.
        const double scale[]={.5,2,4,1};
        #pragma omp parallel for num_threads(8)
        for(int r=0;r<c.Q();++r) { Random g{seed+r}; for(int j=0;j<H*W;++j) q[size_t(r)*H*W+j]=save(scale[r%4]*g()); }
        #pragma omp parallel for num_threads(8)
        for(int r=0;r<c.K();++r) {
            Random g{(seed+7)*1000003+uint64_t(r)*0x100000001ull};
            for(int j=0;j<H*W;++j) k[size_t(r)*H*W+j]=save(2*g());
            for(int h=0;h<H;++h) for(int e=0;e<D;++e) v[(size_t(r)*H+h)*256+128+e]=save(2*g());
        }
    }
};

struct Exact {
    const Shape c;
    std::vector<double> O,A,M,L,size;     // [row][head][column], and [row][head]
    Exact(const Shape &shape,const Inputs &in):c(shape) {
        size_t rows=size_t(c.Q())*H;
        O.resize(rows*D); A.resize(rows*D); M.resize(rows*D); L.resize(rows); size.resize(rows);
        auto cq=c.cq(), ck=c.ck();
        #pragma omp parallel for collapse(2) schedule(dynamic) num_threads(8)
        for(int b=0;b<c.B();++b) for(int h=0;h<H;++h) {
            int n=c.k[b];
            std::vector<float> K(size_t(n)*W), V(size_t(n)*D);
            std::vector<double> s(n);
            double most[D]{};
            for(int j=0;j<n;++j) {
                for(int e=0;e<W;++e) K[size_t(j)*W+e]=value(in.k[(size_t(ck[b]+j)*H+h)*W+e]);
                for(int e=0;e<D;++e) {
                    float x=V[size_t(j)*D+e]=value(in.v[(size_t(ck[b]+j)*H+h)*256+128+e]);
                    most[e]=std::max(most[e],double(std::fabs(x)));
                }
            }
            for(int i=0;i<c.q[b];++i) {
                size_t row=size_t(cq[b]+i)*H+h;
                float q[W];
                for(int e=0;e<W;++e) q[e]=value(in.q[row*W+e]);
                double top=-INFINITY, big=0;
                for(int j=0;j<n;++j) {
                    const float *k=&K[size_t(j)*W];
                    double dot=0,mag=0;
                    #pragma omp simd reduction(+:dot,mag)
                    for(int e=0;e<W;++e) { double t=double(q[e])*double(k[e]); dot+=t; mag+=std::fabs(t); }
                    s[j]=a*dot; top=std::max(top,s[j]); big=std::max(big,mag);
                }
                double Z=0, o[D]{}, m[D]{};
                for(int j=0;j<n;++j) {
                    double w=std::exp2(s[j]-top);
                    const float *v=&V[size_t(j)*D];
                    Z+=w;
                    #pragma omp simd
                    for(int e=0;e<D;++e) { double t=w*double(v[e]); o[e]+=t; m[e]+=std::fabs(t); }
                }
                for(int e=0;e<D;++e) {
                    O[row*D+e]=o[e]/Z; A[row*D+e]=m[e]/Z; M[row*D+e]=std::max(0x1p-104,most[e]);
                }
                L[row]=std::log(Z)+top*std::log(2.);
                size[row]=a*std::max(0x1p-126,big);
            }
        }
    }
    int request(int r) const { int b=0; auto cq=c.cq(); while(cq[b+1]<=r) ++b; return b; }
    double most() const { return *std::max_element(size.begin(),size.end()); }
};

struct Output { std::vector<uint16_t> o; std::vector<float> l; };  // l is [head][row]

struct Verdict { long bad=0, badRows=0; double ratio=0, logRatio=0; };
// Every component of every row against Close, with the published piece counts.
inline Verdict judge(const Exact &x,const std::vector<int> &d,const Output &y,const char *tag) {
    const Shape &c=x.c;
    Verdict r;
    double square=0, truth=0, worst=0, worstLog=0;
    long bad=0,badLog=0;
    for(int i=0;i<c.Q();++i) {
        int b=x.request(i);
        double pieces=d[b], blocks=((c.k[b]+63)/64+d[b]-1)/d[b];
        for(int h=0;h<H;++h) {
            size_t row=size_t(i)*H+h;
            double kappa=x.size[row], L=x.L[row];
            double rel=17./2048+blocks*0x1p-18+7*kappa*0x1p-19+pieces*0x1p-23;
            bool wrong=!(kappa<=1024);
            for(int e=0;e<D;++e) {
                double err=double(value(y.o[row*D+e]))-x.O[row*D+e];
                double bound=rel*x.A[row*D+e]+3*blocks*0x1p-24*x.M[row*D+e]+0x1p-134;
                if(!(std::fabs(err)<=bound)) { ++bad; wrong=true; }
                r.ratio=std::max(r.ratio,std::isfinite(err)?std::fabs(err)/bound:INFINITY);
                worst=std::max(worst,std::fabs(err));
                square+=err*err; truth+=x.O[row*D+e]*x.O[row*D+e];
            }
            double err=double(y.l[size_t(h)*c.Q()+i])-L;
            double bound=0x1p-15+blocks*0x1p-20+7*kappa*0x1p-20+std::fabs(L)*0x1p-22;
            if(!(std::fabs(err)<=bound)) { ++badLog; wrong=true; }
            r.logRatio=std::max(r.logRatio,std::isfinite(err)?std::fabs(err)/bound:INFINITY);
            worstLog=std::max(worstLog,std::fabs(err));
            r.badRows+=wrong;
        }
    }
    double n=double(c.Q())*H*D;
    r.bad=bad+badLog;
    std::printf("exact %s O words=%.0f rms=%.3g of %.3g max=%.3g over=%ld worst/bound=%.4f; log-sums=%d max=%.3g over=%ld worst/bound=%.4f; rows over=%ld\n",
        tag,n,std::sqrt(square/n),std::sqrt(truth/n),worst,bad,r.ratio,c.Q()*H,worstLog,badLog,r.logRatio,r.badRows);
    return r;
}
} // namespace split
