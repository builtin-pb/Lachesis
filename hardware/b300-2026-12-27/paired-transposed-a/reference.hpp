// CPU oracle for the five-launch test. All arithmetic except the explicit
// saves and the test inputs is binary64. See Results.lean for the formulas.
#pragma once
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <vector>

namespace backward {
using BF = uint16_t;
using Words = std::vector<BF>;
constexpr int B = 2, H = 8, QH = 8*H, D = 128;
enum Grad { Q, K, V };
constexpr const char *names[] = {"dQ","dK","dV"};
constexpr int sample[] = {0,1,15,31,32,63,64,127};
constexpr int NS = std::size(sample);
constexpr double u = 0x1p-24, v = 0x1p-8, f = 0x1p-126;
constexpr uint32_t base2bits = 0x3e0293ee, scalebits = 0x3db504f3;
inline float asFloat(uint32_t w) {
    float x;
    std::memcpy(&x,&w,4);
    return x;
}
inline double value(BF b) { return asFloat(uint32_t(b)<<16); }
// Round directly, including ties. The reference values lie well inside bf16 range.
inline BF save(double x) {
    int shift = std::min(133, 7 - std::ilogb(x == 0 ? 1 : x));
    float exact = std::ldexp(std::nearbyint(std::ldexp(x,shift)),-shift);
    uint32_t bits;
    std::memcpy(&bits,&exact,4);
    return BF(bits>>16);
}
const double a2 = asFloat(base2bits), ln2 = std::log(2.), a = a2*ln2;
inline void require(bool ok, const char *msg) {
    if (!ok) {
        std::fprintf(stderr,"ERROR %s\n",msg);
        std::exit(2);
    }
}

struct Shape {
    int m,n;
    int rows(int x) const { return x==Q ? m : n; }
    int heads(int x) const { return x==Q ? QH : H; }
    int count(int x) const { return B*rows(x)*heads(x); }
    int pairs() const { return (n+255)/256; }
    int stride(int x) const { return D*(x==Q ? 4*m : 256*pairs()); }
    int groups(int x) const { return x==Q ? 2*H : H; }
    void check() const {
        int c=B*H*pairs(), tiles=(m+127)/128;
        auto loss=[](int l){return 1.-double(l)/(148*((l+147)/148));};
        require(0<m && m%32==0 && m<=n && n<=1024, "shape outside test range");
        require(4*tiles <= 1.25*B*QH*pairs()*tiles*0.5/74 &&
                0.6*512/m-0.02 > loss(4*c)-loss(16*c), "selector would change pack");
    }
};

struct Budget {
    double mass=0, error=0;
};
struct Row {
    double grad[D]{};
    Budget money[NS]{};
    void add(const double *x, double factor, double allowance) {
        #pragma omp simd
        for(int e=0;e<D;++e) grad[e]+=factor*x[e];
        for(int s=0;s<NS;++s) {
            // The operands are multiples of 1/256, hence charge(x)=abs(x).
            double magnitude=std::abs(x[sample[s]]);
            money[s].mass+=(std::abs(factor)+allowance+f)*magnitude;
            money[s].error+=allowance*magnitude;
        }
    }
    void finish(int x, int i, Shape c) {
        int adds=x==Q ? (std::min(c.n,32*(i/32+1)+c.n-c.m)+255)/256 : 2;
        int first=std::max(0,256*(i/256)+c.m-c.n)/32*32;
        int depth=x==Q ? 2 : (c.m-first)/32;
        double scale=x==V ? 1. : a, post=x==V ? 1. : asFloat(scalebits);
        double rounding=post*(std::pow(1+u,adds+1)*(1+v)-1);
        for(int s=0;s<NS;++s) {
            auto &b=money[s];
            double J=adds*f+b.mass;
            double delta=b.error+80*u*depth*J;
            b.error=std::abs(post-scale)*std::abs(grad[sample[s]])+post*delta+rounding*J+f;
            require(std::isfinite(b.error) && b.error>0,"invalid bound");
        }
        for(double &z:grad) z*=scale;
    }
};
struct Pair {
    double p,size;
};
struct KV {
    double k[D],v[D];
    Row dk,dv;
};

struct Reference {
    Shape c;
    Words q,k,vv,g,o;
    std::vector<float> l;
    std::array<std::vector<Row>,3> result;

    explicit Reference(Shape dims): c(dims) {
        c.check();
        std::mt19937 rng(0x16b300u+c.n);
        // Random exactly representable bf16 throughout [-1,1].
        auto draw=[&](Words &w,int count) {
            w.resize(D*count);
            for(auto &x:w) x=save((int(rng()%513)-256)/256.);
        };
        draw(q,c.count(Q)); draw(k,c.count(K)); draw(vv,c.count(V)); draw(g,c.count(Q));
        o.resize(q.size());
        l.resize(c.count(Q));
        for(int x=0;x<3;++x) result[x].resize(c.count(x));
    }
    // Accumulate each key head in isolation, in query head then row order.
    void compute() {
        #pragma omp parallel for num_threads(4) schedule(static)
        for(int bh=0;bh<B*H;++bh) {
            int b=bh/H, kh=bh%H;
            auto key=[&](int j){return (b*c.n+j)*H+kh;};
            std::vector<KV> kv(c.n);
            for(int j=0;j<c.n;++j) for(int e=0;e<D;++e) {
                kv[j].k[e]=value(k[key(j)*D+e]);
                kv[j].v[e]=value(vv[key(j)*D+e]);
            }
            std::vector<Pair> pair(c.n);
            for(int h=kh*8;h<kh*8+8;++h) for(int i=0;i<c.m;++i) {
                int r=(b*c.m+i)*QH+h, log=(b*QH+h)*c.m+i, end=i+1+c.n-c.m;
                double qr[D],gr[D],out[D]{};
                for(int e=0;e<D;++e) {
                    qr[e]=value(q[r*D+e]);
                    gr[e]=value(g[r*D+e]);
                }
                // Exponents have magnitude at most 128*a2. No rescaling needed.
                double z=0;
                for(int j=0;j<end;++j) {
                    double dot=0,sz=0;
                    #pragma omp simd reduction(+:dot,sz)
                    for(int e=0;e<D;++e) {
                        double t=qr[e]*kv[j].k[e];
                        dot+=t;
                        sz+=std::abs(t);
                    }
                    pair[j]={std::exp2(a2*dot),a2*std::max(f,sz)};
                    z+=pair[j].p;
                }
                for(int j=0;j<end;++j) {
                    double p=pair[j].p/=z;
                    #pragma omp simd
                    for(int e=0;e<D;++e) out[e]+=p*kv[j].v[e];
                }
                double logz=std::log(z);
                l[log]=float(logz);
                double m=asFloat(0x3fb8aa3b);
                double logErr=m*std::abs(l[log]-logz)+std::abs(m-1/ln2)*std::abs(logz)
                            +u*m*std::abs(l[log])+0x1p-150;
                require(std::abs(l[log])<=0x1p126 && logErr<=0.25,"saved L outside Moderate");
                double sizeGO=0, forward=0;
                for(int e=0;e<D;++e) {
                    double saved=value(o[r*D+e]=save(out[e]));
                    require(std::abs(saved)<=1,"saved O outside convex hull");
                    sizeGO+=std::abs(gr[e]*saved);
                    forward+=std::abs(gr[e])*std::abs(saved-out[e]);
                }
                double F=(1+v)*(1+u)*(1+u);
                Row dq;
                for(int j=0;j<end;++j) {
                    auto &t=kv[j];
                    double tangent=0, sizeGV=0;
                    #pragma omp simd reduction(+:tangent,sizeGV)
                    for(int e=0;e<D;++e) {
                        tangent+=gr[e]*(t.v[e]-out[e]);
                        sizeGV+=std::abs(gr[e]*t.v[e]);
                    }
                    double p=pair[j].p;
                    double d=logErr+86*u*std::max(1.,pair[j].size)+u*std::abs(logz/ln2);
                    double eps=p*((1+6*u)*std::exp2(d)-1)+2*f;
                    double err=80*u*std::max(f,sizeGV)+13*u*std::max(f,sizeGO)+forward+f;
                    double allowance=F*(eps*std::abs(tangent)+(p+eps)*err)
                                     +(F-1)*p*std::abs(tangent)+8*f;
                    dq.add(t.k,p*tangent,allowance);
                    t.dk.add(qr,p*tangent,allowance);
                    t.dv.add(gr,p,(1+v)*eps+v*p+f);
                }
                dq.finish(Q,i,c);
                result[Q][r]=dq;
            }
            for(int j=0;j<c.n;++j) {
                kv[j].dk.finish(K,j,c); kv[j].dv.finish(V,j,c);
                result[K][key(j)]=kv[j].dk;
                result[V][key(j)]=kv[j].dv;
            }
        }
    }
};

using Gradients = std::array<Words,3>;
struct Error {
    double squares=0, worst=0;
    int at=-1, invalid=0;
    void add(int i,double x) {
        if(!std::isfinite(x)) { ++invalid; return; }
        squares+=x*x;
        if(std::abs(x)>worst) { worst=std::abs(x); at=i; }
    }
    double rms(int n) const { return std::sqrt(squares/n); }
};
inline bool check(const Reference &ref, const Gradients &got, const char *tag) {
    bool ok=true;
    for(int x=0;x<3;++x) {
        int rows=ref.c.count(x), n=D*rows, bad=0, first=-1;
        require(int(got[x].size())==n,"gradient size");
        Error err, ratio, truth;
        for(int r=0;r<rows;++r) {
            const Row &row=ref.result[x][r];
            for(int e=0;e<D;++e) {
                int i=r*D+e;
                truth.add(i,row.grad[e]);
                err.add(i,value(got[x][i])-row.grad[e]);
            }
            for(int s=0;s<NS;++s) {
                int e=sample[s], i=r*D+e;
                double z=value(got[x][i]), y=row.grad[e], bound=row.money[s].error;
                ratio.add(i,(z-y)/bound);
                if(!(std::abs(z-y)<=bound)) {
                    if(++bad==1) {
                        first=i;
                        std::printf("first violation %s %s index=%d bf16=%04x oracle=%.17g bound=%.17g\n",
                                    tag,names[x],i,unsigned(got[x][i]),y,bound);
                    }
                }
            }
        }
        std::printf("reference %s %s words=%d rms=%.7g ref_rms=%.7g max=%.8g at=%d nonfinite=%d "
                    "sample=%d violations=%d worst_ratio=%.7g at=%d\n",
                    tag,names[x],n,err.rms(n),truth.rms(n),err.worst,err.at,err.invalid,
                    NS*rows,bad,ratio.worst,ratio.at);
        ok &= first<0 && !err.invalid && !truth.invalid && !ratio.invalid;
    }
    return ok;
}

inline void compare(const Gradients &a, const Gradients &b, const char *tag) {
    for(int x=0;x<3;++x) {
        Error diff;
        int n=int(a[x].size()), changed=0;
        for(int i=0;i<n;++i) {
            changed+=a[x][i]!=b[x][i];
            diff.add(i,value(a[x][i])-value(b[x][i]));
        }
        std::printf("compare %s %s changed=%d/%d rms=%.7g max=%.8g at=%d nonfinite=%d\n",
                    tag,names[x],changed,n,diff.rms(n),diff.worst,diff.at,diff.invalid);
    }
}
} // namespace backward
