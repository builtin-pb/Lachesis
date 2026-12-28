// FlashAttention-4's split context attention, shipped and edited, at the same
// addresses: prepare, forward, combine as host.md of Kernels/FA4SplitContext.
// `split --cpu` checks the reference and the controls without a device.
#include "split.hpp"
#include "gpu.hpp"
#include <memory>
using namespace split;
using U=uint64_t;

struct alignas(64) Arg {
    U data[16]{};
    Arg(U x=0) { data[0]=x; }
    Arg(U base,std::initializer_list<unsigned> sizes,std::initializer_list<U> strides={}) {
        data[0]=base;
        int i=0;
        for(unsigned n:sizes) { data[1+i/2]|=U(n)<<(32*(i%2)); ++i; }
        int j=1+(i+1)/2;
        for(U n:strides) data[j++]=n;
    }
};
// CuTe's divider by 2^e (host.md, schedulerArgs 8-11).
static Arg power(unsigned e) { Arg x((U(1)<<e)+(U(1)<<32)); x.data[1]=1+256*(e-1); return x; }

struct Text {
    std::string name;
    Entry prepare,forward,combine;
    explicit Text(const std::string &n):name(n),
        prepare("split-prepare-"+n,{4,4,4,16,16,4,4,4,12,4,12,4,16,16,16}),
        forward("split-forward-"+n,{12,12,12,40,24,48,40,16,16,128,128,128,4,32,32,4,4,4,4,4,16,16,8,4,16,16}),
        combine("split-combine-"+n,{48,40,32,24,16,16,12,4,12,4,4,4,4,16}) {
        CALL(cuFuncSetAttribute(forward.fn,CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES,232448));
    }
};

struct State {                             // everything the call leaves behind
    std::vector<uint32_t> counts,blocks,part,logs;
    Output out;
};

struct Call {
    const Device &gpu;
    const Shape &c;
    const Inputs &in;
    Buffer q,k,v,cq,ck,counter,blocks,counts,maps,part,logs,out,lse;
    std::vector<Arg> p,f,a;
    Call(const Device &g,const Shape &s,const Inputs &x):gpu(g),c(s),in(x) {
        const unsigned B=c.B(), Q=c.Q(), K=c.K(), S=c.splits();
        q.input(x.q); k.input(x.k); v.input(x.v); cq.input(c.cq()); ck.input(c.ck());
        counter.allocate(4); blocks.allocate(4*B); counts.allocate(4*B);
        maps.allocate(size_t(128)*c.slots());
        part.allocate(size_t(8192)*Q*S); logs.allocate(size_t(64)*Q*S);
        out.allocate(size_t(4096)*Q); lse.allocate(size_t(64)*Q);
        Arg qs(cq.ptr,{B+1}),ks(ck.ptr,{B+1}),ts(counter.ptr,{1}),ms(blocks.ptr,{B}),ds(counts.ptr,{B});
        p={unsigned(c.qmax()),unsigned(c.kmax()),0,qs,ks,B,148,S,power(7),128,power(6),64,ts,ms,ds};
        f={0,0,0,{v.ptr+256,{128,K,16},{4096,256}},{maps.ptr,{unsigned(c.slots()),16},{16}},
           {part.ptr,{Q,128,16,S},{2048,128,U(2048)*Q}},{logs.ptr,{Q,16,S},{Q,U(16)*Q}},qs,ks,
           map(q.ptr,Q,true,false),map(k.ptr,K,false,false),map(v.ptr+256,K,false,true),
           scaleBits,0,0,Q,16,B,S,0,qs,ds,counter.ptr,S,ds,ts};
        a={{part.ptr,{Q,S,16},{2048,U(2048)*Q,128}},{logs.ptr,{Q,S,16},{U(16)*Q,Q}},
           {out.ptr,{Q,16},{2048,128}},{lse.ptr,{Q,16},{Q}},qs,ds,power(8),256,power(4),16,0,B,0,qs};
    }
    static Arg map(CUdeviceptr at,unsigned rows,bool query,bool values) {
        alignas(64) CUtensorMap t{};
        cuuint64_t dims[]={values?128u:192u,rows,16}, strides[]={values?8192u:6144u,values?512u:384u};
        cuuint32_t box[]={64,query?128u:64u,1}, steps[]={1,1,1};
        CALL(cuTensorMapEncodeTiled(&t,CU_TENSOR_MAP_DATA_TYPE_BFLOAT16,3,(void*)at,dims,strides,box,steps,
            CU_TENSOR_MAP_INTERLEAVE_NONE,CU_TENSOR_MAP_SWIZZLE_128B,CU_TENSOR_MAP_L2_PROMOTION_NONE,
            CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE));
        Arg x; std::memcpy(x.data,&t,sizeof t); return x;
    }
    void launch(CUfunction fn,int grid,int block,int shared,std::vector<Arg> &args) {
        void *ptr[32];
        for(size_t i=0;i<args.size();++i) ptr[i]=args[i].data;
        CALL(cuLaunchKernel(fn,grid,1,1,block,1,1,shared,gpu.stream,ptr,nullptr));
    }
    std::vector<Timing::Step> steps(const Text &t) {
        return {[&]{ launch(t.prepare.fn,1,32,4,p); },
                [&]{ launch(t.forward.fn,c.grid(),512,232448,f); },
                [&]{ launch(t.combine.fn,c.combineGrid(),256,17536,a); }};
    }
    // The caller owes no contents of these. NaNs make any use of them show.
    void poison() { for(auto b:{&counter,&blocks,&counts,&maps,&part,&logs,&out,&lse}) b->fill(0xff,gpu.stream); }
    State read() const {
        gpu.sync();
        return {counts.read<uint32_t>(),blocks.read<uint32_t>(),part.read<uint32_t>(),logs.read<uint32_t>(),
                {out.read<uint16_t>(),lse.read<float>()}};
    }
    State run(const Text &t) { poison(); for(auto &s:steps(t)) s(); return read(); }
    bool intact() const {
        bool ok=true;
        for(auto b:{&q,&k,&v,&cq,&ck,&counter,&blocks,&counts,&maps,&part,&logs,&out,&lse}) ok&=b->intact();
        if(!ok) std::puts("FAILED a write outside a buffer");
        if(!(q.same(in.q) && k.same(in.k) && v.same(in.v) && cq.same(c.cq()) && ck.same(c.ck()))) {
            std::puts("FAILED an input changed"); ok=false;
        }
        return ok;
    }
};

// The scheduler's counts, and no write to a slot beyond a request's count.
static bool schedule(const Shape &c,const State &s,const char *tag) {
    auto live=c.live(); auto cq=c.cq();
    bool ok=true;
    long touched=0, missing=0;
    std::printf("pieces %s",tag);
    for(int b=0;b<c.B();++b) {
        std::printf(" %u of %d",s.counts[b],c.splits());
        ok&=int(s.counts[b])==live[b] && int(s.blocks[b])==(c.q[b]+127)/128;
        for(int i=cq[b];i<cq[b+1];++i) for(int h=0;h<H;++h) for(int z=0;z<c.splits();++z) {
            size_t at=((size_t(z)*c.Q()+i)*H+h)*D;
            long unset=s.logs[(size_t(H)*z+h)*c.Q()+i]==~0u;
            for(int e=0;e<D;++e) unset+=s.part[at+e]==~0u;
            if(z<live[b]) missing+=unset; else touched+=D+1-unset;
        }
    }
    std::printf("; words missing=%ld, written in unused slots=%ld\n",missing,touched);
    return ok && !missing && !touched;
}

template<class T,class N> static long differ(const std::vector<T> &x,const std::vector<T> &y,N number,const char *tag,const char *what) {
    long n=0; double most=0,top=0;
    for(size_t i=0;i<x.size();++i) if(std::memcmp(&x[i],&y[i],sizeof(T))) {
        ++n;
        double u=number(x[i]),w=number(y[i]);
        most=std::max(most,std::fabs(u-w)); top=std::max(top,std::fabs(u-w)/std::max(std::fabs(u),std::fabs(w)));
    }
    std::printf("compare %s %s differ=%ld of %zu, largest %.3g, relative %.3g\n",tag,what,n,x.size(),most,top);
    return n;
}
static long compare(const State &x,const State &y,const char *tag) {
    auto whole=[](uint32_t w){return double(w);};
    auto real=[](uint32_t w){return double(asFloat(w));};
    return differ(x.counts,y.counts,whole,tag,"counts")+differ(x.blocks,y.blocks,whole,tag,"stages")+
        differ(x.part,y.part,real,tag,"partial-O")+differ(x.logs,y.logs,real,tag,"partial-log")+
        differ(x.out.o,y.out.o,[](uint16_t w){return double(value(w));},tag,"O")+
        differ(x.out.l,y.out.l,[](float w){return double(w);},tag,"log-sum");
}

// Aim one key of the last request at its query row 2, in head 0.
static size_t aim(const Shape &c,Inputs &in,size_t &from) {
    int b=c.B()-1;
    from=size_t(c.cq()[b]+2)*H*W;
    size_t to=size_t(c.ck()[b]+c.k[b]/2+5)*H*W;
    std::copy_n(in.q.begin()+from,W,in.k.begin()+to);
    return to;
}

static bool byteControl(const Exact &x,const std::vector<int> &d,Output y,const char *tag) {
    y.o[5*D+3]^=0x4000;                    // the high byte of one word
    return judge(x,d,y,tag).bad==1;
}

static bool test(const Device &gpu,Timing &timing,const Shape &c,uint64_t seed,
                 const std::vector<const Text*> &texts,const std::string &label) {
    std::printf("\ncase %s queries",label.c_str());
    for(int n:c.q) std::printf(" %d",n);
    std::printf(" keys"); for(int n:c.k) std::printf(" %d",n);
    std::printf(" capacity=%d grids=1,%d,%d\n",c.splits(),c.grid(),c.combineGrid());
    require(c.admitted(),"shape outside the claim");
    Inputs in(c,seed);
    Exact exact(c,in);
    std::printf("largest score size %.1f of 1024\n",exact.most());
    require(exact.most()<=1024,"score size");
    Call call(gpu,c,in);
    bool ok=true;
    State got[2][2];
    for(int r=0;r<2;++r) for(int t=0;t<2;++t) {
        got[t][r]=call.run(*texts[t]);
        ok&=schedule(c,got[t][r],texts[t]->name.c_str());
        ok&=judge(exact,c.live(),got[t][r].out,texts[t]->name.c_str()).bad==0;
        ok&=call.intact();
    }
    long repeat=compare(got[0][0],got[0][1],"shipped-twice")+compare(got[1][0],got[1][1],"edited-twice");
    long between=compare(got[0][0],got[1][0],"shipped-edited");
    std::printf("words %s same text twice differ=%ld, shipped and edited differ=%ld\n",label.c_str(),repeat,between);
    ok&=repeat==0;

    std::vector<std::string> names;
    for(auto t:texts) names.push_back(t->name);
    timing.run(label,names,{"prepare","forward","combine"},[&](int){ call.poison(); },
               [&](int t){ return call.steps(*texts[t]); });
    // Outputs of the last timed call, whichever text ran it.
    ok&=judge(exact,c.live(),call.read().out,"after-timing").bad==0;

    for(int t=0;t<2;++t) {
        std::string tag=texts[t]->name+"-control-";
        // One key row changed: only its request's head 0 may move, and must.
        Inputs aimed=in; size_t from;
        size_t to=aim(c,aimed,from);
        CALL(cuMemcpyHtoD(call.k.ptr+2*to,&aimed.k[to],2*W));
        auto moved=call.run(*texts[t]);
        CALL(cuMemcpyHtoD(call.k.ptr+2*to,&in.k[to],2*W));
        bool key=judge(exact,c.live(),moved.out,(tag+"key").c_str()).bad>0;
        long outside=0;
        int first=c.cq()[c.B()-1];
        for(int i=0;i<c.Q();++i) for(int h=0;h<H;++h) if(i<first || h)
            for(int e=0;e<D;++e) { size_t at=(size_t(i)*H+h)*D+e; outside+=moved.out.o[at]!=got[t][0].out.o[at]; }
        std::printf("key control moved %ld words outside its request and head\n",outside);
        // Pieces 0 and 1 of request 0 exchange their vectors, not their logs.
        call.run(*texts[t]);
        auto part=call.part.read<uint32_t>();
        size_t span=size_t(c.q[0])*H*D, slot=size_t(c.Q())*H*D;
        require(c.live()[0]>=2,"exchange needs two pieces");
        CALL(cuMemcpyHtoD(call.part.ptr,&part[slot],4*span));
        CALL(cuMemcpyHtoD(call.part.ptr+4*slot,&part[0],4*span));
        call.out.fill(0xff,gpu.stream); call.lse.fill(0xff,gpu.stream);
        call.steps(*texts[t])[2]();
        bool swap=judge(exact,c.live(),call.read().out,(tag+"exchange").c_str()).bad>0;
        bool byte=byteControl(exact,c.live(),got[t][0].out,(tag+"byte").c_str());
        std::printf("controls %s rejected key=%d exchange=%d byte=%d\n",texts[t]->name.c_str(),key,swap,byte);
        ok&=key && !outside && swap && byte && call.intact();
    }
    std::printf("case %s %s\n",label.c_str(),ok?"PASS":"FAIL");
    return ok;
}

// The device's part played by the reference, rounded to the output formats.
static Output rounded(const Exact &x) {
    Output y{std::vector<uint16_t>(x.O.size()),std::vector<float>(x.L.size())};
    for(size_t i=0;i<x.O.size();++i) y.o[i]=save(x.O[i]);
    for(int i=0;i<x.c.Q();++i) for(int h=0;h<H;++h) y.l[size_t(h)*x.c.Q()+i]=float(x.L[size_t(i)*H+h]);
    return y;
}
static bool simulate(const Shape &c,uint64_t seed) {
    require(c.admitted(),"shape outside the claim");
    Inputs in(c,seed);
    Exact x(c,in);
    std::printf("largest score size %.1f; pieces",x.most());
    auto d=c.live();
    for(int n:d) std::printf(" %d",n);
    std::printf(" of %d; grids %d %d\n",c.splits(),c.grid(),c.combineGrid());
    auto y=rounded(x);
    bool ok=judge(x,d,y,"rounded").bad==0;
    ok&=byteControl(x,d,y,"byte");
    Inputs aimed=in; size_t from;
    aim(c,aimed,from);
    ok&=judge(x,d,rounded(Exact(c,aimed)),"key").bad>0;
    // Exact pieces, then combine with the first two vectors of request 0 exchanged.
    int width=64*(((c.k[0]+63)/64+d[0]-1)/d[0]);
    for(bool swap:{false,true}) {
        std::vector<Exact> piece;
        for(int s=0;s<d[0];++s) {
            int lo=s*width, n=std::min(c.k[0],lo+width)-lo;
            Shape one{{c.q[0]},{n}};
            Inputs part(one,0);
            std::copy_n(in.q.begin(),part.q.size(),part.q.begin());
            std::copy_n(in.k.begin()+size_t(lo)*H*W,part.k.size(),part.k.begin());
            std::copy_n(in.v.begin()+size_t(lo)*H*256,part.v.size(),part.v.begin());
            piece.emplace_back(one,part);
        }
        auto z=y;
        for(size_t row=0;row<size_t(c.q[0])*H;++row) for(int e=0;e<D;++e) {
            double o=0;
            for(int s=0;s<d[0];++s) o+=std::exp(piece[s].L[row]-x.L[row])*piece[swap && s<2 ? 1-s : s].O[row*D+e];
            z.o[row*D+e]=save(o);
        }
        long bad=judge(x,d,z,swap?"exchange":"pieces").bad;
        ok&=swap ? bad>0 : bad==0;
    }
    return ok;
}

int main(int argc,char **argv) {
    std::setvbuf(stdout,nullptr,_IOLBF,0);
    const std::vector<std::pair<std::string,Shape>> cases={
        {"one-16384",{{256},{16384}}},
        {"batch",{{256,192,77},{16384,8200,3001}}},
        {"one-40000",{{256},{40000}}}};
    bool ok=true;
    if(argc==2 && !std::strcmp(argv[1],"--cpu")) {
        uint64_t seed=1;
        for(auto &[label,c]:cases) { std::printf("%s\n",label.c_str()); ok&=simulate(c,seed++); }
        std::puts(ok?"CPU PASS":"CPU FAIL");
        return ok?0:1;
    }
    Device gpu;
    {
        Timing timing(gpu);
        std::vector<std::unique_ptr<Text>> own;
        std::vector<const Text*> texts;
        std::vector<std::string> names={"shipped","edited"};
        for(int i=1;i<argc;++i) names.push_back(argv[i]);   // further texts, timed only
        for(auto &n:names) { own.emplace_back(new Text(n)); texts.push_back(own.back().get()); }
        uint64_t seed=1;
        for(auto &[label,c]:cases) ok&=test(gpu,timing,c,seed++,texts,label);
    }
    std::puts(ok?"PASS":"FAIL");
    return ok?0:1;
}
