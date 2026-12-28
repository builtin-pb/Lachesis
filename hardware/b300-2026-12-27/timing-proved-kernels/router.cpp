// FlashInfer's DeepSeek-V3 router, shipped and edited, at the same addresses:
// the producer and the dependent cluster as host.md of Kernels/DeepSeekRouter calls them.
// `router --cpu` checks the oracle and the controls without a device.
#include "gpu.hpp"
#include <array>
#include <memory>
#include <numeric>
#include <random>
using namespace std;
using Words=vector<uint32_t>;
constexpr uint32_t poison=0xa5a5a5a5, none=0xffffffff;
constexpr double slack=1/4000.;            // choice.md: a score's error beyond the bias's rounding

static float value(uint16_t b) { uint32_t w=uint32_t(b)<<16; float x; memcpy(&x,&w,4); return x; }
static uint16_t save(double x) {           // to nearest even, normal range
    if(x==0) return 0;
    int shift=7-ilogb(x);
    float y=float(ldexp(nearbyint(ldexp(x,shift)),-shift));
    uint32_t w; memcpy(&w,&y,4);
    return uint16_t(w>>16);
}

struct Case {
    string label;
    int n,t; bool bf;                      // rows, tile width, bf16 logits (vLLM) or fp32 (SGLang)
    int slots() const { return 8*n; }
    int tiles() const { int b=min(slots(),256); return b+(slots()-b)/t; }
    double scale() const { return bf ? 1. : 2.5; }
};

struct Inputs {
    vector<float> logits,bias;
    explicit Inputs(const Case &c):logits(256*c.n),bias(256) {
        mt19937 g(20261227+c.n);
        normal_distribution<double> z(-1,2);
        for(auto &x:logits) { x=float(z(g)); if(c.bf) x=value(save(x)); }
        // Corrections near 5, where the kernel's bf16 rounding is coarse, as in a real layer.
        for(auto &x:bias) x=float(5+.25*(int(g()%2001)-1000)/1000.);
    }
};

struct Output { Words scratch,padded,place,token,batch,limit,tiles,packed; vector<uint16_t> weight; };

// The exact rule on the corrections as the kernel rounds them.
struct Oracle {
    const Case &c;
    vector<double> v,s;
    Oracle(const Case &k,const Inputs &in):c(k) {
        for(int i=0;i<256*c.n;++i) {
            v.push_back(1/(1+exp(-double(in.logits[i]))));
            s.push_back(v.back()+value(save(in.bias[i%256])));
        }
    }
    array<double,8> groups(int r) const {
        array<double,8> u;
        for(int h=0;h<8;++h) {
            vector<double> x(s.begin()+256*r+32*h,s.begin()+256*r+32*h+32);
            sort(x.rbegin(),x.rend()); u[h]=x[0]+x[1];
        }
        return u;
    }
    vector<int> best(int r,vector<bool> kept={}) const {
        auto u=groups(r);
        vector<int> g(8); iota(g.begin(),g.end(),0);
        stable_sort(g.begin(),g.end(),[&](int a,int b){return u[a]>u[b];});
        if(kept.empty()) kept.assign(8,false);
        for(int h:g) if(count(kept.begin(),kept.end(),true)<4) kept[h]=true;
        vector<int> e;
        for(int i=0;i<256;++i) if(kept[i/32]) e.push_back(i);
        stable_sort(e.begin(),e.end(),[&](int a,int b){return s[256*r+a]>s[256*r+b];});
        return e;
    }
    // Empty if row r's eight packed records are an admitted choice with its weights.
    string row(int r,const uint32_t *rec) const {
        vector<bool> kept(8,false), won(256,false);
        double low=INFINITY, sum=1e-20, before=INFINITY;
        for(int j=0;j<8;++j) {
            uint32_t e=rec[j]>>16;
            if(e>=256 || won[e]) return "expert absent or repeated";
            won[e]=true; kept[e/32]=true;
            double q=s[256*r+e];
            if(q>before+2*slack) return "order";
            before=q; low=min(low,q); sum+=v[256*r+e];
        }
        if(count(kept.begin(),kept.end(),true)>4) return "more than four groups";
        auto u=groups(r);
        auto e=best(r,kept);               // fills up to four groups, best first
        for(int i:e) kept[i/32]=true;
        double worst=INFINITY;
        for(int h=0;h<8;++h) if(kept[h]) worst=min(worst,u[h]);
        for(int h=0;h<8;++h) if(!kept[h] && u[h]>worst+4*slack) return "a better group was left out";
        for(int i:e) if(!won[i] && s[256*r+i]>low+2*slack) return "a better expert was left out";
        for(int j=0;j<8;++j) {             // my tolerance, the claim gives none
            double w=c.scale()*v[256*r+(rec[j]>>16)]/sum;
            if(!(fabs(value(uint16_t(rec[j]))-w)<=w/256+c.scale()*0x1p-9/sum)) return "weight";
        }
        return "";
    }
    string check(const Output &o) const {
        const int x=c.slots(), m=c.tiles();
        for(int r=0;r<c.n;++r) if(auto e=row(r,&o.packed[8*r]); !e.empty()) return e+" in row "+to_string(r);
        for(int i=0;i<x;++i) if(o.weight[i]!=uint16_t(o.packed[i])) return "copied weight";
        if(o.scratch!=Words(512,0)) return "scratch";
        vector<int> n(256),first(256);
        for(auto p:o.packed) ++n[p>>16];
        Words batch(m,poison),limit(m,poison),token(m*c.t+1,poison);
        vector<bool> used(m*c.t);
        int u=0;
        for(int e=0;e<256;++e) {
            first[e]=u*c.t;
            int end=first[e]+n[e];
            for(;u*c.t<end;++u) { batch.at(u)=e; limit.at(u)=min(end,(u+1)*c.t); }
            for(int p=end;p<u*c.t;++p) token.at(p)=none;
        }
        if(o.tiles[0]!=unsigned(u) || o.padded[0]!=unsigned(u*c.t)) return "totals";
        if(o.batch!=batch || o.limit!=limit) return "tile list";
        for(int i=0;i<x;++i) {
            int e=o.packed[i]>>16; uint32_t p=o.place[i];
            if(p<unsigned(first[e]) || p>=unsigned(first[e]+n[e]) || used[p]) return "place";
            used[p]=true; token[p]=i/8;
        }
        return o.token==token ? "" : "token map or padding";
    }
    // A correct output, tickets in slot order.
    Output simulate() const {
        const int x=c.slots(), m=c.tiles();
        Output o{Words(512,0),Words(1),Words(x),Words(m*c.t+1,poison),Words(m,poison),Words(m,poison),Words(1),Words(x),vector<uint16_t>(x)};
        for(int r=0;r<c.n;++r) {
            auto e=best(r); double sum=1e-20;
            for(int j=0;j<8;++j) sum+=v[256*r+e[j]];
            for(int j=0;j<8;++j) {
                auto w=save(c.scale()*v[256*r+e[j]]/sum);
                o.weight[8*r+j]=w; o.packed[8*r+j]=uint32_t(e[j])<<16|w;
            }
        }
        int u=0;
        for(int e=0;e<256;++e) {
            int p=u*c.t;
            for(int i=0;i<x;++i) if(int(o.packed[i]>>16)==e) { o.place[i]=p; o.token[p++]=i/8; }
            for(;u*c.t<p;++u) { o.batch[u]=e; o.limit[u]=min(p,(u+1)*c.t); }
            for(;p<u*c.t;++p) o.token[p]=none;
        }
        o.tiles[0]=u; o.padded[0]=u*c.t;
        return o;
    }
};

// Host-side controls: each must be refused.
static bool refuses(const Oracle &x,Output o,const string &tag) {
    auto bad=[&](const char *what,const Output &y) {
        auto why=x.check(y);
        printf("control %s %s: %s\n",tag.c_str(),what,why.empty()?"MISSED":why.c_str());
        return !why.empty();
    };
    bool ok=true;
    auto y=o; y.packed[0]^=0x4000; ok&=bad("flipped byte of a record",y);
    y=o; y.limit[0]^=1; ok&=bad("flipped limit bit",y);
    size_t j=1; while(j<o.packed.size() && o.packed[j]>>16==o.packed[0]>>16) ++j;
    if(j==o.packed.size()) { printf("control %s MISSED: all records name one expert\n",tag.c_str()); return false; }
    y=o; swap(y.place[0],y.place[j]); ok&=bad("two places exchanged",y);
    y=o; for(int i=0;i<8;++i) swap(y.packed[i],y.packed[8+i]); ok&=bad("two rows' records exchanged",y);
    return ok;
}

struct alignas(8) Args {
    unsigned char bytes[224]{};
    template<class V> void set(int off,V n) { memcpy(bytes+off,&n,sizeof n); }
};
struct Text {
    string name; Entry fp32,bf16,cluster;
    explicit Text(const string &n):name(n),fp32("router-fp32-"+n,{224}),bf16("router-bf16-"+n,{224}),cluster("router-kernel-"+n,{224}) {}
};
struct Call {
    const Device &gpu; const Case &c; const Inputs &in;
    Buffer scratch,padded,place,token,batch,limit,tiles,weight,logits,packed,bias;
    vector<uint16_t> half;
    Args main,cluster;
    Call(const Device &g,const Case &k,const Inputs &i):gpu(g),c(k),in(i) {
        const int x=c.slots(), m=c.tiles();
        scratch.allocate(2048); padded.allocate(4); place.allocate(4*x); token.allocate(4*(m*c.t+1));
        batch.allocate(4*m); limit.allocate(4*m); tiles.allocate(4); weight.allocate(2*x); packed.allocate(4*x);
        for(float z:in.logits) half.push_back(save(z));
        if(c.bf) logits.input(half); else logits.input(in.logits);
        bias.input(in.bias);
        main.set(0,uint16_t(257));
        for(auto [off,b]:vector<pair<int,Buffer*>>{{8,&scratch},{16,&padded},{24,&place},{40,&token},{48,&batch},
                {56,&limit},{64,&tiles},{72,&weight},{88,&logits},{168,&packed},{176,&bias}}) main.set(off,b->ptr);
        main.set(96,c.n); main.set(100,256); main.set(104,int(log2(c.t))); main.set(108,c.t); main.set(120,256);
        main.set(132,c.n); main.set(136,8); main.set(184,0x102008); main.set(188,8); main.set(192,32); main.set(196,4);
        main.set(200,8); main.set(204,0x80000001u); main.set(208,2); main.set(212,1);
        main.set(216,float(c.scale())); main.set(220,1e-20f);
        cluster=main; cluster.set(8,CUdeviceptr(0));
    }
    void launch(CUfunction f,int blocks,Args &a) {
        CUlaunchAttribute early{};
        early.id=CU_LAUNCH_ATTRIBUTE_PROGRAMMATIC_STREAM_SERIALIZATION;
        early.value.programmaticStreamSerializationAllowed=1;
        CUlaunchConfig cfg{unsigned(blocks),1,1,256,1,1,0,gpu.stream,&early,1};
        void *argv[]={&a};
        CALL(cuLaunchKernelEx(&cfg,f,argv,nullptr));
    }
    vector<Timing::Step> steps(const Text &t) {
        return {[&]{ launch(c.bf?t.bf16.fn:t.fp32.fn,c.n,main); },[&]{ launch(t.cluster.fn,8,cluster); }};
    }
    void clear() { for(auto b:{&scratch,&padded,&place,&token,&batch,&limit,&tiles,&weight,&packed}) b->fill(0xa5,gpu.stream); }
    Output read() const {
        gpu.sync();
        return {scratch.read<uint32_t>(),padded.read<uint32_t>(),place.read<uint32_t>(),token.read<uint32_t>(),
            batch.read<uint32_t>(),limit.read<uint32_t>(),tiles.read<uint32_t>(),packed.read<uint32_t>(),weight.read<uint16_t>()};
    }
    Output run(const Text &t) { clear(); for(auto &s:steps(t)) s(); return read(); }
    bool intact() const {
        bool ok=c.bf ? logits.same(half) : logits.same(in.logits);
        ok&=bias.same(in.bias);
        for(auto b:{&scratch,&padded,&place,&token,&batch,&limit,&tiles,&weight,&logits,&packed,&bias}) ok&=b->intact();
        if(!ok) puts("FAILED an input or a guard changed");
        return ok;
    }
};

// Rows inside an expert come in the order of its tickets, which is free: they
// are reported. Everything else must agree in every word.
static bool compare(const Output &x,const Output &y,const char *tag) {
    auto diff=[](const auto &a,const auto &b){ long n=0; for(size_t i=0;i<a.size();++i) n+=a[i]!=b[i]; return n; };
    long fixed=diff(x.scratch,y.scratch)+diff(x.padded,y.padded)+diff(x.batch,y.batch)+diff(x.limit,y.limit)+
        diff(x.tiles,y.tiles)+diff(x.packed,y.packed)+diff(x.weight,y.weight);
    printf("compare %s records, weights, tiles, totals differ=%ld; places in another order=%ld of %zu, tokens=%ld\n",
        tag,fixed,diff(x.place,y.place),x.place.size(),diff(x.token,y.token));
    return fixed==0;
}

static bool test(const Device &gpu,Timing &timing,const Case &c,const Text *const texts[2]) {
    printf("\ncase %s rows=%d tile=%d logits=%s scale=%.1f\n",c.label.c_str(),c.n,c.t,c.bf?"bf16":"fp32",c.scale());
    Inputs in(c); Oracle oracle(c,in); Call call(gpu,c,in);
    bool ok=true;
    Output got[2][2];
    auto judge=[&](const Output &o,const string &tag) {
        auto why=oracle.check(o);
        printf("check %s %s\n",tag.c_str(),why.empty()?"ok":why.c_str());
        return why.empty();
    };
    for(int r=0;r<2;++r) for(int t=0;t<2;++t) {
        got[t][r]=call.run(*texts[t]);
        ok&=judge(got[t][r],texts[t]->name) && call.intact();
    }
    ok&=compare(got[0][0],got[0][1],"shipped-twice");
    ok&=compare(got[1][0],got[1][1],"edited-twice");
    ok&=compare(got[0][0],got[1][0],"shipped-edited");
    vector<string> names{"shipped","edited"};
    timing.run(c.label,names,{"producer","cluster"},[&](int){ call.clear(); },[&](int t){ return call.steps(*texts[t]); });
    ok&=judge(call.read(),"after-timing");
    // Queueing hundreds of launches takes the host longer, so keep the device busy longer.
    auto hold=[&]{ for(int i=0;i<8;++i) timing.busy.fill(0,gpu.stream); };
    timing.run(c.label+"-both-x100",names,{"producer","cluster"},[&](int){ call.clear(); hold(); },[&](int t){ return call.steps(*texts[t]); },100);
    // The records stay, so the cluster alone can repeat.
    timing.run(c.label+"-cluster-x200",names,{"cluster"},[&](int){ hold(); },[&](int t){ return vector<Timing::Step>{call.steps(*texts[t])[1]}; },200);
    ok&=judge(call.read(),"after-bursts") && call.intact();
    for(int t=0;t<2;++t) {
        ok&=refuses(oracle,got[t][0],texts[t]->name);
        // One token's logits reversed on the device: its row must be refused, the rest unmoved.
        int r=c.n/2; size_t w=c.bf?2:4;
        auto rows=in.logits; reverse(rows.begin()+256*r,rows.begin()+256*(r+1));
        vector<uint16_t> h; for(float z:rows) h.push_back(save(z));
        CALL(cuMemcpyHtoD(call.logits.ptr+256*w*r,c.bf?(void*)&h[256*r]:(void*)&rows[256*r],256*w));
        auto o=call.run(*texts[t]);
        CALL(cuMemcpyHtoD(call.logits.ptr+256*w*r,c.bf?(void*)&call.half[256*r]:(void*)&in.logits[256*r],256*w));
        bool other=true;
        for(int i=0;i<c.slots();++i) if(i/8!=r) other&=o.packed[i]==got[t][0].packed[i];
        auto why=oracle.row(r,&o.packed[8*r]);
        printf("control %s changed logits: %s, other rows %s\n",texts[t]->name.c_str(),why.empty()?"MISSED":why.c_str(),other?"unmoved":"MOVED");
        ok&=!why.empty() && other && call.intact();
    }
    printf("case %s %s\n",c.label.c_str(),ok?"PASS":"FAIL");
    return ok;
}

int main(int argc,char **argv) {
    setvbuf(stdout,nullptr,_IOLBF,0);
    const Case cases[]={{"vllm-32",32,8,true},{"vllm-256",256,8,true},{"sglang-32",32,8,false},{"sglang-256",256,8,false}};
    bool ok=true;
    if(argc==2 && !strcmp(argv[1],"--cpu")) {
        for(auto &c:cases) {
            Inputs in(c); Oracle x(c,in); auto o=x.simulate();
            auto why=x.check(o);
            printf("%s simulated: %s\n",c.label.c_str(),why.empty()?"ok":why.c_str());
            ok&=why.empty() && refuses(x,o,"simulated");
            int r=c.n/2; auto rows=in; reverse(rows.logits.begin()+256*r,rows.logits.begin()+256*(r+1));
            auto y=Oracle(c,rows).simulate();
            why=x.row(r,&y.packed[8*r]);
            printf("control simulated changed logits: %s\n",why.empty()?"MISSED":why.c_str());
            ok&=!why.empty();
        }
        puts(ok?"CPU PASS":"CPU FAIL");
        return ok?0:1;
    }
    Device gpu;
    {
        Timing timing(gpu);
        Text shipped("shipped"),edited("edited");
        const Text *texts[]={&shipped,&edited};
        for(auto &c:cases) ok&=test(gpu,timing,c,texts);
    }
    puts(ok?"PASS":"FAIL");
    return ok?0:1;
}
