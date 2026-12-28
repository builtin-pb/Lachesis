// FlashInfer's top-k mask as vLLM calls it, shipped and with one more fence, at
// the same addresses and on one shared state buffer (host.md of Kernels/TopkMask).
// `topk --cpu` checks the oracle and the controls without a device.
#include "gpu.hpp"
#include <random>
using namespace std;
using Words=vector<uint32_t>;
constexpr uint32_t minusInf=0xff800000;
static uint32_t bits(float x) { uint32_t w; memcpy(&w,&x,4); return w; }

struct Case { string label; int rows,vocab; int chunk() const { return 4*((vocab+11)/12); } };
struct Inputs { Words x; vector<int> k; };

static Inputs draw(const Case &c,bool mixed) {
    Inputs in{Words(size_t(c.rows)*c.vocab),vector<int>(c.rows,20)};
    #pragma omp parallel for num_threads(8)
    for(int r=0;r<c.rows;++r) {
        mt19937 g(1000*r+c.vocab+mixed);
        normal_distribution<float> z(0,4);
        uint32_t *x=&in.x[size_t(r)*c.vocab];
        for(int i=0;i<c.vocab;++i) x[i]=bits(z(g));
        if(!mixed) continue;
        auto some=[&](int n,auto f){ for(int i=0;i<n;++i) f(x[g()%c.vocab]); };
        switch(r%8) {
        case 0: in.k[r]=1; break;
        case 1: in.k[r]=c.vocab; some(9,[](uint32_t &w){w=0x7fc00000;}); break;      // no top-k, NaNs and all
        case 2: for(int i=0;i<c.vocab;++i) x[i]=bits(float(int(g()%64))); break;     // many ties at the cut
        case 3: in.k[r]=1000; some(c.vocab/2,[](uint32_t &w){w=minusInf;}); break;   // after min-p
        case 4: fill(x,x+c.vocab,0); for(int i=0;i<19;++i) x[i*977]=bits(1); x[77]=1; break;  // subnormal at the cut
        case 5: some(7,[](uint32_t &w){w=0x7fc00000;}); some(7,[](uint32_t &w){w=0xffc00001;}); break;
        case 6: some(200,[](uint32_t &w){w=0x7fffffff;}); break;                     // the k-th is a NaN
        case 7: in.k[r]=c.vocab-1; some(40,[](uint32_t &w){w=0x80000000;}); break;
        }
    }
    return in;
}

// Spec.lean: the k-th word in the order of keys, then an FP32 comparison with flush to zero.
static uint32_t key(uint32_t w) { return w>>31 ? ~w : w|0x80000000; }
static Words exact(const Case &c,const Inputs &in) {
    Words y(in.x.size());
    #pragma omp parallel for num_threads(8)
    for(int r=0;r<c.rows;++r) {
        const uint32_t *x=&in.x[size_t(r)*c.vocab]; uint32_t *out=&y[size_t(r)*c.vocab];
        if(in.k[r]==c.vocab) { copy_n(x,c.vocab,out); continue; }
        Words w(c.vocab);
        transform(x,x+c.vocab,w.begin(),key);
        nth_element(w.begin(),w.begin()+in.k[r]-1,w.end(),greater<>());
        uint32_t p=w[in.k[r]-1]; p=p>>31 ? p^0x80000000 : ~p;
        auto flush=[](uint32_t b){ if(!(b&0x7f800000)) b&=0x80000000; float f; memcpy(&f,&b,4); return f; };
        for(int i=0;i<c.vocab;++i) out[i]=flush(x[i])>=flush(p) ? x[i] : minusInf;   // false on a NaN
    }
    return y;
}
struct Diff { long words=0, rows=0; int first=-1; };
static Diff differ(const Case &c,const Words &a,const Words &b,const string &tag) {
    Diff d;
    for(int r=0;r<c.rows;++r) {
        long n=0;
        for(size_t i=size_t(r)*c.vocab;i<size_t(r+1)*c.vocab;++i) n+=a[i]!=b[i];
        if(n && !d.rows++) d.first=r;
        d.words+=n;
    }
    printf("compare %s differ=%ld of %zu words, in %ld rows",tag.c_str(),d.words,a.size(),d.rows);
    if(d.rows) printf(", first row %d",d.first);
    puts("");
    return d;
}
// Host copies: one flipped byte, and two rows' answers exchanged.
static bool refused(const Case &c,const Words &want,Words y,const string &tag) {
    y[12345]^=0x01000000;
    bool ok=differ(c,y,want,tag+"-control-byte").words==1;
    y[12345]^=0x01000000;
    swap_ranges(y.begin(),y.begin()+c.vocab,y.begin()+c.vocab);
    return (differ(c,y,want,tag+"-control-rows").rows==2) && ok;
}
// The row's largest logit sunk, or its k one higher. Only that row may change.
static Inputs altered(const Case &c,Inputs in,int r,bool logit) {
    if(!logit) { ++in.k[r]; return in; }
    auto at=in.x.begin()+size_t(r)*c.vocab;
    *max_element(at,at+c.vocab,[](uint32_t a,uint32_t b){return key(a)<key(b);})=bits(-1000);
    return in;
}

struct Text { string name; Entry e; explicit Text(const string &n):name(n),e("topk-"+n,{8,8,8,4,4,4,8,4,4}) {
    CALL(cuFuncSetAttribute(e.fn,CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES,2080+4*57588));
} };
struct Call {
    const Device &gpu; const Case &c; const Buffer &state;
    Buffer k,x,y;
    Call(const Device &g,const Case &s,const Buffer &b,const Inputs &in):gpu(g),c(s),state(b) {
        k.input(in.k); x.input(in.x); y.allocate(x.bytes);
        CALL(cuCtxSynchronize());
    }
    void set(const Inputs &in) { k.input(in.k); x.input(in.x); CALL(cuCtxSynchronize()); }
    void launch(const Text &t) {
        unsigned zero=0,vocab=c.vocab,rows=c.rows,chunk=c.chunk(),blocks=3;
        void *argv[]={&x.ptr,&y.ptr,&k.ptr,&zero,&vocab,&rows,(void*)&state.ptr,&chunk,&blocks};
        CALL(cuLaunchKernel(t.e.fn,3*min(49,c.rows),1,1,1024,1,1,2080+4*chunk,gpu.stream,argv,nullptr));
    }
    Words run(const Text &t) { y.fill(0xa5,gpu.stream); launch(t); gpu.sync(); return y.read<uint32_t>(); }
    bool intact(const Inputs &in) const {
        bool ok=k.same(in.k) && x.same(in.x) && k.intact() && x.intact() && y.intact() && state.intact();
        for(auto w:state.read<uint32_t>()) ok&=w==0;   // as the next call needs it
        if(!ok) puts("FAILED an input or a guard changed, or the state is not zero");
        return ok;
    }
};

static bool test(const Device &gpu,Timing &timing,const Case &c,const Buffer &state,const vector<const Text*> &texts) {
    bool ok=true;
    for(bool mixed:{false,true}) {
        printf("\ncase %s rows=%d vocabulary=%d blocks=%d %s\n",c.label.c_str(),c.rows,c.vocab,3*min(49,c.rows),
            mixed?"mixed k, ties, NaNs, subnormals":"k=20");
        Inputs in=draw(c,mixed);
        Words want=exact(c,in), got[2][2];
        Call call(gpu,c,state,in);
        for(int r=0;r<2;++r) for(int t=0;t<2;++t) {
            got[t][r]=call.run(*texts[t]);
            ok&=differ(c,got[t][r],want,texts[t]->name+"-exact").words==0 && call.intact(in);
        }
        ok&=differ(c,got[0][0],got[0][1],"shipped-twice").words==0;
        ok&=differ(c,got[1][0],got[1][1],"edited-twice").words==0;
        ok&=differ(c,got[0][0],got[1][0],"shipped-edited").words==0;
        if(!mixed) {
            vector<string> names{"shipped","edited"};
            auto before=[&](int){ call.y.fill(0xa5,gpu.stream); };
            auto steps=[&](int t){ return vector<Timing::Step>{[&,t]{ call.launch(*texts[t]); }}; };
            timing.run(c.label,names,{"mask"},before,steps);
            timing.run(c.label+"-x20",names,{"mask"},before,steps,20);
            gpu.sync();
            ok&=differ(c,call.y.read<uint32_t>(),want,"after-timing-exact").words==0 && call.intact(in);
        }
        for(int t=0;t<2;++t) {
            ok&=refused(c,want,got[t][0],texts[t]->name);
            if(mixed) continue;
            for(bool logit:{true,false}) {
                int r=c.rows/2;
                call.set(altered(c,in,r,logit));
                auto d=differ(c,call.run(*texts[t]),want,texts[t]->name+(logit?"-control-logit":"-control-k"));
                ok&=d.rows==1 && d.first==r;
            }
            call.set(in);
        }
        ok&=call.intact(in);
    }
    printf("case %s %s\n",c.label.c_str(),ok?"PASS":"FAIL");
    return ok;
}

int main(int argc,char **argv) {
    setvbuf(stdout,nullptr,_IOLBF,0);
    const Case cases[]={{"qwen3-32",32,151936},{"deepseek-128",128,129280}};
    bool ok=true;
    if(argc==2 && !strcmp(argv[1],"--cpu")) {
        for(auto &c:cases) for(bool mixed:{false,true}) {
            Inputs in=draw(c,mixed);
            auto want=exact(c,in);
            printf("%s %s kept",c.label.c_str(),mixed?"mixed":"k=20");
            for(int r=0;r<8;++r) printf(" %ld",long(count_if(&want[size_t(r)*c.vocab],&want[size_t(r+1)*c.vocab-1]+1,[](uint32_t w){return w!=minusInf;})));
            puts("");
            ok&=refused(c,want,want,"simulated");
            if(!mixed) for(bool logit:{true,false}) {
                auto d=differ(c,exact(c,altered(c,in,c.rows/2,logit)),want,logit?"simulated-control-logit":"simulated-control-k");
                ok&=d.rows==1 && d.first==c.rows/2;
            }
        }
        puts(ok?"CPU PASS":"CPU FAIL");
        return ok?0:1;
    }
    Device gpu;
    {
        Timing timing(gpu);
        Buffer state(1<<20);
        state.fill(0,gpu.stream);          // once, as the host does
        Text shipped("shipped"),edited("edited");
        for(auto &c:cases) ok&=test(gpu,timing,c,state,{&shipped,&edited});
    }
    puts(ok?"PASS":"FAIL");
    return ok?0:1;
}
