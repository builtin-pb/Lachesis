// Tail soak. Share the exact five-launch setup with cheaper5.
#include "reference.hpp"
#include <cuda.h>
#include <string>

using namespace backward;

static void cudaCheck(CUresult rc,const char *what,int line) {
    if(rc==CUDA_SUCCESS) return;
    const char *why=nullptr;
    cuGetErrorString(rc,&why);
    std::fprintf(stderr,"CUDA error %d at %d %s (%s)\n",int(rc),line,what,why?why:"unknown");
    std::exit(2);
}
#define CALL(expr) cudaCheck((expr),#expr,__LINE__)

struct Entry {
    CUmodule module{};
    CUfunction fn{};
    void load(const std::string &stem,std::initializer_list<size_t> sizes) {
        std::string path=stem+".cubin";
        std::printf("loading %s\n",path.c_str());
        CALL(cuModuleLoad(&module,path.c_str()));
        unsigned count;
        CALL(cuModuleGetFunctionCount(&count,module));
        require(count==1,"expected a single entry");
        CALL(cuModuleEnumerateFunctions(&fn,1,module));
        size_t i=0;
        for(size_t size:sizes) {
            size_t off,actual;
            CALL(cuFuncGetParamInfo(fn,i,&off,&actual));
            require(size==actual,"unexpected parameter width");
            ++i;
        }
    }
    ~Entry() { if(module) CALL(cuModuleUnload(module)); }
};
struct Program {
    Entry pre,main,pq,pkv;
    explicit Program(const std::string &suffix,const std::string &kernel) {
        pre.load("pre-"+suffix,{56,56,40,40,40,40,4,4,4,12,4});
        main.load("kernel-"+kernel,{16,16,16,16,16,40,40,16,16,40,40,40,40,40,
                  128,128,128,128,128,128,128,64,64,64,64,64,4,4,4,4,4,12,4});
        pq.load("postq-"+suffix,{40,56,4,32,4,4,4,12,4});
        pkv.load("postkv-"+suffix,{40,48,4,32,4,4,4,12,4});
        CALL(cuFuncSetAttribute(main.fn,CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES,231424));
    }
};

struct Buffer {
    static constexpr size_t guard=4096;
    CUdeviceptr ptr{};
    size_t bytes{};
    void allocate(size_t n) {
        bytes=n;
        CUdeviceptr start;
        CALL(cuMemAlloc(&start,n+2*guard));
        ptr=start+guard;
        CALL(cuMemsetD8(start,0xa5,guard));
        CALL(cuMemsetD8(ptr+n,0xa5,guard));
    }
    template<typename T> void input(const std::vector<T> &v) {
        allocate(v.size()*sizeof(T));
        CALL(cuMemcpyHtoD(ptr,v.data(),bytes));
    }
    template<typename T> bool same(const std::vector<T> &v) const {
        std::vector<T> copy(v.size());
        CALL(cuMemcpyDtoH(copy.data(),ptr,bytes));
        return std::memcmp(copy.data(),v.data(),bytes)==0;
    }
    bool intact() const {
        unsigned char x[guard];
        for(auto addr:{ptr-guard,ptr+bytes}) {
            CALL(cuMemcpyDtoH(x,addr,guard));
            for(unsigned char b:x) if(b!=0xa5) return false;
        }
        return true;
    }
    ~Buffer() { if(ptr) CALL(cuMemFree(ptr-guard)); }
};

// Field offsets are byte offsets in Contract.lean. Driver parameters are
// separate by-value objects, including the seven real CUtensorMaps.
struct alignas(64) Arg {
    uint8_t data[128]{};
    void word(int at,uint32_t n) { std::memcpy(data+at,&n,4); }
    void wide(int at,uint64_t n) { std::memcpy(data+at,&n,8); }
    void scratch(const Buffer &b,int stride,int groups,bool post=false) {
        wide(0,b.ptr);
        wide(post?32:24,stride);
        wide(post?24:32,stride*groups);
    }
    void map(const Buffer &b,Shape c,bool query,int height) {
        CUtensorMap t{};
        const cuuint64_t qdims[]={128,4,unsigned(c.m),2*H,B};
        const cuuint64_t kdims[]={128,unsigned(c.n),H,B};
        const cuuint64_t qstr[]={256,2048*H,1024,2048*H*unsigned(c.m)};
        const cuuint64_t kstr[]={256*H,256,256*H*unsigned(c.n)};
        const cuuint32_t qbox[]={64,4,unsigned(height),1,1};
        const cuuint32_t kbox[]={64,unsigned(height),1,1};
        const cuuint32_t step[]={1,1,1,1,1};
        CALL(cuTensorMapEncodeTiled(&t,CU_TENSOR_MAP_DATA_TYPE_BFLOAT16,query?5:4,
             reinterpret_cast<void *>(b.ptr),query?qdims:kdims,query?qstr:kstr,
             query?qbox:kbox,step,CU_TENSOR_MAP_INTERLEAVE_NONE,CU_TENSOR_MAP_SWIZZLE_128B,
             CU_TENSOR_MAP_L2_PROMOTION_NONE,CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE));
        static_assert(sizeof(t)==sizeof(data));
        std::memcpy(data,&t,sizeof(t));
    }
};

struct Launch {
    Arg arg[33];
    CUlaunchConfig cfg{};
    CUlaunchAttribute attr{};
    void setup(CUstream stream,int gx,int gy,int threads,int dyn) {
        cfg.gridDimX=gx; cfg.gridDimY=gy; cfg.gridDimZ=B;
        cfg.blockDimX=threads; cfg.blockDimY=1; cfg.blockDimZ=1;
        cfg.sharedMemBytes=dyn;
        cfg.hStream=stream;
        if(threads==512) {
            attr.id=CU_LAUNCH_ATTRIBUTE_CLUSTER_DIMENSION;
            attr.value.clusterDim={2,1,1};
        } else if(threads==256) {
            attr.id=CU_LAUNCH_ATTRIBUTE_PROGRAMMATIC_STREAM_SERIALIZATION;
            attr.value.programmaticStreamSerializationAllowed=1;
        } else return;
        cfg.attrs=&attr;
        cfg.numAttrs=1;
    }
    void run(const Entry &e) {
        void *argv[33];
        for(int i=0;i<33;++i) argv[i]=arg[i].data;
        CALL(cuLaunchKernelEx(&cfg,e.fn,argv,nullptr));
    }
};

struct Call {
    const Reference &ref;
    Shape c;
    CUstream stream{};
    Buffer q,k,vv,o,g,l,dot,log2,acc[3],out[3];
    Launch pre,main,post[3];
    explicit Call(const Reference &r):ref(r),c(r.c) {
        CALL(cuStreamCreate(&stream,CU_STREAM_NON_BLOCKING));
        q.input(r.q); k.input(r.k); vv.input(r.vv);
        o.input(r.o); g.input(r.g); l.input(r.l);
        dot.allocate(l.bytes); log2.allocate(l.bytes);
        for(int x=0;x<3;++x) {
            acc[x].allocate(4*B*c.groups(x)*c.stride(x));
            out[x].allocate(2*D*c.count(x));
        }
        int M=c.m, N=c.n, R=4*M;
        pre.setup(stream,M/32,2*H,256,0);
        for(int j=0;j<2;++j) {
            Arg &p=pre.arg[j];
            p.wide(0,j?g.ptr:o.ptr); p.word(8,M); p.word(12,D);
            p.wide(24,D); p.wide(32,QH*D); p.wide(40,4*D); p.wide(48,QH*D*M);
        }
        pre.arg[2].scratch(dot,R,2*H);
        pre.arg[3].wide(0,l.ptr); pre.arg[3].wide(16,M);
        pre.arg[3].wide(24,R); pre.arg[3].wide(32,QH*M);
        pre.arg[4].scratch(log2,R,2*H);
        pre.arg[5].scratch(acc[Q],c.stride(Q),2*H);

        main.setup(stream,2*c.pairs(),2*H,512,231424);
        Arg *p=main.arg;
        p[0].word(0,M); p[2].word(0,N);
        p[5]=pre.arg[4]; p[6]=pre.arg[2];
        p[11]=pre.arg[5];
        p[12].scratch(acc[V],c.stride(V),H);
        p[13].scratch(acc[K],c.stride(K),H);
        p[9]=p[12]; p[10]=p[13];
        p[14].map(q,c,true,16); p[15].map(q,c,true,32);
        p[16].map(k,c,false,128); p[17].map(k,c,false,256);
        p[18].map(vv,c,false,128);
        p[19].map(g,c,true,32); p[20].map(g,c,true,16);
        p[26].word(0,scalebits); p[27].word(0,base2bits);
        for(int x=0;x<3;++x) {
            post[x].setup(stream,x==Q ? M/32 : (N+127)/128,c.groups(x),128,32768);
            Arg *s=post[x].arg;
            s[0].scratch(acc[x],c.stride(x),c.groups(x),true);
            s[1].wide(0,out[x].ptr); s[1].word(12,c.rows(x)); s[1].word(20,D);
            s[1].wide(24,c.rows(x)*c.heads(x)*D);
            s[1].wide(32,x==Q?D:H*D); s[1].wide(40,x==Q?QH*D:D);
            if(x==Q) s[1].wide(48,4*D);
            s[2].word(0,x==V ? 0x3f800000 : scalebits);
        }
        CALL(cuCtxSynchronize());
        std::printf("same pointers Q=%llx K=%llx V=%llx G=%llx dQ=%llx dK=%llx dV=%llx\n",
                    q.ptr,k.ptr,vv.ptr,g.ptr,out[Q].ptr,out[K].ptr,out[V].ptr);
    }
    ~Call() { CALL(cuStreamDestroy(stream)); }

    void run(const Program &program) {
        // Begin each call with fresh dK/dV zeros. Poison everything that
        // the program should itself initialize. Only pre can clear dQ.
        for(auto b:{&dot,&log2,&acc[Q],&out[Q],&out[K],&out[V]})
            CALL(cuMemsetD8Async(b->ptr,0xff,b->bytes,stream));
        for(auto b:{&acc[K],&acc[V]}) CALL(cuMemsetD8Async(b->ptr,0,b->bytes,stream));
        CALL(cuStreamSynchronize(stream)); // nothing in flight when pre starts
        pre.run(program.pre);
        main.run(program.main);
        for(int x=0;x<3;++x) post[x].run(x==Q ? program.pq : program.pkv);
        CALL(cuStreamSynchronize(stream));
    }
    Gradients read() const {
        Gradients result;
        for(int x=0;x<3;++x) {
            result[x].resize(c.count(x)*D);
            CALL(cuMemcpyDtoH(result[x].data(),out[x].ptr,out[x].bytes));
        }
        return result;
    }
    bool verify() const {
        bool good=true;
        for(auto b:{&q,&k,&vv,&g,&o,&l,&dot,&log2,&acc[Q],&acc[K],&acc[V],&out[Q],&out[K],&out[V]}) {
            if(!b->intact()) {
                std::printf("guard changed at allocation %llx\n",b->ptr);
                good=false;
            }
        }
        if(!(q.same(ref.q) && k.same(ref.k) && vv.same(ref.vv) && g.same(ref.g)
                && o.same(ref.o) && l.same(ref.l))) {
            std::puts("input changed");
            good=false;
        }
        return good;
    }
};

#include <cfenv>
#include <map>
#include <set>

constexpr Shape tail{992,1019};
constexpr int focus=15713455, rounds=1000;
constexpr const char *variant[]={"shipped","a2p"};

// Cell coordinates and accumulator offsets from Accounting.lean.
// The output is contiguous [batch,row,head,feature], unlike the accumulator.
struct Cell {
    int x,id;
    bool operator<(Cell z) const { return x<z.x || (x==z.x && id<z.id); }
    int e() const { return id%D; }
    int h() const { return id/D%tail.heads(x); }
    int i() const { return id/D/tail.heads(x)%tail.rows(x); }
    int b() const { return id/D/tail.heads(x)/tail.rows(x); }
    int terms() const {
        return x==Q ? (std::min(tail.n,32*(i()/32+1)+tail.n-tail.m)+255)/256 : 2;
    }
    int pos() const {
        int group=x==Q?h()/4:h(), r=x==Q?4*i()+h()%4:i(), u=r%128;
        int off=x==Q?8192*(u/64)+4*(u%64)+256*(e()/64)+512*(e()%64/4):4*u+512*(e()/4);
        return (b()*tail.groups(x)+group)*tail.stride(x)+16384*(r/128)+off+e()%4;
    }
    void print() const {
        std::printf("%s flat=%d b=%d row=%d head=%d feature=%d accWord=%d",
                    names[x],id,b(),i(),h(),e(),pos());
    }
};
static uint32_t bits32(float z) {
    uint32_t u;
    std::memcpy(&u,&z,4);
    return u;
}
static BF post(int x,float z) {
    float scaled=z*(x==V?1.f:asFloat(scalebits));
    require(std::isfinite(scaled),"nonfinite replay");
    uint32_t u=bits32(scaled);
    return BF((u+0x7fff+((u>>16)&1))>>16);
}
static int rankBF(BF x) { return (x&0x8000) ? -(x&0x7fff) : int(x); }
static int ulps(BF a,BF b) { return std::abs(rankBF(a)-rankBF(b)); }
using State=std::pair<uint32_t,BF>;  // raw sum, actual output
using Orders=std::map<State,std::string>;
using Parts=std::array<uint32_t,4>;
static Orders orders(Cell y,const Parts &v) {
    std::string perm="0123";
    perm.resize(y.terms());
    Orders all;
    do {
        float z=0;
        for(char p:perm) z+=asFloat(v[p-'0']);
        all.emplace(State{bits32(z),post(y.x,z)},perm);
    } while(std::next_permutation(perm.begin(),perm.end()));
    return all;
}
static const char *witness(const Orders &o,State s) {
    auto it=o.find(s);
    return it==o.end()?"NONE":it->second.c_str();
}
static void controls() {
    require(std::fegetround()==FE_TONEAREST,"CPU rounding");
    require(post(V,asFloat(0x3f808000))==0x3f80 && post(V,asFloat(0xbf818000))==0xbf82,
            "ties to even");
    Cell y{Q,focus};
    require(y.b()==1 && y.i()==926 && y.h()==9 && y.e()==47 && y.terms()==4,"focus location");
    auto o=orders(y,{bits32(0x1p26f),bits32(1.f),bits32(-0x1p26f),0});
    require(o.size()==2 && o.count({0,0}) && o.count({bits32(1.f),post(Q,1.f)}),"order control");
    require(!o.count({0,BF(0x4000)}) && !o.count({bits32(2.f),post(Q,2.f)}),"bad replay accepted");
}

static uint32_t readWord(const Call &call,Cell y) {
    uint32_t r;
    CALL(cuMemcpyDtoH(&r,call.acc[y.x].ptr+4*y.pos(),4));
    return r;
}
struct Record {
    State baseline;
    Parts parts[2]{};
    Orders replay;
};
using Records=std::map<Cell,Record>;

// Extra diagnostic calls only. Keep the original O and L, the data of the
// active writer and the original binaries. All other contributions to the
// selected output vanish. Inspect FP32 before postprocessing quantization.
static bool isolate(Call &call,const Program &program,int t,Records &rows) {
    bool good=true;
    for(bool query:{true,false}) {
        const Words &src=query?call.ref.k:call.ref.g;
        auto &buf=query?call.k:call.g;
        for(int p=0;p<(query?tail.pairs():2);++p) {
            Words masked(src.size(),0);
            for(int r=0;r<tail.count(query?K:Q);++r) {
                int owner=query?(r/H%tail.n)/256:(r%QH)/4%2;
                if(owner==p) std::copy_n(src.data()+D*r,D,masked.data()+D*r);
            }
            CALL(cuMemcpyHtoD(buf.ptr,masked.data(),buf.bytes));
            CALL(cuCtxSynchronize());
            call.run(program);
            for(auto &[y,r]:rows) if((y.x==Q)==query) {
                uint32_t z=readWord(call,y);
                require(std::isfinite(asFloat(z)),"nonfinite isolated term");
                if(p<y.terms()) r.parts[t][p]=z;
                else if(asFloat(z)!=0) {
                    std::printf("unexpected contributor %s p=%d ",variant[t],p);
                    y.print();
                    std::printf(" term=%08x\n",z);
                    good=false;
                }
            }
        }
        CALL(cuMemcpyHtoD(buf.ptr,src.data(),buf.bytes));
        CALL(cuCtxSynchronize());
    }
    return call.verify() && good;
}

struct Observation {
    Cell y;
    int t,iteration;
    State state;
};

static bool soak(const Program &shipped,const Program &a2p) {
    controls();
    std::puts("controls PASS (two possible orders distinguished, flipped BF16 byte and impossible FP32 sum rejected)");
    std::printf("case B=%d QH=%d H=%d M=%d N=%d seed=%u calls/text=%d\n",
                B,QH,H,tail.m,tail.n,0x16b300u+tail.n,rounds);
    Reference ref(tail);
    ref.compute();
    Call call(ref);
    Gradients base,got;
    std::array<std::vector<uint32_t>,3> sums;
    const Cell target{Q,focus};
    Records rows;
    std::vector<Observation> diffs;
    std::map<State,int> seen[2];
    int changed[2]{},calls[2]{};
    bool ok=true;
    for(int i=1;i<=rounds;++i) for(int t=0;t<2;++t) {
        call.run(t?a2p:shipped);
        if(i==1 && t==0) {
            base=call.read();
            for(int x=0;x<3;++x) {
                sums[x].resize(call.acc[x].bytes/4);
                CALL(cuMemcpyDtoH(sums[x].data(),call.acc[x].ptr,call.acc[x].bytes));
                got[x].resize(base[x].size());
                for(auto w:base[x]) require(std::isfinite(value(w)),"bad reference word");
            }
            rows[target].baseline={sums[Q][target.pos()],base[Q][focus]};
        }
        int before=changed[t];
        for(int x=0;x<3;++x) {
            CALL(cuMemcpyDtoH(got[x].data(),call.out[x].ptr,call.out[x].bytes));
            // Skip equal spans only after a full bytewise comparison.
            const int words=int(got[x].size());
            for(int start=0;start<words;start+=16384) {
                int end=std::min(start+16384,words);
                if(!std::memcmp(base[x].data()+start,got[x].data()+start,2*(end-start))) continue;
                for(int j=start;j<end;++j) if(base[x][j]!=got[x][j]) {
                    Cell y{x,j};
                    rows[y].baseline={sums[x][y.pos()],base[x][j]};
                    diffs.push_back({y,t,i,{readWord(call,y),got[x][j]}});
                    ++changed[t];
                }
            }
        }
        ++seen[t][{readWord(call,target),got[Q][focus]}];
        if(before!=changed[t]) ++calls[t];
        if(t==1 && i%100==0) {
            std::printf("pairs=%d changed words shipped=%d a2p=%d\n",i,changed[0],changed[1]);
            if(!call.verify()) return false;
        }
    }
    std::printf("words/call dQ=%zu dK=%zu dV=%zu calls-with-differences shipped=%d a2p=%d\n",
                base[Q].size(),base[K].size(),base[V].size(),calls[0],calls[1]);
    ok &= isolate(call,shipped,0,rows);
    ok &= isolate(call,a2p,1,rows);
    for(auto &[y,r]:rows) {
        std::printf("parts ");
        y.print();
        bool same=r.parts[0]==r.parts[1];
        for(int t=0;t<2;++t) {
            std::printf(" %s=",variant[t]);
            for(int p=0;p<y.terms();++p) std::printf("%s%08x",p?",":"",r.parts[t][p]);
        }
        r.replay=orders(y,r.parts[0]);
        auto s=r.baseline;
        std::printf(" same=%d base=%08x/%04x baseOrder=%s\n",same,s.first,s.second,witness(r.replay,s));
        ok &= same && r.replay.count(s);
        for(auto &[state,perm]:r.replay)
            std::printf("  possible fp32=%08x bf16=%04x value=%.17g order=%s\n",
                        state.first,state.second,value(state.second),perm.c_str());
    }
    auto &allowed=rows.at(target).replay;
    for(int t=0;t<2;++t) for(auto [s,n]:seen[t]) {
        std::printf("focus %s count=%d fp32=%08x bf16=%04x value=%.17g order=%s\n",
                    variant[t],n,s.first,s.second,value(s.second),witness(allowed,s));
        ok &= allowed.count(s)!=0;
    }
    // The earlier record contains the distance, but neither endpoint.
    int matches=0;
    for(auto &[s,p]:allowed) for(auto &[z,q]:allowed)
        if(s<z && std::abs(value(s.second)-value(z.second))==0x1p-32) {
            std::printf("historical gap=2^-32 possible=%04x/%04x ulps=%d orders=%s/%s\n",
                        s.second,z.second,ulps(s.second,z.second),p.c_str(),q.c_str());
            ++matches;
        }
    std::printf("historical gap matching pairs=%d\n",matches);
    ok &= matches>0;
    size_t failures=0;
    for(const auto &d:diffs) {
        auto &r=rows.at(d.y);
        auto s=r.baseline,z=d.state;
        const auto alt=orders(d.y,r.parts[d.t]);
        bool pass=r.parts[0]==r.parts[d.t] && r.replay.count(s) && r.replay.count(z);
        std::printf("diff %s call=%d ",variant[d.t],d.iteration);
        d.y.print();
        std::printf(" base=%08x/%04x %.17g got=%08x/%04x %.17g ulps=%d abs=%.17g "
                    "baseOrder=%s gotOrder=%s ownOrder=%s common=%d\n",
                    s.first,s.second,value(s.second),z.first,z.second,value(z.second),
                    ulps(s.second,z.second),std::abs(value(s.second)-value(z.second)),
                    witness(r.replay,s),witness(r.replay,z),witness(alt,z),pass);
        if(!pass) ++failures;
    }
    std::printf("observed differences=%zu unexplained=%zu\n",diffs.size(),failures);
    return ok && !failures;
}

int main() {
    std::setvbuf(stdout,nullptr,_IOLBF,0);
    CALL(cuInit(0));
    int count,major,minor,version;
    CALL(cuDeviceGetCount(&count));
    require(count==1,"expose exactly one B300");
    CUdevice dev;
    CALL(cuDeviceGet(&dev,0));
    char name[256]{};
    CALL(cuDeviceGetName(name,sizeof(name),dev));
    CALL(cuDriverGetVersion(&version));
    CALL(cuDeviceGetAttribute(&major,CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR,dev));
    CALL(cuDeviceGetAttribute(&minor,CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR,dev));
    std::printf("device=%s sm=%d%d driver=%d\n",name,major,minor,version);
    require(major==10 && minor==3 && std::strstr(name,"B300"),"expected B300");
    CUcontext ctx;
    CALL(cuDevicePrimaryCtxRetain(&ctx,dev));
    CALL(cuCtxSetCurrent(ctx));
    bool ok=true;
    {
        Program shipped("shipped","shipped"),a2p("edited","a2p");
        ok=soak(shipped,a2p);
    }
    CALL(cuCtxSetCurrent(nullptr));
    CALL(cuDevicePrimaryCtxRelease(dev));
    std::puts(ok?"PASS":"FAIL");
    return ok?0:1;
}
