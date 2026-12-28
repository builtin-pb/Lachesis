// One device, one stream. The cubins come from the unmodified captures and
// the four files read by Text.lean (same assembler options on both sides).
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
    explicit Program(const std::string &suffix) {
        pre.load("pre-"+suffix,{56,56,40,40,40,40,4,4,4,12,4});
        main.load("kernel-"+suffix,{16,16,16,16,16,40,40,16,16,40,40,40,40,40,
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

    void run(const Program &program,CUevent start=nullptr,CUevent stop=nullptr) {
        // Begin each call with fresh dK/dV zeros. Poison everything that
        // the program should itself initialize. Only pre can clear dQ.
        for(auto b:{&dot,&log2,&acc[Q],&out[Q],&out[K],&out[V]})
            CALL(cuMemsetD8Async(b->ptr,0xff,b->bytes,stream));
        for(auto b:{&acc[K],&acc[V]}) CALL(cuMemsetD8Async(b->ptr,0,b->bytes,stream));
        CALL(cuStreamSynchronize(stream)); // nothing in flight when pre starts
        pre.run(program.pre);
        if(start) CALL(cuEventRecord(start,stream));
        main.run(program.main);
        if(stop) CALL(cuEventRecord(stop,stream));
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
    bool controls(const Program &program,Gradients &normal) {
        // Only dO changes. Its forward O and L remain valid. The oracle
        // intentionally still uses the original dO.
        BF changed[D];
        std::fill_n(changed,D,save(6));
        CALL(cuMemcpyHtoD(g.ptr,changed,sizeof(changed)));
        CALL(cuCtxSynchronize());
        run(program);
        bool row=!check(ref,read(),"wrong-row");
        CALL(cuMemcpyHtoD(g.ptr,ref.g.data(),sizeof(changed)));
        CALL(cuCtxSynchronize());
        normal[V][0]^=0x4000;
        bool byte=!check(ref,normal,"flipped-byte");
        normal[V][0]^=0x4000;
        std::swap(normal[K],normal[V]);
        bool swapped=!check(ref,normal,"K-V-swapped");
        std::swap(normal[K],normal[V]);
        std::printf("controls rejected row=%d byte=%d swap=%d\n",row,byte,swapped);
        return row && byte && swapped && verify();
    }
};

constexpr const char *variant[]={"shipped","edited"};
static void timeMain(Call &call,const Program *const program[]) {
    constexpr int repeats=20;
    double samples[2][repeats]{};
    CUevent start,stop;
    CALL(cuEventCreate(&start,CU_EVENT_DEFAULT));
    CALL(cuEventCreate(&stop,CU_EVENT_DEFAULT));
    for(int t=0;t<2;++t) call.run(*program[t],start,stop);
    for(int i=0;i<repeats;++i) for(int t=0;t<2;++t) {
        call.run(*program[t],start,stop);
        float ms=0;
        CALL(cuEventElapsedTime(&ms,start,stop));
        require(ms>0 && std::isfinite(ms),"invalid event time");
        samples[t][i]=1000.*ms;
    }
    CALL(cuEventDestroy(start));
    CALL(cuEventDestroy(stop));
    for(int t=0;t<2;++t) {
        std::printf("main %s us",variant[t]);
        double sum=0;
        for(double x:samples[t]) { std::printf(" %.3f",x); sum+=x; }
        std::sort(samples[t],samples[t]+repeats);
        std::printf(" mean=%.3f median=%.3f\n",sum/repeats,(samples[t][9]+samples[t][10])/2);
    }
}

static bool test(Shape c,const Program *const program[]) {
    std::printf("case B=%d QH=%d H=%d M=%d N=%d seed=%u\n",B,QH,H,c.m,c.n,0x16b300u+c.n);
    Reference ref(c);
    ref.compute();
    Call call(ref);
    Gradients got[2][2];
    bool ok=true;
    for(int r=0;r<2;++r) for(int t=0;t<2;++t) {
        std::printf("run %s %d\n",variant[t],r+1);
        call.run(*program[t]);
        got[t][r]=call.read();
        if(!call.verify()) return false;
        ok &= check(ref,got[t][r],variant[t]);
    }
    compare(got[0][0],got[0][1],"shipped-repeat");
    compare(got[1][0],got[1][1],"edited-repeat");
    compare(got[0][0],got[1][0],"shipped-edited-1");
    compare(got[0][1],got[1][1],"shipped-edited-2");
    std::puts("timing");
    timeMain(call,program);
    if(!call.verify()) return false;
    for(int t=0;t<2;++t) {
        std::printf("negative controls %s\n",variant[t]);
        ok &= call.controls(*program[t],got[t][0]);
    }
    std::printf("case %s\n",ok?"PASS":"FAIL");
    return ok;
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
        Program shipped("shipped"),edited("edited");
        const Program *both[]={&shipped,&edited};
        for(Shape c:{Shape{1024,1024},Shape{992,1019}}) ok &= test(c,both);
    }
    CALL(cuCtxSetCurrent(nullptr));
    CALL(cuDevicePrimaryCtxRelease(dev));
    std::puts(ok?"PASS":"FAIL");
    return ok?0:1;
}
