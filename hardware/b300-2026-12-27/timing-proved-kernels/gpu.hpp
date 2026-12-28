// What the three drivers share: one B300, modules, guarded buffers, timing.
#pragma once
#include <cuda.h>
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <string>
#include <vector>

inline void cudaCheck(CUresult rc,const char *what,int line) {
    if(rc==CUDA_SUCCESS) return;
    const char *why=nullptr;
    cuGetErrorString(rc,&why);
    std::fprintf(stderr,"CUDA error %d at %d %s (%s)\n",int(rc),line,what,why?why:"unknown");
    std::exit(2);
}
#define CALL(expr) cudaCheck((expr),#expr,__LINE__)
inline void require(bool ok,const char *msg) {
    if(ok) return;
    std::fprintf(stderr,"ERROR %s\n",msg);
    std::exit(2);
}

struct Device {
    CUdevice dev{};
    CUcontext ctx{};
    CUstream stream{};
    Device() {
        CALL(cuInit(0));
        int count,major,minor,version;
        CALL(cuDeviceGetCount(&count));
        require(count==1,"expose exactly one B300");
        CALL(cuDeviceGet(&dev,0));
        char name[256]{};
        CALL(cuDeviceGetName(name,sizeof(name),dev));
        CALL(cuDriverGetVersion(&version));
        CALL(cuDeviceGetAttribute(&major,CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR,dev));
        CALL(cuDeviceGetAttribute(&minor,CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR,dev));
        std::printf("device=%s sm=%d%d driver=%d\n",name,major,minor,version);
        require(major==10 && minor==3,"expected a B300");
        CALL(cuDevicePrimaryCtxRetain(&ctx,dev));
        CALL(cuCtxSetCurrent(ctx));
        CALL(cuStreamCreate(&stream,CU_STREAM_NON_BLOCKING));
    }
    ~Device() { CALL(cuStreamDestroy(stream)); CALL(cuDevicePrimaryCtxRelease(dev)); }
    void sync() const { CALL(cuStreamSynchronize(stream)); }
};

// The one entry of a cubin, its parameter widths checked against the call.
struct Entry {
    CUmodule module{};
    CUfunction fn{};
    std::string name;
    Entry(const std::string &stem,std::initializer_list<size_t> widths):name(stem) {
        CALL(cuModuleLoad(&module,(stem+".cubin").c_str()));
        unsigned count;
        CALL(cuModuleGetFunctionCount(&count,module));
        require(count==1,"expected a single entry");
        CALL(cuModuleEnumerateFunctions(&fn,1,module));
        size_t i=0;
        for(size_t w:widths) {
            size_t off,actual;
            CALL(cuFuncGetParamInfo(fn,i++,&off,&actual));
            require(w==actual,"unexpected parameter width");
        }
    }
    Entry(const Entry &)=delete;
    ~Entry() { CALL(cuModuleUnload(module)); }
};

struct Buffer {
    static constexpr size_t guard=4096;
    CUdeviceptr ptr{};
    size_t bytes{};
    Buffer()=default;
    explicit Buffer(size_t n) { allocate(n); }
    Buffer(const Buffer &)=delete;
    void allocate(size_t n) {
        bytes=n;
        CUdeviceptr start;
        size_t room=(n+4095)/4096*4096;
        CALL(cuMemAlloc(&start,room+2*guard));
        ptr=start+guard;
        CALL(cuMemsetD8(start,0xa5,guard));
        CALL(cuMemsetD8(ptr+n,0xa5,room-n+guard));
    }
    template<class T> void input(const std::vector<T> &v) {
        if(!ptr) allocate(v.size()*sizeof(T));
        require(bytes==v.size()*sizeof(T),"input size");
        CALL(cuMemcpyHtoD(ptr,v.data(),bytes));
    }
    template<class T> std::vector<T> read() const {
        std::vector<T> v(bytes/sizeof(T));
        CALL(cuMemcpyDtoH(v.data(),ptr,v.size()*sizeof(T)));
        return v;
    }
    template<class T> bool same(const std::vector<T> &v) const {
        auto now=read<T>();
        return now.size()==v.size() && !std::memcmp(now.data(),v.data(),bytes);
    }
    void fill(int byte,CUstream s) const { CALL(cuMemsetD8Async(ptr,byte,bytes,s)); }
    bool intact() const {
        std::vector<unsigned char> x(guard);
        for(auto at:{ptr-guard,ptr+bytes}) {
            CALL(cuMemcpyDtoH(x.data(),at,guard));
            for(auto b:x) if(b!=0xa5) return false;
        }
        return true;
    }
    ~Buffer() { if(ptr) CALL(cuMemFree(ptr-guard)); }
};

struct Spread { double median,q1,q3,low,high; };
inline Spread spread(std::vector<double> x) {
    std::sort(x.begin(),x.end());
    auto at=[&](double p){ double k=p*(x.size()-1); size_t i=size_t(k); return x[i]+(k-i)*(x[std::min(i+1,x.size()-1)]-x[i]); };
    return {at(.5),at(.25),at(.75),x.front(),x.back()};
}

// Twenty rounds. In each, every text runs the call twice, once with an event
// between launches and once with events only around the call. The order of the
// texts rotates. A long memset ahead of the first event keeps the device busy
// until the host has queued the whole call, so host time stays out.
struct Timing {
    const Device &gpu;
    Buffer busy;
    explicit Timing(const Device &d):gpu(d),busy(size_t(256)<<20) {}
    using Step=std::function<void()>;
    // Medians in us of the whole call, one for each text, the first the reference.
    std::vector<double> run(const std::string &label,const std::vector<std::string> &texts,
             const std::vector<std::string> &launches,const std::function<void(int)> &before,
             const std::function<std::vector<Step>(int)> &steps,int calls=1) {
        constexpr int rounds=20;
        const int n=texts.size(), m=launches.size();
        std::vector<CUevent> ev(m+1);
        for(auto &e:ev) CALL(cuEventCreate(&e,CU_EVENT_DEFAULT));
        std::vector<std::vector<std::vector<double>>> us(m+1,std::vector<std::vector<double>>(n));
        auto once=[&](int t,bool keep) {
            for(bool inner:{true,false}) {
                if(inner && calls>1) continue;
                before(t);
                busy.fill(0,gpu.stream);
                auto todo=steps(t);
                CALL(cuEventRecord(ev[0],gpu.stream));
                for(int c=0;c<calls;++c) for(int i=0;i<m;++i) {
                    todo[i]();
                    if(inner) CALL(cuEventRecord(ev[i+1],gpu.stream));
                }
                if(!inner) CALL(cuEventRecord(ev[m],gpu.stream));
                gpu.sync();
                auto gap=[&](int a,int b) {
                    float ms=0;
                    CALL(cuEventElapsedTime(&ms,ev[a],ev[b]));
                    require(ms>0 && std::isfinite(ms),"invalid event time");
                    return 1000.*ms/calls;
                };
                if(!keep) continue;
                if(inner) for(int i=0;i<m;++i) us[i][t].push_back(gap(i,i+1));
                else us[m][t].push_back(gap(0,m));
            }
        };
        for(int t=0;t<n;++t) once(t,false);
        for(int r=0;r<rounds;++r) for(int j=0;j<n;++j) once((r+j)%n,true);
        for(auto &e:ev) CALL(cuEventDestroy(e));
        std::vector<double> result;
        for(int i=0;i<=m;++i) {
            if(i<m && calls>1) continue;
            std::string what=i<m ? launches[i] : calls>1 ? "burst" : "call";
            for(int t=0;t<n;++t) {
                std::printf("us %s %s %s",label.c_str(),what.c_str(),texts[t].c_str());
                for(double x:us[i][t]) std::printf(" %.3f",x);
                std::puts("");
            }
            double base=spread(us[i][0]).median;
            for(int t=0;t<n;++t) {
                auto s=spread(us[i][t]);
                std::vector<double> d;
                for(int r=0;r<rounds;++r) d.push_back(100*(us[i][t][r]/us[i][0][r]-1));
                auto p=spread(d);
                std::printf("time %s %s %s median=%.3f quartiles=%.3f..%.3f range=%.3f..%.3f us; to %s %+.2f%% (same round %+.2f%%, quartiles %+.2f..%+.2f)\n",
                    label.c_str(),what.c_str(),texts[t].c_str(),s.median,s.q1,s.q3,s.low,s.high,
                    texts[0].c_str(),100*(s.median/base-1),p.median,p.q1,p.q3);
                if(i==m) result.push_back(s.median);
            }
        }
        return result;
    }
};
