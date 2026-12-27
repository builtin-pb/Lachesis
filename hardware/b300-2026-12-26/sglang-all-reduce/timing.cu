// Time the JIT kernels and PTX probes from kernels.py, without a CUDA graph.
// Use one host thread and one stream per device. No inter-call event in a batch.
#include "pair.cuh"
#include <algorithm>
#include <array>
#include <barrier>
#include <string>
#include <thread>
#include <vector>

struct Params {
    CUdeviceptr output;
    unsigned vecs, rank;
    CUdeviceptr graph, sem[2], work[2], mcSem, mcWork;
};
static_assert(sizeof(Params)==72 && offsetof(Params,sem)==24 && offsetof(Params,mcWork)==64);

constexpr unsigned batch = 16;
enum Kernel { Shipped, RA, First, Late, Today, SumNormal, Extra, Weak, Rel, Acq, Once, Twice, Serial, Warp, Gate, FromSource };
const char *files[] = {"shipped", "ra", "first", "late", "today", "sumNormal", "extra", "weak", "rel", "acq", "once", "twice", "serial", "warp", "gate", "source"};
// Attribute bits in launch order. The two controls use the very same functions.
enum Early { In=1, Sum=2, Out=4, All=7 };
struct Row { const char *name; Kernel sum; int early; Kernel copy=RA; };
constexpr Row row[] = {
    {"shipped", Shipped, All, Shipped},
    {"coherent", Shipped, All},
    {"ra-only", RA, All},
    {"first", First, All},
    {"late", Late, All},
    {"today", Today, All},
    {"normal-out", First, In|Sum},
    {"extra-alias", Extra, In|Sum},
    {"normal-sum", SumNormal, In|Out},
    {"normal-both", RA, In},
    {"ordinary", RA, 0},
    {"repeat", Shipped, All, Shipped},
    {"ordinary-relaxed", Shipped, 0},
    {"weak", Weak, 0},
    {"release", Rel, 0},
    {"acquire", Acq, 0},
    {"once", Once, 0},
    {"twice", Twice, 0},
    {"serial", Serial, 0},
    {"warp", Warp, 0},
    {"gate", Gate, 0},
    {"source", FromSource, 0, FromSource}
};
constexpr int count = std::size(row), full = 12;
constexpr int shortlist[] = {0,5,8,10};  // shipped, today, normal-sum and ordinary

constexpr int price[] = {0,1,12,13,14,15,10,16,17}; // break down the remaining cost
constexpr int publish[] = {0,10,13,18,19,20};
constexpr int sources[] = {0,10,18,21};
enum Run { Full, Short, Price, Publish, Source };

// Exact positive integers <= 127. The answer changes by address and call.
// bf16 represents all these integers exactly, including the two-term sum.
__device__ unsigned value(unsigned i, unsigned j, unsigned rank) {
    return 1 + ((i ^ (i>>8) ^ (i>>17)) & 15) + 16*rank + j;
}
__device__ unsigned short bits(unsigned v) { return __float_as_uint(float(v)) >> 16; }

__global__ void fill(unsigned short *in, unsigned rank, unsigned elements) {
    const unsigned k = blockDim.x*blockIdx.x + threadIdx.x;
    if (k < batch*elements) in[k] = bits(value(k%elements, k/elements, rank));
}

__global__ void check(const unsigned short *out, unsigned elements, const unsigned *sem, unsigned *wrong) {
    const unsigned k = blockDim.x*blockIdx.x + threadIdx.x;
    if (k < batch*elements) {
        const unsigned i = k%elements, j = k/elements;
        if (out[k] != bits(value(i,j,0) + value(i,j,1))) atomicAdd(wrong, 1);
    }
    if (k < flags/4 && sem[k]) atomicAdd(wrong+1, 1);
}

struct Device {
    CUfunction pull[std::size(files)], copy[std::size(files)];
    CUdeviceptr in, out, wrong;
    cudaEvent_t start, stop;
    std::vector<float> samples[count];
    unsigned long long errors[count]{};

    void prepare(Pair &p, int r, const char *dir) {
        CUDA(cudaSetDevice(p.dev[r]));
        for (unsigned k=0; k<std::size(files); ++k) {
            std::string path = std::string(dir) + "/" + files[k] + "2.cubin";
            CUmodule m;
            DRIVER(cuModuleLoad(&m, path.c_str()));
            DRIVER(cuModuleGetFunction(&pull[k], m, "pull"));
            DRIVER(cuModuleGetFunction(&copy[k], m, "copy32"));
        }
        DRIVER(cuMemAlloc(&in, batch*SEM));
        DRIVER(cuMemAlloc(&out, batch*SEM));
        DRIVER(cuMemAlloc(&wrong, 8));
        CUDA(cudaEventCreate(&start));
        CUDA(cudaEventCreate(&stop));
    }
    void measure(Pair &p, unsigned r, unsigned bytes, int rounds, Run mode, std::barrier<> &both) {
        CUDA(cudaSetDevice(p.dev[r]));
        cudaStream_t stream = p.st[r];
        unsigned n = bytes/32, elements = bytes/2, grid = (n+127)/128;
        const unsigned checker = (batch*elements+255)/256;
        Params args{0, bytes/16, r, 0, {p.own[0]+SEM,p.own[1]+SEM},
                    {p.own[0],p.own[1]}, p.group+SEM,p.group};
        CUlaunchAttribute attr{};
        attr.id = CU_LAUNCH_ATTRIBUTE_PROGRAMMATIC_STREAM_SERIALIZATION;
        attr.value.programmaticStreamSerializationAllowed = 1;
        auto config = [&](unsigned g, unsigned t, bool early) {
            return CUlaunchConfig{g,1,1,t,1,1,0,stream,early ? &attr : nullptr,unsigned(early)};
        };
        auto verify = [&]() {
            DRIVER(cuMemsetD8Async(wrong, 0, 8, stream));
            check<<<checker,256,0,stream>>>((unsigned short*)out, elements,
                (unsigned*)(p.own[r]+SEM), (unsigned*)wrong);
            CUDA(cudaGetLastError());
            std::array<unsigned,2> h{};
            CUDA(cudaStreamSynchronize(stream));
            DRIVER(cuMemcpyDtoH(h.data(),wrong,8));
            return h;
        };
        fill<<<checker,256,0,stream>>>((unsigned short*)in,r,elements);
        CUDA(cudaGetLastError());
        DRIVER(cuMemsetD8Async(out, 0, batch*bytes, stream));
        DRIVER(cuMemsetD32Async(p.own[r]+SEM, 1, flags/4, stream));
        auto bad = verify();
        printf("control rank=%u bytes=%u zero-output wrong=%u/%u nonzero-flags=%u/%zu\n",
               r,bytes,bad[0],batch*elements,bad[1],flags/4);
        if (bad[0] != batch*elements || bad[1] != flags/4) exit(2);
        for (int i=0;i<count;++i) { samples[i].clear(); errors[i]=0; }
        const int variants = mode==Source ? std::size(sources) : mode==Publish ? std::size(publish) : mode==Price ? std::size(price) : mode==Short ? std::size(shortlist) : full;
        const int *order = mode==Source ? sources : mode==Publish ? publish : mode==Price ? price : mode==Short ? shortlist : nullptr;
        for (int q=-3; q<rounds; ++q) for (int t=0; t<variants; ++t) {
            // Rotate the first variant, reverse the order on successive traversals.
            int i = ((q+4)/2 + ((q+4)%2 ? variants-1-t : t)) % variants;
            if (order) i = order[i];
            const Row &v = row[i];
            auto ci = config(grid,128,v.early & In);
            auto su = config(blocks,threads,v.early & Sum);
            auto co = config(grid,128,v.early & Out);
            DRIVER(cuMemsetD8Async(p.own[r],0,SEM+flags,stream));
            DRIVER(cuMemsetD8Async(out,0,batch*bytes,stream));
            CUDA(cudaStreamSynchronize(stream));
            both.arrive_and_wait();
            CUDA(cudaEventRecord(start,stream));
            for (unsigned j=0;j<batch;++j) {
                CUdeviceptr src = in + j*bytes;
                args.output = out + j*bytes;
                void *a[] = {&p.own[r],&src,&n}, *b[] = {&args}, *c[] = {&args.output,&p.own[r],&n};
                DRIVER(cuLaunchKernelEx(&ci,copy[v.copy],a,nullptr));
                DRIVER(cuLaunchKernelEx(&su,pull[v.sum],b,nullptr));
                DRIVER(cuLaunchKernelEx(&co,copy[v.copy],c,nullptr));
            }
            CUDA(cudaEventRecord(stop,stream));
            CUDA(cudaEventSynchronize(stop));
            float ms;
            CUDA(cudaEventElapsedTime(&ms,start,stop));
            if (q>=0) samples[i].push_back(ms*1000/batch);
            both.arrive_and_wait();
            auto got = verify();
            errors[i] += got[0];
            if (got[1]) { fprintf(stderr,"%s rank %u left %u nonzero flag words\n",v.name,r,got[1]); exit(2); }
        }
    }
};

using Times = std::vector<float>;
void spread(Times a) {
    std::sort(a.begin(),a.end());
    auto percentile = [&](double p) {
        double x = p*(a.size()-1);
        size_t k = x;
        return a[k] + (x-k)*(a[k+1]-a[k]);
    };
    printf(" %8.3f [%8.3f,%8.3f]",percentile(.5),percentile(.1),percentile(.9));
}
int main(int argc, char **argv) {
    Run mode = argc==6 && std::string(argv[5])=="short" ? Short :
               argc==6 && std::string(argv[5])=="price" ? Price :
               argc==6 && std::string(argv[5])=="publish" ? Publish :
               argc==6 && std::string(argv[5])=="source" ? Source : Full;
    bool brief = mode!=Full;
    if ((!brief && argc != 5) || atoi(argv[3]) < 3) {
        fprintf(stderr,"timing GPU GPU ROUNDS CUBIN_DIRECTORY [short|price|publish|source]\n"); return 1;
    }
    setvbuf(stdout,nullptr,_IOLBF,0);
    int rounds = atoi(argv[3]);
    Pair p(atoi(argv[1]),atoi(argv[2]));
    Device gpu[2];
    for (int r : {0,1}) gpu[r].prepare(p,r,argv[4]);
    bool valid = true;
    std::barrier both(2);
    for (unsigned rows : {512,513,600,768,1024}) {
        if (brief && rows!=513 && (mode!=Short || rows!=1024)) continue;
        unsigned bytes = rows*16384;
        std::thread peer([&]{ gpu[1].measure(p,1,bytes,rounds,mode,both); });
        gpu[0].measure(p,0,bytes,rounds,mode,both);
        peer.join();
        printf("rows=%u bytes=%u copy=%ux128 sum=32x512 samples=%d batch=%u us/call median [p10,p90] paired differences\n",
               rows,bytes,bytes/4096,rounds,batch);
        Times times[count];
        for (int i=0;i<count;++i)
            for (int k=0;k<int(gpu[0].samples[i].size());++k)
                times[i].push_back(std::max(gpu[0].samples[i][k],gpu[1].samples[i][k]));
        auto delta = [&](int a,int b) {
            Times d;
            for (int k=0;k<rounds;++k) d.push_back(times[a][k]-times[b][k]);
            spread(d);
        };
        for (int i=0;i<count;++i) {
            if (times[i].empty()) continue;
            printf("%-13s",row[i].name);
            spread(times[i]); printf(" vs shipped"); delta(i,0);
            if (mode==Price || mode==Publish || mode==Source) { printf(" vs ordinary"); delta(i,10); }
            else { printf(" vs today"); delta(i,5); }
            auto wrong = gpu[0].errors[i] + gpu[1].errors[i];
            printf(" wrong=%llu\n", wrong);
            if (wrong) valid=false;
        }
        if (brief) {
            if (mode==Short) { printf("paired ordinary minus normal-sum"); delta(10,8); puts(""); }
            printf("round");
            for (int i=0;i<count;++i) if (!times[i].empty()) printf(",%s",row[i].name);
            puts("");
            for (int k=0;k<rounds;++k) {
                printf("%d",k);
                for (int i=0;i<count;++i) if (!times[i].empty()) printf(",%.3f",times[i][k]);
                puts("");
            }
        } else for (auto [a,b] : {std::pair{2,1},{3,2},{5,3},{5,4},{7,6},{6,3},{8,5},{9,6},{10,9}}) {
            printf("paired %s minus %s",row[a].name,row[b].name); delta(a,b); puts("");
        }
    }
    return valid ? 0 : 3;
}
