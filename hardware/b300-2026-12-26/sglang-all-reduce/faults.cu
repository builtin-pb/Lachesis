// Isolate the first wait. Rank 1 samples exactly its first iteration and saves
// the reduction registers. Neither sum writes the workspace. No copy-out or
// reuse until the host has joined both streams. One process, two B300s.
#include "pair.cuh"
#include <array>

using U = unsigned;
constexpr U copyGrid = SEM / (128*32), first = copyGrid / 2;
constexpr U samples = blocks * threads, tail = samples * 16 / (128*32);
static_assert(tail == 64);
enum Mode { Reverse, Live, NoWait, Shipped, Edited, Ordinary };
struct Args { CUdeviceptr sem[2], group; uint4 *out; };

__device__ __forceinline__ void waitGrid() { asm volatile("griddepcontrol.wait;" ::: "memory"); }
__device__ __forceinline__ void trigger() { asm volatile("griddepcontrol.launch_dependents;" ::: "memory"); }

template<bool publish>
__device__ __forceinline__ void arrive(Args a, U rank, U block) {
    U t = threadIdx.x;
    if (t >= 2) return;
    auto s = a.sem[t] + 128*block + (publish ? 4 : 0);
    if constexpr (publish)
        asm volatile("red.release.sys.global.add.u32 [%0], 1;" :: "l"(s) : "memory");
    else
        asm volatile("red.relaxed.sys.global.add.u32 [%0], 1;" :: "l"(s) : "memory");
    if (t != rank) return;
    int v;
    if constexpr (publish)
        asm volatile("atom.acquire.sys.global.add.u32 %0, [%1], -2;" : "=r"(v) : "l"(s) : "memory");
    else
        asm volatile("atom.relaxed.sys.global.add.u32 %0, [%1], -2;" : "=r"(v) : "l"(s) : "memory");
    if (v >= 2) return;
    do {
        if constexpr (publish)
            asm volatile("ld.acquire.sys.global.u32 %0, [%1];" : "=r"(v) : "l"(s) : "memory");
        else
            asm volatile("ld.relaxed.sys.global.u32 %0, [%1];" : "=r"(v) : "l"(s) : "memory");
    } while (v < 0);
}

// Move rank 1's first 256 KiB of work to the last 64 copy CTAs on rank 0.
// After triggering, hold those CTAs back. All 4096 CTAs still copy 4 KiB each.
template<bool live, bool coherent>
__global__ void copyIn(CUdeviceptr dst, CUdeviceptr src, Args a, U delay) {
    U b = blockIdx.x;
    waitGrid();
    trigger();
    if (delay && b >= first && b < first+tail) b += copyGrid-tail-first;
    else if (delay && b >= copyGrid-tail) {
        const U j = b - (copyGrid-tail);
        b = first + j;
        // Positive control independent of whether PDL actually overlaps.
        // Two copy CTAs supply each reading CTA. The first announces early.
        if constexpr (live) {
            if (j%2 == 0) arrive<false>(a,0,j/2);
            __syncthreads();
        }
        for (U start=clock(); U(clock()-start) < delay;) {}
    }
    const U offset = 32*(128*b + threadIdx.x);
    unsigned long long x,y,z,w;
    if constexpr (coherent)
        asm volatile("ld.global.v4.b64 {%0,%1,%2,%3}, [%4];"
                     : "=l"(x),"=l"(y),"=l"(z),"=l"(w) : "l"(src+offset) : "memory");
    else
        asm volatile("ld.global.nc.v4.b64 {%0,%1,%2,%3}, [%4];"
                     : "=l"(x),"=l"(y),"=l"(z),"=l"(w) : "l"(src+offset) : "memory");
    asm volatile("st.global.v4.b64 [%0], {%1,%2,%3,%4};"
                 :: "l"(dst+offset),"l"(x),"l"(y),"l"(z),"l"(w) : "memory");
}

template<bool acquire, bool aliasFence, bool wait, U rank>
__global__ void sum(Args a) {
    if constexpr (wait) waitGrid();
    arrive<acquire>(a,rank,blockIdx.x);
    if constexpr (aliasFence)
        if (threadIdx.x == rank) asm volatile("fence.proxy.alias;" ::: "memory");
    __syncthreads();
    if constexpr (rank == 1) {
        U i = blockIdx.x*threads + threadIdx.x;
        uint4 x;
        asm volatile("multimem.ld_reduce.weak.global.add.acc::f32.v4.bf16x2 {%0,%1,%2,%3}, [%4];"
                     : "=r"(x.x),"=r"(x.y),"=r"(x.z),"=r"(x.w)
                     : "l"(a.group+SEM/2+16*i) : "memory");
        a.out[i] = x;
    }
}

// Recheck both backing images, the two semaphore words, and every packed
// pair. A pair may contain two fresh halves, two stale, or a mixture.
__global__ void inspect(Args a, CUdeviceptr w0, CUdeviceptr w1, U *n) {
    const U k = blockIdx.x*blockDim.x+threadIdx.x;
    if (k < samples*4) {
        U x = reinterpret_cast<U*>(a.out)[k];
        for (U j=0;j<2;++j,x>>=16) {
            U v = x & 65535;
            if (v == 0x4000) atomicAdd(n,1);              // old rank 0 + 2
            else if (v != 0x4040) atomicAdd(n+1,1);       // expected 1 + 2
        }
        if (((U*)w0)[SEM/8+k] != 0x3f803f80 || ((U*)w1)[SEM/8+k] != 0x40004000)
            atomicAdd(n+2,1);
    }
    if (k < flags/4 && (((U*)a.sem[0])[k] || ((U*)a.sem[1])[k])) atomicAdd(n+3,1);
}

template<class... T>
void launch(cudaStream_t s, bool early, void (*f)(T...), U g, U t, T... args) {
    cudaLaunchAttribute attr{};
    attr.id = cudaLaunchAttributeProgrammaticStreamSerialization;
    attr.val.programmaticStreamSerializationAllowed = 1;
    cudaLaunchConfig_t cfg{};
    cfg.gridDim=dim3(g); cfg.blockDim=dim3(t); cfg.stream=s;
    if (early) { cfg.attrs=&attr; cfg.numAttrs=1; }
    CUDA(cudaLaunchKernelEx(&cfg,f,args...));
}

struct Trial {
    Pair &p;
    CUdeviceptr in[2];
    U *counts;
    Args a;

    explicit Trial(Pair &pair) : p(pair), a{{p.own[0]+SEM,p.own[1]+SEM},p.group,nullptr} {
        for (int r : {0,1}) {
            CUDA(cudaSetDevice(p.dev[r]));
            DRIVER(cuMemAlloc(in+r,SEM));
            DRIVER(cuMemsetD16Async(in[r],r ? 0x4000 : 0x3f80,SEM/2,p.st[r]));
        }
        CUDA(cudaMalloc(&a.out,samples*16));
        CUDA(cudaMalloc(&counts,16));
        p.sync();
    }

    template<Mode m>
    unsigned long long run(const char *name, int rounds, U delay) {
        constexpr bool order = m==Edited || m==Ordinary, pdl = m!=Ordinary;
        unsigned long long old=0, other=0, badCopy=0, badSem=0, hits=0;
        for (int j=0;j<rounds;++j) {
            for (int r : {0,1}) {
                CUDA(cudaSetDevice(p.dev[r]));
                DRIVER(cuMemsetD8Async(p.own[r],0,SEM+flags,p.st[r]));
            }
            CUDA(cudaMemsetAsync(a.out,0xff,samples*16,p.st[1]));
            CUDA(cudaMemsetAsync(counts,0,16,p.st[1]));
            p.sync();
            // Reader first so the rendezvous, rather than host skew, gates its load.
            launch(p.st[1],pdl,copyIn<false,order>,copyGrid,128,p.own[1],in[1],a,0u);
            launch(p.st[1],pdl,sum<order,m==Edited,true,1>,blocks,threads,a);
            CUDA(cudaSetDevice(p.dev[0]));
            if constexpr (m==Reverse) {
                launch(p.st[0],false,sum<false,false,false,0>,blocks,threads,a);
                p.sync(); // guaranteed stale. Only now issue the missing copy.
                CUDA(cudaSetDevice(p.dev[0]));
            }
            launch(p.st[0],pdl,copyIn<m==Live,order>,copyGrid,128,p.own[0],in[0],a,delay);
            if constexpr (m!=Reverse && m!=Live)
                launch(p.st[0],pdl,sum<order,m==Edited,m!=NoWait,0>,blocks,threads,a);
            p.sync();
            inspect<<<samples*4/256,256,0,p.st[1]>>>(a,p.own[0],p.own[1],counts);
            CUDA(cudaGetLastError());
            U stat[4];
            CUDA(cudaStreamSynchronize(p.st[1]));
            CUDA(cudaMemcpy(stat,counts,16,cudaMemcpyDeviceToHost));
            old+=stat[0]; other+=stat[1]; badCopy+=stat[2]; badSem+=stat[3]; hits+=stat[0]!=0;
        }
        printf("%-12s delay=%u stale=%llu/%llu hit_rounds=%llu/%d other=%llu bad_copy=%llu bad_flags=%llu\n",
               name,delay,old,8ull*samples*rounds,hits,rounds,other,badCopy,badSem);
        if (other || badCopy || badSem) { puts("invalid sample or final state"); exit(2); }
        return old;
    }
};

int main(int argc,char **argv) {
    if (argc!=4 || atoi(argv[3])<=0) { fprintf(stderr,"faults GPU GPU ROUNDS\n"); return 1; }
    setvbuf(stdout,nullptr,_IOLBF,0);
    Pair p(atoi(argv[1]),atoi(argv[2]));
    Trial t(p);
    int rounds=atoi(argv[3]);
    bool good=t.run<Reverse>("reversed",4,0)==4*8ull*samples;
    bool broken=false;
    for (U delay : {0u,50000u,500000u}) {
        if (delay) good &= t.run<Live>("live",rounds,delay)>0;
        auto forced=t.run<NoWait>("no-wait-sum",rounds,delay);
        if (delay && !forced) { puts("silent matched no-wait control"); good=false; }
        t.run<Shipped>("shipped",rounds,delay);
        broken |= t.run<Edited>("edited",rounds,delay)!=0;
        broken |= t.run<Ordinary>("ordinary",rounds,delay)!=0;
    }
    if (broken) { puts("stale despite ordering"); return 3; }
    puts(good ? "delayed controls fired" : "calibration failed");
    return good ? 0 : 2;
}
