// Cross-device event vs independent streams, S:7030-7040,7286-7296.
// Two physical words per multicast address, S:6846-6852,18858-18872.
// The writer runs on device 0, the consumer on device 1. No host read
// of either GPU until both have been launched, including the reverse rows.
#include "../ours/common.cuh"
#include <algorithm>
#include <vector>
#include <numeric>

using U = unsigned;
constexpr U lanes = 128, blocks = 256, n = lanes*blocks;
struct Sample { U a, b, c; };
enum Path { Event, Apart, Reverse, RA, Relaxed, Device, Ahead, AfterEvent, BeforeEvent, Rmw, RmwAhead, RmwGap };
enum Kind { Plain, Strong, Noncoherent, Module, Atom, Red, Bulk, BulkWait, BulkRead, BulkIssue,
            Reduce, ReduceWait, ReduceRead, ReduceIssue, MultiWeak, MultiStore, MultiAdd, Sum };
__device__ U module[n];
struct Data { U *one[2], *group, *flag; Sample *out; };

__device__ void hold(U cycles = 300000u) {
    U t = clock();
    while (U(clock()) - t < cycles) {}
}
template<Kind kind, Path path>
__global__ void write_peer(Data d, U tag) {
    const U i = blockIdx.x * lanes + threadIdx.x;
    if constexpr (path == Ahead)
        asm volatile("st.release.sys.global.u32 [%0], %1;" :: "l"(d.flag+i), "r"(tag) : "memory");
    if constexpr (path == RmwGap)
        asm volatile("st.release.sys.global.u32 [%0], 1;" :: "l"(d.flag+i) : "memory");
    if constexpr (path == Apart || path == Ahead) hold();
    // A delayed consumer on a shared GPU can miss the original 300k-cycle gap.
    if constexpr (path == RmwGap) hold(5000000u);
    if constexpr (kind == MultiWeak)
        asm volatile("multimem.st.weak.global.u32 [%0], %1;" :: "l"(d.group+i), "r"(tag) : "memory");
    else if constexpr (kind == MultiStore)
        asm volatile("multimem.st.relaxed.sys.global.u32 [%0], %1;" :: "l"(d.group+i), "r"(tag) : "memory");
    else if constexpr (kind == MultiAdd)
        asm volatile("multimem.red.relaxed.sys.global.add.u32 [%0], %1;" :: "l"(d.group+i), "r"(tag) : "memory");
    else if constexpr (kind == Module)
        asm volatile("st.global.u32 [%0], %1;" :: "l"(module+i), "r"(tag) : "memory");
    else if constexpr (kind >= Bulk && kind <= ReduceIssue) {
        __shared__ __align__(128) U src[lanes];
        src[threadIdx.x] = tag;
        asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
        __syncthreads();
        if (threadIdx.x) return;
        const U sm = __cvta_generic_to_shared(src);
        #pragma unroll
        for (int j = 0; j < 2; ++j) {
            if constexpr (kind >= Reduce)
                asm volatile("cp.reduce.async.bulk.global.shared::cta.bulk_group.add.u32 [%0], [%1], %2;"
                             :: "l"(d.one[j]+i), "r"(sm), "n"(lanes*4) : "memory");
            else
                asm volatile("cp.async.bulk.global.shared::cta.bulk_group [%0], [%1], %2;"
                             :: "l"(d.one[j]+i), "r"(sm), "n"(lanes*4) : "memory");
        }
        if constexpr (kind != BulkIssue && kind != ReduceIssue)
            asm volatile("cp.async.bulk.commit_group;" ::: "memory");
        if constexpr (kind == BulkWait || kind == ReduceWait)
            asm volatile("cp.async.bulk.wait_group 0;" ::: "memory");
        if constexpr (kind == BulkRead || kind == ReduceRead)
            asm volatile("cp.async.bulk.wait_group.read 0;" ::: "memory");
    } else {
        #pragma unroll
        for (int j = 0; j < 2; ++j) {
            if constexpr (kind == Strong)
                asm volatile("st.relaxed.sys.global.u32 [%0], %1;" :: "l"(d.one[j]+i), "r"(tag) : "memory");
            else
                asm volatile("st.global.u32 [%0], %1;" :: "l"(d.one[j]+i), "r"(tag) : "memory");
        }
    }
    if constexpr (path == Rmw)
        asm volatile("st.release.sys.global.u32 [%0], 1;" :: "l"(d.flag+i) : "memory");
    if constexpr (path == RA || path == AfterEvent || path == BeforeEvent)
        asm volatile("st.release.sys.global.u32 [%0], %1;" :: "l"(d.flag+i), "r"(tag) : "memory");
    if constexpr (path == Relaxed)
        asm volatile("st.relaxed.sys.global.u32 [%0], %1;" :: "l"(d.flag+i), "r"(tag) : "memory");
    if constexpr (path == Device)
        asm volatile("st.release.gpu.global.u32 [%0], %1;" :: "l"(d.flag+i), "r"(tag) : "memory");
}

template<Kind kind, Path path>
__global__ void read_peer(Data d, U tag) {
    const U i = ((blockIdx.x + 1) % gridDim.x) * lanes + threadIdx.x;
    if constexpr (path >= RA && path <= BeforeEvent) {
        U f, t = clock();
        do {
            if constexpr (path == Device)
                asm volatile("ld.acquire.gpu.global.u32 %0, [%1];" : "=r"(f) : "l"(d.flag+i) : "memory");
            else
                asm volatile("ld.acquire.sys.global.u32 %0, [%1];" : "=r"(f) : "l"(d.flag+i) : "memory");
        } while (f != tag && U(clock()) - t < 3000000u);
        if (f != tag) { d.out[i] = {~0u, ~0u, ~0u}; return; }
    }
    Sample s{};
    // handoff-multimem-sum: read the weak sum first, before sampling
    // either backing through its own unicast address.
    if constexpr (kind == MultiWeak)
        asm volatile("multimem.ld_reduce.weak.global.add.u32 %0, [%1];"
                     : "=r"(s.c) : "l"(d.group+i) : "memory");
    if constexpr (kind == Atom || kind == Red) {
        if constexpr (path == RmwGap) hold(150000u);
        if constexpr (kind == Atom)
            asm volatile("atom.relaxed.sys.global.add.u32 %0, [%1], 1;" : "=r"(s.c) : "l"(d.flag+i) : "memory");
        else
            asm volatile("red.relaxed.sys.global.add.u32 [%0], 1;" :: "l"(d.flag+i) : "memory");
        asm volatile("fence.acquire.sys;" ::: "memory");
    }
    if constexpr (kind == Strong) {
        asm volatile("ld.relaxed.sys.global.u32 %0, [%1];" : "=r"(s.a) : "l"(d.one[0]+i) : "memory");
        asm volatile("ld.relaxed.sys.global.u32 %0, [%1];" : "=r"(s.b) : "l"(d.one[1]+i) : "memory");
    } else if constexpr (kind == Noncoherent) {
        asm volatile("ld.global.nc.u32 %0, [%1];" : "=r"(s.a) : "l"(d.one[0]+i) : "memory");
        asm volatile("ld.global.nc.u32 %0, [%1];" : "=r"(s.b) : "l"(d.one[1]+i) : "memory");
    } else {
        asm volatile("ld.global.ca.u32 %0, [%1];" : "=r"(s.a) : "l"(d.one[0]+i) : "memory");
        asm volatile("ld.global.ca.u32 %0, [%1];" : "=r"(s.b) : "l"(d.one[1]+i) : "memory");
    }
    if constexpr (kind == MultiStore || kind == MultiAdd || kind == Sum)
        asm volatile("multimem.ld_reduce.relaxed.sys.global.add.u32 %0, [%1];"
                     : "=r"(s.c) : "l"(d.group+i) : "memory");
    d.out[i] = s;
}

// An ordered control works even if the two devices get disjoint time slices.
__global__ void flags_only(U *flag) {
    U i = blockIdx.x * lanes + threadIdx.x;
    asm volatile("st.release.sys.global.u32 [%0], 1;" :: "l"(flag+i) : "memory");
}

struct Probe {
    Data d{};
    int rounds;
    cudaStream_t stream[2];
    cudaEvent_t done[2];
    bool calibrated = true;
    std::vector<Sample> host;

    template<Kind kind, Path path>
    void run(const char *label, U *peerSymbol = nullptr) {
        constexpr bool group = kind >= MultiWeak;
        constexpr bool rmw = kind == Red || kind == Atom;
        constexpr bool reverse = path == Reverse || path == BeforeEvent || path == RmwAhead;
        // d.one[] holds owner addresses for initialization. In module rows
        // GPU 1 needs its own mapping of GPU 0's symbol. For the separate
        // relay test use the otherwise idle cudaMalloc flag array as a mirror.
        Data reader = d;
        if constexpr (kind == Module) reader.one[0] = peerSymbol ? peerSymbol : d.flag;
        std::vector<U> flags(rmw ? n : 0);
        Count a, b, c;
        unsigned long long timeout = 0, partial = 0;
        for (int k = 1; k <= rounds; ++k) {
            const U tag = 0x10000u + k;
            for (int i : {0,1}) {
                CUDA(cudaSetDevice(i));
                CUDA(cudaMemsetAsync(d.one[i], 0, n*sizeof(U), stream[i]));
                if (!i) CUDA(cudaMemsetAsync(d.flag, 0, n*sizeof(U), stream[i]));
                else CUDA(cudaMemsetAsync(d.out, 0xfe, n*sizeof(Sample), stream[i]));
                CUDA(cudaStreamSynchronize(stream[i]));
            }
            // Prime both views with the old image, including the
            // read-only cache path of the peer and the multicast reduction.
            read_peer<rmw ? Plain : kind,Event><<<blocks,lanes,0,stream[1]>>>(reader, tag);
            CUDA(cudaGetLastError());
            CUDA(cudaStreamSynchronize(stream[1]));
            CUDA(cudaMemsetAsync(d.out, 0xfe, n*sizeof(Sample), stream[1]));
            // RmwAhead: post exactly the flag, sample with the same atom/red
            // as the experiment, then write the payload behind the reader.
            if constexpr (path == RmwAhead) {
                CUDA(cudaSetDevice(0));
                flags_only<<<blocks,lanes,0,stream[0]>>>(d.flag);
                CUDA(cudaGetLastError());
                CUDA(cudaEventRecord(done[0], stream[0]));
                CUDA(cudaSetDevice(1));
                CUDA(cudaStreamWaitEvent(stream[1], done[0]));
            }
            for (int j = 0; j < 2; ++j) {
                int i = reverse ? 1-j : j;
                CUDA(cudaSetDevice(i));
                if (j && (reverse || path == Event || path == AfterEvent))
                    CUDA(cudaStreamWaitEvent(stream[i], done[1-i]));
                if (i) read_peer<kind,path><<<blocks,lanes,0,stream[1]>>>(reader, tag);
                else write_peer<kind,path><<<blocks,lanes,0,stream[0]>>>(d, tag);
                CUDA(cudaGetLastError());
                if (kind == Module && !i && !peerSymbol)
                    CUDA(cudaMemcpyFromSymbolAsync(d.flag, module, n*sizeof(U), 0,
                                                   cudaMemcpyDeviceToDevice, stream[0]));
                CUDA(cudaEventRecord(done[i], stream[i]));
            }
            for (int i : {0,1}) {
                CUDA(cudaSetDevice(i));
                CUDA(cudaEventSynchronize(done[i]));
            }
            if constexpr (rmw) {
                CUDA(cudaSetDevice(0));
                CUDA(cudaMemcpy(flags.data(), d.flag, n*sizeof(U), cudaMemcpyDeviceToHost));
                CUDA(cudaSetDevice(1));
            }
            CUDA(cudaMemcpy(host.data(), d.out, n*sizeof(Sample), cudaMemcpyDeviceToHost));
            for (U i = 0; i < n; ++i) {
                Sample s = host[i];
                if constexpr (rmw) {
                    if (flags[i] == 1) { ++partial; continue; }
                    if (flags[i] != 2 || (kind == Atom && s.c != 1)) {
                        fprintf(stderr, "inconsistent flag %u / old %u\n", flags[i], s.c);
                        exit(1);
                    }
                }
                if (s.a == ~0u && s.b == ~0u && s.c == ~0u) { ++timeout; continue; }
                a.add(s.a, tag);
                b.add(s.b, kind == Module ? 0 : tag, kind == Module ? tag : 0);
                if (group && s.c == tag) ++partial;
                if constexpr (group) c.add(s.c, 2*tag);
            }
        }
        a.print(label, "remote");
        b.print(label, kind == Module ? "independent-module-old-means-changed" : "local");
        if constexpr (group) c.print(label, "sum");
        printf("%s timeouts=%llu %s=%llu\n", label, timeout, rmw ? "rmw_first" : "sum_one_of_two", partial);
        if constexpr (path == Reverse) calibrated &= a.fired() && (kind == Module ? !b.stale && !b.other : b.fired()) && (!group || c.fired());
        if constexpr (path == BeforeEvent) calibrated &= timeout == n*1ull*rounds;
        if constexpr (path == AfterEvent) calibrated &= timeout == 0;
        if constexpr (path == Rmw) calibrated &= a.total > 0;
        if constexpr (path == RmwAhead) calibrated &= !partial && a.fired() && b.fired();
        if constexpr (path == RmwGap)
            printf("%s overlap=%s (diagnostic, scheduling-dependent)\n", label,
                   a.stale && b.stale ? "observed" : "unconfirmed");
        if constexpr (path == Ahead) calibrated &= a.stale && b.stale;
        if constexpr (path == RA || path == Relaxed || path == Device || path == Ahead) calibrated &= a.total != 0;
    }
};

// The allocation and multicast binding follow hardware/tests/multimem/harness.cpp.
// All addresses are virtual memory mappings, no process outside the two contexts.
static void multicast(Probe &p) {
    CUdevice dev[2];
    CUmulticastObjectProp group{};
    group.numDevices = 2;
    group.size = n*sizeof(U);
    size_t g;
    DRIVER(cuMulticastGetGranularity(&g, &group, CU_MULTICAST_GRANULARITY_MINIMUM));
    CUmemAccessDesc access[2]{};
    CUmemAllocationProp prop[2]{};
    for (int i : {0,1}) {
        DRIVER(cuDeviceGet(&dev[i], i));
        prop[i].type = CU_MEM_ALLOCATION_TYPE_PINNED;
        prop[i].location = {CU_MEM_LOCATION_TYPE_DEVICE, dev[i]};
        access[i].location = prop[i].location;
        access[i].flags = CU_MEM_ACCESS_FLAGS_PROT_READWRITE;
        size_t grain;
        DRIVER(cuMemGetAllocationGranularity(&grain, &prop[i], CU_MEM_ALLOC_GRANULARITY_MINIMUM));
        g = std::lcm(g, grain);
    }
    const size_t bytes = group.size = ((group.size + g-1)/g)*g;
    CUmemGenericAllocationHandle handles[3];
    CUdeviceptr va[3];
    DRIVER(cuMulticastCreate(&handles[2], &group));
    for (auto d : dev) DRIVER(cuMulticastAddDevice(handles[2], d));
    for (int i : {0,1,2}) {
        if (i < 2) {
            CUDA(cudaSetDevice(i));
            DRIVER(cuMemCreate(&handles[i], bytes, &prop[i], 0));
            DRIVER(cuMulticastBindMem(handles[2], 0, handles[i], 0, bytes, 0));
        }
        DRIVER(cuMemAddressReserve(&va[i], bytes, g, 0, 0));
        DRIVER(cuMemMap(va[i], bytes, 0, handles[i], 0));
        DRIVER(cuMemSetAccess(va[i], bytes, access, 2));
        (i < 2 ? p.d.one[i] : p.d.group) = reinterpret_cast<U *>(va[i]);
    }
    printf("multicast bytes/member=%zu\n", bytes);
    p.run<MultiWeak,Reverse>("multi-weak-reverse");
    p.run<MultiWeak,Event>("multi-weak-event");
    p.run<MultiWeak,Apart>("multi-weak-apart");
    p.run<MultiStore,Reverse>("multi-store-reverse");
    p.run<MultiStore,Event>("multi-store-event");
    p.run<MultiStore,Apart>("multi-store-apart");
    p.run<MultiAdd,Reverse>("multi-add-reverse");
    p.run<MultiAdd,Event>("multi-add-event");
    p.run<MultiAdd,Apart>("multi-add-apart");
    p.run<Sum,Reverse>("unicast-reverse");
    p.run<Sum,Event>("unicast-event");
    p.run<Sum,Apart>("unicast-apart");
    for (int i : {2,1,0}) {
        DRIVER(cuMemUnmap(va[i], bytes));
        DRIVER(cuMemAddressFree(va[i], bytes));
    }
    for (auto d : dev) DRIVER(cuMulticastUnbind(handles[2], d, 0, bytes));
    for (auto h : handles) DRIVER(cuMemRelease(h));
}

int main(int argc, char **argv) {
    setvbuf(stdout, nullptr, _IOLBF, 0);
    Probe p{};
    p.rounds = argc > 1 ? atoi(argv[1]) : 128;
    p.host.resize(n);
    bool multi = true;
    for (int i : {0,1}) {
        CUDA(cudaSetDevice(i));
        cudaDeviceProp prop{};
        CUDA(cudaGetDeviceProperties(&prop, i));
        int access, supports;
        CUDA(cudaDeviceCanAccessPeer(&access, i, 1-i));
        CUdevice dev;
        DRIVER(cuDeviceGet(&dev, i));
        DRIVER(cuDeviceGetAttribute(&supports, CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED, dev));
        printf("gpu=%d %s pci=%x:%02x:%02x access=%d multicast=%d\n",
               i, prop.name, prop.pciDomainID, prop.pciBusID, prop.pciDeviceID, access, supports);
        if (!access) { puts("SKIP no bidirectional peer access"); return 0; }
        multi &= bool(supports);
    }
    for (int i : {0,1}) {
        CUDA(cudaSetDevice(i));
        CUDA(cudaDeviceEnablePeerAccess(1-i, 0));
        CUDA(cudaStreamCreateWithFlags(&p.stream[i], cudaStreamNonBlocking));
        CUDA(cudaEventCreateWithFlags(&p.done[i], cudaEventDisableTiming));
        CUDA(cudaMalloc(&p.d.one[i], n*sizeof(U)));
        if (i) CUDA(cudaMalloc(&p.d.out, n*sizeof(Sample)));
        else CUDA(cudaMalloc(&p.d.flag, n*sizeof(U)));
    }
    p.run<Plain,Reverse>("peer-reverse");
    p.run<Plain,Event>("peer-event");
    p.run<Plain,Apart>("peer-apart");
    p.run<Strong,Reverse>("peer-strong-reverse");
    p.run<Strong,Event>("peer-strong-event");
    p.run<Strong,Apart>("peer-strong-apart");
    p.run<Noncoherent,Reverse>("peer-nc-reverse");
    p.run<Noncoherent,Event>("peer-nc-event");
    p.run<Noncoherent,Apart>("peer-nc-apart");
    p.run<Plain,BeforeEvent>("poll-before-producer");
    p.run<Plain,AfterEvent>("poll-after-producer");
    p.run<BulkRead,Event>("peer-bulk-read-event");
    p.run<BulkIssue,Event>("peer-bulk-issue-event");
    p.run<BulkWait,Event>("peer-bulk-wait-event");
    p.run<Bulk,Reverse>("peer-bulk-reverse");
    p.run<Bulk,Event>("peer-bulk-event");
    p.run<Bulk,Apart>("peer-bulk-apart");
    int atomic;
    CUDA(cudaDeviceGetP2PAttribute(&atomic, cudaDevP2PAttrNativeAtomicSupported, 1, 0));
    if (atomic) {
        p.run<Atom,RmwAhead>("atom-flag-before-data");
        p.run<Red,RmwAhead>("red-flag-before-data");
        p.run<Atom,RmwGap>("atom-overlap");
        p.run<Red,RmwGap>("red-overlap");
        p.run<Atom,Rmw>("atom-acquire");
        p.run<Red,Rmw>("red-acquire");
    } else puts("SKIP peer atomics unsupported");
    CUDA(cudaDeviceGetP2PAttribute(&atomic, cudaDevP2PAttrNativeAtomicSupported, 0, 1));
    if (atomic) {
        p.run<Reduce,Reverse>("peer-reduce-reverse");
        p.run<Reduce,Event>("peer-reduce-event");
        p.run<ReduceWait,Event>("peer-reduce-wait-event");
        p.run<ReduceRead,Event>("peer-reduce-read-event");
        p.run<ReduceIssue,Event>("peer-reduce-issue-event");
        p.run<Reduce,Apart>("peer-reduce-apart");
    } else puts("SKIP peer reductions unsupported");
    p.run<Plain,Ahead>("peer-flag-before-data");
    p.run<Plain,RA>("peer-sys");
    p.run<Plain,Relaxed>("peer-relaxed");
    p.run<Plain,Device>("peer-gpu");
    for (int i : {0,1}) { CUDA(cudaSetDevice(i)); CUDA(cudaFree(p.d.one[i])); }
    // Finish all other rows before testing the module mapping. A fault on
    // the direct probe, even if the driver reports a mapping, is sticky.
    if (multi) multicast(p);
    else puts("SKIP multicast unsupported");
    printf("non-module calibration=%s\n", p.calibrated ? "ok" : "FAILED");
    for (int i : {0,1}) {
        CUDA(cudaSetDevice(i));
        void *address;
        CUDA(cudaGetSymbolAddress(&address, module));
        p.d.one[i] = static_cast<U *>(address);
    }
    // The relay checks independence of the two static instances and a
    // handoff through a copy on GPU 0. It cannot test a direct symbol load.
    p.run<Module,Reverse>("peer-module-relay-reverse");
    p.run<Module,Event>("peer-module-relay-event");
    p.run<Module,Apart>("peer-module-relay-apart");

    // cudaDeviceEnablePeerAccess covers cudaMalloc. A module address
    // returned on GPU 0 is not evidence of a mapping on GPU 1. Query
    // CU_POINTER_ATTRIBUTE_DEVICE_POINTER in the *reader's* context.
    CUDA(cudaSetDevice(1));
    CUdeviceptr alias = 0;
    CUresult rc = cuPointerGetAttribute(&alias, CU_POINTER_ATTRIBUTE_DEVICE_POINTER,
                                        reinterpret_cast<CUdeviceptr>(p.d.one[0]));
    if (rc != CUDA_SUCCESS && rc != CUDA_ERROR_INVALID_VALUE) DRIVER(rc);
    U *peer = reinterpret_cast<U *>(alias);
    printf("module0=%p module1=%p GPU1-view-of-module0=%p query=%d calibration=%s\n",
           (void *)p.d.one[0], (void *)p.d.one[1], (void *)peer, int(rc),
           p.calibrated ? "ok" : "FAILED");
    if (rc == CUDA_SUCCESS && peer && peer != p.d.one[1]) {
        puts("priming peer-module direct on GPU 1");
        p.run<Module,Reverse>("peer-module-reverse", peer);
        p.run<Module,Event>("peer-module-event", peer);
        p.run<Module,Apart>("peer-module-apart", peer);
    } else puts("SKIP peer-module direct, no distinct GPU 1 mapping");
    for (int i : {0,1}) {
        CUDA(cudaSetDevice(i));
        if (i) CUDA(cudaFree(p.d.out));
        else CUDA(cudaFree(p.d.flag));
        CUDA(cudaStreamDestroy(p.stream[i]));
        CUDA(cudaEventDestroy(p.done[i]));
    }
    return p.calibrated ? 0 : 2;
}
