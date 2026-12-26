// One GPU. S:16856-16879,6802-6803,1746-1747,20834-20844,23078-23100.
// Prime the old lines, publish, sample at the next kernel or across PDL.
// Reverse controls run exactly the reader used in the probe before publication.
#include "common.cuh"
#include <vector>
#include <cstdint>
#include <cstring>

using U = unsigned;
constexpr U blocks = 255, lanes = 128, n = blocks * lanes;
constexpr U chunk = 8192, flood = 4 * chunk;
__device__ U module_words[n];
enum Op { Plain, Red, Module, Bulk, BulkRead, BulkCommit, BulkIssue, Reduce, ReduceRead,
          ReduceCommit, ReduceIssue, Alias, AliasFence };
enum Order { Full, Reverse, EarlyRead, EarlyWait, Prefix };

__device__ void delay() {
    U begin = clock();
    while (U(clock()) - begin < 90000) {}
}

template<Op op, bool prefix = false>
__global__ void publish(U *p, U v, bool early) {
    U i = blockIdx.x * lanes + threadIdx.x;
    if (early) {
        if (!threadIdx.x) asm volatile("griddepcontrol.launch_dependents;" ::: "memory");
        __syncthreads();
        delay();
    }
    if constexpr (op >= Bulk && op <= ReduceIssue) {
        __shared__ __align__(128) U src[chunk];
        for (U j = threadIdx.x; j < chunk; j += lanes) src[j] = v;
        asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
        __syncthreads();
        if (threadIdx.x) return;
        U s = __cvta_generic_to_shared(src);
        // Queue 128 KiB ahead of the measured 512 B, disjoint destinations.
        #pragma unroll
        for (U j = 0; j < flood; j += chunk)
            asm volatile("cp.async.bulk.global.shared::cta.bulk_group [%0], [%1], %2;"
                         :: "l"(p + n + blockIdx.x*flood + j), "r"(s), "n"(chunk*4) : "memory");
        if constexpr (op >= Reduce)
            asm volatile("cp.reduce.async.bulk.global.shared::cta.bulk_group.add.u32 [%0], [%1], %2;"
                         :: "l"(p+i), "r"(s), "n"(lanes*4) : "memory");
        else
            asm volatile("cp.async.bulk.global.shared::cta.bulk_group [%0], [%1], %2;"
                         :: "l"(p+i), "r"(s), "n"(lanes*4) : "memory");
        if constexpr (op != BulkIssue && op != ReduceIssue)
            asm volatile("cp.async.bulk.commit_group;" ::: "memory");
        if constexpr (op == BulkRead || op == ReduceRead)
            asm volatile("cp.async.bulk.wait_group.read 0;" ::: "memory");
        if constexpr (op == Bulk || op == Reduce)
            asm volatile("cp.async.bulk.wait_group 0;" ::: "memory");
    } else if constexpr (op == Red) {
        asm volatile("red.relaxed.gpu.global.add.u32 [%0], %1;" :: "l"(p+i), "r"(v) : "memory");
    } else {
        if constexpr (op == Module) p = module_words;
        asm volatile("st.global.u32 [%0], %1;" :: "l"(p+i), "r"(v) : "memory");
        if constexpr (op == AliasFence) asm volatile("fence.proxy.alias;" ::: "memory");
    }
    if constexpr (prefix) {
        if constexpr (op < Bulk || op > ReduceIssue) {
            __syncthreads();
            if (threadIdx.x) return;
        }
        asm volatile("fence.release.gpu; griddepcontrol.launch_dependents;" ::: "memory");
        delay();
        if constexpr (op == BulkRead || op == ReduceRead)
            asm volatile("cp.async.bulk.wait_group 0;" ::: "memory");
    }
}

template<bool module, Order order>
__global__ void sample(U *p, U *out) {
    U i = ((blockIdx.x + 1) % gridDim.x) * lanes + threadIdx.x;
    if constexpr (module) p = module_words;
    if constexpr (order == EarlyWait) asm volatile("griddepcontrol.wait;" ::: "memory");
    // Each line gets only one kind of load. CTA groups cover equal, disjoint thirds.
    U word;
    switch (i / lanes % 3) {
        case 0: asm volatile("ld.global.ca.u32 %0, [%1];" : "=r"(word) : "l"(p+i) : "memory"); break;
        case 1: asm volatile("ld.global.cg.u32 %0, [%1];" : "=r"(word) : "l"(p+i) : "memory"); break;
        default: asm volatile("ld.global.nc.u32 %0, [%1];" : "=r"(word) : "l"(p+i) : "memory");
    }
    out[i] = word;
    if constexpr (order == EarlyRead || order == Prefix) asm volatile("griddepcontrol.wait;" ::: "memory");
}

static cudaLaunchConfig_t dependent(cudaLaunchAttribute &attr, cudaStream_t stream, U threads) {
    attr.id = cudaLaunchAttributeProgrammaticStreamSerialization;
    attr.val.programmaticStreamSerializationAllowed = 1;
    cudaLaunchConfig_t cfg{};
    cfg.gridDim = dim3(blocks);
    cfg.blockDim = dim3(threads);
    cfg.attrs = &attr;
    cfg.numAttrs = 1;
    cfg.stream = stream;
    return cfg;
}

struct Series {
    cudaStream_t stream;
    int rounds;
    U *out;
    std::vector<U> host;
    bool calibrated = true;

    template<Op op, Order order = Full>
    void run(const char *label, U *write, U *read) {
        constexpr bool module = op == Module;
        constexpr bool early = order == EarlyRead || order == EarlyWait;
        cudaLaunchAttribute attr{};
        auto cfg = dependent(attr, stream, lanes);
        Count views[3];
        for (int k = 1; k <= rounds; ++k) {
            U tag = 0x40000000u + k;
            publish<module ? Module : Plain><<<blocks,lanes,0,stream>>>(write, 0, false);
            sample<module, Full><<<blocks,lanes,0,stream>>>(read, out);
            CUDA(cudaMemsetAsync(out, 0xff, n*sizeof(U), stream));
            if constexpr (order != Reverse) publish<op, order == Prefix><<<blocks,lanes,0,stream>>>(write, tag, early);
            if constexpr (early || order == Prefix) {
                CUDA(cudaLaunchKernelEx(&cfg, sample<module,order>, read, out));
            } else {
                sample<module, Full><<<blocks,lanes,0,stream>>>(read, out);
            }
            if constexpr (order == Reverse) publish<op><<<blocks,lanes,0,stream>>>(write, tag, false);
            CUDA(cudaGetLastError());
            CUDA(cudaMemcpyAsync(host.data(), out, n*sizeof(U), cudaMemcpyDeviceToHost, stream));
            CUDA(cudaStreamSynchronize(stream));
            for (U i = 0; i < n; ++i) views[i / lanes % 3].add(host[i], tag);
        }
        const char *names[] = {"ca", "cg", "nc"};
        for (U j = 0; j < 3; ++j) {
            views[j].print(label, names[j]);
            if constexpr (order == Reverse) calibrated &= views[j].fired();
            if constexpr (order == EarlyRead) calibrated &= views[j].stale > 0;
        }
    }
};

// S:7313-7316. Use two valid maps differing only in the tensor base.
// Re-prime each slot through the tensor proxy with the old image, before
// changing its address in the producer. Only bit 7 of the address changes.
template<bool release, bool sys = false, bool signal = false, bool fence = false>
__global__ void edit(CUtensorMap *map, U *fresh, bool early, CUtensorMap *source = nullptr) {
    if (early) {
        asm volatile("griddepcontrol.launch_dependents;" ::: "memory");
        delay();
    }
    if (source) {
        // The litmus copies all 128 bytes via the generic proxy.
        #pragma unroll
        for (U j = 0; j < 8; ++j) {
            auto *src = reinterpret_cast<uint4 *>(source) + j;
            auto *dst = reinterpret_cast<uint4 *>(map + blockIdx.x) + j;
            asm volatile("{ .reg .b32 r<4>; ld.global.v4.b32 {r0,r1,r2,r3}, [%0];"
                         " st.global.v4.b32 [%1], {r0,r1,r2,r3}; }" :: "l"(src), "l"(dst) : "memory");
        }
    } else {
        asm volatile("tensormap.replace.tile.global_address.global.b1024.b64 [%0], %1;"
                     :: "l"(map + blockIdx.x), "l"(fresh) : "memory");
    }
    if constexpr (sys) asm volatile("fence.proxy.tensormap::generic.release.sys;" ::: "memory");
    else if constexpr (release) asm volatile("fence.proxy.tensormap::generic.release.gpu;" ::: "memory");
    if constexpr (fence) asm volatile("fence.release.gpu;" ::: "memory");
    if constexpr (signal) {
        asm volatile("griddepcontrol.launch_dependents;" ::: "memory");
        delay();
    }
}

template<bool acquire, bool wait, bool sys = false, bool before = false>
__global__ void read_tile(CUtensorMap *map, U *out) {
    if constexpr (wait) asm volatile("griddepcontrol.wait;" ::: "memory");
    __shared__ __align__(128) U tile[4];
    __shared__ __align__(8) unsigned long long barrier;
    U bar = __cvta_generic_to_shared(&barrier), dst = __cvta_generic_to_shared(tile);
    if constexpr (sys)
        asm volatile("fence.proxy.tensormap::generic.acquire.sys [%0], 128;"
                     :: "l"(map + blockIdx.x) : "memory");
    else if constexpr (acquire)
        asm volatile("fence.proxy.tensormap::generic.acquire.gpu [%0], 128;"
                     :: "l"(map + blockIdx.x) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;\n"
                 "fence.proxy.async.shared::cta;\n"
                 "mbarrier.arrive.expect_tx.shared::cta.b64 _, [%0], 16;\n"
                 "cp.async.bulk.tensor.1d.shared::cta.global.tile.mbarrier::complete_tx::bytes "
                 "[%1], [%2, {0}], [%0];" :: "r"(bar), "r"(dst), "l"(map + blockIdx.x) : "memory");
    U done, start = clock();
    bool slow = false;
    do {
        asm volatile("{ .reg .pred q; mbarrier.try_wait.parity.shared::cta.b64 q, [%1], 0;"
                     " selp.u32 %0, 1, 0, q; }" : "=r"(done) : "r"(bar) : "memory");
        slow |= U(clock()) - start > 80000000u;
    } while (!done);
    out[blockIdx.x] = slow ? ~0u : tile[0];
    if constexpr (before) asm volatile("griddepcontrol.wait;" ::: "memory");
}

static bool descriptors(Series &s, U *p) {
    CUtensorMap tm{};
    // As in hardware/tests/fold-d69, pass a real byte pitch even for rank 1.
    const cuuint64_t extent[]{4}, pitch[]{16};
    const cuuint32_t box[]{4}, strides[]{1};
    DRIVER(cuTensorMapEncodeTiled(&tm, CU_TENSOR_MAP_DATA_TYPE_UINT32, 1, p,
        extent, pitch, box, strides, CU_TENSOR_MAP_INTERLEAVE_NONE, CU_TENSOR_MAP_SWIZZLE_NONE,
        CU_TENSOR_MAP_L2_PROMOTION_NONE, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE));
    std::vector<CUtensorMap> initial(blocks, tm);
    CUtensorMap *maps, *source;
    U *out;
    U *fresh = p + 32;
    DRIVER(cuTensorMapReplaceAddress(&tm, fresh));
    CUDA(cudaMalloc(&source, sizeof(tm)));
    CUDA(cudaMemcpyAsync(source, &tm, sizeof(tm), cudaMemcpyHostToDevice, s.stream));
    CUDA(cudaMalloc(&maps, sizeof(tm)*blocks));
    CUDA(cudaMalloc(&out, blocks*sizeof(U)));
    CUDA(cudaMemcpyAsync(maps, initial.data(), sizeof(tm)*blocks, cudaMemcpyHostToDevice, s.stream));
    CUDA(cudaMemsetAsync(p, 0, 16, s.stream));
    CUDA(cudaMemsetAsync(fresh, 1, 16, s.stream));
    U result[blocks];
    cudaLaunchAttribute attr{};
    auto cfg = dependent(attr, s.stream, 1);
    bool control = true;
    // Keep maps and tensors on GPU 0. Only the peer writer accesses remote
    // memory. A matching event returns the handoff to GPU 0.
    int devices, peer = 0;
    CUDA(cudaGetDeviceCount(&devices));
    if (devices == 2) CUDA(cudaDeviceCanAccessPeer(&peer, 1, 0));
    cudaStream_t remote{};
    cudaEvent_t wrote{};
    if (peer) {
        CUDA(cudaSetDevice(1));
        CUDA(cudaDeviceEnablePeerAccess(0, 0));
        CUDA(cudaStreamCreateWithFlags(&remote, cudaStreamNonBlocking));
        CUDA(cudaEventCreateWithFlags(&wrote, cudaEventDisableTiming));
        CUDA(cudaSetDevice(0));
    } else puts("SKIP peer descriptor requires two devices and access to GPU 0");
    const char *names[] = {"reverse", "stream", "wait", "prefix", "prefix-fenced",
                           "peer-reverse", "peer-gpu", "peer-sys"};
    for (bool copy : {false,true}) for (int mode = -1; mode < (peer ? 13 : 10); ++mode) {
        const bool early = mode >= 4 && mode < 8, reverse = mode < 0 || mode == 10;
        const bool release = mode >= 8 || (mode & 2), acquire = mode >= 8 || (mode & 1);
        const char *order = names[mode < 0 ? 0 : mode < 4 ? 1 : mode < 8 ? 2 : mode-5];
        Count samples;
        for (int k = 0; k < s.rounds; ++k) {
            CUDA(cudaMemsetAsync(out, 0xff, sizeof result, s.stream));
            edit<true><<<blocks,1,0,s.stream>>>(maps, p, false);
            read_tile<true,false><<<blocks,1,0,s.stream>>>(maps, out);
            CUDA(cudaMemcpyAsync(result, out, sizeof result, cudaMemcpyDeviceToHost, s.stream));
            CUDA(cudaStreamSynchronize(s.stream));
            for (U v : result) if (v != 0) {
                fprintf(stderr, "map failed to prime old tensor, word=%u\n", v);
                return false;
            }
            CUDA(cudaMemsetAsync(out, 0xff, sizeof result, s.stream));
            auto writer = mode == 8 ? edit<true,false,true> :
                          mode == 9 ? edit<true,false,true,true> :
                          mode == 10 || mode == 12 ? edit<true,true> :
                          release ? edit<true> : edit<false>;
            auto write = [&]() {
                if (mode >= 10) CUDA(cudaSetDevice(1));
                auto stream = mode >= 10 ? remote : s.stream;
                writer<<<blocks,1,0,stream>>>(maps, fresh, early, copy ? source : nullptr);
                CUDA(cudaGetLastError());
                if (mode >= 10) {
                    CUDA(cudaEventRecord(wrote, remote));
                    CUDA(cudaSetDevice(0));
                    CUDA(cudaStreamWaitEvent(s.stream, wrote));
                }
            };
            if (!reverse) write();
            if (mode == 8 || mode == 9) {
                CUDA(cudaLaunchKernelEx(&cfg, (read_tile<true,false,false,true>), maps, out));
            } else if (early) {
                auto reader = acquire ? read_tile<true,true> : read_tile<false,true>;
                CUDA(cudaLaunchKernelEx(&cfg, reader, maps, out));
            } else {
                auto reader = mode == 10 || mode == 12 ? read_tile<true,false,true> :
                              acquire ? read_tile<true,false> : read_tile<false,false>;
                reader<<<blocks,1,0,s.stream>>>(maps, out);
            }
            if (reverse) {
                if (mode == 10) CUDA(cudaStreamSynchronize(s.stream));
                write();
            }
            CUDA(cudaGetLastError());
            CUDA(cudaMemcpyAsync(result, out, sizeof result, cudaMemcpyDeviceToHost, s.stream));
            CUDA(cudaStreamSynchronize(s.stream));
            for (U v : result) samples.add(v, 0x01010101u);
        }
        printf("tensor %s order=%s release=%d acquire=%d ", copy ? "copy" : "replace", order,
               release, acquire);
        samples.print("map", "tile");
        if (reverse) control &= samples.fired();
    }
    if (peer) {
        CUDA(cudaSetDevice(1));
        CUDA(cudaEventDestroy(wrote));
        CUDA(cudaStreamDestroy(remote));
        CUDA(cudaDeviceDisablePeerAccess(0));
        CUDA(cudaSetDevice(0));
    }
    CUDA(cudaFree(out));
    CUDA(cudaFree(maps));
    CUDA(cudaFree(source));
    return control;
}

// S:6819-6843,6873-6876. Exercise a second VA of one allocation and an
// identical VA with a different allocation. Never access an unmapped byte.
// Only compare initialized sentinels. An allocator owes no particular bytes.
static bool mappings(Series &s) {
    CUdevice dev;
    DRIVER(cuCtxGetDevice(&dev));
    int vmm;
    DRIVER(cuDeviceGetAttribute(&vmm, CU_DEVICE_ATTRIBUTE_VIRTUAL_ADDRESS_MANAGEMENT_SUPPORTED, dev));
    if (!vmm) {
        puts("SKIP aliases and exact remap: no virtual memory management");
        return true;
    }
    CUmemAllocationProp prop{};
    prop.type = CU_MEM_ALLOCATION_TYPE_PINNED;
    prop.location = {CU_MEM_LOCATION_TYPE_DEVICE, dev};
    CUmemAccessDesc access{};
    access.location = prop.location;
    access.flags = CU_MEM_ACCESS_FLAGS_PROT_READWRITE;
    size_t g;
    DRIVER(cuMemGetAllocationGranularity(&g, &prop, CU_MEM_ALLOC_GRANULARITY_MINIMUM));
    const size_t bytes = ((n*sizeof(U)+g-1)/g)*g;
    CUdeviceptr a, b;
    DRIVER(cuMemAddressReserve(&a, bytes, g, 0, 0));
    DRIVER(cuMemAddressReserve(&b, bytes, g, 0, 0));
    auto map = [&](CUdeviceptr va, CUmemGenericAllocationHandle h) {
        DRIVER(cuMemMap(va, bytes, 0, h, 0));
        DRIVER(cuMemSetAccess(va, bytes, &access, 1));
    };
    CUmemGenericAllocationHandle h;
    DRIVER(cuMemCreate(&h, bytes, &prop, 0));
    map(a, h);
    map(b, h);
    U *x = reinterpret_cast<U *>(a), *y = reinterpret_cast<U *>(b);
    s.run<Alias, Reverse>("alias-reverse", x, y);
    s.run<Alias>("alias", x, y);
    s.run<AliasFence>("alias-fence", x, y);
    s.run<Alias, Prefix>("alias-prefix", x, y);
    s.run<AliasFence, Prefix>("alias-fence-prefix", x, y);
    s.run<Alias, EarlyRead>("alias-before", x, y);
    s.run<Alias, EarlyWait>("alias-wait", x, y);
    DRIVER(cuMemUnmap(b, bytes));
    Count old, after;
    for (int k = 1; k <= s.rounds; ++k) {
        U tag = 0x70000000u + k;
        CUmemGenericAllocationHandle next;
        DRIVER(cuMemCreate(&next, bytes, &prop, 0));
        map(b, next);
        publish<Plain><<<blocks,lanes,0,s.stream>>>(y, tag, false);
        publish<Plain><<<blocks,lanes,0,s.stream>>>(x, 1, false);
        auto probe = [&](Count &v) {
            sample<false,Full><<<blocks,lanes,0,s.stream>>>(x, s.out);
            CUDA(cudaMemcpyAsync(s.host.data(), s.out, n*sizeof(U), cudaMemcpyDeviceToHost, s.stream));
            CUDA(cudaStreamSynchronize(s.stream));
            for (U f : s.host) v.add(f, tag, 1);
        };
        probe(old);
        DRIVER(cuMemUnmap(a, bytes));
        DRIVER(cuMemRelease(h));
        DRIVER(cuMemUnmap(b, bytes));
        h = next;
        map(a, h);
        probe(after);
    }
    old.print("remap-control", "old-backing");
    after.print("remap", "new-backing");
    DRIVER(cuMemUnmap(a, bytes));
    DRIVER(cuMemRelease(h));
    DRIVER(cuMemAddressFree(a, bytes));
    DRIVER(cuMemAddressFree(b, bytes));
    return old.fired();
}

static bool reuse(Series &s) {
    Count old, fresh;
    int hits = 0;
    U *p;
    CUDA(cudaMalloc(&p, n*sizeof(U)));
    for (int k = 1; k <= s.rounds; ++k) {
        U tag = 0x30000000u + k;
        auto probe = [&](Count &v, U value) {
            publish<Plain><<<blocks,lanes,0,s.stream>>>(p, value, false);
            sample<false,Full><<<blocks,lanes,0,s.stream>>>(p, s.out);
            CUDA(cudaMemcpyAsync(s.host.data(), s.out, n*sizeof(U), cudaMemcpyDeviceToHost, s.stream));
            CUDA(cudaStreamSynchronize(s.stream));
            for (U f : s.host) v.add(f, tag, 1);
        };
        probe(old, 1);
        const auto va = reinterpret_cast<uintptr_t>(p);
        CUDA(cudaFree(p));
        CUDA(cudaMalloc(&p, n*sizeof(U)));
        if (reinterpret_cast<uintptr_t>(p) != va) continue;
        ++hits;
        probe(fresh, tag);
    }
    CUDA(cudaFree(p));
    old.print("reuse-control", "before-free");
    if (hits) fresh.print("reuse", "same-VA-fresh-store");
    else puts("SKIP cudaMalloc reuse: no equal address");
    printf("cudaMalloc same_address=%d attempts=%d\n", hits, s.rounds);
    return old.fired();
}

static bool readonly_proxy(Series &s, U *p) {
    CUmodule mod;
    const char *path = std::getenv("READONLY_IMAGE");
    if (!path) { puts("SKIP no readonly image"); return true; }
    CUresult rc = cuModuleLoad(&mod, path);
    if (rc == CUDA_ERROR_UNSUPPORTED_PTX_VERSION) {
        puts("SKIP readonly proxy needs PTX 9.4 driver or PTXAS94");
        return true;
    }
    DRIVER(rc);
    CUfunction observe;
    DRIVER(cuModuleGetFunction(&observe, mod, "observe"));
    cudaStream_t other;
    CUDA(cudaStreamCreateWithFlags(&other, cudaStreamNonBlocking));
    void *args[] = {&p, &s.out};
    bool control = true;
    for (auto path : {Reverse, Full, EarlyRead}) {
        Count samples;
        for (int k = 1; k <= s.rounds; ++k) {
            const U tag = 0x20000000u + k;
            CUDA(cudaMemsetAsync(p, 0, n*sizeof(U), s.stream));
            CUDA(cudaMemsetAsync(s.out, 0xff, n*sizeof(U), s.stream));
            CUDA(cudaStreamSynchronize(s.stream));
            if (path != Reverse)
                publish<Plain><<<blocks,lanes,0,s.stream>>>(p, tag, false);
            DRIVER(cuLaunchKernel(observe, blocks,1,1, lanes,1,1, 0,
                                  path == EarlyRead ? other : s.stream, args, nullptr));
            if (path == Reverse) publish<Plain><<<blocks,lanes,0,s.stream>>>(p, tag, false);
            CUDA(cudaDeviceSynchronize());
            CUDA(cudaMemcpy(s.host.data(), s.out, n*sizeof(U), cudaMemcpyDeviceToHost));
            for (auto v : s.host) samples.add(v, tag);
        }
        samples.print("readonly", path == Reverse ? "reverse" : path == Full ? "stream" : "apart");
        if (path == Reverse) control &= samples.fired();
    }
    CUDA(cudaStreamDestroy(other));
    DRIVER(cuModuleUnload(mod));
    return control;
}

int main(int argc, char **argv) {
    setvbuf(stdout, nullptr, _IOLBF, 0);
    Series s{};
    s.rounds = argc > 1 ? atoi(argv[1]) : 128;
    CUDA(cudaStreamCreateWithFlags(&s.stream, cudaStreamNonBlocking));
    if (argc > 2 && !std::strcmp(argv[2], "maps")) {
        U *tensors;
        CUDA(cudaMalloc(&tensors, 64*sizeof(U)));
        bool ok = descriptors(s, tensors);
        CUDA(cudaFree(tensors));
        CUDA(cudaStreamDestroy(s.stream));
        return ok ? 0 : 2;
    }
    CUDA(cudaMalloc(&s.out, n*sizeof(U)));
    s.host.resize(n);
    U *x;
    CUDA(cudaMalloc(&x, (n + blocks*flood)*sizeof(U)));
    s.run<Plain, Reverse>("reverse", x, x);
    s.run<Plain>("plain", x, x);
    s.run<Plain, Prefix>("plain-prefix", x, x);
    s.run<Plain, EarlyRead>("plain-before", x, x);
    s.run<Plain, EarlyWait>("plain-wait", x, x);
    s.run<Module, Reverse>("module-reverse", x, x);
    s.run<Module>("module", x, x);
    s.run<Module, EarlyRead>("module-before", x, x);
    s.run<Module, EarlyWait>("module-wait", x, x);
    s.run<Red, Reverse>("red-reverse", x, x);
    s.run<Red>("red", x, x);
    s.run<Bulk, Reverse>("bulk-reverse", x, x);
    s.run<Bulk>("bulk-wait", x, x);
    s.run<Bulk, Prefix>("bulk-wait-trigger", x, x);
    s.run<BulkRead, Prefix>("bulk-read-trigger", x, x);
    s.run<BulkRead>("bulk-read", x, x);
    s.run<BulkCommit>("bulk-commit", x, x);
    s.run<BulkIssue>("bulk-issue", x, x);
    s.run<BulkCommit, EarlyRead>("bulk-commit-before", x, x);
    s.run<BulkCommit, EarlyWait>("bulk-commit-wait", x, x);
    s.run<Reduce, Reverse>("bulk-red-reverse", x, x);
    s.run<Reduce>("bulk-red-wait", x, x);
    s.run<Reduce, Prefix>("bulk-red-wait-trigger", x, x);
    s.run<ReduceRead, Prefix>("bulk-red-read-trigger", x, x);
    s.run<ReduceRead>("bulk-red-read", x, x);
    s.run<ReduceCommit, EarlyRead>("bulk-red-commit-before", x, x);
    s.run<ReduceCommit, EarlyWait>("bulk-red-commit-wait", x, x);
    s.run<ReduceCommit>("bulk-red-commit", x, x);
    s.run<ReduceIssue>("bulk-red-issue", x, x);
    s.calibrated &= mappings(s);
    s.calibrated &= reuse(s);
    s.calibrated &= descriptors(s, x);
    s.calibrated &= readonly_proxy(s, x);
    CUDA(cudaFree(x));
    CUDA(cudaFree(s.out));
    CUDA(cudaStreamDestroy(s.stream));
    return s.calibrated ? 0 : 2;
}
