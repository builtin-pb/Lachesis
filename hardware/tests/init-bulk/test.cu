// ours, row 4 (D-INIT on the H200, the inventory's second weak spot): is an mbarrier.init over a word holding a
// live barrier ordered before the arrive.expect_tx and the bulk copy's complete_tx that follow it? fa3-dq-postprocess
// (sm_90a, K:fa3-dq-postprocess:93-103): one thread runs mbarrier.init.shared::cta.b64 [mb], 1, then at once, with no
// fence or barrier, mbarrier.arrive.expect_tx.shared::cta.b64 _, [mb], N and cp.async.bulk.shared::cluster.global
// .mbarrier::complete_tx::bytes [dst], [src], N, [mb]. tma-scale (sm_90a, K:tma-scale:28-44): init, then
// fence.mbarrier_init.release.cluster and bar.sync, then the copy. T1462 and T1407 tested the same thread's copies after
// init on the B300 (CO: the copy waits on the init's scoreboard); no record has run either shape on the H200.
//
// The sentinel (T1462's): at the start thread 0 makes a scratch word a count-3 barrier, arrives on it three times (phase
// 0 completed, phase 1 pending three arrivals), invalidates it and reads its bytes, so the encoding is the machine's
// (printed as `sentinel`; PTX makes an init over an initialized object undefined, S:28746-28749, so each trial's word
// holds these bytes as plain data). Per trial t, one fresh 8-byte word w_t and 16-byte slot d_t in shared memory: warp
// 0's lane 0 stores the sentinel to w_t, clears d_t and runs fence.proxy.async.shared::cta. Then warp 0's lanes
// each issue Q stores to a flood area (T1462's flood: the init queued behind them). Then, by mode M:
//   0 same: lane 0 of warp 0 runs init [w_t], 1; arrive.expect_tx [w_t], 16; the bulk copy of 16 bytes of src_t into d_t
//     completing on w_t; then waits for phase 0 (try_wait.parity, bounded) and reads d_t;
//   1 same_noinit: the same without the init (the calibration: the arrive meets the sentinel, whose phase 0 has
//     completed, so the wait returns at once and the read precedes the copy);
//   2 other: lane 0 of warp 0 runs init [w_t], 1 and fence.mbarrier_init.release.cluster, then warps 0 and 1 meet at
//     bar.sync 1, 64; lane 0 of warp 1 then runs the arrive.expect_tx, the copy, the wait and the read;
//   3 other_noinit: the same without the init.
// A read differing from src_t's bytes is STALE; a wait that never sees phase 0 (2^22 polls) a TIMEOUT: either is the
// init overtaken (the arrive or the complete_tx applied to the sentinel, or the init landing over a counted arrival).
// Every trial then polls d_t, each poll after fence.proxy.async.shared::cta, until it holds src_t's bytes (LOST after
// 2^22 polls), so no CTA exits over a pending copy (a fixed 4,000-cycle wait let a calibration launch fault), and ends
// with bar.sync 2, 64. In the noinit rows no wait observes the complete_tx, so the CTA spins 2,000,000 cycles before it
// exits. Each row runs in its own process (run.sh), so a faulting calibration stops only itself.
#include <cuda_runtime.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <chrono>
#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { printf("CUDA error %s at line %d: %s\n", cudaGetErrorName(e_), __LINE__, cudaGetErrorString(e_)); std::exit(1); } } while (0)
constexpr int TRIALS = 128;
__device__ unsigned long long g_sent;
__device__ __forceinline__ unsigned sa(const void* p) { return (unsigned)__cvta_generic_to_shared(p); }
__device__ __forceinline__ unsigned waitp0(unsigned w) {   // 1 when phase 0 is seen within 2^22 polls
    unsigned p = 0, n = 0;
    do { asm volatile("{\n\t.reg .pred q;\n\tmbarrier.try_wait.parity.shared::cta.b64 q, [%1], 0;\n\tselp.u32 %0, 1, 0, q;\n\t}" : "=r"(p) : "r"(w) : "memory"); }
    while (!p && ++n < (1u << 22));
    return p;
}
template <int M, int Q>
__global__ void __launch_bounds__(64) kern(const uint4* __restrict__ src, unsigned long long* cnt) {
    __shared__ __align__(8) unsigned long long mb[TRIALS];
    __shared__ __align__(16) uint4 dst[TRIALS];
    __shared__ __align__(16) uint4 fl[32 * 8];
    __shared__ __align__(8) unsigned long long scratch, sent;
    const unsigned lane = threadIdx.x & 31, warp = threadIdx.x >> 5;
    if (threadIdx.x == 0) {
        const unsigned c = sa(&scratch); unsigned long long b;
        asm volatile("mbarrier.init.shared::cta.b64 [%1], 3;\n\tmbarrier.arrive.shared::cta.b64 _, [%1];\n\t"
                     "mbarrier.arrive.shared::cta.b64 _, [%1];\n\tmbarrier.arrive.shared::cta.b64 _, [%1];\n\t"
                     "mbarrier.inval.shared::cta.b64 [%1];\n\tld.volatile.shared.u64 %0, [%1];" : "=l"(b) : "r"(c) : "memory");
        sent = b;
        if (blockIdx.x == 0) g_sent = b;
    }
    __syncthreads();
    unsigned stale = 0, timeout = 0, lost = 0, ok = 0;
    for (int t = 0; t < TRIALS; ++t) {
        const unsigned w = sa(&mb[t]), d = sa(&dst[t]);
        const uint4 v = src[blockIdx.x * TRIALS + t];
        if (warp == 0 && lane == 0)   // the sentinel's bytes over w_t, d_t cleared
            asm volatile("st.shared.u64 [%0], %3;\n\tst.shared.v4.u32 [%1], {%2, %2, %2, %2};\n\tfence.proxy.async.shared::cta;"
                         :: "r"(w), "r"(d), "r"(0u), "l"(sent) : "memory");
        __syncwarp();
        if (warp == 0) {
#pragma unroll
            for (int k = 0; k < Q; ++k)
                asm volatile("st.volatile.shared.v4.u32 [%0], {%1, %1, %1, %1};" :: "r"(sa(&fl[lane * 8 + (k & 7)])), "r"((unsigned)k) : "memory");
        }
        const bool issuer = (M < 2) ? (warp == 0 && lane == 0) : (warp == 1 && lane == 0);
        if (warp == 0 && lane == 0 && (M == 0 || M == 2)) asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(w) : "memory");
        if (M >= 2) {
            if (warp == 0 && lane == 0 && M == 2) asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
            asm volatile("bar.sync 1, 64;" ::: "memory");
        }
        if (issuer) {
            asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _, [%0], 16;\n\t"
                         "cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [%1], [%2], 16, [%0];"
                         :: "r"(w), "r"(d), "l"(src + blockIdx.x * TRIALS + t) : "memory");
            const unsigned seen = waitp0(w);
            uint4 a; asm volatile("ld.shared.v4.u32 {%0, %1, %2, %3}, [%4];" : "=r"(a.x), "=r"(a.y), "=r"(a.z), "=r"(a.w) : "r"(d) : "memory");
            const bool same = a.x == v.x && a.y == v.y && a.z == v.z && a.w == v.w;
            bool landed = false;   // no CTA may exit over a pending copy: poll until it lands (2^22 polls at most)
            for (unsigned n = 0; !landed && n < (1u << 22); ++n) {
                asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
                uint4 b; asm volatile("ld.volatile.shared.v4.u32 {%0, %1, %2, %3}, [%4];" : "=r"(b.x), "=r"(b.y), "=r"(b.z), "=r"(b.w) : "r"(d) : "memory");
                landed = b.x == v.x && b.y == v.y && b.z == v.z && b.w == v.w;
            }
            if (!seen) ++timeout; else if (!same) ++stale; else ++ok;
            if (!landed) ++lost;
        }
        asm volatile("bar.sync 2, 64;" ::: "memory");
    }
    if (M == 1 || M == 3) {   // no wait observes a noinit row's complete_tx: let the last ones land before the CTA exits
        const long long t0 = clock64(); while (clock64() - t0 < 2000000) { }
    }
    if (threadIdx.x == 32 * (M < 2 ? 0 : 1)) {
        atomicAdd(cnt + 0, (unsigned long long)ok); atomicAdd(cnt + 1, (unsigned long long)stale);
        atomicAdd(cnt + 2, (unsigned long long)timeout); atomicAdd(cnt + 3, (unsigned long long)lost);
    }
}
typedef void (*Kern)(const uint4*, unsigned long long*);
struct Row { const char* name; Kern k; };
static const Row rows[] = {
    {"same_q0", kern<0, 0>}, {"same_noinit_q0", kern<1, 0>}, {"same_q64", kern<0, 64>}, {"same_noinit_q64", kern<1, 64>},
    {"other_q0", kern<2, 0>}, {"other_noinit_q0", kern<3, 0>}, {"other_q64", kern<2, 64>}, {"other_noinit_q64", kern<3, 64>},
};
int main(int argc, char** argv) {
    const int L = argc > 1 ? atoi(argv[1]) : 16;
    const char* only = argc > 2 ? argv[2] : nullptr;
    cudaDeviceProp p; CK(cudaGetDeviceProperties(&p, 0));
    int drv = 0, rt = 0; cudaDriverGetVersion(&drv); cudaRuntimeGetVersion(&rt);
    const int grid = 4 * p.multiProcessorCount;
    printf("device=%s sm=%d.%d sms=%d grid=%d trials=%d launches=%d driver=%d runtime=%d\n", p.name, p.major, p.minor,
           p.multiProcessorCount, grid, TRIALS, L, drv, rt);
    uint4* src; unsigned long long* cnt;
    CK(cudaMalloc(&src, (size_t)grid * TRIALS * sizeof(uint4))); CK(cudaMalloc(&cnt, 4 * sizeof(unsigned long long)));
    uint4* h = (uint4*)malloc((size_t)grid * TRIALS * sizeof(uint4));
    for (int i = 0; i < grid * TRIALS; ++i) h[i] = make_uint4(4 * i + 1, 4 * i + 2, 4 * i + 3, 4 * i + 4);
    CK(cudaMemcpy(src, h, (size_t)grid * TRIALS * sizeof(uint4), cudaMemcpyHostToDevice));
    for (const Row& r : rows) {
        if (only && !strstr(r.name, only)) continue;
        CK(cudaMemset(cnt, 0, 4 * sizeof(unsigned long long)));
        auto t0 = std::chrono::steady_clock::now();
        for (int l = 0; l < L; ++l) { r.k<<<grid, 64>>>(src, cnt); CK(cudaGetLastError()); }
        CK(cudaDeviceSynchronize());
        const double s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        unsigned long long c[4]; CK(cudaMemcpy(c, cnt, sizeof(c), cudaMemcpyDeviceToHost));
        unsigned long long sv; CK(cudaMemcpyFromSymbol(&sv, g_sent, sizeof(sv)));
        printf("row %-17s sentinel %016llx stale %llu timeout %llu lost %llu ok %llu trials %llu secs %.2f\n", r.name, sv, c[1], c[2], c[3], c[0],
               (unsigned long long)grid * TRIALS * L, s);
    }
    return 0;
}
