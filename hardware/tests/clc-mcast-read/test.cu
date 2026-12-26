// ours, row 4 (D-CLCF, the inventory's first weak spot): is a generic read of a MULTICAST try_cancel response,
// made by a thread of a multi-CTA cluster right after its own wait observed the response's completion on its CTA's
// barrier, with no proxy fence, ever different from a proxy-fenced re-read? The four central kernels that read the
// response do exactly this (fa4-clc-causal:785-798: elected try_cancel.multicast, a hinted try_wait.parity loop, then
// ld.shared.v2.b64 of the slot; c70-blackwell-gemm:1204-1240, cutlass-sm100-streamk:1422-1439,
// cutlass-sm100-fp8-amax:913-930). T1176 tested a non-multicast read, T1172 and T1141 multicast writes, T1127 a read in
// one-CTA clusters only.
//
// Per cluster of K CTAs (K = 2 or 4), 64 threads per CTA: every CTA's thread 0 writes a 16-byte marker over its slot,
// initializes its count-one barrier and arms it with expect_tx 16 (fa4-clc-causal:780-785), then a cluster barrier;
// rank 0's thread 0 then issues clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes
// .multicast::cluster::all.b128 [slot], [bar], which writes the response into every rank's slot and completes every
// rank's barrier. In every rank the reader (R 0: warp 0's lane 0, the issuer's thread in rank 0; R 1: warp 1's lane 0,
// another warp) then, by mode:
//   0 cal: spins `delay` cycles from its start (its clock read right after the cluster barrier), reads the slot with
//     ld.shared.v2.b64 without waiting, then waits;
//   1 q: the kernels' wait, mbarrier.try_wait.parity.shared::cta.b64 with a 10,000,000 suspend hint in a loop (the
//     default .acquire.cta), then at once ld.shared.v2.b64 of the slot;
//   2 ref: the wait, fence.proxy.async.shared::cta, then the read (PTX's order: the control).
// Then fence.proxy.async.shared::cta and a reference re-read; the trial differs when the first read differs from it.
// Each trial's start-to-read lag (to just after the first read is dispatched) goes in a 64-cycle bin, so the
// calibration's per-bin rate can be applied to the question's bins (T1157's and T1172's rule). The reference equal to
// the marker (no response ever landed) is counted apart and must be 0. A cluster barrier and mbarrier.inval end the CTA.
#include <cuda_runtime.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <chrono>
#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { printf("CUDA error %s at line %d: %s\n", cudaGetErrorName(e_), __LINE__, cudaGetErrorString(e_)); std::exit(1); } } while (0)
constexpr unsigned MARK = 0x5a5a5a5au;
constexpr int NB = 128, NC = 8 + 4 * NB;   // [trials, differing, nomark, lagsum] x {issuer rank, other ranks}, then bins
__device__ __forceinline__ unsigned sa(const void* p) { return (unsigned)__cvta_generic_to_shared(p); }
__device__ __forceinline__ void csync() { asm volatile("barrier.cluster.arrive.release;\n\tbarrier.cluster.wait.acquire;" ::: "memory"); }
__device__ __forceinline__ void waitk(unsigned b) {   // the kernels' wait (fa4-clc-causal:788-796)
    asm volatile("{\n\t.reg .pred P1;\nW%=:\n\tmbarrier.try_wait.parity.shared::cta.b64 P1, [%0], 0, 10000000;\n\t@P1 bra D%=;\n\tbra W%=;\nD%=:\n\t}" :: "r"(b) : "memory");
}
template <int K, int R, int MODE>
__global__ void __launch_bounds__(64) probe(unsigned delay, unsigned long long* cnt) {
    __shared__ __align__(16) unsigned long long slot[2];
    __shared__ __align__(8) unsigned long long bar;
    const unsigned s = sa(slot), b = sa(&bar), tid = threadIdx.x;
    unsigned rank; asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(rank));
    if (tid == 0)
        asm volatile("st.shared.v4.u32 [%0], {%2, %2, %2, %2};\n\tmbarrier.init.shared::cta.b64 [%1], 1;\n\t"
                     "fence.mbarrier_init.release.cluster;\n\tfence.proxy.async.shared::cta;\n\t"
                     "mbarrier.arrive.expect_tx.shared::cta.b64 _, [%1], 16;" :: "r"(s), "r"(b), "r"(MARK) : "memory");
    csync();   // every rank's barrier armed before rank 0 issues
    const unsigned long long start = clock64();
    if (rank == 0 && tid == 0)
        asm volatile("clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.multicast::cluster::all.b128 [%0], [%1];"
                     :: "r"(s), "r"(b) : "memory");
    const bool reader = tid == (R == 0 ? 0u : 32u);
    if (reader) {
        if (MODE == 0) { while (clock64() - start < delay) { asm volatile("" ::: "memory"); } }
        else waitk(b);
        if (MODE == 2) asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
        unsigned long long a0, a1;
        asm volatile("ld.shared.v2.b64 {%0, %1}, [%2];" : "=l"(a0), "=l"(a1) : "r"(s) : "memory");
        const unsigned long long lag = clock64() - start;
        if (MODE == 0) waitk(b);
        asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
        unsigned long long z0, z1;
        asm volatile("ld.volatile.shared.v2.b64 {%0, %1}, [%2];" : "=l"(z0), "=l"(z1) : "r"(s) : "memory");
        const unsigned long long m = ((unsigned long long)MARK << 32) | MARK;
        const unsigned g = rank == 0 ? 0 : 1;
        unsigned bin = (unsigned)(lag / 64); if (bin >= NB) bin = NB - 1;
        const unsigned long long d = (a0 != z0 || a1 != z1);
        atomicAdd(cnt + 4 * g + 0, 1ull); atomicAdd(cnt + 4 * g + 1, d);
        atomicAdd(cnt + 4 * g + 2, (unsigned long long)(z0 == m && z1 == m)); atomicAdd(cnt + 4 * g + 3, lag);
        atomicAdd(cnt + 8 + (2 * g) * NB + bin, 1ull); atomicAdd(cnt + 8 + (2 * g + 1) * NB + bin, d);
    } else if (tid == 0) {
        waitk(b);   // the issuer's thread (R 1) waits too, so no CTA exits over a pending response
    }
    __syncthreads();
    csync();
    if (tid == 0) asm volatile("mbarrier.inval.shared::cta.b64 [%0];" :: "r"(b) : "memory");
}
typedef void (*Kern)(unsigned, unsigned long long*);
struct Row { const char* name; Kern k; int K, R, mode; };
#define ROWS(K, R) {"cal_k" #K "_r" #R, probe<K, R, 0>, K, R, 0}, {"q_k" #K "_r" #R, probe<K, R, 1>, K, R, 1}, {"ref_k" #K "_r" #R, probe<K, R, 2>, K, R, 2}
static const Row rows[] = { ROWS(2, 0), ROWS(2, 1), ROWS(4, 0), ROWS(4, 1) };
int main(int argc, char** argv) {
    const int reps = argc > 1 ? atoi(argv[1]) : 24;
    const char* only = argc > 2 ? argv[2] : nullptr;
    cudaDeviceProp p; CK(cudaGetDeviceProperties(&p, 0));
    int drv = 0, rt = 0; cudaDriverGetVersion(&drv); cudaRuntimeGetVersion(&rt);
    printf("device=%s sm=%d.%d sms=%d grid=%d reps=%d driver=%d runtime=%d\n", p.name, p.major, p.minor, p.multiProcessorCount,
           16 * p.multiProcessorCount, reps, drv, rt);
    if (p.major < 10) { printf("SKIP: clusterlaunchcontrol needs sm_100 or later\n"); return 0; }
    unsigned long long* d; CK(cudaMalloc(&d, NC * sizeof(*d)));
    const unsigned delays[] = {0, 128, 256, 384, 512, 640, 768, 1024, 1280, 1536, 2048, 2560, 3072, 4096};
    for (const Row& row : rows) {
        if (only && !strstr(row.name, only)) continue;
        for (unsigned delay : delays) {
            if (row.mode != 0 && delay) continue;
            CK(cudaMemset(d, 0, NC * sizeof(*d)));
            auto t0 = std::chrono::steady_clock::now();
            for (int rep = 0; rep < reps; ++rep) {
                cudaLaunchConfig_t c = {}; cudaLaunchAttribute at = {};
                at.id = cudaLaunchAttributeClusterDimension; at.val.clusterDim.x = row.K; at.val.clusterDim.y = 1; at.val.clusterDim.z = 1;
                c.gridDim = dim3(16 * p.multiProcessorCount); c.blockDim = dim3(64); c.attrs = &at; c.numAttrs = 1;
                CK(cudaLaunchKernelEx(&c, row.k, delay, d));
            }
            CK(cudaDeviceSynchronize());
            const double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            unsigned long long h[NC]; CK(cudaMemcpy(h, d, sizeof(h), cudaMemcpyDeviceToHost));
            for (int g = 0; g < 2; ++g) {
                printf("row %-12s delay %4u ranks %-6s trials %llu differing %llu nomark %llu meanlag %.0f secs %.2f\n", row.name, delay,
                       g ? "others" : "issuer", h[4 * g], h[4 * g + 1], h[4 * g + 2], h[4 * g] ? (double)h[4 * g + 3] / h[4 * g] : 0.0, secs);
                for (int k = 0; k < NB; ++k)
                    if (h[8 + 2 * g * NB + k])
                        printf("bin %-12s delay %4u ranks %-6s cycles %d..%d n %llu differing %llu\n", row.name, delay, g ? "others" : "issuer",
                               64 * k, 64 * k + 63, h[8 + 2 * g * NB + k], h[8 + (2 * g + 1) * NB + k]);
            }
        }
    }
    CK(cudaFree(d));
    return 0;
}
