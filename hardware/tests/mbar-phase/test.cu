// ours, row 2: does a releasing mbarrier arrive completing phase 2t order its thread's earlier access before an
// access made by a thread whose ACQUIRING wait observed only the LATER phase 2t+1, completed by a relaxed relay?
// (D-OBJ, Model/Model.lean Obs: a wait observes the object's history across phases; PTX's S:29956-29961 grants an
// acquiring wait only the completed phase's own releasing arrivals.) Both directions: DIR 0, A loads X and C stores it
// after its wait (load then store, overtaken: A's load returns C's store); DIR 1, A stores X and C loads it (store then
// load, stale: C's load returns an older value). T1460 tested DIR 1 across CTAs, where the .release.cluster arrive
// drains at its source (CO), and in one CTA uncalibrated; here a flood queues A's access so a window can open.
//
// F is a count-one mbarrier in rank 0's shared memory; trial t completes its phases 2t (parity 0) and 2t+1 (parity 1).
//   A (warp 0 of the CTA, or of rank 1 when CL = 1): FLOOD (Q loads per lane, all lanes), then lane 0's access of X,
//     then lane 0's mbarrier.arrive.release.{cta|cluster} on F (completes phase 2t);
//   C (rank 0, warp 2, lane 0): try_wait.parity.relaxed.cta on parity 0 (phase 2t observed), then a relaxed .cta flag
//     store of v to B, then try_wait.parity.acquire.{cta|cluster} on parity 1, then its access of X;
//   B (rank 0, warp 1, lane 0): polls the flag until v, then mbarrier.arrive.relaxed.cta on F (completes phase 2t+1);
//   then a rendezvous ends the trial (barrier.sync 2, 128; barrier.cluster.arrive/wait when CL = 1).
// Modes M: 0 q (flood, access, arrive); 1 cal_pre (arrive, flood, access: the access after the arrive); 2 cal_mid
// (flood, arrive, access); 3 part (as q, but C's acquiring wait is on parity 0, A's own phase, which PTX grants, and C,
// not B, then completes phase 2t+1 with its relaxed arrive); 4 part_cal (part's roles, cal_pre's order); 5 cal_spin
// (arrive, 2,000-cycle spin, flood, access: the detector).
// Self-relay modes (the shape ours's D-OBJ witness has, which the model certifies across CTAs): C, not B, completes
// phase 2t+1 with its own relaxed arrive right after its relaxed wait saw phase 2t, then acquires parity 1 and accesses X;
// B idles. 6 sq (A as q), 7 scal_pre (A as cal_pre), 8 scal_mid (A as cal_mid), 9 scal_spin (A as cal_spin).
// D data space: 0 global (a fresh 128-byte line per trial, ROT regions taken in turn by launches; flood: ld.global.cg,
// every lane its own line), 1 shared (X in rank 0's shared memory, reached by A over DSMEM when CL = 1; flood: shared
// loads on one bank, 8 bytes apart, in A's own CTA when CL = 0 and in rank 0's over DSMEM when CL = 1).
// The measured access's address adds bit 63 of a %clock64 read taken after the flood, so it issues behind the flood.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <chrono>
#include <thread>
#include <cuda_runtime.h>

#ifndef TRIALS
#define TRIALS 512
#endif
#define QMAX 64
#ifndef ROT
#define ROT 8
#endif
#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { printf("CUDA error %s at line %d: %s\n", cudaGetErrorName(e_), __LINE__, cudaGetErrorString(e_)); std::exit(1); } } while (0)

__device__ __forceinline__ unsigned smem(const void* p) { return (unsigned)__cvta_generic_to_shared(p); }
__device__ __forceinline__ unsigned long long gmem(const void* p) { return (unsigned long long)__cvta_generic_to_global(p); }
__device__ __forceinline__ unsigned mapa0(unsigned a) { unsigned r; asm volatile("mapa.shared::cluster.u32 %0, %1, 0;" : "=r"(r) : "r"(a)); return r; }

template <int CL, int D, int DIR, int Q, int M>
__global__ void __launch_bounds__(128) kern(unsigned* gx, unsigned* gq, unsigned* out, unsigned launch) {
    __shared__ __align__(8) unsigned long long F;
    __shared__ __align__(128) unsigned sq[64 * 32];
    __shared__ __align__(128) unsigned sx[32];
    __shared__ __align__(128) unsigned sflag[32];
    const unsigned tid = threadIdx.x, lane = tid & 31, warp = tid >> 5;
    unsigned rank = 0;
    if (CL) asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(rank));
    const unsigned cl = CL ? blockIdx.x / 2 : blockIdx.x;                 // the pair's index
    unsigned* xg = gx + ((size_t)(launch % ROT) * (CL ? gridDim.x / 2 : gridDim.x) + cl) * TRIALS * 32;
    unsigned* qg = gq + (size_t)blockIdx.x * QMAX * 32 * 32;
    const unsigned Fa = smem(&F), sxa = smem(sx), sqa = smem(sq), sfa = smem(sflag);
    if (tid == 0) {
        sx[0] = 0; sflag[0] = 0;
        asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(Fa) : "memory");
    }
    for (int i = tid; i < 64 * 32; i += 128) sq[i] = i;
    if (CL) {
        asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
        asm volatile("barrier.cluster.arrive;\n\tbarrier.cluster.wait;" ::: "memory");
    } else {
        __syncthreads();
    }
    // A's view of F, X and the shared flood: its own CTA's (CL = 0) or rank 0's over DSMEM (CL = 1)
    const unsigned Fr = CL ? mapa0(Fa) : Fa, sxr = CL ? mapa0(sxa) : sxa, sqr = CL ? mapa0(sqa) : sqa;
    const bool isA = CL ? (rank == 1 && warp == 0) : (warp == 0);
    const bool isB = rank == 0 && warp == 1 && lane == 0, isC = rank == 0 && warp == 2 && lane == 0;
    unsigned hit = 0, ok = 0, other = 0, acc = 0, timeouts = 0;
    const unsigned base = launch * TRIALS;
    for (unsigned t = 0; t < TRIALS; ++t) {
        const unsigned v = base + t + 1;
        const unsigned long long xa = gmem(xg + t * 32);
        if (isA) {
            unsigned f[QMAX > 0 ? QMAX : 1], r = 0;
            const unsigned l0 = lane == 0;
#define ARRIVE_A() do { if (CL) asm volatile("{\n\t.reg .pred p;\n\tsetp.ne.u32 p, %1, 0;\n\t@p mbarrier.arrive.release.cluster.shared::cluster.b64 _, [%0];\n\t}" :: "r"(Fr), "r"(l0) : "memory"); \
                        else asm volatile("{\n\t.reg .pred p;\n\tsetp.ne.u32 p, %1, 0;\n\t@p mbarrier.arrive.release.cta.shared::cta.b64 _, [%0];\n\t}" :: "r"(Fr), "r"(l0) : "memory"); } while (0)
            if (M == 1 || M == 4 || M == 5 || M == 7 || M == 9) ARRIVE_A();
            if (M == 5 || M == 9) asm volatile("{\n\t.reg .u64 s, n, d;\n\t.reg .pred p;\n\tmov.u64 s, %%clock64;\nSPIN%=:\n\tmov.u64 n, %%clock64;\n\t"
                                     "sub.u64 d, n, s;\n\tsetp.lt.u64 p, d, %0;\n\t@p bra SPIN%=;\n\t}" :: "l"(2000ull) : "memory");
#pragma unroll
            for (int k = 0; k < Q; ++k) {
                if (D == 0) asm volatile("ld.global.cg.u32 %0, [%1];" : "=r"(f[k]) : "l"(gmem(qg + (k * 32 + lane) * 32)) : "memory");
                else if (CL) asm volatile("ld.shared::cluster.u32 %0, [%1];" : "=r"(f[k]) : "r"(sqr + lane * 128 + k * 8) : "memory");
                else asm volatile("ld.shared.u32 %0, [%1];" : "=r"(f[k]) : "r"(sqr + lane * 128 + k * 8) : "memory");
            }
            if (M == 2 || M == 8) ARRIVE_A();
            // lane 0's access; its address adds bit 63 of a clock read (always 0) so ptxas keeps it behind the flood
            if (D == 0 && DIR == 0) asm volatile("{\n\t.reg .u64 c;\n\t.reg .pred p;\n\tsetp.ne.u32 p, %2, 0;\n\tmov.u64 c, %%clock64;\n\tshr.u64 c, c, 63;\n\t"
                                                 "add.u64 c, c, %1;\n\t@p ld.global.u32 %0, [c];\n\t}" : "+r"(r) : "l"(xa), "r"(l0) : "memory");
            if (D == 0 && DIR == 1) asm volatile("{\n\t.reg .u64 c;\n\t.reg .pred p;\n\tsetp.ne.u32 p, %2, 0;\n\tmov.u64 c, %%clock64;\n\tshr.u64 c, c, 63;\n\t"
                                                 "add.u64 c, c, %0;\n\t@p st.global.u32 [c], %1;\n\t}" :: "l"(xa), "r"(v), "r"(l0) : "memory");
            if (D == 1 && DIR == 0) {
                if (CL) asm volatile("{\n\t.reg .u64 c;\n\t.reg .u32 z;\n\t.reg .pred p;\n\tsetp.ne.u32 p, %2, 0;\n\tmov.u64 c, %%clock64;\n\tshr.u64 c, c, 63;\n\tcvt.u32.u64 z, c;\n\t"
                                     "add.u32 z, z, %1;\n\t@p ld.shared::cluster.u32 %0, [z];\n\t}" : "+r"(r) : "r"(sxr), "r"(l0) : "memory");
                else asm volatile("{\n\t.reg .u64 c;\n\t.reg .u32 z;\n\t.reg .pred p;\n\tsetp.ne.u32 p, %2, 0;\n\tmov.u64 c, %%clock64;\n\tshr.u64 c, c, 63;\n\tcvt.u32.u64 z, c;\n\t"
                                  "add.u32 z, z, %1;\n\t@p ld.shared.u32 %0, [z];\n\t}" : "+r"(r) : "r"(sxr), "r"(l0) : "memory");
            }
            if (D == 1 && DIR == 1) {
                if (CL) asm volatile("{\n\t.reg .u64 c;\n\t.reg .u32 z;\n\t.reg .pred p;\n\tsetp.ne.u32 p, %2, 0;\n\tmov.u64 c, %%clock64;\n\tshr.u64 c, c, 63;\n\tcvt.u32.u64 z, c;\n\t"
                                     "add.u32 z, z, %0;\n\t@p st.shared::cluster.u32 [z], %1;\n\t}" :: "r"(sxr), "r"(v), "r"(l0) : "memory");
                else asm volatile("{\n\t.reg .u64 c;\n\t.reg .u32 z;\n\t.reg .pred p;\n\tsetp.ne.u32 p, %2, 0;\n\tmov.u64 c, %%clock64;\n\tshr.u64 c, c, 63;\n\tcvt.u32.u64 z, c;\n\t"
                                  "add.u32 z, z, %0;\n\t@p st.shared.u32 [z], %1;\n\t}" :: "r"(sxr), "r"(v), "r"(l0) : "memory");
            }
            if (M == 0 || M == 3 || M == 6) ARRIVE_A();
            {   // the flood's consumers start from a %clock64 read after the arrive (bit 63, always 0) and chain by
                // multiply-add: with a plain xor chain ptxas hoisted them above X, draining the flood before X issued
                unsigned z;
                asm volatile("{\n\t.reg .u64 c;\n\tmov.u64 c, %%clock64;\n\tshr.u64 c, c, 63;\n\tcvt.u32.u64 %0, c;\n\t}" : "=r"(z) :: "memory");
                acc += z;
#pragma unroll
                for (int k = 0; k < Q; ++k) asm volatile("mad.lo.u32 %0, %0, 3, %1;" : "+r"(acc) : "r"(f[k]));
            }
            if (DIR == 0 && lane == 0) {   // overtaken: A's load returned C's store of this trial
                unsigned h, o;
                asm volatile("{\n\t.reg .pred p, q;\n\tsetp.eq.u32 p, %2, %3;\n\tselp.u32 %0, 1, 0, p;\n\t"
                             "setp.lt.u32 q, %2, %3;\n\tselp.u32 %1, 1, 0, q;\n\t}" : "=r"(h), "=r"(o) : "r"(r), "r"(v));
                hit += h; ok += o; other += 1 - h - o;
            }
        } else if (isC) {
            unsigned p, n = 0;
            do { asm volatile("{\n\t.reg .pred q;\n\tmbarrier.try_wait.parity.relaxed.cta.shared::cta.b64 q, [%1], 0;\n\tselp.u32 %0, 1, 0, q;\n\t}" : "=r"(p) : "r"(Fa) : "memory"); } while (!p && ++n < (1u << 24));
            if (!p) ++timeouts;
            if (M == 3 || M == 4) {   // A's own phase: PTX grants the order; C completes phase 2t+1 itself
                n = 0;
                do { if (CL) asm volatile("{\n\t.reg .pred q;\n\tmbarrier.try_wait.parity.acquire.cluster.shared::cta.b64 q, [%1], 0;\n\tselp.u32 %0, 1, 0, q;\n\t}" : "=r"(p) : "r"(Fa) : "memory");
                     else asm volatile("{\n\t.reg .pred q;\n\tmbarrier.try_wait.parity.acquire.cta.shared::cta.b64 q, [%1], 0;\n\tselp.u32 %0, 1, 0, q;\n\t}" : "=r"(p) : "r"(Fa) : "memory"); } while (!p && ++n < (1u << 24));
            } else {
                if (M >= 6) asm volatile("mbarrier.arrive.relaxed.cta.shared::cta.b64 _, [%0];" :: "r"(Fa) : "memory");   // self relay
                else asm volatile("st.relaxed.cta.shared.u32 [%0], %1;" :: "r"(sfa), "r"(v) : "memory");
                n = 0;
                do { if (CL) asm volatile("{\n\t.reg .pred q;\n\tmbarrier.try_wait.parity.acquire.cluster.shared::cta.b64 q, [%1], 1;\n\tselp.u32 %0, 1, 0, q;\n\t}" : "=r"(p) : "r"(Fa) : "memory");
                     else asm volatile("{\n\t.reg .pred q;\n\tmbarrier.try_wait.parity.acquire.cta.shared::cta.b64 q, [%1], 1;\n\tselp.u32 %0, 1, 0, q;\n\t}" : "=r"(p) : "r"(Fa) : "memory"); } while (!p && ++n < (1u << 24));
            }
            if (!p) ++timeouts;
            unsigned r = 0;
            if (DIR == 0) {
                if (D == 0) asm volatile("st.global.u32 [%0], %1;" :: "l"(xa), "r"(v) : "memory");
                else asm volatile("st.shared.u32 [%0], %1;" :: "r"(sxa), "r"(v) : "memory");
            } else {
                if (D == 0) asm volatile("ld.global.u32 %0, [%1];" : "=r"(r) : "l"(xa) : "memory");
                else asm volatile("ld.shared.u32 %0, [%1];" : "=r"(r) : "r"(sxa) : "memory");
                unsigned h, o;   // stale: C's load returned a value older than A's store of this trial
                asm volatile("{\n\t.reg .pred p, q;\n\tsetp.lt.u32 p, %2, %3;\n\tselp.u32 %0, 1, 0, p;\n\t"
                             "setp.eq.u32 q, %2, %3;\n\tselp.u32 %1, 1, 0, q;\n\t}" : "=r"(h), "=r"(o) : "r"(r), "r"(v));
                hit += h; ok += o; other += 1 - h - o;
            }
            if (M == 3 || M == 4) asm volatile("mbarrier.arrive.relaxed.cta.shared::cta.b64 _, [%0];" :: "r"(Fa) : "memory");
        } else if (isB && !(M == 3 || M == 4) && M < 6) {
            unsigned g, n = 0;
            do { asm volatile("ld.relaxed.cta.shared.u32 %0, [%1];" : "=r"(g) : "r"(sfa) : "memory"); } while (g != v && ++n < (1u << 24));
            if (g != v) ++timeouts;
            asm volatile("mbarrier.arrive.relaxed.cta.shared::cta.b64 _, [%0];" :: "r"(Fa) : "memory");
        }
        if (CL) asm volatile("barrier.cluster.arrive;\n\tbarrier.cluster.wait;" ::: "memory");
        else asm volatile("barrier.sync 2, 128;" ::: "memory");
    }
    // the reader of each direction reports: DIR 0 A's lane 0, DIR 1 C; out[pair * 4 + ...]
    const bool reporter = DIR == 0 ? (isA && lane == 0) : isC;
    if (reporter) { out[cl * 4 + 0] = hit; out[cl * 4 + 1] = ok; out[cl * 4 + 2] = other; out[cl * 4 + 3] = acc; }
    if (isC && timeouts) atomicAdd(out + 4 * (CL ? gridDim.x / 2 : gridDim.x), timeouts);
    if (CL) asm volatile("barrier.cluster.arrive;\n\tbarrier.cluster.wait;" ::: "memory");   // no CTA exits while its peer may still reach it
}

typedef void (*Kern)(unsigned*, unsigned*, unsigned*, unsigned);
struct Row { const char* name; Kern k; int cl; };
#define MODES(CL, D, DIR, Q, tag) \
    {"q_" tag, kern<CL, D, DIR, Q, 0>, CL}, {"cal_pre_" tag, kern<CL, D, DIR, Q, 1>, CL}, {"cal_mid_" tag, kern<CL, D, DIR, Q, 2>, CL}, \
    {"part_" tag, kern<CL, D, DIR, Q, 3>, CL}, {"part_cal_" tag, kern<CL, D, DIR, Q, 4>, CL}, {"cal_spin_" tag, kern<CL, D, DIR, Q, 5>, CL}, \
    {"sq_" tag, kern<CL, D, DIR, Q, 6>, CL}, {"scal_pre_" tag, kern<CL, D, DIR, Q, 7>, CL}, {"scal_mid_" tag, kern<CL, D, DIR, Q, 8>, CL}, \
    {"scal_spin_" tag, kern<CL, D, DIR, Q, 9>, CL}
static const Row rows[] = {
    MODES(0, 1, 0, 64, "cta_ds_war_q64"), MODES(0, 0, 0, 64, "cta_dg_war_q64"),
    MODES(0, 1, 1, 64, "cta_ds_raw_q64"), MODES(0, 0, 1, 64, "cta_dg_raw_q64"),
    MODES(1, 0, 0, 64, "cl_dg_war_q64"), MODES(1, 1, 0, 16, "cl_ds_war_q16"),
    MODES(1, 0, 1, 64, "cl_dg_raw_q64"), MODES(1, 1, 1, 16, "cl_ds_raw_q16"),
};

int main(int argc, char** argv) {
    const int launches = argc > 1 ? atoi(argv[1]) : 64;
    const char* only = argc > 2 ? argv[2] : nullptr;
    int dev = 0, sms = 0;
    CK(cudaSetDevice(dev));
    CK(cudaDeviceGetAttribute(&sms, cudaDevAttrMultiProcessorCount, dev));
    cudaDeviceProp p; CK(cudaGetDeviceProperties(&p, dev));
    int drv = 0, rt = 0; CK(cudaDriverGetVersion(&drv)); CK(cudaRuntimeGetVersion(&rt));
    const int blocks = 2 * sms;   // CL = 0: 296 CTAs; CL = 1: 148 clusters of two
    printf("device=%s sm=%d.%d sms=%d blocks=%d trials=%d launches=%d driver=%d runtime=%d\n", p.name, p.major, p.minor,
           sms, blocks, TRIALS, launches, drv, rt);
    unsigned *gx, *gq, *out;
    CK(cudaMalloc(&gx, (size_t)ROT * blocks * TRIALS * 32 * 4));
    CK(cudaMalloc(&gq, (size_t)blocks * QMAX * 32 * 32 * 4));
    CK(cudaMalloc(&out, (size_t)(blocks * 4 + 1) * 4));
    CK(cudaMemset(gq, 0, (size_t)blocks * QMAX * 32 * 32 * 4));
    std::vector<unsigned> h(blocks * 4 + 1);
    for (const Row& row : rows) {
        if (only && !strstr(row.name, only)) continue;
        cudaFuncAttributes fa; CK(cudaFuncGetAttributes(&fa, (const void*)row.k));
        CK(cudaMemset(gx, 0, (size_t)ROT * blocks * TRIALS * 32 * 4));
        const int pairs = row.cl ? blocks / 2 : blocks;
        unsigned long long hit = 0, ok = 0, other = 0, trials = 0, units = 0, tmo = 0;
        auto t0 = std::chrono::steady_clock::now();
        for (int l = 0; l < launches; ++l) {
            CK(cudaMemset(out, 0xff, (size_t)blocks * 4 * 4));
            CK(cudaMemset(out + blocks * 4, 0, 4));
            cudaLaunchConfig_t cfg = {};
            cfg.gridDim = dim3(blocks); cfg.blockDim = dim3(128);
            cudaLaunchAttribute at[1];
            at[0].id = cudaLaunchAttributeClusterDimension;
            at[0].val.clusterDim.x = row.cl ? 2 : 1; at[0].val.clusterDim.y = 1; at[0].val.clusterDim.z = 1;
            cfg.attrs = at; cfg.numAttrs = 1;
            CK(cudaLaunchKernelEx(&cfg, row.k, gx, gq, out, (unsigned)l));
            CK(cudaGetLastError());
            cudaEvent_t ev; CK(cudaEventCreateWithFlags(&ev, cudaEventDisableTiming)); CK(cudaEventRecord(ev));
            auto dl = std::chrono::steady_clock::now() + std::chrono::seconds(20);
            cudaError_t q;
            while ((q = cudaEventQuery(ev)) == cudaErrorNotReady) {
                if (std::chrono::steady_clock::now() > dl) { printf("HOST_WATCHDOG row=%s launch=%d\n", row.name, l); fflush(stdout); std::_Exit(124); }
                std::this_thread::sleep_for(std::chrono::microseconds(100));
            }
            CK(q); CK(cudaEventDestroy(ev));
            CK(cudaMemcpy(h.data(), out, (size_t)(blocks * 4 + 1) * 4, cudaMemcpyDeviceToHost));
            for (int b = 0; b < pairs; ++b) {
                hit += h[b * 4]; ok += h[b * 4 + 1]; other += h[b * 4 + 2]; trials += TRIALS; units += h[b * 4] != 0;
                if (h[b * 4] + h[b * 4 + 1] + h[b * 4 + 2] != TRIALS) printf("BAD_COUNTS row=%s unit=%d\n", row.name, b);
            }
            tmo += h[blocks * 4];
        }
        double s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("row %-24s hit %llu ok %llu other %llu trials %llu units_hit %llu timeouts %llu regs %d secs %.2f\n",
               row.name, hit, ok, other, trials, units, tmo, fa.numRegs, s);
        fflush(stdout);
    }
    return 0;
}
