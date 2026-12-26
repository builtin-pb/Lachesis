// ours, row 1: does a CTA barrier's arrive in round A order its warp's earlier LOAD before a STORE made after
// round B by a warp that took no part in round A? (D-BAR's load-to-store direction; Tests/Ends.lean war_phase_publishes;
// T1468 tested only the store-to-load direction.)
//
// Four warps per CTA. Per trial (v = launch * TRIALS + t + 1, unique and rising):
//   warp 0: FLOOD (Q loads per lane to other words, issued first so the measured load queues behind them), then the
//           measured load r = X, then barrier.arrive 1, 64 (round A); r and the flood are consumed only after the arrive;
//   warp 1: barrier.sync 1, 64 (completes round A), then a relaxed .cta FLAG store of v;
//   warps 2 and 3: poll FLAG until v, then warp 3 barrier.arrive 1, 64 and warp 2 barrier.sync 1, 64 (round B);
//           warp 2 then stores v to X;
//   barrier.sync 2, 128 by all four warps ends the trial.
// Overtaken: r == v, warp 0's load returned the store made after round B of its own trial.
// Template parameters: D data space (0 global, a fresh 128-byte line per trial; 1 shared, one word), F flag space
// (0 global, 1 shared), Q flood loads per lane (global: ld.global.cg, every lane a different line; shared: every lane
// the same bank, a 32-way conflict, words 8 bytes apart so ptxas cannot merge them), M mode. The measured load is a
// plain ld whose address adds bit 63 of a %clock64 read taken after the flood, so it issues behind the flood. Global X
// is a fresh 128-byte line per trial in one of ROT regions taken in turn by launches (ROT x 38.8 MB on 296 CTAs, more
// than L2), so it misses in L1 and, most likely, in L2.
//   0 q        flood, load, arrive                       (the question)
//   1 cal_pre  arrive, flood, load                       (calibration: the load after the arrive, otherwise the same)
//   2 cal_mid  flood, arrive, load                       (where the arrive lands relative to the queued flood)
//   3 part     as q, but warp 1 stores X after its round-A sync instead of warp 2 after round B (PTX's own order)
//   4 part_cal as cal_pre with warp 1 storing             (the participant shape's calibration)
//   5 cal_spin arrive, 2,000-cycle clock64 spin, flood, load (the detector: X is surely stored first)
// Rows rq_*, rcal_*, rpart_* (kernel kraw, below) are the store-then-load direction, T1468's, now behind a flood of
// stores: their first count ("overtaken" in the output) is the reader's stale loads.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <string>
#include <chrono>
#include <thread>
#include <cuda_runtime.h>

#ifndef TRIALS
#define TRIALS 1024
#endif
#define QMAX 64
#ifndef ROT
#define ROT 8
#endif

#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { printf("CUDA error %s at line %d: %s\n", cudaGetErrorName(e_), __LINE__, cudaGetErrorString(e_)); std::exit(1); } } while (0)

__device__ __forceinline__ unsigned smem(const void* p) { return (unsigned)__cvta_generic_to_shared(p); }
__device__ __forceinline__ unsigned long long gmem(const void* p) { return (unsigned long long)__cvta_generic_to_global(p); }

template <int D, int F, int Q, int M>
__global__ void __launch_bounds__(128) kern(unsigned* gx, unsigned* gq, unsigned* gf, unsigned* out, unsigned launch) {
    __shared__ __align__(128) unsigned sq[64 * 32];
    __shared__ __align__(128) unsigned sx[32];
    __shared__ __align__(128) unsigned sf[32];
    const unsigned tid = threadIdx.x, lane = tid & 31, warp = tid >> 5, cta = blockIdx.x;
    unsigned* xg = gx + ((size_t)(launch % ROT) * gridDim.x + cta) * TRIALS * 32;   // + t * 32: this trial's line
    unsigned* qg = gq + (size_t)cta * QMAX * 32 * 32;        // the CTA's flood lines
    unsigned* fg = gf + (size_t)cta * 32;
    const unsigned sxa = smem(sx), sfa = smem(sf), sqa = smem(sq);
    if (tid == 0) { sx[0] = 0; sf[0] = 0; }
    for (int i = tid; i < 64 * 32; i += 128) sq[i] = i;
    __syncthreads();
    unsigned over = 0, old = 0, other = 0, acc = 0;
    const unsigned base = launch * TRIALS;
    for (unsigned t = 0; t < TRIALS; ++t) {
        const unsigned v = base + t + 1;
        const unsigned long long xa = gmem(xg + t * 32), fa = gmem(fg);
        if (warp == 0) {
            unsigned f[QMAX > 0 ? QMAX : 1];
            unsigned r;
            if (M == 1 || M == 4 || M == 5) asm volatile("barrier.arrive 1, 64;" ::: "memory");
            if (M == 5) {
                asm volatile("{\n\t.reg .u64 s, n, d;\n\t.reg .pred p;\n\tmov.u64 s, %%clock64;\n"
                             "SPIN%=:\n\tmov.u64 n, %%clock64;\n\tsub.u64 d, n, s;\n\tsetp.lt.u64 p, d, %0;\n\t@p bra SPIN%=;\n\t}"
                             :: "l"(2000ull) : "memory");
            }
#pragma unroll
            for (int k = 0; k < Q; ++k) {
                if (D == 0) asm volatile("ld.global.cg.u32 %0, [%1];" : "=r"(f[k]) : "l"(gmem(qg + (k * 32 + lane) * 32)) : "memory");
                else asm volatile("ld.shared.u32 %0, [%1];" : "=r"(f[k]) : "r"(sqa + lane * 128 + k * 8) : "memory");
            }
            if (M == 2) asm volatile("barrier.arrive 1, 64;" ::: "memory");
            // the address adds bit 63 of a clock read (always 0): ptxas otherwise hoisted the load above the flood
            if (D == 0) asm volatile("{\n\t.reg .u64 c, z;\n\tmov.u64 c, %%clock64;\n\tshr.u64 z, c, 63;\n\tadd.u64 z, z, %1;\n\t"
                                     "ld.global.u32 %0, [z];\n\t}" : "=r"(r) : "l"(xa) : "memory");
            else asm volatile("{\n\t.reg .u64 c;\n\t.reg .u32 z;\n\tmov.u64 c, %%clock64;\n\tshr.u64 c, c, 63;\n\tcvt.u32.u64 z, c;\n\t"
                              "add.u32 z, z, %1;\n\tld.shared.u32 %0, [z];\n\t}" : "=r"(r) : "r"(sxa) : "memory");
            if (M == 0 || M == 3) asm volatile("barrier.arrive 1, 64;" ::: "memory");
            // consumers only after the arrive, in volatile asm so nvcc keeps them there
#pragma unroll
            for (int k = 0; k < Q; ++k) asm volatile("xor.b32 %0, %0, %1;" : "+r"(acc) : "r"(f[k]));
            unsigned h, o;
            asm volatile("{\n\t.reg .pred p, q;\n\tsetp.eq.u32 p, %2, %3;\n\tselp.u32 %0, 1, 0, p;\n\t"
                         "setp.lt.u32 q, %2, %3;\n\tselp.u32 %1, 1, 0, q;\n\t}" : "=r"(h), "=r"(o) : "r"(r), "r"(v));
            over += h; old += o; other += 1 - h - o;
        } else if (warp == 1) {
            asm volatile("barrier.sync 1, 64;" ::: "memory");
            if (M == 3 || M == 4) {
                if (lane == 0) {
                    if (D == 0) asm volatile("st.global.u32 [%0], %1;" :: "l"(xa), "r"(v) : "memory");
                    else asm volatile("st.shared.u32 [%0], %1;" :: "r"(sxa), "r"(v) : "memory");
                }
            }
            if (lane == 0) {
                if (F == 0) asm volatile("st.relaxed.cta.global.u32 [%0], %1;" :: "l"(fa), "r"(v) : "memory");
                else asm volatile("st.relaxed.cta.shared.u32 [%0], %1;" :: "r"(sfa), "r"(v) : "memory");
            }
        } else {
            unsigned g;
            do {
                if (F == 0) asm volatile("ld.relaxed.cta.global.u32 %0, [%1];" : "=r"(g) : "l"(fa) : "memory");
                else asm volatile("ld.relaxed.cta.shared.u32 %0, [%1];" : "=r"(g) : "r"(sfa) : "memory");
            } while (g != v);
            if (warp == 3) {
                asm volatile("barrier.arrive 1, 64;" ::: "memory");
            } else {
                asm volatile("barrier.sync 1, 64;" ::: "memory");
                if (!(M == 3 || M == 4) && lane == 0) {
                    if (D == 0) asm volatile("st.global.u32 [%0], %1;" :: "l"(xa), "r"(v) : "memory");
                    else asm volatile("st.shared.u32 [%0], %1;" :: "r"(sxa), "r"(v) : "memory");
                }
            }
        }
        asm volatile("barrier.sync 2, 128;" ::: "memory");
    }
    if (warp == 0 && lane == 0) {
        out[cta * 4 + 0] = over; out[cta * 4 + 1] = old; out[cta * 4 + 2] = other; out[cta * 4 + 3] = acc;
    }
}


// The store-then-load direction (T1468's, now behind a flood): warp 0 FLOODs with Q stores per lane (global: every lane
// its own line; shared: one bank, 8 bytes apart), stores v to X (address behind a clock read), then arrives; the reader
// (warp 2 after round B; warp 1 after round A in the part modes) loads X: stale if it returns less than v.
template <int D, int F, int Q, int M>
__global__ void __launch_bounds__(128) kraw(unsigned* gx, unsigned* gq, unsigned* gf, unsigned* out, unsigned launch) {
    __shared__ __align__(128) unsigned sq[64 * 32];
    __shared__ __align__(128) unsigned sx[32];
    __shared__ __align__(128) unsigned sf[32];
    const unsigned tid = threadIdx.x, lane = tid & 31, warp = tid >> 5, cta = blockIdx.x;
    unsigned* xg = gx + ((size_t)(launch % ROT) * gridDim.x + cta) * TRIALS * 32;
    unsigned* qg = gq + (size_t)cta * QMAX * 32 * 32;
    unsigned* fg = gf + (size_t)cta * 32;
    const unsigned sxa = smem(sx), sfa = smem(sf), sqa = smem(sq);
    if (tid == 0) { sx[0] = 0; sf[0] = 0; }
    __syncthreads();
    unsigned stale = 0, fresh = 0, other = 0;
    const unsigned base = launch * TRIALS;
    const bool PART = M == 3 || M == 4;
    for (unsigned t = 0; t < TRIALS; ++t) {
        const unsigned v = base + t + 1;
        const unsigned long long xa = gmem(xg + t * 32), fa = gmem(fg);
        bool reader = false;
        if (warp == 0) {
            if (M == 1 || M == 4 || M == 5) asm volatile("barrier.arrive 1, 64;" ::: "memory");
            if (M == 5) asm volatile("{\n\t.reg .u64 s, n, d;\n\t.reg .pred p;\n\tmov.u64 s, %%clock64;\nSPIN%=:\n\tmov.u64 n, %%clock64;\n\t"
                                     "sub.u64 d, n, s;\n\tsetp.lt.u64 p, d, %0;\n\t@p bra SPIN%=;\n\t}" :: "l"(2000ull) : "memory");
#pragma unroll
            for (int k = 0; k < Q; ++k) {
                if (D == 0) asm volatile("st.global.u32 [%0], %1;" :: "l"(gmem(qg + (k * 32 + lane) * 32)), "r"(v) : "memory");
                else asm volatile("st.shared.u32 [%0], %1;" :: "r"(sqa + lane * 128 + k * 8), "r"(v) : "memory");
            }
            if (M == 2) asm volatile("barrier.arrive 1, 64;" ::: "memory");
            if (D == 0) asm volatile("{\n\t.reg .u64 c, z;\n\tmov.u64 c, %%clock64;\n\tshr.u64 z, c, 63;\n\tadd.u64 z, z, %0;\n\t"
                                     "st.global.u32 [z], %1;\n\t}" :: "l"(xa), "r"(v) : "memory");
            else asm volatile("{\n\t.reg .u64 c;\n\t.reg .u32 z;\n\tmov.u64 c, %%clock64;\n\tshr.u64 c, c, 63;\n\tcvt.u32.u64 z, c;\n\t"
                              "add.u32 z, z, %0;\n\tst.shared.u32 [z], %1;\n\t}" :: "r"(sxa), "r"(v) : "memory");
            if (M == 0 || M == 3) asm volatile("barrier.arrive 1, 64;" ::: "memory");
        } else if (warp == 1) {
            asm volatile("barrier.sync 1, 64;" ::: "memory");
            reader = PART;
            if (!PART && lane == 0) {
                if (F == 0) asm volatile("st.relaxed.cta.global.u32 [%0], %1;" :: "l"(fa), "r"(v) : "memory");
                else asm volatile("st.relaxed.cta.shared.u32 [%0], %1;" :: "r"(sfa), "r"(v) : "memory");
            }
        } else if (!PART) {
            unsigned g;
            do {
                if (F == 0) asm volatile("ld.relaxed.cta.global.u32 %0, [%1];" : "=r"(g) : "l"(fa) : "memory");
                else asm volatile("ld.relaxed.cta.shared.u32 %0, [%1];" : "=r"(g) : "r"(sfa) : "memory");
            } while (g != v);
            if (warp == 3) asm volatile("barrier.arrive 1, 64;" ::: "memory");
            else { asm volatile("barrier.sync 1, 64;" ::: "memory"); reader = true; }
        }
        if (reader) {
            unsigned r, h, o;
            if (D == 0) asm volatile("ld.global.u32 %0, [%1];" : "=r"(r) : "l"(xa) : "memory");
            else asm volatile("ld.shared.u32 %0, [%1];" : "=r"(r) : "r"(sxa) : "memory");
            asm volatile("{\n\t.reg .pred p, q;\n\tsetp.lt.u32 p, %2, %3;\n\tselp.u32 %0, 1, 0, p;\n\t"
                         "setp.eq.u32 q, %2, %3;\n\tselp.u32 %1, 1, 0, q;\n\t}" : "=r"(h), "=r"(o) : "r"(r), "r"(v));
            stale += h; fresh += o; other += 1 - h - o;
        }
        asm volatile("barrier.sync 2, 128;" ::: "memory");
    }
    if (lane == 0 && warp == (PART ? 1 : 2)) {
        out[cta * 4 + 0] = stale; out[cta * 4 + 1] = fresh; out[cta * 4 + 2] = other; out[cta * 4 + 3] = 0;
    }
}

typedef void (*Kern)(unsigned*, unsigned*, unsigned*, unsigned*, unsigned);
struct Row { const char* name; Kern k; };
#define MODES(D, F, Q, tag) \
    {"q_" tag, kern<D, F, Q, 0>}, {"cal_pre_" tag, kern<D, F, Q, 1>}, {"cal_mid_" tag, kern<D, F, Q, 2>}, \
    {"part_" tag, kern<D, F, Q, 3>}, {"part_cal_" tag, kern<D, F, Q, 4>}, {"cal_spin_" tag, kern<D, F, Q, 5>}
#define RMODES(D, F, Q, tag) \
    {"rq_" tag, kraw<D, F, Q, 0>}, {"rcal_pre_" tag, kraw<D, F, Q, 1>}, {"rcal_mid_" tag, kraw<D, F, Q, 2>}, \
    {"rpart_" tag, kraw<D, F, Q, 3>}, {"rpart_cal_" tag, kraw<D, F, Q, 4>}, {"rcal_spin_" tag, kraw<D, F, Q, 5>}
static const Row rows[] = {
    MODES(0, 1, 8, "dg_fs_q8"), MODES(0, 1, 0, "dg_fs_q0"), MODES(0, 0, 8, "dg_fg_q8"),
    MODES(0, 1, 32, "dg_fs_q32"), MODES(0, 1, 64, "dg_fs_q64"),
    MODES(1, 0, 32, "ds_fg_q32"), MODES(1, 1, 32, "ds_fs_q32"), MODES(1, 1, 64, "ds_fs_q64"),
    RMODES(0, 1, 0, "dg_fs_q0"), RMODES(0, 1, 64, "dg_fs_q64"), RMODES(1, 1, 64, "ds_fs_q64"), RMODES(1, 0, 64, "ds_fg_q64"),
};

int main(int argc, char** argv) {
    const int launches = argc > 1 ? atoi(argv[1]) : 64;
    const char* only = argc > 2 ? argv[2] : nullptr;   // a substring: run only rows whose name contains it
    int dev = 0, sms = 0, cr = 0;
    CK(cudaSetDevice(dev));
    CK(cudaDeviceGetAttribute(&sms, cudaDevAttrMultiProcessorCount, dev));
    CK(cudaDeviceGetAttribute(&cr, cudaDevAttrClockRate, dev));
    cudaDeviceProp p; CK(cudaGetDeviceProperties(&p, dev));
    int drv = 0, rt = 0; CK(cudaDriverGetVersion(&drv)); CK(cudaRuntimeGetVersion(&rt));
    const int blocks = 2 * sms;
    printf("device=%s sm=%d.%d sms=%d blocks=%d trials=%d launches=%d driver=%d runtime=%d\n", p.name, p.major, p.minor,
           sms, blocks, TRIALS, launches, drv, rt);
    unsigned *gx, *gq, *gf, *out;
    CK(cudaMalloc(&gx, (size_t)ROT * blocks * TRIALS * 32 * 4));
    CK(cudaMalloc(&gq, (size_t)blocks * QMAX * 32 * 32 * 4));
    CK(cudaMalloc(&gf, (size_t)blocks * 32 * 4));
    CK(cudaMalloc(&out, (size_t)blocks * 4 * 4));
    CK(cudaMemset(gx, 0, (size_t)ROT * blocks * TRIALS * 32 * 4));
    CK(cudaMemset(gq, 0, (size_t)blocks * QMAX * 32 * 32 * 4));
    std::vector<unsigned> h(blocks * 4);
    for (const Row& row : rows) {
        if (only && !strstr(row.name, only)) continue;
        cudaFuncAttributes fa; CK(cudaFuncGetAttributes(&fa, (const void*)row.k));
        CK(cudaMemset(gf, 0, (size_t)blocks * 32 * 4));
        CK(cudaMemset(gx, 0, (size_t)ROT * blocks * TRIALS * 32 * 4));   // every row starts from X = 0: v repeats across rows
        unsigned long long over = 0, old = 0, other = 0, trials = 0, ctas_over = 0;
        auto t0 = std::chrono::steady_clock::now();
        bool hung = false;
        for (int l = 0; l < launches && !hung; ++l) {
            CK(cudaMemset(out, 0xff, (size_t)blocks * 4 * 4));
            row.k<<<blocks, 128>>>(gx, gq, gf, out, (unsigned)l);
            CK(cudaGetLastError());
            cudaEvent_t ev; CK(cudaEventCreateWithFlags(&ev, cudaEventDisableTiming)); CK(cudaEventRecord(ev));
            auto dl = std::chrono::steady_clock::now() + std::chrono::seconds(10);
            cudaError_t q;
            while ((q = cudaEventQuery(ev)) == cudaErrorNotReady) {
                if (std::chrono::steady_clock::now() > dl) { printf("HOST_WATCHDOG row=%s launch=%d\n", row.name, l); fflush(stdout); std::_Exit(124); }
                std::this_thread::sleep_for(std::chrono::microseconds(100));
            }
            CK(q); CK(cudaEventDestroy(ev));
            CK(cudaMemcpy(h.data(), out, (size_t)blocks * 4 * 4, cudaMemcpyDeviceToHost));
            for (int b = 0; b < blocks; ++b) {
                over += h[b * 4]; old += h[b * 4 + 1]; other += h[b * 4 + 2]; trials += TRIALS;
                ctas_over += h[b * 4] != 0;
                if (h[b * 4] + h[b * 4 + 1] + h[b * 4 + 2] != TRIALS) { printf("BAD_COUNTS row=%s cta=%d\n", row.name, b); }
            }
        }
        double s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("row %-20s overtaken %llu old %llu other %llu trials %llu ctas_with_overtaken %llu regs %d secs %.2f\n",
               row.name, over, old, other, trials, ctas_over, fa.numRegs, s);
        fflush(stdout);
    }
    return 0;
}
