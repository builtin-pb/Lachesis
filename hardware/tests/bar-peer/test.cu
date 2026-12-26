// ours, row 3: a peer CTA's shared memory, reached over DSMEM before an earlier round of a CTA barrier, and the
// peer's release after the later round (Tests/Ends.lean lifetime_phase_hidden; S:1666-1669; T734: a remote store still
// pending when its destination CTA exits faults the launch). Clusters of two CTAs, one per SM. Per trial:
//   rank 1, warp 0 (A): FLOOD (Q remote stores or loads per lane into rank 0's shared memory, all lanes), then lane 0's
//     remote access of S in rank 0 (DIR 0: st.shared::cluster of v; DIR 1: ld.shared::cluster), then
//     barrier.sync 1, 32 (round A, warp 0 alone), then a relaxed .cta flag store of v (rank 1's shared memory);
//   rank 1, warp 1 (B): polls the flag until v, then barrier.sync 1, 32 (round B, warp 1 alone), then
//     st.release.cluster of v to FLAG2 (F2 0: global, as the Lean program; F2 1: rank 0's shared memory over DSMEM);
//   rank 0, warp 0, lane 0 (R): polls FLAG2 with ld.acquire.cluster until v, then its own access of S (DIR 0: a load,
//     late if it returns less than v; DIR 1: a store of v, overtaking A's load if A's load returns v);
//   barrier.cluster.arrive/wait ends the trial.
// A late remote store found by R (DIR 0) is one that, had R's CTA exited right after its acquire (lifetime_phase_hidden),
// would have reached an exited CTA's shared memory (T734's fault); A's remote load returning R's later store (DIR 1) is
// one that would have read it after the exit. No CTA exits early here: the trial's cluster barrier keeps both resident.
// Modes M: 0 q (flood, access, round A alone, flag); 1 cal_pre (round A, flood, access, flag: the access after A's
// barrier, before its flag); 2 part (one round: A barrier.sync 1, 64 after its access, B barrier.sync 1, 64 and then
// its release: B joins A's round, PTX's own order; no flag); 3 part_cal (part's roles, the access after A's sync);
// 4 cal_spin (as cal_pre with a 2,000-cycle spin after the barrier, before the flood); 5 cal_post (round A, the flag,
// then the flood and the access: the access after A's flag, so B's chain can start before it: the detector). Warps 2
// and 3 of rank 1 send the same remote flood every trial, so the DSMEM path is congested in every mode alike.
// The access's address adds bit 63 of a %clock64 read taken after the flood, so it issues behind the flood.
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
#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { printf("CUDA error %s at line %d: %s\n", cudaGetErrorName(e_), __LINE__, cudaGetErrorString(e_)); std::exit(1); } } while (0)

__device__ __forceinline__ unsigned smem(const void* p) { return (unsigned)__cvta_generic_to_shared(p); }
__device__ __forceinline__ unsigned long long gmem(const void* p) { return (unsigned long long)__cvta_generic_to_global(p); }

template <int DIR, int Q, int M, int F2>
__global__ void __launch_bounds__(128) kern(unsigned* gflag, unsigned* out, unsigned launch) {
    __shared__ __align__(128) unsigned sflood[QMAX * 32 * 4 + 32];
    __shared__ __align__(128) unsigned S[32];
    __shared__ __align__(128) unsigned sfl[32];    // A -> B, rank 1's own
    __shared__ __align__(128) unsigned sf2[32];    // B -> R when F2 = 1, rank 0's
    const unsigned tid = threadIdx.x, lane = tid & 31, warp = tid >> 5;
    unsigned rank; asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(rank));
    const unsigned pair = blockIdx.x / 2;
    const unsigned long long fa = gmem(gflag + pair * 64), f2a = gmem(gflag + pair * 64 + 32);
    unsigned Sr, Fr, F2r;
    asm volatile("mapa.shared::cluster.u32 %0, %1, 0;" : "=r"(F2r) : "r"(smem(sf2)));
    asm volatile("mapa.shared::cluster.u32 %0, %1, 0;" : "=r"(Sr) : "r"(smem(S)));
    asm volatile("mapa.shared::cluster.u32 %0, %1, 0;" : "=r"(Fr) : "r"(smem(sflood)));
    if (tid == 0) { S[0] = 0; sfl[0] = 0; sf2[0] = 0; }
    asm volatile("barrier.cluster.arrive;\n\tbarrier.cluster.wait;" ::: "memory");
    unsigned hit = 0, ok = 0, other = 0, acc = 0;
    const unsigned base = launch * TRIALS;
    const bool PART = M == 2 || M == 3;
    for (unsigned t = 0; t < TRIALS; ++t) {
        const unsigned v = base + t + 1;
        if (rank == 1 && warp == 0) {
            unsigned f[QMAX > 0 ? QMAX : 1], r = 0;
            const unsigned l0 = lane == 0;
            const bool early = M == 1 || M == 3 || M == 4 || M == 5;   // the barrier before the access
            if (early) { if (PART) asm volatile("barrier.sync 1, 64;" ::: "memory"); else asm volatile("barrier.sync 1, 32;" ::: "memory"); }
            if (M == 5 && lane == 0) asm volatile("st.relaxed.cta.shared.u32 [%0], %1;" :: "r"(smem(sfl)), "r"(v) : "memory");
            if (M == 4) asm volatile("{\n\t.reg .u64 s, n, d;\n\t.reg .pred p;\n\tmov.u64 s, %%clock64;\nSPIN%=:\n\tmov.u64 n, %%clock64;\n\t"
                                     "sub.u64 d, n, s;\n\tsetp.lt.u64 p, d, %0;\n\t@p bra SPIN%=;\n\t}" :: "l"(2000ull) : "memory");
#pragma unroll
            for (int k = 0; k < Q; ++k) {   // remote flood into rank 0: 16-byte stores (DIR 0) or loads (DIR 1), every lane its own words
                if (DIR == 0) asm volatile("st.shared::cluster.v4.u32 [%0], {%1, %1, %1, %1};" :: "r"(Fr + (k * 32 + lane) * 16), "r"(v) : "memory");
                else asm volatile("ld.shared::cluster.u32 %0, [%1];" : "=r"(f[k]) : "r"(Fr + (k * 32 + lane) * 16) : "memory");
            }
            if (DIR == 0) asm volatile("{\n\t.reg .u64 c;\n\t.reg .u32 z;\n\t.reg .pred p;\n\tsetp.ne.u32 p, %2, 0;\n\tmov.u64 c, %%clock64;\n\tshr.u64 c, c, 63;\n\tcvt.u32.u64 z, c;\n\t"
                                  "add.u32 z, z, %0;\n\t@p st.shared::cluster.u32 [z], %1;\n\t}" :: "r"(Sr), "r"(v), "r"(l0) : "memory");
            else asm volatile("{\n\t.reg .u64 c;\n\t.reg .u32 z;\n\t.reg .pred p;\n\tsetp.ne.u32 p, %2, 0;\n\tmov.u64 c, %%clock64;\n\tshr.u64 c, c, 63;\n\tcvt.u32.u64 z, c;\n\t"
                              "add.u32 z, z, %1;\n\t@p ld.shared::cluster.u32 %0, [z];\n\t}" : "+r"(r) : "r"(Sr), "r"(l0) : "memory");
            if (!early) { if (PART) asm volatile("barrier.sync 1, 64;" ::: "memory"); else asm volatile("barrier.sync 1, 32;" ::: "memory"); }
            if (M != 5 && lane == 0) asm volatile("st.relaxed.cta.shared.u32 [%0], %1;" :: "r"(smem(sfl)), "r"(v) : "memory");
            if (DIR == 1) {   // A's consumers start from a %clock64 read after its access and barrier (bit 63, always 0) and chain
                // by multiply-add: with a plain xor chain ptxas hoisted them above the access where no BAR.ARV stood between
                unsigned z;
                asm volatile("{\n\t.reg .u64 c;\n\tmov.u64 c, %%clock64;\n\tshr.u64 c, c, 63;\n\tcvt.u32.u64 %0, c;\n\t}" : "=r"(z) :: "memory");
                acc += z;
#pragma unroll
                for (int k = 0; k < Q; ++k) asm volatile("mad.lo.u32 %0, %0, 3, %1;" : "+r"(acc) : "r"(f[k]));
            }
            if (DIR == 1 && lane == 0) {   // A's remote load returned R's store of this trial
                unsigned h, o;
                asm volatile("{\n\t.reg .pred p, q;\n\tsetp.eq.u32 p, %2, %3;\n\tselp.u32 %0, 1, 0, p;\n\t"
                             "setp.lt.u32 q, %2, %3;\n\tselp.u32 %1, 1, 0, q;\n\t}" : "=r"(h), "=r"(o) : "r"(r), "r"(v));
                hit += h; ok += o; other += 1 - h - o;
            }
        } else if (rank == 1 && warp == 1) {
            if (PART) asm volatile("barrier.sync 1, 64;" ::: "memory");
            else {
                unsigned g;
                do { asm volatile("ld.relaxed.cta.shared.u32 %0, [%1];" : "=r"(g) : "r"(smem(sfl)) : "memory"); } while (g != v);
                asm volatile("barrier.sync 1, 32;" ::: "memory");
            }
            if (lane == 0) {
                if (F2 == 0) asm volatile("st.release.cluster.global.u32 [%0], %1;" :: "l"(f2a), "r"(v) : "memory");
                else asm volatile("st.release.cluster.shared::cluster.u32 [%0], %1;" :: "r"(F2r), "r"(v) : "memory");
            }
        } else if (rank == 1 && warp >= 2) {   // helpers: the same remote flood from two more warps, every trial
            unsigned f[QMAX > 0 ? QMAX : 1];
#pragma unroll
            for (int k = 0; k < Q; ++k) {
                if (DIR == 0) asm volatile("st.shared::cluster.v4.u32 [%0], {%1, %1, %1, %1};" :: "r"(Fr + ((k * 32 + lane) * 16 + warp * 128) % (QMAX * 32 * 16)), "r"(v) : "memory");
                else asm volatile("ld.shared::cluster.u32 %0, [%1];" : "=r"(f[k]) : "r"(Fr + ((k * 32 + lane) * 16 + warp * 128) % (QMAX * 32 * 16)) : "memory");
            }
#pragma unroll
            for (int k = 0; k < Q; ++k) if (DIR == 1) asm volatile("xor.b32 %0, %0, %1;" : "+r"(acc) : "r"(f[k]));
        } else if (rank == 0 && warp == 0 && lane == 0) {
            unsigned g;
            do { if (F2 == 0) asm volatile("ld.acquire.cluster.global.u32 %0, [%1];" : "=r"(g) : "l"(f2a) : "memory");
                 else asm volatile("ld.acquire.cluster.shared.u32 %0, [%1];" : "=r"(g) : "r"(smem(sf2)) : "memory"); } while (g != v);
            if (DIR == 0) {
                unsigned r, h, o;   // late: R's load returned less than A's store of this trial
                asm volatile("ld.shared.u32 %0, [%1];" : "=r"(r) : "r"(smem(S)) : "memory");
                asm volatile("{\n\t.reg .pred p, q;\n\tsetp.lt.u32 p, %2, %3;\n\tselp.u32 %0, 1, 0, p;\n\t"
                             "setp.eq.u32 q, %2, %3;\n\tselp.u32 %1, 1, 0, q;\n\t}" : "=r"(h), "=r"(o) : "r"(r), "r"(v));
                hit += h; ok += o; other += 1 - h - o;
            } else {
                asm volatile("st.shared.u32 [%0], %1;" :: "r"(smem(S)), "r"(v) : "memory");
            }
        }
        asm volatile("barrier.cluster.arrive;\n\tbarrier.cluster.wait;" ::: "memory");
    }
    const bool reporter = DIR == 0 ? (rank == 0 && tid == 0) : (rank == 1 && tid == 0);
    if (reporter) { out[pair * 4 + 0] = hit; out[pair * 4 + 1] = ok; out[pair * 4 + 2] = other; out[pair * 4 + 3] = acc; }
}


// The separated shape (as bar-war's): rank 1's warp 0 (A) floods, accesses S, then barrier.arrive 1, 64 (round A, with
// warp 1's barrier.sync 1, 64) and publishes nothing; warp 1 then stores a relaxed .cta flag in rank 1's shared memory;
// warps 2 and 3 poll it and form round B (warp 3 barrier.arrive 1, 64, warp 2 barrier.sync 1, 64); warp 2 then releases
// FLAG2 at cluster scope to R. Warps 4 and 5 of rank 1 send the same remote flood every trial. Modes: 0 q (flood,
// access, arrive); 1 cal_pre (arrive, flood, access: the access after A's arrive, otherwise the same); 2 part (warp 1,
// round A's participant, releases FLAG2 itself: PTX's own order; no round B); 3 part_cal (part with cal_pre's order);
// 4 cal_spin (cal_pre with a 2,000-cycle spin before the flood).
template <int DIR, int Q, int M, int F2>
__global__ void __launch_bounds__(192) ksep(unsigned* gflag, unsigned* out, unsigned launch) {
    __shared__ __align__(128) unsigned sflood[QMAX * 32 * 4 + 32];
    __shared__ __align__(128) unsigned S[32];
    __shared__ __align__(128) unsigned sfl[32];
    __shared__ __align__(128) unsigned sf2[32];
    const unsigned tid = threadIdx.x, lane = tid & 31, warp = tid >> 5;
    unsigned rank; asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(rank));
    const unsigned pair = blockIdx.x / 2;
    const unsigned long long f2a = gmem(gflag + pair * 64 + 32);
    unsigned Sr, Fr, F2r;
    asm volatile("mapa.shared::cluster.u32 %0, %1, 0;" : "=r"(F2r) : "r"(smem(sf2)));
    asm volatile("mapa.shared::cluster.u32 %0, %1, 0;" : "=r"(Sr) : "r"(smem(S)));
    asm volatile("mapa.shared::cluster.u32 %0, %1, 0;" : "=r"(Fr) : "r"(smem(sflood)));
    if (tid == 0) { S[0] = 0; sfl[0] = 0; sf2[0] = 0; }
    asm volatile("barrier.cluster.arrive;\n\tbarrier.cluster.wait;" ::: "memory");
    unsigned hit = 0, ok = 0, other = 0, acc = 0;
    const unsigned base = launch * TRIALS;
    const bool PART = M == 2 || M == 3;
    for (unsigned t = 0; t < TRIALS; ++t) {
        const unsigned v = base + t + 1;
        bool release = false;
        if (rank == 1 && warp == 0) {
            unsigned f[QMAX > 0 ? QMAX : 1], r = 0;
            const unsigned l0 = lane == 0;
            const bool early = M == 1 || M == 3 || M == 4;
            if (early) asm volatile("barrier.arrive 1, 64;" ::: "memory");
            if (M == 4) asm volatile("{\n\t.reg .u64 s, n, d;\n\t.reg .pred p;\n\tmov.u64 s, %%clock64;\nSPIN%=:\n\tmov.u64 n, %%clock64;\n\t"
                                     "sub.u64 d, n, s;\n\tsetp.lt.u64 p, d, %0;\n\t@p bra SPIN%=;\n\t}" :: "l"(2000ull) : "memory");
#pragma unroll
            for (int k = 0; k < Q; ++k) {
                if (DIR == 0) asm volatile("st.shared::cluster.v4.u32 [%0], {%1, %1, %1, %1};" :: "r"(Fr + (k * 32 + lane) * 16), "r"(v) : "memory");
                else asm volatile("ld.shared::cluster.u32 %0, [%1];" : "=r"(f[k]) : "r"(Fr + (k * 32 + lane) * 16) : "memory");
            }
            if (DIR == 0) asm volatile("{\n\t.reg .u64 c;\n\t.reg .u32 z;\n\t.reg .pred p;\n\tsetp.ne.u32 p, %2, 0;\n\tmov.u64 c, %%clock64;\n\tshr.u64 c, c, 63;\n\tcvt.u32.u64 z, c;\n\t"
                                  "add.u32 z, z, %0;\n\t@p st.shared::cluster.u32 [z], %1;\n\t}" :: "r"(Sr), "r"(v), "r"(l0) : "memory");
            else asm volatile("{\n\t.reg .u64 c;\n\t.reg .u32 z;\n\t.reg .pred p;\n\tsetp.ne.u32 p, %2, 0;\n\tmov.u64 c, %%clock64;\n\tshr.u64 c, c, 63;\n\tcvt.u32.u64 z, c;\n\t"
                              "add.u32 z, z, %1;\n\t@p ld.shared::cluster.u32 %0, [z];\n\t}" : "+r"(r) : "r"(Sr), "r"(l0) : "memory");
            if (!early) asm volatile("barrier.arrive 1, 64;" ::: "memory");
            if (DIR == 1) {   // A's consumers start from a %clock64 read after its access and barrier (bit 63, always 0) and chain
                // by multiply-add: with a plain xor chain ptxas hoisted them above the access where no BAR.ARV stood between
                unsigned z;
                asm volatile("{\n\t.reg .u64 c;\n\tmov.u64 c, %%clock64;\n\tshr.u64 c, c, 63;\n\tcvt.u32.u64 %0, c;\n\t}" : "=r"(z) :: "memory");
                acc += z;
#pragma unroll
                for (int k = 0; k < Q; ++k) asm volatile("mad.lo.u32 %0, %0, 3, %1;" : "+r"(acc) : "r"(f[k]));
            }
            if (DIR == 1 && lane == 0) {
                unsigned h, o;
                asm volatile("{\n\t.reg .pred p, q;\n\tsetp.eq.u32 p, %2, %3;\n\tselp.u32 %0, 1, 0, p;\n\t"
                             "setp.lt.u32 q, %2, %3;\n\tselp.u32 %1, 1, 0, q;\n\t}" : "=r"(h), "=r"(o) : "r"(r), "r"(v));
                hit += h; ok += o; other += 1 - h - o;
            }
        } else if (rank == 1 && warp == 1) {
            asm volatile("barrier.sync 1, 64;" ::: "memory");
            if (PART) release = true;
            else if (lane == 0) asm volatile("st.relaxed.cta.shared.u32 [%0], %1;" :: "r"(smem(sfl)), "r"(v) : "memory");
        } else if (rank == 1 && (warp == 2 || warp == 3) && !PART) {
            unsigned g;
            do { asm volatile("ld.relaxed.cta.shared.u32 %0, [%1];" : "=r"(g) : "r"(smem(sfl)) : "memory"); } while (g != v);
            if (warp == 3) asm volatile("barrier.arrive 1, 64;" ::: "memory");
            else { asm volatile("barrier.sync 1, 64;" ::: "memory"); release = true; }
        } else if (rank == 1 && warp >= 4) {
            unsigned f[QMAX > 0 ? QMAX : 1];
#pragma unroll
            for (int k = 0; k < Q; ++k) {
                if (DIR == 0) asm volatile("st.shared::cluster.v4.u32 [%0], {%1, %1, %1, %1};" :: "r"(Fr + ((k * 32 + lane) * 16 + warp * 128) % (QMAX * 32 * 16)), "r"(v) : "memory");
                else asm volatile("ld.shared::cluster.u32 %0, [%1];" : "=r"(f[k]) : "r"(Fr + ((k * 32 + lane) * 16 + warp * 128) % (QMAX * 32 * 16)) : "memory");
            }
#pragma unroll
            for (int k = 0; k < Q; ++k) if (DIR == 1) asm volatile("xor.b32 %0, %0, %1;" : "+r"(acc) : "r"(f[k]));
        } else if (rank == 0 && warp == 0 && lane == 0) {
            unsigned g;
            do { if (F2 == 0) asm volatile("ld.acquire.cluster.global.u32 %0, [%1];" : "=r"(g) : "l"(f2a) : "memory");
                 else asm volatile("ld.acquire.cluster.shared.u32 %0, [%1];" : "=r"(g) : "r"(smem(sf2)) : "memory"); } while (g != v);
            if (DIR == 0) {
                unsigned r, h, o;
                asm volatile("ld.shared.u32 %0, [%1];" : "=r"(r) : "r"(smem(S)) : "memory");
                asm volatile("{\n\t.reg .pred p, q;\n\tsetp.lt.u32 p, %2, %3;\n\tselp.u32 %0, 1, 0, p;\n\t"
                             "setp.eq.u32 q, %2, %3;\n\tselp.u32 %1, 1, 0, q;\n\t}" : "=r"(h), "=r"(o) : "r"(r), "r"(v));
                hit += h; ok += o; other += 1 - h - o;
            } else {
                asm volatile("st.shared.u32 [%0], %1;" :: "r"(smem(S)), "r"(v) : "memory");
            }
        }
        if (release && lane == 0) {
            if (F2 == 0) asm volatile("st.release.cluster.global.u32 [%0], %1;" :: "l"(f2a), "r"(v) : "memory");
            else asm volatile("st.release.cluster.shared::cluster.u32 [%0], %1;" :: "r"(F2r), "r"(v) : "memory");
        }
        asm volatile("barrier.cluster.arrive;\n\tbarrier.cluster.wait;" ::: "memory");
    }
    const bool reporter = DIR == 0 ? (rank == 0 && tid == 0) : (rank == 1 && tid == 0);
    if (reporter) { out[pair * 4 + 0] = hit; out[pair * 4 + 1] = ok; out[pair * 4 + 2] = other; out[pair * 4 + 3] = acc; }
}

typedef void (*Kern)(unsigned*, unsigned*, unsigned);
struct Row { const char* name; Kern k; int threads; };
#define MODES(DIR, Q, F2, tag) \
    {"q_" tag, kern<DIR, Q, 0, F2>, 128}, {"cal_pre_" tag, kern<DIR, Q, 1, F2>, 128}, {"part_" tag, kern<DIR, Q, 2, F2>, 128}, \
    {"part_cal_" tag, kern<DIR, Q, 3, F2>, 128}, {"cal_spin_" tag, kern<DIR, Q, 4, F2>, 128}, {"cal_post_" tag, kern<DIR, Q, 5, F2>, 128}
#define SMODES(DIR, Q, F2, tag) \
    {"sq_" tag, ksep<DIR, Q, 0, F2>, 192}, {"scal_pre_" tag, ksep<DIR, Q, 1, F2>, 192}, {"spart_" tag, ksep<DIR, Q, 2, F2>, 192}, \
    {"spart_cal_" tag, ksep<DIR, Q, 3, F2>, 192}, {"scal_spin_" tag, ksep<DIR, Q, 4, F2>, 192}
static const Row rows[] = { MODES(0, 16, 0, "st_q16_f2g"), MODES(0, 64, 0, "st_q64_f2g"), MODES(0, 64, 1, "st_q64_f2s"),
                            MODES(1, 16, 0, "ld_q16_f2g"), MODES(1, 64, 0, "ld_q64_f2g"), MODES(1, 64, 1, "ld_q64_f2s"),
                            SMODES(0, 64, 0, "st_q64_f2g"), SMODES(0, 64, 1, "st_q64_f2s"),
                            SMODES(1, 64, 0, "ld_q64_f2g"), SMODES(1, 64, 1, "ld_q64_f2s") };

int main(int argc, char** argv) {
    const int launches = argc > 1 ? atoi(argv[1]) : 64;
    const char* only = argc > 2 ? argv[2] : nullptr;
    int dev = 0, sms = 0;
    CK(cudaSetDevice(dev));
    CK(cudaDeviceGetAttribute(&sms, cudaDevAttrMultiProcessorCount, dev));
    cudaDeviceProp p; CK(cudaGetDeviceProperties(&p, dev));
    int drv = 0, rt = 0; CK(cudaDriverGetVersion(&drv)); CK(cudaRuntimeGetVersion(&rt));
    const int blocks = sms & ~1;   // one CTA per SM by shared memory (below): sms / 2 clusters of two
    printf("device=%s sm=%d.%d sms=%d blocks=%d trials=%d launches=%d driver=%d runtime=%d\n", p.name, p.major, p.minor,
           sms, blocks, TRIALS, launches, drv, rt);
    unsigned *gflag, *out;
    CK(cudaMalloc(&gflag, (size_t)blocks * 64 * 4));
    CK(cudaMalloc(&out, (size_t)blocks * 4 * 4));
    std::vector<unsigned> h(blocks * 4);
    int perSm = 0; CK(cudaDeviceGetAttribute(&perSm, cudaDevAttrMaxSharedMemoryPerMultiprocessor, dev));
    const int dyn = perSm / 2 + 1024;   // forces one CTA per SM, so the two ranks sit on different SMs
    for (const Row& row : rows) {
        if (only && !strstr(row.name, only)) continue;
        CK(cudaFuncSetAttribute(row.k, cudaFuncAttributeMaxDynamicSharedMemorySize, dyn));
        cudaFuncAttributes fa; CK(cudaFuncGetAttributes(&fa, (const void*)row.k));
        CK(cudaMemset(gflag, 0, (size_t)blocks * 64 * 4));
        unsigned long long hit = 0, ok = 0, other = 0, trials = 0, units = 0;
        auto t0 = std::chrono::steady_clock::now();
        for (int l = 0; l < launches; ++l) {
            CK(cudaMemset(out, 0xff, (size_t)blocks * 4 * 4));
            cudaLaunchConfig_t cfg = {};
            cfg.gridDim = dim3(blocks); cfg.blockDim = dim3(row.threads); cfg.dynamicSmemBytes = dyn;
            cudaLaunchAttribute at[1];
            at[0].id = cudaLaunchAttributeClusterDimension;
            at[0].val.clusterDim.x = 2; at[0].val.clusterDim.y = 1; at[0].val.clusterDim.z = 1;
            cfg.attrs = at; cfg.numAttrs = 1;
            CK(cudaLaunchKernelEx(&cfg, row.k, gflag, out, (unsigned)l));
            CK(cudaGetLastError());
            cudaEvent_t ev; CK(cudaEventCreateWithFlags(&ev, cudaEventDisableTiming)); CK(cudaEventRecord(ev));
            auto dl = std::chrono::steady_clock::now() + std::chrono::seconds(20);
            cudaError_t q;
            while ((q = cudaEventQuery(ev)) == cudaErrorNotReady) {
                if (std::chrono::steady_clock::now() > dl) { printf("HOST_WATCHDOG row=%s launch=%d\n", row.name, l); fflush(stdout); std::_Exit(124); }
                std::this_thread::sleep_for(std::chrono::microseconds(100));
            }
            CK(q); CK(cudaEventDestroy(ev));
            CK(cudaMemcpy(h.data(), out, (size_t)blocks * 4 * 4, cudaMemcpyDeviceToHost));
            for (int b = 0; b < blocks / 2; ++b) {
                hit += h[b * 4]; ok += h[b * 4 + 1]; other += h[b * 4 + 2]; trials += TRIALS; units += h[b * 4] != 0;
                if (h[b * 4] + h[b * 4 + 1] + h[b * 4 + 2] != TRIALS) printf("BAD_COUNTS row=%s pair=%d\n", row.name, b);
            }
        }
        double s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        printf("row %-20s hit %llu ok %llu other %llu trials %llu pairs_hit %llu regs %d secs %.2f\n",
               row.name, hit, ok, other, trials, units, fa.numRegs, s);
        fflush(stdout);
    }
    return 0;
}
