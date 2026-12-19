// TMAP-PREFETCH kernels (README.md): does `cp.async.bulk.prefetch.tensor` touch its box?
// Compiled to PTX once (nvcc -arch=sm_103a -ptx), then assembled by each ptxas or the driver's JIT.
//   fault_<param|global>_<op>: one warp, one tensor-map operation (README's fault rows); one row per process.
//   race_<mode>: writer CTA p and reader CTA p + P on fresh 4 KiB boxes, one per trial (README's race rows).
//   warm_<mode>, flush: whether a prefetch leaves its box in L2 (README's warm rows).
#include <cuda.h>

#include <cstdint>

namespace {

__device__ __forceinline__ std::uint64_t now_ns() {
    std::uint64_t t;
    asm volatile("mov.u64 %0, %%globaltimer;" : "=l"(t));
    return t;
}
__device__ __forceinline__ long long clk() {
    long long t;
    asm volatile("mov.u64 %0, %%clock64;" : "=l"(t));
    return t;
}
__device__ __forceinline__ unsigned smid() {
    unsigned s;
    asm volatile("mov.u32 %0, %%smid;" : "=r"(s));
    return s;
}
__device__ __forceinline__ unsigned shared_addr(const void* p) {
    return static_cast<unsigned>(__cvta_generic_to_shared(p));
}
__device__ __forceinline__ void spin_ns(std::uint64_t ns) {
    const std::uint64_t end = now_ns() + ns;
    while (now_ns() < end) {
    }
}

template <int RANK>
__device__ __forceinline__ void prefetch_tensor(std::uint64_t map, const int* c) {
    if constexpr (RANK == 3)
        asm volatile("cp.async.bulk.prefetch.tensor.3d.L2.global.tile [%0, {%1, %2, %3}];" ::"l"(map), "r"(c[0]), "r"(c[1]),
                     "r"(c[2])
                     : "memory");
    else
        asm volatile("cp.async.bulk.prefetch.tensor.4d.L2.global.tile [%0, {%1, %2, %3, %4}];" ::"l"(map), "r"(c[0]),
                     "r"(c[1]), "r"(c[2]), "r"(c[3])
                     : "memory");
}
template <int RANK>
__device__ __forceinline__ void load_tensor(unsigned dst, std::uint64_t map, const int* c, unsigned mbar) {
    if constexpr (RANK == 3)
        asm volatile(
            "cp.async.bulk.tensor.3d.shared::cluster.global.tile.mbarrier::complete_tx::bytes [%0], [%1, {%2, %3, %4}], [%5];" ::"r"(
                dst),
            "l"(map), "r"(c[0]), "r"(c[1]), "r"(c[2]), "r"(mbar)
            : "memory");
    else
        asm volatile(
            "cp.async.bulk.tensor.4d.shared::cluster.global.tile.mbarrier::complete_tx::bytes [%0], [%1, {%2, %3, %4, %5}], [%6];" ::"r"(
                dst),
            "l"(map), "r"(c[0]), "r"(c[1]), "r"(c[2]), "r"(c[3]), "r"(mbar)
            : "memory");
}
__device__ __forceinline__ void mbar_init(unsigned mbar) {
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" ::"r"(mbar) : "memory");
    asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
    asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
}
__device__ __forceinline__ void mbar_expect(unsigned mbar, unsigned bytes) {
    asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _, [%0], %1;" ::"r"(mbar), "r"(bytes) : "memory");
}
// Waits for phase `parity` to complete; false after `timeout` ns (the copy is then still waited for by the caller).
__device__ __forceinline__ bool mbar_wait(unsigned mbar, unsigned parity, std::uint64_t timeout) {
    const std::uint64_t end = now_ns() + timeout;
    while (true) {
        unsigned done;
        asm volatile(
            "{ .reg .pred p; mbarrier.try_wait.parity.shared::cta.b64 p, [%1], %2; selp.u32 %0, 1, 0, p; }"
            : "=r"(done)
            : "r"(mbar), "r"(parity)
            : "memory");
        if (done) return true;
        if (now_ns() > end) return false;
    }
}
__device__ __forceinline__ unsigned ld_relaxed(const unsigned* p) {
    unsigned v;
    asm volatile("ld.relaxed.gpu.global.u32 %0, [%1];" : "=r"(v) : "l"(__cvta_generic_to_global(p)) : "memory");
    return v;
}
__device__ __forceinline__ unsigned ld_acquire(const unsigned* p) {
    unsigned v;
    asm volatile("ld.acquire.gpu.global.u32 %0, [%1];" : "=r"(v) : "l"(__cvta_generic_to_global(p)) : "memory");
    return v;
}

}  // namespace

// ---------------------------------------------------------------------------------------------------------------------
// Fault rows. `op`: 0 none, 1 prefetch.tensor, 2 tile load, 3 prefetch.tensormap of `addr`. out[0] = 1 when lane 0 is
// done, out[1] = 1 if a tile load's wait timed out, out[2..3] a load's first and last word.
struct FaultArgs {
    std::uint64_t addr;  // prefetch.tensormap's operand
    int c[4];            // the box's coordinates
    unsigned bytes;      // a tile load's box bytes
    unsigned* out;
};

template <int OP, int RANK>
__device__ __forceinline__ void fault_body(std::uint64_t map, const FaultArgs& a, bool global) {
    extern __shared__ __align__(1024) unsigned char smem[];
    if (global) asm volatile("fence.proxy.tensormap::generic.acquire.gpu [%0], 128;" ::"l"(map) : "memory");
    if (threadIdx.x != 0) return;
    if constexpr (OP == 1) {
        for (int i = 0; i < 4; ++i) prefetch_tensor<RANK>(map, a.c);
        spin_ns(50000);
    } else if constexpr (OP == 2) {
        const unsigned mbar = shared_addr(smem + 4096);
        mbar_init(mbar);
        mbar_expect(mbar, a.bytes);
        load_tensor<RANK>(shared_addr(smem), map, a.c, mbar);
        if (!mbar_wait(mbar, 0, 1000000000ull)) {
            a.out[1] = 1;
            while (!mbar_wait(mbar, 0, 1000000000ull)) {
            }
        }
        const unsigned* s = reinterpret_cast<const unsigned*>(smem);
        a.out[2] = s[0];
        a.out[3] = s[1023];
    } else if constexpr (OP == 3) {
        asm volatile("prefetch.tensormap [%0];" ::"l"(a.addr) : "memory");
        spin_ns(50000);
    }
    a.out[0] = 1;
}

#define TPF_FAULT(NAME, OP, RANK)                                                                                        \
    extern "C" __global__ void __launch_bounds__(32) fault_param_##NAME(const __grid_constant__ CUtensorMap tm, FaultArgs a) { \
        fault_body<OP, RANK>(reinterpret_cast<std::uint64_t>(&tm), a, false);                                            \
    }                                                                                                                    \
    extern "C" __global__ void __launch_bounds__(32) fault_global_##NAME(const CUtensorMap* tm, FaultArgs a) {           \
        fault_body<OP, RANK>(reinterpret_cast<std::uint64_t>(tm), a, true);                                              \
    }
TPF_FAULT(none, 0, 3)
TPF_FAULT(pf3, 1, 3)
TPF_FAULT(pf4, 1, 4)
TPF_FAULT(ld3, 2, 3)
TPF_FAULT(ld4, 2, 4)
TPF_FAULT(tmapf, 3, 3)

// ---------------------------------------------------------------------------------------------------------------------
// Race rows. A 4D u32 tensor (64, 16, T, P), rows 256 bytes: pair p's trial t owns the fresh 4 KiB box (0, 0, t, p),
// zero before the launch. Writer CTA p, reader CTA P + p, one warp each, one CTA per SM (the host's shared size).
// Per trial: the reader's pre-step, a rendezvous, the writer's random delay and rounds 1..4 of stores to all 1,024
// words (odd rounds st.relaxed.gpu, even rounds weak st.global; word w of round r holds val(t, r, w)), then its flag
// t + 1 (st.release.gpu, or st.relaxed.gpu in cal3.relaxed); the reader's mid-step, then every word read plainly and by
// a tile load, each compared with the final round's value.
enum Mode {
    Q2_RACE,       // pre: nothing; mid: loop {4 prefetches; ld.acquire flag} until t + 1
    CAL2_L1,       // pre: ld.global.ca of its words (L1 holds them); mid: loop {4 prefetches; ld.relaxed flag}; plain: ld.global.ca
    Q3_PF,         // pre: prefetch; mid: ld.acquire flag poll
    Q3_NOPF,       // pre: nothing; mid: ld.acquire flag poll
    Q3_CG,         // pre: ld.global.cg of its words (an ordinary read leaves them in L2); mid: ld.acquire flag poll
    CAL3_EARLY,    // pre: prefetch; mid: tile load issued at once, then ld.acquire flag poll
    CAL3_RELAXED,  // as Q3_PF, the writer's flag relaxed with no fence
    Q3_PF_LATE,    // as Q3_PF, the writer's delay 40,000 cycles longer: the prefetch has landed (warm rows) before the stores
};
struct RaceArgs {
    unsigned* data;   // the tensor's base
    unsigned* sync;   // per pair 64 words: [0] the rendezvous counter, [32] the flag (two 128-byte lines)
    unsigned* stats;  // per pair kStats words
    int T, P;
    unsigned seed, delay_mask;
    std::uint64_t timeout_ns;
};
enum Stat {
    S_TRIALS,
    S_PLAIN_STALE,         // stale words, plain read
    S_TILE_STALE,          // stale words, tile load
    S_PLAIN_STALE_TRIALS,  // trials with any stale word
    S_TILE_STALE_TRIALS,
    S_PLAIN_ZERO,  // stale words holding the box's value before the launch (0)
    S_PLAIN_INTER,  // holding an earlier round of this trial
    S_PLAIN_OTHER,
    S_TILE_ZERO,
    S_TILE_INTER,
    S_TILE_OTHER,
    S_TIMEOUT,
    S_SMID_W,
    S_SMID_R,
    S_SINK,
    S_PREFETCHES,  // prefetches the reader issued after the rendezvous (q2.race, cal2.l1)
    kStats = 16
};

__device__ __forceinline__ unsigned val(int t, int r, int w) {
    return (static_cast<unsigned>(t + 1) << 13) | (static_cast<unsigned>(r) << 10) | static_cast<unsigned>(w);
}
// A stale word's class: 0 the value before the launch, 1 an earlier round of this trial, 2 anything else.
__device__ __forceinline__ int stale_class(unsigned got, int t, int w) {
    if (got == 0) return 0;
    for (int r = 1; r < 4; ++r)
        if (got == val(t, r, w)) return 1;
    return 2;
}

template <int MODE>
__device__ __forceinline__ void race_body(std::uint64_t map, const RaceArgs& a) {
    extern __shared__ __align__(1024) unsigned char smem[];
    const int lane = threadIdx.x;
    const bool writer = static_cast<int>(blockIdx.x) < a.P;
    const int p = writer ? blockIdx.x : blockIdx.x - a.P;
    unsigned* ctr = a.sync + 64 * p;
    unsigned* flag = ctr + 32;
    unsigned* st = a.stats + kStats * p;
    if (lane == 0) st[writer ? S_SMID_W : S_SMID_R] = smid();
    const unsigned mbar = shared_addr(smem + 4096);
    if (!writer && lane == 0) mbar_init(mbar);
    __syncwarp();
    unsigned rng = a.seed ^ (0x9e3779b9u * (p + 1));
    unsigned plain_stale = 0, tile_stale = 0, plain_trials = 0, tile_trials = 0, cls[6] = {0, 0, 0, 0, 0, 0}, sink = 0, prefetches = 0;
    bool timed_out = false;
    for (int t = 0; t < a.T && !timed_out; ++t) {
        unsigned* box = a.data + (static_cast<std::size_t>(p) * a.T + t) * 1024;
        const int c[4] = {0, 0, t, p};
        // The reader's pre-step.
        if (!writer) {
            if constexpr (MODE == CAL2_L1) {
                for (int j = 0; j < 32; ++j) {
                    unsigned v;
                    asm volatile("ld.global.ca.u32 %0, [%1];" : "=r"(v) : "l"(__cvta_generic_to_global(box + lane + 32 * j)) : "memory");
                    sink += v;
                }
            } else if constexpr (MODE == Q3_CG) {
                for (int j = 0; j < 32; ++j) {
                    unsigned v;
                    asm volatile("ld.global.cg.u32 %0, [%1];" : "=r"(v) : "l"(__cvta_generic_to_global(box + lane + 32 * j)) : "memory");
                    sink += v;
                }
            } else if constexpr (MODE == Q3_PF || MODE == CAL3_EARLY || MODE == CAL3_RELAXED || MODE == Q3_PF_LATE) {
                if (lane == 0) prefetch_tensor<4>(map, c);
            }
        }
        // Rendezvous.
        if (lane == 0) {
            asm volatile("red.relaxed.gpu.global.add.u32 [%0], 1;" ::"l"(__cvta_generic_to_global(ctr)) : "memory");
            const std::uint64_t end = now_ns() + a.timeout_ns;
            while (ld_relaxed(ctr) < 2u * (t + 1)) {
                if (now_ns() > end) {
                    timed_out = true;
                    break;
                }
            }
        }
        timed_out = __shfl_sync(0xffffffffu, timed_out, 0);
        if (timed_out) break;
        if (writer) {
            rng = rng * 1664525u + 1013904223u;
            const long long until = clk() + ((rng >> 8) & a.delay_mask) + (MODE == Q3_PF_LATE ? 40000 : 0);
            while (clk() < until) {
            }
            for (int r = 1; r <= 4; ++r) {
                for (int j = 0; j < 32; ++j) {
                    const int w = lane + 32 * j;
                    const std::uint64_t g = __cvta_generic_to_global(box + w);
                    if (r & 1)
                        asm volatile("st.relaxed.gpu.global.u32 [%0], %1;" ::"l"(g), "r"(val(t, r, w)) : "memory");
                    else
                        asm volatile("st.global.u32 [%0], %1;" ::"l"(g), "r"(val(t, r, w)) : "memory");
                }
            }
            __syncwarp();
            if (lane == 0) {
                if constexpr (MODE == CAL3_RELAXED)
                    asm volatile("st.relaxed.gpu.global.u32 [%0], %1;" ::"l"(__cvta_generic_to_global(flag)), "r"(t + 1) : "memory");
                else
                    asm volatile("st.release.gpu.global.u32 [%0], %1;" ::"l"(__cvta_generic_to_global(flag)), "r"(t + 1) : "memory");
            }
            continue;
        }
        // The reader's mid-step.
        const unsigned parity = t & 1;
        bool issued = false;
        if (lane == 0) {
            if constexpr (MODE == CAL3_EARLY) {
                asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
                mbar_expect(mbar, 4096);
                load_tensor<4>(shared_addr(smem), map, c, mbar);
                issued = true;
            }
            const std::uint64_t end = now_ns() + a.timeout_ns;
            while (true) {
                unsigned f;
                if constexpr (MODE == Q2_RACE || MODE == CAL2_L1) {
#pragma unroll 1
                    for (int i = 0; i < 4; ++i) prefetch_tensor<4>(map, c);
                    prefetches += 4;
                }
                if constexpr (MODE == CAL2_L1)
                    f = ld_relaxed(flag);
                else
                    f = ld_acquire(flag);
                if (f == static_cast<unsigned>(t + 1)) break;
                if (now_ns() > end) {
                    timed_out = true;
                    break;
                }
            }
        }
        issued = __shfl_sync(0xffffffffu, issued, 0);
        timed_out = __shfl_sync(0xffffffffu, timed_out, 0);
        __syncwarp();
        if (!timed_out) {
            // Plain reads of every word.
            unsigned stale = 0;
            for (int j = 0; j < 32; ++j) {
                const int w = lane + 32 * j;
                unsigned v;
                if constexpr (MODE == CAL2_L1)
                    asm volatile("ld.global.ca.u32 %0, [%1];" : "=r"(v) : "l"(__cvta_generic_to_global(box + w)) : "memory");
                else
                    asm volatile("ld.global.u32 %0, [%1];" : "=r"(v) : "l"(__cvta_generic_to_global(box + w)) : "memory");
                if (v != val(t, 4, w)) {
                    ++stale;
                    ++cls[stale_class(v, t, w)];
                }
            }
            plain_stale += stale;
            if (__any_sync(0xffffffffu, stale != 0) && lane == 0) ++plain_trials;
        }
        // The tile load of the box.
        if (lane == 0 && !issued) {
            asm volatile("fence.proxy.async.global;" ::: "memory");
            asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
            mbar_expect(mbar, 4096);
            load_tensor<4>(shared_addr(smem), map, c, mbar);
        }
        while (!mbar_wait(mbar, parity, 1000000000ull)) {
        }
        if (!timed_out) {
            unsigned stale = 0;
            const unsigned* s = reinterpret_cast<const unsigned*>(smem);
            for (int j = 0; j < 32; ++j) {
                const int w = lane + 32 * j;
                const unsigned v = s[w];
                if (v != val(t, 4, w)) {
                    ++stale;
                    ++cls[3 + stale_class(v, t, w)];
                }
            }
            tile_stale += stale;
            if (__any_sync(0xffffffffu, stale != 0) && lane == 0) ++tile_trials;
        }
        __syncwarp();
    }
    if (!writer) {
        atomicAdd(st + S_PLAIN_STALE, plain_stale);
        atomicAdd(st + S_TILE_STALE, tile_stale);
        atomicAdd(st + S_PLAIN_ZERO, cls[0]);
        atomicAdd(st + S_PLAIN_INTER, cls[1]);
        atomicAdd(st + S_PLAIN_OTHER, cls[2]);
        atomicAdd(st + S_TILE_ZERO, cls[3]);
        atomicAdd(st + S_TILE_INTER, cls[4]);
        atomicAdd(st + S_TILE_OTHER, cls[5]);
        atomicAdd(st + S_SINK, sink);
        if (lane == 0) {
            st[S_PLAIN_STALE_TRIALS] += plain_trials;
            st[S_TILE_STALE_TRIALS] += tile_trials;
            st[S_PREFETCHES] += prefetches;
        }
    }
    if (lane == 0 && timed_out) atomicAdd(st + S_TIMEOUT, 1u);
}

#define TPF_RACE(NAME, MODE)                                                                                         \
    extern "C" __global__ void __launch_bounds__(32) race_##NAME(const __grid_constant__ CUtensorMap tm, RaceArgs a) { \
        race_body<MODE>(reinterpret_cast<std::uint64_t>(&tm), a);                                                    \
    }
TPF_RACE(q2_race, Q2_RACE)
TPF_RACE(cal2_l1, CAL2_L1)
TPF_RACE(q3_pf, Q3_PF)
TPF_RACE(q3_nopf, Q3_NOPF)
TPF_RACE(q3_cg, Q3_CG)
TPF_RACE(cal3_early, CAL3_EARLY)
TPF_RACE(cal3_relaxed, CAL3_RELAXED)
TPF_RACE(q3_pf_late, Q3_PF_LATE)

// ---------------------------------------------------------------------------------------------------------------------
// Warm rows: after `flush` has streamed a buffer larger than L2, lane 0 prefetches box (0, 0, t, p) (pf), prefetches
// its 32 lines by prefetch.global.L2 (l2pf), reads them once by the chain below (hot) or does nothing (none), waits
// 20 us, then times a dependent chain of ld.global.cg over the box's 32 lines (each load's address depends on the
// previous value). out[0] = cycles, out[1] = the chain's value (kept live), out[2] = the SM.
template <int MODE>
__device__ __forceinline__ void warm_body(std::uint64_t map, unsigned* box, int t, int p, unsigned* out) {
    if (threadIdx.x != 0) return;
    const int c[4] = {0, 0, t, p};
    if constexpr (MODE == 1) prefetch_tensor<4>(map, c);
    if constexpr (MODE == 2)
        for (int j = 0; j < 32; ++j) asm volatile("prefetch.global.L2 [%0];" ::"l"(__cvta_generic_to_global(box + 32 * j)) : "memory");
    unsigned v = 0;
    if constexpr (MODE == 3)
        for (int j = 0; j < 32; ++j) {
            unsigned x;
            asm volatile("ld.global.cg.u32 %0, [%1];" : "=r"(x) : "l"(__cvta_generic_to_global(box + 32 * j + (v & 0x80000000u))) : "memory");
            v = x;
        }
    spin_ns(20000);
    const long long t0 = clk();
    for (int j = 0; j < 32; ++j) {
        unsigned x;
        asm volatile("ld.global.cg.u32 %0, [%1];" : "=r"(x) : "l"(__cvta_generic_to_global(box + 32 * j + (v & 0x80000000u))) : "memory");
        v = x;
    }
    const long long t1 = clk();
    out[0] = static_cast<unsigned>(t1 - t0);
    out[1] = v;
    out[2] = smid();
}
#define TPF_WARM(NAME, MODE)                                                                                             \
    extern "C" __global__ void __launch_bounds__(32) warm_##NAME(const __grid_constant__ CUtensorMap tm, unsigned* box, int t, \
                                                                 int p, unsigned* out) {                                  \
        warm_body<MODE>(reinterpret_cast<std::uint64_t>(&tm), box, t, p, out);                                           \
    }
TPF_WARM(none, 0)
TPF_WARM(pf, 1)
TPF_WARM(l2pf, 2)
TPF_WARM(hot, 3)

// Streams `n` words (more than L2 holds) so later reads of other lines miss L2.
extern "C" __global__ void flush(const unsigned* buf, std::size_t n, unsigned* sink) {
    unsigned s = 0;
    for (std::size_t i = blockIdx.x * blockDim.x + threadIdx.x; i < n; i += static_cast<std::size_t>(gridDim.x) * blockDim.x) {
        unsigned v;
        asm volatile("ld.global.cg.u32 %0, [%1];" : "=r"(v) : "l"(__cvta_generic_to_global(buf + i)));
        s += v;
    }
    if (s == 0x12345678u) sink[0] = s;
}
