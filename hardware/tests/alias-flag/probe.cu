// Message passing where a writer and a reader name one memory at one address or at two.
// Writers w_* and readers r_* are separate kernels, launched together on two GPUs or on one; b_* runs a writer warp and a
// reader warp in one CTA. The addresses are arguments: a row at one address and its twin at two run the same instructions.
// A trial is one lane's 128-byte line of data and its own line of flag; a round r writes r over r - 1 in both.
#include <cstdint>
typedef uint32_t u32; typedef uint64_t u64;

struct Args {
    char *data, *flag, *rdata, *rflag;  // the writer's addresses and the reader's
    char *gate, *flood, *out, *rout;    // the meeting place, other lines beside the data, each side's results
    u32 round, epochs, prime, lever, spin, seed;
};
struct Out { u32 checked, stale, odd, timeouts, waited, primebad, torn, sm; u64 cycles, slowest; u32 under[4]; };

enum { LANES = 32, LINE = 128, BLOCK = 4096, LIMIT = 200000000, LATER = 1 << 22, SHORT = 1 << 18 };  // cycles a poll may take: in the first trial (the peer may start late), later, after a loss
enum Data { ST, BULK, BULKF };                         // BULKF: fence.proxy.async.global after the wait
enum Flag { RELST, RELRED, RELF, RLXST, RLXRED, EARLY, ALONE };  // EARLY: the flag goes before the data (ST) or before their wait (BULK)
enum Poll { ACQ, RLX, ACQF, WEAK };
enum Scope { SYS, GPU, CLUSTER, CTA };
extern __shared__ __align__(128) char dyn[];           // held whole, so that one CTA fills an SM

#define G(p) "l"(__cvta_generic_to_global(p))
#define SCOPED(S, A) \
    if constexpr (S == SYS) { A(".sys"); } else if constexpr (S == GPU) { A(".gpu"); } \
    else if constexpr (S == CLUSTER) { A(".cluster"); } else { A(".cta"); }
__device__ __forceinline__ void aliasFence() { asm volatile("fence.proxy.alias;" ::: "memory"); }
__device__ __forceinline__ void stWeak(void* p, u32 v) { asm volatile("st.global.u32 [%0], %1;" :: G(p), "r"(v) : "memory"); }
__device__ __forceinline__ u32 ldWeak(void* p) { u32 v; asm volatile("ld.global.u32 %0, [%1];" : "=r"(v) : G(p) : "memory"); return v; }
template <Scope S> __device__ __forceinline__ void stRlx(void* p, u32 v) {
#define A(s) asm volatile("st.relaxed" s ".global.u32 [%0], %1;" :: G(p), "r"(v) : "memory")
    SCOPED(S, A)
#undef A
}
template <Scope S> __device__ __forceinline__ void stRel(void* p, u32 v) {
#define A(s) asm volatile("st.release" s ".global.u32 [%0], %1;" :: G(p), "r"(v) : "memory")
    SCOPED(S, A)
#undef A
}
template <Scope S> __device__ __forceinline__ void redRel(void* p, u32 v) {
#define A(s) asm volatile("red.release" s ".global.add.u32 [%0], %1;" :: G(p), "r"(v) : "memory")
    SCOPED(S, A)
#undef A
}
template <Scope S> __device__ __forceinline__ void redRlx(void* p, u32 v) {
#define A(s) asm volatile("red.relaxed" s ".global.add.u32 [%0], %1;" :: G(p), "r"(v) : "memory")
    SCOPED(S, A)
#undef A
}
#ifdef PTX94                                             // the two directed forms PTX 9.4 adds, in place of fence.release and fence.acquire
template <Scope S> __device__ __forceinline__ void fenceRel() { asm volatile("fence.proxy.alias.release.sys;" ::: "memory"); }
template <Scope S> __device__ __forceinline__ void fenceAcq() { asm volatile("fence.proxy.alias.acquire.sys;" ::: "memory"); }
#else
template <Scope S> __device__ __forceinline__ void fenceRel() {
#define A(s) asm volatile("fence.release" s ";" ::: "memory")
    SCOPED(S, A)
#undef A
}
template <Scope S> __device__ __forceinline__ void fenceAcq() {
#define A(s) asm volatile("fence.acquire" s ";" ::: "memory")
    SCOPED(S, A)
#undef A
}
#endif
template <Scope S> __device__ __forceinline__ u32 ldRlx(void* p) { u32 v;
#define A(s) asm volatile("ld.relaxed" s ".global.u32 %0, [%1];" : "=r"(v) : G(p) : "memory")
    SCOPED(S, A)
#undef A
    return v; }
template <Scope S> __device__ __forceinline__ u32 ldAcq(void* p) { u32 v;
#define A(s) asm volatile("ld.acquire" s ".global.u32 %0, [%1];" : "=r"(v) : G(p) : "memory")
    SCOPED(S, A)
#undef A
    return v; }
__device__ __forceinline__ u32 mix(u32 x) { x ^= x >> 16; x *= 0x7feb352du; x ^= x >> 15; x *= 0x846ca68bu; return x ^ (x >> 16); }
__device__ __forceinline__ void spin(u32 n) { const u64 t = clock64(); while (clock64() - t < n) {} }
__device__ __forceinline__ u32 smid() { u32 v; asm volatile("mov.u32 %0, %%smid;" : "=r"(v)); return v; }
__device__ __forceinline__ u32 lane() { return threadIdx.x % LANES; }
__device__ __forceinline__ u32 warp() { return threadIdx.x / LANES; }
__device__ __forceinline__ u32 block(const Args& a, u32 e) { return (blockIdx.x * a.epochs + e) * BLOCK; }
__device__ __forceinline__ volatile u32* stopped() { return (volatile u32*)(dyn + 64); }
__device__ __forceinline__ volatile u32* current() { return (volatile u32*)(dyn + 68); }

// The meeting: the reader says "primed", so the writer overwrites only what the reader has read.
__device__ __forceinline__ bool meet(const Args& a, u32 e) {
    const u64 t = clock64(); bool ok = true;
    if (lane() == 0) while (ldRlx<SYS>(a.gate + (blockIdx.x * a.epochs + e) * LINE) != a.round) if (clock64() - t > LIMIT) { ok = false; break; }
    __syncwarp();
    return __shfl_sync(~0u, (int)ok, 0);
}

__device__ __forceinline__ void bulkOut(char* d, char* src) {
    asm volatile("cp.async.bulk.global.shared::cta.bulk_group.L2::cache_hint [%0], [%1], %2, %3;"
        :: G(d), "r"((u32)__cvta_generic_to_shared(src)), "r"((u32)BLOCK), "l"(1152921504606846976ull) : "memory");
    asm volatile("cp.async.bulk.commit_group;" ::: "memory");
}
template <Data D> __device__ __forceinline__ void write(const Args& a, char* d, char* src) {
    if constexpr (D == ST) { stWeak(d + lane() * LINE, a.round); stWeak(d + lane() * LINE + 64, a.round); }
    else {
        if (lane() == 0) bulkOut(d, src);
    }
}
template <Data D> __device__ __forceinline__ void written() {
    if constexpr (D != ST) {
        if (lane() == 0) asm volatile("cp.async.bulk.wait_group 0;" ::: "memory");
        if constexpr (D == BULKF) asm volatile("fence.proxy.async.global;" ::: "memory");
        __syncwarp();
    }
}

template <Data D, Flag F, Scope S, bool AF> __device__ __forceinline__ void writer(const Args& a) {
    Out* out = (Out*)a.out + blockIdx.x * LANES + lane();
    char* src = dyn + 1024;
    if constexpr (D != ST) {
        for (u32 i = lane() * 4; i < BLOCK; i += LANES * 4) *(volatile u32*)(src + i) = a.round;
        __syncwarp(); asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
    }
    u32 missed = 0, under[4]{}; u64 cycles = 0, slowest = 0;
    for (u32 e = 0; e < a.epochs; ++e) {
        char *d = a.data + block(a, e), *f = a.flag + block(a, e) + lane() * LINE;
        missed += !meet(a, e);
        spin(mix(a.seed ^ (blockIdx.x * 7919 + e)) & 2047);
        const u64 t = clock64();
        if constexpr (F == EARLY && D == ST) stRlx<S>(f, a.round);
        if constexpr (F != ALONE) write<D>(a, d, src);
        if constexpr (F == EARLY && D != ST) stRlx<S>(f, a.round);
        if constexpr (F != EARLY && F != ALONE) written<D>();
        if constexpr (AF) aliasFence();
        if constexpr (F == RELST) stRel<S>(f, a.round);
        if constexpr (F == RELRED) redRel<S>(f, 1);
        if constexpr (F == RELF) { fenceRel<S>(); stRlx<S>(f, a.round); }
        if constexpr (F == RLXST) { if (a.spin) spin(a.spin); stRlx<S>(f, a.round); }
        if constexpr (F == RLXRED) { if (a.spin) spin(a.spin); redRlx<S>(f, 1); }
        // the word that is flag and data at once, as SGLang's all-reduce pushes it
        if constexpr (F == ALONE) asm volatile("st.relaxed.sys.global.v4.b32 [%0], {%1, %1, %1, %1};" :: G(d + lane() * LINE), "r"(a.round) : "memory");
        const u64 c = clock64() - t; cycles += c; slowest = c > slowest ? c : slowest;
        under[0] += c < 3000; under[1] += c < 10000; under[2] += c < 30000;
        if constexpr (F == EARLY && D != ST) written<D>();
    }
    out->timeouts = missed; out->sm = smid(); out->cycles = cycles; out->slowest = slowest; for (int i = 0; i < 4; ++i) out->under[i] = under[i];
}

template <Data D, Poll P, Scope S, bool AF, bool ONE = false> __device__ __forceinline__ void reader(const Args& a) {
    Out o{}; o.sm = smid();
    char* dst = dyn + 1024 + BLOCK; u64* bar = (u64*)dyn; u32 parity = 0;
    if constexpr (D != ST) {
        if (lane() == 0) { asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"((u32)__cvta_generic_to_shared(bar)) : "memory");
            asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory"); }
        __syncwarp();
    }
    u32 limit = LIMIT;
    for (u32 e = 0; e < a.epochs; ++e) {
        if (e == 1 && limit == LIMIT) limit = LATER;
        char *b = a.rdata + block(a, e), *d = b + lane() * LINE, *f = a.rflag + block(a, e) + lane() * LINE;
        if (lane() == 0) *current() = e;
        u32 seen = 0;
        if (a.prime & 1) { const u32 x = ldWeak(d), y = ldWeak(d + 64); o.primebad += (x == a.round) + (y == a.round); seen = x | y; }
        if (a.prime & 2) seen |= ldWeak(f);                      // the flag's line too, weakly, under the reader's address
        const int go = __any_sync(~0u, seen == ~0u);             // waits for every lane's old value
        if (lane() == 0) stRlx<SYS>(a.gate + (blockIdx.x * a.epochs + e) * LINE, a.round + go);
        const u64 t = clock64(); u32 v, polls = 0; bool in = true;
        if constexpr (ONE) {
            u32 y, z, w;
            for (;;) {
                asm volatile("ld.relaxed.sys.global.v4.b32 {%0, %1, %2, %3}, [%4];" : "=r"(v), "=r"(y), "=r"(z), "=r"(w) : G(d) : "memory");
                o.torn += v != y || v != z || v != w;
                if (v == a.round && y == v && z == v && w == v) break;
                ++polls; if (clock64() - t > limit) { in = false; limit = SHORT; break; }
            }
            o.waited += polls != 0; if (in) ++o.checked; else ++o.timeouts;
            continue;
        }
        for (;;) {
            if constexpr (P == ACQ) v = ldAcq<S>(f); else if constexpr (P == WEAK) v = ldWeak(f); else v = ldRlx<S>(f);
            if (v == a.round) break;
            ++polls; if (clock64() - t > limit) { in = false; limit = SHORT; break; }
        }
        if constexpr (P == ACQF) fenceAcq<S>();
        if constexpr (AF) aliasFence();
        o.waited += polls != 0;
        u32 x, y;
        if constexpr (D == ST) { x = ldWeak(d); y = ldWeak(d + 64); }
        else {
            in = __all_sync(~0u, in);                            // the copy is every lane's: all flags first
            asm volatile("fence.proxy.async.global;" ::: "memory");
            if (lane() == 0) {
                const u32 m = (u32)__cvta_generic_to_shared(bar);
                asm volatile("cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes.L2::cache_hint [%0], [%1], %2, [%3], %4;"
                    :: "r"((u32)__cvta_generic_to_shared(dst)), G(b), "r"((u32)BLOCK), "r"(m), "l"(1364590687093260288ull) : "memory");
                asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _, [%0], %1;" :: "r"(m), "r"((u32)BLOCK) : "memory");
            }
            u32 done = 0;
            while (!done) asm volatile("{ .reg .pred p; mbarrier.try_wait.parity.shared::cta.b64 p, [%1], %2; selp.u32 %0, 1, 0, p; }"
                : "=r"(done) : "r"((u32)__cvta_generic_to_shared(bar)), "r"(parity) : "memory");
            parity ^= 1;
            x = *(volatile u32*)(dst + lane() * LINE); y = *(volatile u32*)(dst + lane() * LINE + 64);
        }
        if (!in) { ++o.timeouts; continue; }
        ++o.checked; o.stale += x == a.round - 1 || y == a.round - 1;
        o.odd += (x != a.round && x != a.round - 1) || (y != a.round && y != a.round - 1);
    }
    ((Out*)a.rout)[blockIdx.x * LANES + lane()] = o;
}

// Traffic from the other warps until the measured one is done. Bit 0: the writer's side stores to other lines where the data
// live, bit 3 the same by bulk copies; bit 1: the reader's side rereads the trial's lines; bit 2: the reader's side reads cold lines where the data live.
__device__ __forceinline__ void helpWriter(const Args& a) {
    u32 x = mix(threadIdx.x * 9781 + blockIdx.x * 6271 + a.seed); const u64 t = clock64();
    while (!*stopped() && (a.lever & 9) && clock64() - t < 4ull * LIMIT) {
        x = mix(x + 1);
        if (a.lever & 1) stWeak(a.flood + (x & 0x1fffff) * LINE, x);
        if ((a.lever & 8) && lane() == 0) {
            bulkOut(a.flood + (x & 0xffff) * BLOCK, dyn + 1024 + 2 * BLOCK);
            asm volatile("cp.async.bulk.wait_group 8;" ::: "memory");
        }
    }
    if ((a.lever & 8) && lane() == 0) asm volatile("cp.async.bulk.wait_group 0;" ::: "memory");
}
__device__ __forceinline__ void helpReader(const Args& a) {
    u32 x = mix(threadIdx.x * 9781 + blockIdx.x * 6271 + a.seed), sum = 0; const u64 t = clock64();
    while (!*stopped() && (a.lever & 6) && clock64() - t < 4ull * LIMIT) {
        if (a.lever & 2) {
            sum += ldWeak(a.rdata + block(a, *current()) + lane() * LINE);
            if (a.prime & 2) sum += ldWeak(a.rflag + block(a, *current()) + lane() * LINE);
        }
        if ((a.lever & 4) && (warp() & 1)) { x = mix(x + 1); sum += ldWeak(a.flood + (x & 0x1fffff) * LINE); }
    }
    if (sum == 0x12345678) *(volatile u32*)(dyn + 72) = sum;
}
__device__ __forceinline__ void start() { if (threadIdx.x == 0) { *stopped() = 0; *current() = 0; } __syncthreads(); }
#define KERNEL(name, main, help) extern "C" __global__ void name(Args a) { start(); \
    if (warp() == 0) { main(a); __syncwarp(); *stopped() = 1; } else help(a); }
#define W(d, f, s, g) KERNEL(w_##d##_##f##_##s##_##g, (writer<d, f, s, g>), helpWriter)
#define R(d, p, s, g) KERNEL(r_##d##_##p##_##s##_##g, (reader<d, p, s, g>), helpReader)
#define WS(d, s) W(d, RELST, s, 0) W(d, RELST, s, 1) W(d, RELRED, s, 0) W(d, RELRED, s, 1) W(d, RELF, s, 0) W(d, RELF, s, 1) \
    W(d, RLXST, s, 0) W(d, RLXST, s, 1) W(d, RLXRED, s, 0) W(d, EARLY, s, 0)
#define RS(d, s) R(d, ACQ, s, 0) R(d, ACQ, s, 1) R(d, RLX, s, 0) R(d, RLX, s, 1) R(d, ACQF, s, 0) R(d, ACQF, s, 1)
WS(ST, SYS) WS(BULK, SYS) W(BULKF, RELRED, SYS, 0) W(BULKF, RELRED, SYS, 1) RS(ST, SYS) RS(BULK, SYS)
WS(ST, GPU) RS(ST, GPU)
W(ST, ALONE, SYS, 0) R(ST, WEAK, SYS, 0)
extern "C" __global__ void r_one(Args a) { start(); if (warp() == 0) { reader<ST, RLX, SYS, 0, true>(a); __syncwarp(); *stopped() = 1; } else helpReader(a); }

// One CTA: warp 0 writes, warp 1 reads.
#define B(f, wg, p, rg, s) extern "C" __global__ void b_##f##_##wg##_##p##_##rg##_##s(Args a) { start(); \
    if (warp() == 0) writer<ST, f, s, wg>(a); else if (warp() == 1) reader<ST, p, s, rg>(a); }
#define BS(s) B(RELST, 0, ACQ, 0, s) B(RELST, 1, ACQ, 0, s) B(RELST, 0, ACQ, 1, s) B(RELST, 0, ACQF, 0, s) \
    B(RLXST, 0, ACQ, 0, s) B(RELST, 0, RLX, 0, s) B(RLXST, 0, RLX, 0, s) B(EARLY, 0, ACQ, 0, s)
BS(SYS) BS(GPU) BS(CLUSTER) BS(CTA)

// A word given back and used again, as the all-reduce reuses a slot: the owner clears it weakly at its own address, tells the
// peer, and the peer stores the next value. The clear must not land on that value. Data: the slots; flag: the owner's word to
// the peer. The host looks at the slots afterwards; a poll that never sees the value counts as a timeout.
template <int REL> __device__ __forceinline__ void owner(const Args& a) {   // 0: no release; 1: release; 2: the clear follows the word
    Out o{}; o.sm = smid();
    for (u32 e = 0; e < a.epochs; ++e) {
        char *d = a.rdata + block(a, e) + lane() * LINE, *f = a.rflag + block(a, e) + lane() * LINE;
        spin(mix(a.seed ^ (blockIdx.x * 7919 + e)) & 1023);
        if constexpr (REL < 2) asm volatile("st.global.v4.b32 [%0], {%1, %1, %1, %1};" :: G(d), "r"(0) : "memory");
        if constexpr (REL == 1) fenceRel<SYS>();
        stRlx<SYS>(f, a.round);
        if constexpr (REL == 2) { spin(a.spin); asm volatile("st.global.v4.b32 [%0], {%1, %1, %1, %1};" :: G(d), "r"(0) : "memory"); }
        const u64 t = clock64(); bool in = true;
        while (ldRlx<SYS>(d) != a.round) if (clock64() - t > (e ? LATER : LIMIT)) { in = false; break; }
        if (in) ++o.checked; else ++o.timeouts;
    }
    ((Out*)a.rout)[blockIdx.x * LANES + lane()] = o;
}
template <bool ACQUIRE, bool AF> __device__ __forceinline__ void pusher(const Args& a) {
    Out o{}; o.sm = smid();
    for (u32 e = 0; e < a.epochs; ++e) {
        char *d = a.data + block(a, e) + lane() * LINE, *f = a.flag + block(a, e) + lane() * LINE;
        const u64 t = clock64(); bool told = true;
        while (ldRlx<SYS>(f) != a.round) if (clock64() - t > LIMIT) { ++o.timeouts; told = false; break; }
        if (!told) break;
        if constexpr (ACQUIRE) fenceAcq<SYS>();
        if constexpr (AF) aliasFence();
        asm volatile("st.relaxed.sys.global.v4.b32 [%0], {%1, %1, %1, %1};" :: G(d), "r"(a.round) : "memory");
    }
    ((Out*)a.out)[blockIdx.x * LANES + lane()] = o;
}
// The owner's helpers store to other lines beside the slots (bit 0).
KERNEL(o_none, owner<0>, helpWriter) KERNEL(o_rel, owner<1>, helpWriter) KERNEL(o_late, owner<2>, helpWriter)
KERNEL(p_plain, (pusher<0, 0>), helpReader) KERNEL(p_acq, (pusher<1, 0>), helpReader) KERNEL(p_acqalias, (pusher<1, 1>), helpReader)

// One location at two addresses, each access in one thread or read by one thread: sequential consistency per location.
// x is the writer's address of a line and y the reader's; before each trial y's line goes into the L1 by a weak load (prime
// bit 1) and helpers reread it (lever bit 1). The weak and .cta forms are the calibrations.
enum { WEAKLY = 4, MIXED = 5 };                           // MIXED: x strong at .sys, y weak
template <int S> __device__ __forceinline__ void stAt(void* p, u32 v) { if constexpr (S == WEAKLY) stWeak(p, v); else stRlx<(Scope)S>(p, v); }
template <int S> __device__ __forceinline__ u32 ldAt(void* p) { if constexpr (S == WEAKLY) return ldWeak(p); else return ldRlx<(Scope)S>(p); }
__device__ __forceinline__ void helpBoth(const Args& a) { if (warp() & 1) helpWriter(a); else helpReader(a); }
// Store or add at x, then load at y: the load must not return the old value. FENCED: fence.proxy.alias between a thread's two.
enum { STORE, ADD, RELACQ };                                   // RELACQ: st.release and ld.acquire
template <int S, int HOW, bool FENCED = false> __device__ __forceinline__ void storeLoad(const Args& a) {
    Out o{}; o.sm = smid();
    for (u32 e = 0; e < a.epochs; ++e) {
        char *x = a.flag + block(a, e) + lane() * LINE, *y = a.rflag + block(a, e) + lane() * LINE;
        if (lane() == 0) *current() = e;
        u32 old = a.prime & 2 ? ldWeak(y) : 0;
        spin((mix(a.seed ^ (blockIdx.x * 7919 + e)) & 1023) + (old >> 31));   // y's old value is in
        u32 v;
        if constexpr (HOW == RELACQ) { stRel<(Scope)S>(x, a.round); v = ldAcq<(Scope)S>(y); }
        else {
            if constexpr (HOW == STORE) stAt<S>(x, a.round); else if constexpr (S == WEAKLY) redRlx<CTA>(x, 1); else redRlx<(Scope)S>(x, 1);
            if constexpr (FENCED) aliasFence();
            v = ldAt<S>(y);
        }
        ++o.checked; o.stale += v == a.round - 1; o.odd += v != a.round && v != a.round - 1;
    }
    ((Out*)a.rout)[blockIdx.x * LANES + lane()] = o;
}
// Load at x and at y in turn while the other side writes: once new, never old again. OWN: all four at y, the writer's at x.
template <int S, bool FENCED = false, bool OWN = false> __device__ __forceinline__ void loadLoad(const Args& a) {
    Out o{}; o.sm = smid(); u32 limit = LIMIT; enum { X = S == MIXED ? SYS : S, Y = S == MIXED ? WEAKLY : S };
    for (u32 e = 0; e < a.epochs; ++e) {
        char *x = (OWN ? a.rflag : a.flag) + block(a, e) + lane() * LINE, *y = a.rflag + block(a, e) + lane() * LINE;
        if (e == 1 && limit == LIMIT) limit = LATER;
        if (lane() == 0) *current() = e;
        u32 old = a.prime & 2 ? ldWeak(y) : 0; const int go = __any_sync(~0u, old == ~0u);
        if (lane() == 0) stRlx<SYS>(a.gate + (blockIdx.x * a.epochs + e) * LINE, a.round + go);
        const u64 t = clock64(); bool in = true, back = false; u32 v[4];
        for (;;) {
            v[0] = ldAt<X>(x); if constexpr (FENCED) aliasFence();
            v[1] = ldAt<Y>(y); if constexpr (FENCED) aliasFence();
            v[2] = ldAt<X>(x); if constexpr (FENCED) aliasFence();
            v[3] = ldAt<Y>(y);
            back = (v[0] == a.round && v[1] != a.round) || (v[1] == a.round && v[2] != a.round) || (v[2] == a.round && v[3] != a.round);
            if (back || v[0] == a.round) break;
            ++o.waited; if (clock64() - t > limit) { in = false; limit = SHORT; break; }
        }
        if (in) { ++o.checked; o.stale += back; } else ++o.timeouts;
    }
    ((Out*)a.rout)[blockIdx.x * LANES + lane()] = o;
}
// Store at x, then store at y: the host finds the second.
template <int S, bool FENCED = false> __device__ __forceinline__ void storeStore(const Args& a) {
    for (u32 e = 0; e < a.epochs; ++e) {
        char *x = a.data + block(a, e) + lane() * LINE, *y = a.rdata + block(a, e) + lane() * LINE;
        stAt<S>(x, ~a.round); if constexpr (FENCED) aliasFence();
        stAt<S>(y, a.round); stAt<S>(x + 12, ~a.round); if constexpr (FENCED) aliasFence();
        stAt<S>(y + 12, a.round);
    }
}
#define S1(s) KERNEL(s_ST_##s, (storeLoad<s, STORE>), helpBoth) KERNEL(s_RED_##s, (storeLoad<s, ADD>), helpBoth) \
    KERNEL(c_LOADS_##s, loadLoad<s>, helpReader) KERNEL(u_STORES_##s, storeStore<s>, helpWriter)
S1(SYS) S1(GPU) S1(CTA) S1(WEAKLY) KERNEL(c_LOADS_MIXED, loadLoad<MIXED>, helpReader)
KERNEL(s_RA_SYS, (storeLoad<SYS, RELACQ>), helpBoth) KERNEL(s_STF_SYS, (storeLoad<SYS, STORE, true>), helpBoth) KERNEL(s_REDF_SYS, (storeLoad<SYS, ADD, true>), helpBoth)
KERNEL(c_OWN_SYS, (loadLoad<SYS, false, true>), helpReader) KERNEL(c_OWN_GPU, (loadLoad<GPU, false, true>), helpReader) KERNEL(c_OWN_CTA, (loadLoad<CTA, false, true>), helpReader)
KERNEL(c_LOADSF_SYS, (loadLoad<SYS, true>), helpReader) KERNEL(u_STORESF_SYS, (storeStore<SYS, true>), helpWriter)

// Every thread of both sides adds to 64 counters; `last` round's sum is the host's to check. The split form loses updates.
template <int HOW> __device__ __forceinline__ void adder(const Args& a, char* c) {
    u32 x = mix(threadIdx.x * 9781 + blockIdx.x * 6271 + a.seed);
    for (u32 e = 0; e < a.epochs; ++e) {
        x = mix(x + 1); char* p = c + (x & 63) * LINE; u32 v;
        if constexpr (HOW == 0) asm volatile("atom.relaxed.sys.global.add.u32 %0, [%1], 1;" : "=r"(v) : G(p) : "memory");
        else { v = ldRlx<SYS>(p); stRlx<SYS>(p, v + 1); }
        x += v & 1;
    }
}
extern "C" __global__ void a_atom(Args a) { adder<0>(a, a.data); }
extern "C" __global__ void a_split(Args a) { adder<1>(a, a.data); }

// What lies between a reader and a peer's memory: CTA 0 loads 64 lines, each after the last, twice; CTA 1, on another SM,
// then loads them once. Cycles per load go to `out`: cold, L1, and what another SM of this GPU finds.
extern "C" __global__ void lat(Args a) {
    volatile u32* gate = (volatile u32*)a.gate; float* out = (float*)a.out;
    if (blockIdx.x == 1) { const u64 t = clock64(); while (ldAcq<SYS>((void*)gate) != a.round) if (clock64() - t > LIMIT) return; }
    for (int k = 0; k < (blockIdx.x ? 1 : 2); ++k) {
        const u64 t = clock64(); u32 z = 0;
        for (u32 i = 0; i < 64; ++i) z = ldWeak(a.data + ((i * 37 + (z >> 31)) & 63) * LINE);
        out[blockIdx.x * 2 + k] = (float)(clock64() - t) / 64 + (z >> 31);
    }
    if (blockIdx.x == 0) stRel<SYS>((void*)gate, a.round);
}

// What the fence costs: cycles from before it to after it, by one warp of `epochs` rounds. A step is timed after k stores
// (`spin`) to the writer's address, so with k = 0 nothing is outstanding.
template <int STEP> __device__ __forceinline__ void timed(const Args& a) {
    Out o{}; o.sm = smid();
    for (u32 e = 0; e < a.epochs; ++e) {
        spin(8000 + (mix(e) & 255));                             // what came before has drained
        for (u32 k = 0; k < a.spin; ++k) stWeak(a.data + ((e * a.spin + k) & 63) * BLOCK + blockIdx.x * 64 * BLOCK + lane() * LINE, e);
        const u64 t = clock64();
        if constexpr (STEP == 1) aliasFence();
        if constexpr (STEP == 2) fenceRel<SYS>();
        if constexpr (STEP == 3) fenceAcq<SYS>();
        if constexpr (STEP == 4) { fenceRel<SYS>(); aliasFence(); }
        if constexpr (STEP == 5) { fenceAcq<SYS>(); aliasFence(); }
        if constexpr (STEP == 6) { aliasFence(); fenceRel<SYS>(); }
        if constexpr (STEP == 7) asm volatile("fence.sc.sys;" ::: "memory");
        if constexpr (STEP == 8) asm volatile("fence.sc.gpu;" ::: "memory");
        const u64 c = clock64() - t; o.cycles += c; ++o.checked; o.slowest = c > o.slowest ? c : o.slowest;
    }
    ((Out*)a.out)[blockIdx.x * LANES + lane()] = o;
}
#define T(n) extern "C" __global__ void t_##n(Args a) { timed<n>(a); }
T(0) T(1) T(2) T(3) T(4) T(5) T(6) T(7) T(8)
