// What a multimem instruction does at each GPU whose memory its address names.
// Every GPU's memory is mapped at its own address (one[k]) and all of them together at the group's (all). A trial is one lane's
// 128-byte line of data and its own line of flag. A launch of round r finds r - 1 in every word and writes r.
#include <cstdint>
typedef uint32_t u32; typedef uint64_t u64;

enum { LANES = 32, LINE = 128, BLOCK = 4096, FLAGS = 1 << 28, GATES = 1 << 29, LIMIT = 200000000, LATER = 1 << 22, SHORT = 1 << 18 };
struct Args {
    char *all, *one[4], *out;                          // the group's address, each memory's, this launch's results
    u32 rank, n, round, epochs, prime, lever, spin, seed, order, shift;   // shift: where this GPU's own lines begin, for the l_ kernels
};
struct Out { u32 checked, stale, odd, timeouts, waited, mid, back, sm; };

#define G(p) "l"(__cvta_generic_to_global(p))
#define FENCE __device__ __forceinline__
enum Scope { SYS, GPU };
#define SCOPED(S, A) if constexpr (S == SYS) { A(".sys"); } else { A(".gpu"); }
FENCE void stWeak(void* p, u32 v) { asm volatile("st.global.u32 [%0], %1;" :: G(p), "r"(v) : "memory"); }
FENCE u32 ldWeak(void* p) { u32 v; asm volatile("ld.global.u32 %0, [%1];" : "=r"(v) : G(p) : "memory"); return v; }
#define STORES(name, text) template <Scope S> FENCE void name(void* p, u32 v) { SCOPED(S, text) }
#define LOADS(name, text) template <Scope S> FENCE u32 name(void* p) { u32 v; SCOPED(S, text) return v; }
#define A(s) asm volatile("st.relaxed" s ".global.u32 [%0], %1;" :: G(p), "r"(v) : "memory")
STORES(stRlx, A)
#undef A
#define A(s) asm volatile("red.relaxed" s ".global.add.u32 [%0], %1;" :: G(p), "r"(v) : "memory")
STORES(redRlx, A)
#undef A
#define A(s) asm volatile("red.release" s ".global.add.u32 [%0], %1;" :: G(p), "r"(v) : "memory")
STORES(redRel, A)
#undef A
#define A(s) asm volatile("multimem.st.relaxed" s ".global.u32 [%0], %1;" :: G(p), "r"(v) : "memory")
STORES(mstRlx, A)
#undef A
#define A(s) asm volatile("multimem.st.release" s ".global.u32 [%0], %1;" :: G(p), "r"(v) : "memory")
STORES(mstRel, A)
#undef A
#define A(s) asm volatile("multimem.red.relaxed" s ".global.add.u32 [%0], %1;" :: G(p), "r"(v) : "memory")
STORES(mredRlx, A)
#undef A
#define A(s) asm volatile("multimem.red.release" s ".global.add.u32 [%0], %1;" :: G(p), "r"(v) : "memory")
STORES(mredRel, A)
#undef A
#ifdef PTX93
#define A(s) asm volatile("multimem.red.async.release" s ".global.add.u32 [%0], %1;" :: G(p), "r"(v) : "memory")
STORES(mredAsync, A)
#undef A
#endif
#define A(s) asm volatile("ld.relaxed" s ".global.u32 %0, [%1];" : "=r"(v) : G(p) : "memory")
LOADS(ldRlx, A)
#undef A
#define A(s) asm volatile("ld.acquire" s ".global.u32 %0, [%1];" : "=r"(v) : G(p) : "memory")
LOADS(ldAcq, A)
#undef A
#define A(s) asm volatile("multimem.ld_reduce.relaxed" s ".global.add.u32 %0, [%1];" : "=r"(v) : G(p) : "memory")
LOADS(mldRlx, A)
#undef A
#define A(s) asm volatile("multimem.ld_reduce.acquire" s ".global.add.u32 %0, [%1];" : "=r"(v) : G(p) : "memory")
LOADS(mldAcq, A)
#undef A
FENCE void mstWeak(void* p, u32 v) { asm volatile("multimem.st.weak.global.u32 [%0], %1;" :: G(p), "r"(v) : "memory"); }
FENCE u32 mldWeak(void* p) { u32 v; asm volatile("multimem.ld_reduce.weak.global.add.u32 %0, [%1];" : "=r"(v) : G(p) : "memory"); return v; }
template <Scope S> FENCE void fenceRel() { if constexpr (S == SYS) asm volatile("fence.release.sys;" ::: "memory"); else asm volatile("fence.release.gpu;" ::: "memory"); }
FENCE void aliasFence() { asm volatile("fence.proxy.alias;" ::: "memory"); }
FENCE u32 mix(u32 x) { x ^= x >> 16; x *= 0x7feb352du; x ^= x >> 15; x *= 0x846ca68bu; return x ^ (x >> 16); }
FENCE void spin(u32 n) { const u64 t = clock64(); while (clock64() - t < n) {} }
FENCE u32 smid() { u32 v; asm volatile("mov.u32 %0, %%smid;" : "=r"(v)); return v; }
FENCE u32 lane() { return threadIdx.x % LANES; }
FENCE u32 warp() { return threadIdx.x / LANES; }
FENCE u32 at(const Args& a, u32 e) { return a.shift + (blockIdx.x * a.epochs + e) * BLOCK + lane() * LINE; }

extern __shared__ __align__(128) char dyn[];           // held whole, so that one CTA fills an SM
FENCE volatile u32* stopped() { return (volatile u32*)dyn; }
FENCE volatile u32* current() { return (volatile u32*)(dyn + 4); }
FENCE void start() { if (threadIdx.x == 0) { *stopped() = 0; *current() = 0; } __syncthreads(); }

// The meeting, a counter in memory 0: a warp says it is ready, and waits for `need` warps where `wait`.
FENCE bool meet(const Args& a, u32 e, bool say, u32 need) {
    char* g = a.one[0] + GATES + (blockIdx.x * a.epochs + e) * LINE; bool ok = true;
    if (lane() == 0) {
        if (say) redRlx<SYS>(g, 1);
        const u64 t = clock64();
        while (need && ldRlx<SYS>(g) < need) if (clock64() - t > (e ? LATER : LIMIT)) { ok = false; break; }
    }
    return __shfl_sync(~0u, (int)ok, 0);
}
FENCE void put(const Args& a, const Out& o) { ((Out*)a.out)[blockIdx.x * LANES + lane()] = o; }

// Traffic while warp 0 is measured. Bit 0: stores to other lines of every memory at its own address; 1: the same at the
// group's; 2: loads of other lines of the next GPU's memory; 3: sums of other lines; 4: rereading this trial's line at this
// GPU's address, so that the L1 keeps it; 5: stores to memory `order` alone; 6: stores to this GPU's memory.
FENCE void help(const Args& a) {
    u32 x = mix(threadIdx.x * 9781 + blockIdx.x * 6271 + a.seed + a.rank * 77777), sum = 0; const u64 t = clock64();
    while (!*stopped() && clock64() - t < 4ull * LIMIT) {
        x = mix(x + 1); const u32 o = (3u << 28) + (x & 0x1fffff) * LINE;
        if (a.lever & 1) stWeak(a.one[(x >> 24) % a.n] + o, x);
        if (a.lever & 2) mstWeak(a.all + o, x);
        if (a.lever & 4) sum += ldWeak(a.one[(a.rank + 1) % a.n] + o);
        if ((a.lever & 8) && (warp() & 1)) sum += mldWeak(a.all + o);
        if (a.lever & 16) sum += ldWeak(a.one[a.rank] + at(a, *current()));
        if (a.lever & 32) stWeak(a.one[a.order] + o, x);
        if (a.lever & 64) stWeak(a.one[a.rank] + o, x);
    }
    if (sum == 0x12345678) *(volatile u32*)(dyn + 8) = sum;
}
#define KERNEL(name, main) extern "C" __global__ void name(Args a) { start(); if (warp() == 0) { main(a); __syncwarp(); *stopped() = 1; } else help(a); }

// Message passing. The writer, on GPU 0, writes data, then a flag at every memory; a reader on each GPU polls its own copy of
// the flag at its own address, then reads.
enum Data { NONE, MST, MRED, UST, LST };                // no data; multimem.st; multimem.red; one st per memory; memory 0's st alone
enum Flag { MREL, MRLX, SREL, SRLX, UREL, URLX, FREL, EARLY, ASYNC };   // multimem.red, multimem.st, one red per memory; FREL: fence.release, relaxed multimem.red
template <Data D> FENCE void write(const Args& a, u32 o) {
    if constexpr (D == MST) mstWeak(a.all + o, a.round);
    if constexpr (D == MRED) mredRlx<SYS>(a.all + o, 1);
    if constexpr (D == UST) for (u32 k = 0; k < a.n; ++k) stWeak(a.one[k] + o, a.round);
    if constexpr (D == LST) stWeak(a.one[0] + o, a.round);
}
template <Data D, Flag F, Scope S> FENCE void writer(const Args& a) {
    Out o{}; o.sm = smid();
    for (u32 e = 0; e < a.epochs; ++e) {
        const u32 i = at(a, e), f = i + FLAGS;
        o.timeouts += !meet(a, e, false, a.n);
        spin(mix(a.seed ^ (blockIdx.x * 7919 + e)) & 2047);
        if constexpr (F == EARLY) mredRlx<S>(a.all + f, 1);
        write<D>(a, i);
        if constexpr (F == MREL) mredRel<S>(a.all + f, 1);
        if constexpr (F == MRLX) mredRlx<S>(a.all + f, 1);
        if constexpr (F == SREL) mstRel<S>(a.all + f, a.round);
        if constexpr (F == SRLX) mstRlx<S>(a.all + f, a.round);
        if constexpr (F == UREL) for (u32 k = 0; k < a.n; ++k) redRel<S>(a.one[(k + e) % a.n] + f, 1);
        if constexpr (F == URLX) for (u32 k = 0; k < a.n; ++k) redRlx<S>(a.one[(k + e) % a.n] + f, 1);
        if constexpr (F == FREL) { fenceRel<S>(); mredRlx<S>(a.all + f, 1); }
#ifdef PTX93
        if constexpr (F == ASYNC) mredAsync<S>(a.all + f, 1);
#endif
    }
    put(a, o);
}
enum Poll { ACQ, RLX, SUMACQ, SUMWEAK, FAR, FARF, ACQF, SUMACQF, SUMRLX };           // SUM*: poll the flags' sum at the group's address; FAR: the next GPU's flag, acquiring; an F: fence.proxy.alias after it
enum Read { OWN, OWNS, NEXT, FIRST, SUM, FNEXT, FSUM, FOWN };  // this GPU's copy weakly, at .sys; the next GPU's, memory 0's, the sum; the flag itself at the next GPU, its sum, at this one
template <Poll P, Scope S, Read R> FENCE void reader(const Args& a) {
    Out o{}; o.sm = smid(); u32 limit = LIMIT; const u32 next = (a.rank + 1) % a.n;
    for (u32 e = 0; e < a.epochs; ++e) {
        if (e == 1 && limit == LIMIT) limit = LATER;
        const u32 i = at(a, e), f = i + FLAGS; u32 old = 0;
        if (lane() == 0) *current() = e;
        char* const d = R == NEXT ? a.one[next] + i : R == FIRST ? a.one[0] + i : R == FNEXT ? a.one[next] + f : R == FOWN ? a.one[a.rank] + f : a.one[a.rank] + i;
        if (a.prime) old = ldWeak(d);
        __any_sync(~0u, old == ~0u);
        meet(a, e, true, 0);
        const u64 t = clock64(); bool in = true, waited = false;
        for (;;) {
            u32 v; bool ok;
            if constexpr (P == ACQ || P == ACQF) v = ldAcq<S>(a.one[a.rank] + f); else if constexpr (P == RLX) v = ldRlx<S>(a.one[a.rank] + f);
            else if constexpr (P == FAR || P == FARF) v = ldAcq<S>(a.one[next] + f); else if constexpr (P == SUMACQ || P == SUMACQF) v = mldAcq<S>(a.all + f); else if constexpr (P == SUMRLX) v = mldRlx<S>(a.all + f); else v = mldWeak(a.all + f);
            if constexpr (P == ACQ || P == ACQF || P == RLX || P == FAR || P == FARF) ok = v == a.round; else ok = v == a.n * a.round;
            if (ok) break;
            waited = true; if (clock64() - t > limit) { in = false; limit = SHORT; break; }
        }
        if constexpr (P == FARF || P == ACQF || P == SUMACQF) aliasFence();
        u32 x, want = a.round;
        if constexpr (R == OWN || R == NEXT || R == FIRST) x = ldWeak(d);
        if constexpr (R == OWNS || R == FNEXT || R == FOWN) x = ldRlx<SYS>(d);
        if constexpr (R == SUM) { x = mldWeak(a.all + i); want *= a.n; }
        if constexpr (R == FSUM) { x = mldWeak(a.all + f); want *= a.n; }
        if (!in) { ++o.timeouts; continue; }
        ++o.checked; o.waited += waited; const u32 lost = want - x; o.stale += lost != 0 && lost <= a.n; o.odd += lost > a.n;
    }
    put(a, o);
}
#define W(d, f, s) KERNEL(w_##d##_##f##_##s, (writer<d, f, s>))
#define R(p, s, r) KERNEL(r_##p##_##s##_##r, (reader<p, s, r>))
#define WS(d, s) W(d, MREL, s) W(d, MRLX, s) W(d, UREL, s) W(d, URLX, s) W(d, EARLY, s)
WS(MST, SYS) WS(MST, GPU) WS(MRED, SYS) WS(MRED, GPU) WS(UST, SYS) WS(LST, SYS) WS(LST, GPU)
W(MST, SREL, SYS) W(MST, SRLX, SYS) W(MST, FREL, SYS) W(NONE, MREL, SYS) W(NONE, SREL, SYS) W(NONE, UREL, SYS)
#ifdef PTX93
W(MST, ASYNC, SYS) W(MST, ASYNC, GPU) W(MRED, ASYNC, SYS)
#endif
#define RS(r) R(ACQ, SYS, r) R(RLX, SYS, r) R(ACQ, GPU, r) R(RLX, GPU, r)
RS(OWN) RS(OWNS) RS(NEXT) RS(FIRST) RS(SUM) RS(FNEXT) R(ACQ, SYS, FSUM) R(RLX, SYS, FSUM)
R(SUMACQ, SYS, OWN) R(SUMWEAK, SYS, OWN) R(SUMACQ, SYS, NEXT) R(SUMACQ, SYS, FOWN)
R(ACQF, GPU, OWN) R(SUMACQF, GPU, OWN) R(SUMACQ, GPU, SUM) R(SUMRLX, SYS, OWN)
R(FARF, SYS, FOWN) R(FAR, SYS, FOWN) R(FAR, SYS, OWN) R(FAR, SYS, OWNS)

// The all-reduce of the production kernels: each GPU stores its own part at its own address, tells every GPU, waits for all of
// them and reads the sum at the group's.
enum Tell { TREL, TRLX, TEARLY };
template <Tell T, Scope S, bool ACQUIRE> FENCE void reduce(const Args& a) {
    Out o{}; o.sm = smid(); u32 limit = LIMIT;
    for (u32 e = 0; e < a.epochs; ++e) {
        if (e == 1 && limit == LIMIT) limit = LATER;
        const u32 i = at(a, e), f = i + FLAGS;
        meet(a, e, true, a.n);
        spin(mix(a.seed ^ (blockIdx.x * 7919 + e + a.rank * 131)) & 1023);
        if constexpr (T == TEARLY) for (u32 k = 0; k < a.n; ++k) redRlx<S>(a.one[k] + f, 1);
        stWeak(a.one[a.rank] + i, a.round);
        if constexpr (T == TREL) for (u32 k = 0; k < a.n; ++k) redRel<S>(a.one[k] + f, 1);
        if constexpr (T == TRLX) for (u32 k = 0; k < a.n; ++k) redRlx<S>(a.one[k] + f, 1);
        const u64 t = clock64(); bool in = true, waited = false;
        for (;;) {
            u32 v; if constexpr (ACQUIRE) v = ldAcq<S>(a.one[a.rank] + f); else v = ldRlx<S>(a.one[a.rank] + f);
            if (v == a.round - 1 + a.n) break;
            waited = true; if (clock64() - t > limit) { in = false; limit = SHORT; break; }
        }
        const u32 lost = a.n * a.round - mldRlx<GPU>(a.all + i);
        if (!in) { ++o.timeouts; continue; }
        ++o.checked; o.waited += waited; o.stale += lost != 0 && lost <= a.n; o.odd += lost > a.n;
    }
    put(a, o);
}
#define P(t, s) KERNEL(s_##t##_##s##_ACQ, (reduce<t, s, true>)) KERNEL(s_##t##_##s##_RLX, (reduce<t, s, false>))
P(TREL, SYS) P(TREL, GPU) P(TRLX, SYS) P(TRLX, GPU) P(TEARLY, SYS)

// The exit of an all-reduce: each GPU stores a word of its own at the group's address, adds 1 to a flag there, and
// takes the flag at its own address by compare-and-swap once all have added; then it reads every word at its own address.
// stale: another GPU's word; mid: its own.
template <Tell T> FENCE void leave(const Args& a) {
    Out o{}; o.sm = smid(); u32 limit = LIMIT;
    for (u32 e = 0; e < a.epochs; ++e) {
        if (e == 1 && limit == LIMIT) limit = LATER;
        const u32 i = at(a, e), f = i + FLAGS; u32 old = 0;
        if (lane() == 0) *current() = e;
        if (a.prime) old = ldWeak(a.one[a.rank] + i);
        __any_sync(~0u, old == ~0u); meet(a, e, true, a.n);
        spin(mix(a.seed ^ (blockIdx.x * 7919 + e + a.rank * 131)) & 1023);
        if constexpr (T == TEARLY) mredRlx<SYS>(a.all + f, 1);
        mstRlx<SYS>(a.all + i + a.rank * 4, a.round);
        if constexpr (T == TREL) mredRel<SYS>(a.all + f, 1);
        if constexpr (T == TRLX) mredRlx<SYS>(a.all + f, 1);
        const u64 t = clock64(); const u32 full = a.round - 1 + a.n; bool in = true, waited = false; u32 v;
        for (;;) {
            asm volatile("atom.acquire.sys.global.cas.b32 %0, [%1], %2, %3;" : "=r"(v) : G(a.one[a.rank] + f), "r"(full), "r"(a.round) : "memory");
            if (v == full) break;
            waited = true; if (clock64() - t > limit) { in = false; limit = SHORT; break; }
        }
        u32 lost = 0, mine = 0;
        for (u32 k = 0; k < a.n; ++k) { const u32 x = ldWeak(a.one[a.rank] + i + k * 4); if (k == a.rank) mine = x != a.round; else lost |= x != a.round; }
        if (!in) { ++o.timeouts; continue; }
        ++o.checked; o.waited += waited; o.stale += lost; o.mid += mine;
    }
    put(a, o);
}
KERNEL(s_leave_TREL, leave<TREL>) KERNEL(s_leave_TRLX, leave<TRLX>) KERNEL(s_leave_TEARLY, leave<TEARLY>)

// One ld_reduce against writers. The writer, on GPU 0, sets bit k of memory k (bits 0 and 1 of memories 0 and 1, the first by
// `order`), a release fence between (FENCED); readers sum until both are in. mid: the first bit alone; stale: the second alone;
// back: a bit seen, then not.
template <bool FENCED> FENCE void steps(const Args& a) {
    Out o{}; o.sm = smid();
    for (u32 e = 0; e < a.epochs; ++e) {
        const u32 i = at(a, e), k = a.order;
        o.timeouts += !meet(a, e, false, a.n);
        spin(mix(a.seed ^ (blockIdx.x * 7919 + e)) & 1023);
        stRlx<SYS>(a.one[k] + i, 1u << k);
        if constexpr (FENCED) fenceRel<SYS>();
        stRlx<SYS>(a.one[1 - k] + i, 2u >> k);
    }
    put(a, o);
}
template <int HOW> FENCE void watch(const Args& a) {     // 0: ld_reduce; 1: the second memory, then the first, each at its own address, acquiring
    Out o{}; o.sm = smid();
    const u32 first = 1u << a.order, second = 2u >> a.order;
    for (u32 e = 0; e < a.epochs; ++e) {
        const u32 i = at(a, e); meet(a, e, true, 0);
        const u64 t = clock64(); u32 seen = 0, v = 0; bool in = true;
        while (v != 3) {
            if constexpr (HOW == 0) v = mldRlx<SYS>(a.all + i);
            else { v = ldAcq<SYS>(a.one[1 - a.order] + i); v |= ldRlx<SYS>(a.one[a.order] + i); }
            o.mid += v == first; o.stale += v == second; o.back += (seen & ~v) != 0; o.odd += v > 3; seen |= v; ++o.waited;
            if (clock64() - t > (e ? LATER : LIMIT)) { in = false; break; }
        }
        if (in) ++o.checked; else ++o.timeouts;
    }
    put(a, o);
}
KERNEL(w_steps_fenced, steps<true>) KERNEL(w_steps_bare, steps<false>) KERNEL(r_watch_sum, watch<0>) KERNEL(r_watch_two, watch<1>)

// One thread's store or add, then its own load. Addresses: X the store's, Y the load's (O this GPU's own, A the group's).
enum Own { AO, AA, OA, OO };
template <Own H, bool ADD, bool WEAKLY, bool FENCED> FENCE void alone(const Args& a) {
    Out o{}; o.sm = smid();
    for (u32 e = 0; e < a.epochs; ++e) {
        const u32 i = at(a, e); char *x = (H == AO || H == AA ? a.all : a.one[a.rank]) + i, *y = (H == AO || H == OO ? a.one[a.rank] : a.all) + i;
        if (lane() == 0) *current() = e;
        const u32 old = a.prime ? ldWeak(a.one[a.rank] + i) : 0;
        spin((mix(a.seed ^ (blockIdx.x * 7919 + e)) & 1023) + (old >> 31));
        const u32 v = a.round;
        if constexpr (H == AO || H == AA) { if constexpr (ADD) mredRlx<SYS>(x, 1); else if constexpr (WEAKLY) mstWeak(x, v); else mstRlx<SYS>(x, v); }
        else { if constexpr (ADD) redRlx<SYS>(x, 1); else if constexpr (WEAKLY) stWeak(x, v); else stRlx<SYS>(x, v); }
        if constexpr (FENCED) aliasFence();
        u32 got, want;
        if constexpr (H == AO || H == OO) { got = WEAKLY ? ldWeak(y) : ldRlx<SYS>(y); want = v; }
        else { got = WEAKLY ? mldWeak(y) : mldRlx<SYS>(y); want = H == AA ? a.n * v : a.n * (v - 1) + 1; }
        ++o.checked; o.stale += got != want && want - got <= a.n; o.odd += want - got > a.n;
    }
    put(a, o);
}
#define L(h) KERNEL(l_##h##_ST, (alone<h, false, false, false>)) KERNEL(l_##h##_RED, (alone<h, true, false, false>)) \
    KERNEL(l_##h##_WEAK, (alone<h, false, true, false>)) KERNEL(l_##h##_STF, (alone<h, false, false, true>))
L(AO) L(AA) L(OA) L(OO)

// Every GPU stores its own value to one line at the group's address; the host asks whether the copies end alike. each: at each
// memory's own address in turn, the calibration; mixed: GPU 0 at the group's, the others at each memory's.
template <int HOW> FENCE void race(const Args& a) {
    for (u32 e = 0; e < a.epochs; ++e) {
        const u32 i = at(a, e), v = a.round * 8 + a.rank;
        meet(a, e, true, a.n);
        spin(mix(a.seed ^ (blockIdx.x * 7919 + e + a.rank * 131)) & a.spin);
        if constexpr (HOW == 0) mstRlx<SYS>(a.all + i, v);
        if constexpr (HOW == 1) for (u32 k = 0; k < a.n; ++k) stRlx<SYS>(a.one[k] + i, v);
        if constexpr (HOW == 2) for (int k = a.rank ? 2 : 1; k--;) asm volatile("multimem.red.relaxed.sys.global.add.f32 [%0], %1;" :: G(a.all + i), "f"(a.rank ? 1.0f : 16777216.0f) : "memory");
        if constexpr (HOW == 4) { if (a.rank == 0) mstRlx<SYS>(a.all + i, v); else for (u32 k = 0; k < a.n; ++k) stRlx<SYS>(a.one[k] + i, v); }
    }
    put(a, Out{});
}
KERNEL(f_race_multi, race<0>) KERNEL(f_race_each, race<1>) KERNEL(f_race_float, race<2>) KERNEL(f_race_mixed, race<4>)

// Every thread of every GPU adds 1 to 64 counters: at the group's address, or at each memory's own. SPLIT: a load and a store,
// which loses updates. MIXED: GPU 0 at the group's address, the others at each memory's.
template <int HOW> FENCE void add(const Args& a) {
    u32 x = mix(threadIdx.x * 9781 + blockIdx.x * 6271 + a.seed + a.rank * 77777);
    meet(a, 0, true, a.n);
    for (u32 e = 0; e < a.epochs; ++e) {
        x = mix(x + 1); const u32 i = (x & 63) * LINE;
        if constexpr (HOW == 0) mredRlx<SYS>(a.all + i, 1);
        if constexpr (HOW == 1) mredRlx<GPU>(a.all + i, 1);
        if constexpr (HOW == 2) asm volatile("multimem.red.relaxed.cta.global.add.u32 [%0], 1;" :: G(a.all + i) : "memory");
        if constexpr (HOW == 3) { if (a.rank == 0) mredRlx<SYS>(a.all + i, 1); else for (u32 k = 0; k < a.n; ++k) redRlx<SYS>(a.one[k] + i, 1); }
        if constexpr (HOW == 4) for (u32 k = 0; k < a.n; ++k) { const u32 v = ldRlx<SYS>(a.one[k] + i); stRlx<SYS>(a.one[k] + i, v + 1); }
        if constexpr (HOW == 5) { if (a.rank == 0) mredRlx<GPU>(a.all + i, 1); else for (u32 k = 0; k < a.n; ++k) redRlx<GPU>(a.one[k] + i, 1); }
    }
}
#define ADDER(n, h) extern "C" __global__ void a_##n(Args a) { add<h>(a); }
ADDER(SYS, 0) ADDER(GPU, 1) ADDER(CTA, 2) ADDER(MIXED, 3) ADDER(SPLIT, 4) ADDER(MIXEDGPU, 5)

// What the last launch left. h_store: each GPU's own part, stored weakly at its own address, by a launch that lets the next
// start at once; h_sum: the next launch waits for it (griddepcontrol.wait) or not, tells every GPU, waits and sums, all relaxed.
extern "C" __global__ void h_store(Args a) {
    asm volatile("griddepcontrol.launch_dependents;" ::: "memory");
    const u64 t = clock64(); while (clock64() - t < a.spin) {}
    for (u32 e = 0; e < a.epochs; ++e) stWeak(a.one[a.rank] + (blockIdx.x * a.epochs + e) * BLOCK + threadIdx.x % 32 * LINE + threadIdx.x / 32 * 4, a.round);
}
template <bool WAIT> FENCE void sums(const Args& a) {
    Out o{}; o.sm = smid();
    if constexpr (WAIT) asm volatile("griddepcontrol.wait;" ::: "memory");
    if (threadIdx.x == 0) {
        const u32 f = FLAGS + blockIdx.x * LINE; for (u32 k = 0; k < a.n; ++k) redRlx<SYS>(a.one[k] + f, 1);
        const u64 t = clock64(); while (ldRlx<SYS>(a.one[a.rank] + f) != a.round - 1 + a.n) if (clock64() - t > LIMIT) { o.timeouts = 1; break; }
    }
    __syncthreads();
    for (u32 e = a.epochs; e-- > 0;) {
        const u32 lost = a.n * a.round - mldWeak(a.all + (blockIdx.x * a.epochs + e) * BLOCK + threadIdx.x % 32 * LINE + threadIdx.x / 32 * 4);
        ++o.checked; o.stale += lost != 0 && lost <= a.n; o.odd += lost > a.n;
    }
    if (warp() == 0) put(a, o);
}
extern "C" __global__ void h_sum_wait(Args a) { sums<true>(a); }
extern "C" __global__ void h_sum_nowait(Args a) { sums<false>(a); }

// Values: memory k holds v[k][lane]; each GPU sums them in three types. The host prints the bits.
extern "C" __global__ void v_values(Args a) {
    if (warp() || blockIdx.x) return;
    const u32 i = lane() * LINE; float f; u32 b, h; double d;
    asm volatile("multimem.ld_reduce.weak.global.add.f32 %0, [%1];" : "=f"(f) : G(a.all + i) : "memory");
    asm volatile("multimem.ld_reduce.weak.global.add.acc::f32.bf16x2 %0, [%1];" : "=r"(b) : G(a.all + i + 16) : "memory");
    asm volatile("multimem.ld_reduce.weak.global.add.bf16x2 %0, [%1];" : "=r"(h) : G(a.all + i + 16) : "memory");
    asm volatile("multimem.ld_reduce.weak.global.add.f64 %0, [%1];" : "=d"(d) : G(a.all + i + 32) : "memory");
    u32* o = (u32*)a.out + lane() * 8; o[0] = __float_as_uint(f); o[1] = b; o[2] = h; *(double*)(o + 4) = d;
}
