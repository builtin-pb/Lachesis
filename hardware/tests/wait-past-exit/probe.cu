// One stream: K1, one or two middles, K3; every one after K1 may start before the one before it has ended (programmatic stream
// serialization), unless the plan says otherwise. K1 lets its dependent start, stays until K3 says it has started (or a time limit),
// stays HOLD cycles more, and only then stores its rows. The middles wait for nothing, or some of their threads do. K3 says it has
// started, waits (griddepcontrol.wait), or not, or polls K1's own counter instead, asks whether K1 has finished its stores, and uses the
// rows: old rows, or K1 not finished, after the wait mean that the wait did not cover K1. K1 may also leave with reductions in flight.
#include <cstdint>
typedef uint32_t u32; typedef uint64_t u64;

struct Args {
    char *rows, *other, *count, *host; struct Rec* rec;   // K1's rows; the middles' lines; the counters; a word the host reads; this launch's record
    u32 round, old, started, finished;             // the value K1 writes, the one the rows held; the counters once all of K3 has started, all of K1 has stored
    u32 lines, reds, reduced;                      // K1's lines; its reductions a thread, and their counter once all have landed
    u32 hold, limit, zero, dry;                    // the cycles K1 stays after K3 has started, and at most before
};
// One launch of the program. Times are %globaltimer's (ns), a minimum kept as the maximum of its complement.
struct Rec { u64 met, unmet, begin1, stored1, middles, middleEarly, ended2, start3, back3, early, still, lines, old, odd, waited, lost, few; };

enum { LANES = 32, EACH = 8, LINE = 128, ROWS = LANES * EACH };                       // 256 lines for each CTA of K3
enum Middle { EXIT, GUARD, WORK, HALF, ONE, ALL };
enum Wait { WAIT, NOWAIT, POLL };
enum Use { LD, COPY, STORE };
constexpr u32 LATER = 1u << 31;                                                       // K3's mark on the rows it stores
extern __shared__ __align__(128) char dyn[];

#define G(p) "l"(__cvta_generic_to_global(p))
__device__ __forceinline__ void stWeak(void* p, u32 v) { asm volatile("st.global.u32 [%0], %1;" :: G(p), "r"(v) : "memory"); }
__device__ __forceinline__ u32 ldWeak(void* p) { u32 v; asm volatile("ld.global.u32 %0, [%1];" : "=r"(v) : G(p) : "memory"); return v; }
__device__ __forceinline__ u32 ldRlx(void* p) { u32 v; asm volatile("ld.relaxed.gpu.global.u32 %0, [%1];" : "=r"(v) : G(p) : "memory"); return v; }
__device__ __forceinline__ void redRlx(void* p, u32 v) { asm volatile("red.relaxed.gpu.global.add.u32 [%0], %1;" :: G(p), "r"(v) : "memory"); }
__device__ __forceinline__ void add(u64* p, u64 v) { asm volatile("red.relaxed.gpu.global.add.u64 [%0], %1;" :: G(p), "l"(v) : "memory"); }
__device__ __forceinline__ void most(u64* p, u64 v) { asm volatile("red.relaxed.gpu.global.max.u64 [%0], %1;" :: G(p), "l"(v) : "memory"); }
__device__ __forceinline__ void trigger() { asm volatile("griddepcontrol.launch_dependents;" ::: "memory"); }
__device__ __forceinline__ void prerequisites() { asm volatile("griddepcontrol.wait;" ::: "memory"); }
__device__ __forceinline__ u64 now() { u64 v; asm volatile("mov.u64 %0, %%globaltimer;" : "=l"(v)); return v; }
__device__ __forceinline__ void spin(u64 n) { const u64 t = clock64(); while (clock64() - t < n) {} }
__device__ __forceinline__ bool finished(const Args& a) { return ldRlx(a.count + LINE) == a.finished; }  // all of K1 past its stores

template <bool TRIGGER> __device__ __forceinline__ void first(const Args& a) {
    if (TRIGGER) trigger();
    if (threadIdx.x == 0) {
        most(&a.rec->begin1, ~now());
        if (blockIdx.x == 0) asm volatile("st.relaxed.sys.global.u32 [%0], %1;" :: G(a.host), "r"(a.round) : "memory");
        const u64 t = clock64(); bool met = false;
        while (!(met = ldRlx(a.count) == a.started) && clock64() - t < a.limit) {}
        add(met ? &a.rec->met : &a.rec->unmet, 1);
        spin(a.hold);
    }
    __syncthreads();
    for (u32 k = blockIdx.x * blockDim.x + threadIdx.x; k < a.lines; k += gridDim.x * blockDim.x) { stWeak(a.rows + (u64)k * LINE, a.round); stWeak(a.rows + (u64)k * LINE + 64, a.round); }
    for (u32 i = 0; i < a.reds; ++i) redRlx(a.count + 2 * LINE, 1);
    __syncwarp();
    if (threadIdx.x % LANES == 0) { redRlx(a.count + LINE, 1); most(&a.rec->stored1, now()); }
}
extern "C" __global__ void k1_EARLY(Args a) { if (!a.dry) first<true>(a); }
extern "C" __global__ void k1_NEVER(Args a) { if (!a.dry) first<false>(a); }

// What a middle's thread does; TRIGGER: launch_dependents first, by every thread.
template <Middle M, bool TRIGGER> __device__ __forceinline__ void middle(const Args& a) {
    if (TRIGGER) trigger();
    if (M == EXIT) return;
    const u32 me = blockIdx.x * blockDim.x + threadIdx.x; char* mine = a.other + (u64)me * LINE;
    if (M == GUARD && me >= a.zero) return;                                           // as sgl-silu-and-mul leaves when it is given no rows
    if (M == WORK) { for (int i = 0; i < 8; ++i) stWeak(mine + i * 4, a.round); spin(4000); }
    if (M == GUARD || M == ALL || (M == HALF && blockIdx.x % 2) || (M == ONE && threadIdx.x == 0)) prerequisites();
    else if (M != WORK) return;
    if (M == GUARD || M == ALL) stWeak(mine, a.round);
    if (threadIdx.x) return;
    add(&a.rec->middles, 1); most(&a.rec->ended2, now());
    if (!finished(a)) add(&a.rec->middleEarly, 1);                                    // K1 not finished: expected of WORK, a broken wait for the others
}
#define MIDDLE(m) extern "C" __global__ void m_##m(Args a) { if (!a.dry) middle<m, false>(a); } extern "C" __global__ void m_T##m(Args a) { if (!a.dry) middle<m, true>(a); }
MIDDLE(EXIT) MIDDLE(GUARD) MIDDLE(WORK) MIDDLE(HALF) MIDDLE(ONE) MIDDLE(ALL)

template <Wait W, Use U> __device__ __forceinline__ void last(const Args& a) {
    const u32 me = threadIdx.x; char *rows = a.rows + (u64)blockIdx.x * ROWS * LINE, *dst = dyn + 128;
    u64* bar = (u64*)dyn; const u32 m = (u32)__cvta_generic_to_shared(bar); const u32 bytes = ROWS * LINE;
    if (U == COPY && me == 0) {
        asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(m) : "memory");
        asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
    }
    if (me == 0) { most(&a.rec->start3, ~now()); redRlx(a.count, 1); }
    __syncwarp();
    const u64 t = clock64();
    if (W == WAIT) prerequisites();
    if (W == POLL && me == 0) while (!finished(a) && clock64() - t < 4 * (u64)a.limit) {}
    const u64 took = clock64() - t; bool early = false; const u32 reduced = U == LD ? ldWeak(a.count + 2 * LINE) : a.reduced;   // first: K1's reductions may land a little after its end
    if (me == 0) { early = !finished(a); most(&a.rec->back3, ~now()); }
    __syncwarp();
    u32 x[EACH], y[EACH], old = 0, odd = 0;
    if (U == COPY) {
        if (me == 0) {
            asm volatile("fence.proxy.async.global;" ::: "memory");
            asm volatile("cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes.L2::cache_hint [%0], [%1], %2, [%3], %4;"
                :: "r"((u32)__cvta_generic_to_shared(dst)), G(rows), "r"(bytes), "r"(m), "l"(1364590687093260288ull) : "memory");
            asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _, [%0], %1;" :: "r"(m), "r"(bytes) : "memory");
        }
        u32 done = 0;
        while (!done) asm volatile("{ .reg .pred p; mbarrier.try_wait.parity.shared::cta.b64 p, [%1], 0; selp.u32 %0, 1, 0, p; }" : "=r"(done) : "r"(m) : "memory");
    }
#pragma unroll
    for (int i = 0; i < EACH; ++i) {
        char* q = (U == COPY ? dst : rows) + (i * LANES + me) * LINE;
        if (U == STORE) { stWeak(q, a.round | LATER); stWeak(q + 64, a.round | LATER); }
        if (U == LD) { x[i] = ldWeak(q); y[i] = ldWeak(q + 64); }
        if (U == COPY) { x[i] = *(volatile u32*)q; y[i] = *(volatile u32*)(q + 64); }
    }
    if (U != STORE) {
#pragma unroll
        for (int i = 0; i < EACH; ++i) { const bool b = x[i] == a.old || y[i] == a.old; old += b; odd += !b && (x[i] != a.round || y[i] != a.round); }
    }
    const int all = __any_sync(~0u, old + odd + a.zero > 100);                        // 0, but waits for every lane's values
    if (me == 0) {
        if (!finished(a)) add(&a.rec->still, 1 + all);
        add(&a.rec->early, early); add(&a.rec->waited, took); add(&a.rec->few, reduced != a.reduced);
    }
    add(&a.rec->lines, EACH); add(&a.rec->old, old); add(&a.rec->odd, odd);
}
#define K3(w, u) extern "C" __global__ void k3_##w##_##u(Args a) { if (!a.dry) last<w, u>(a); }
K3(WAIT, LD) K3(WAIT, COPY) K3(WAIT, STORE) K3(NOWAIT, LD) K3(NOWAIT, COPY) K3(NOWAIT, STORE) K3(POLL, LD)

// Before K1, if asked: keeps the stream busy while the host queues the rest.
extern "C" __global__ void k0(Args a) { if (!a.dry) spin(a.limit); }
// After the stream has ended: the rows K3 stored that hold K1's value.
extern "C" __global__ void check(Args a) {
    if (a.dry) return;
    u32 lost = 0; const u32 g = blockIdx.x * blockDim.x + threadIdx.x;
    for (int i = 0; i < EACH; ++i) lost += ldWeak(a.rows + ((u64)g * EACH + i) * LINE) != (a.round | LATER) || ldWeak(a.rows + ((u64)g * EACH + i) * LINE + 64) != (a.round | LATER);
    add(&a.rec->lost, lost);
}
