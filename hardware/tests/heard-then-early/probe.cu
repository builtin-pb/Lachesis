// One stream of GPU 0: K1, W, K2. K1 hears, by a .sys flag, that P on GPU 1 has stored its rows, and passes nothing on. W starts
// after K1 and stores rows of its own. K2 may start before W has ended, waits (griddepcontrol.wait) and reads both sets of rows.
// B, in another stream of GPU 0, keeps P's rows in every L1 as they were before P's stores and says until when it still reads them so.
// Round r writes r over r - 1. A kernel's extra steps are bits of its `how`, so the same machine code runs with and without them.
#include <cstdint>
typedef uint32_t u32; typedef uint64_t u64;

struct Args {
    char *rows, *mine, *flag, *gate;  // P's rows, W's rows, P's flag, where the first readers say they have read
    char *flood, *mark, *out;         // other lines beside the rows; how far the stream is; results
    u32 round, heard, met, done;      // the value written; the flag's value once P is done; the gate's once all have read; K2's count once it is done
    u32 lever, stores, how, seed, zero, dry;
};
struct Out { u64 lines, heardOld, ownOld, odd, early, timeouts, cycles, sm, phase[6][2]; };

enum { LANES = 32, EACH = 8, LINE = 128, LINES = 256 * LANES * EACH, LIMIT = 200000000 };  // 256 lines for each of up to 256 SMs
enum How { PRIME = 1, TELL = 2, HEAR = 4, HEARACQ = 8, RELAXED = 16, PRIMEOWN = 32 };  // read P's rows weakly; say so; poll the flag, relaxed or acquiring; P: a relaxed flag; read W's rows weakly
enum Trigger { NEVER, EARLY, LAST };                                    // griddepcontrol.launch_dependents: not at all, before W's stores, after them
enum Read { LD, COPY, ATOM };
enum Phase { TOLD, WSTART, BOTH, KSTART, KREAD, DONE };                 // what B has seen: P's flag, W running, both; K2 on its SM before its wait, and after its reads; all of K2 done
extern __shared__ __align__(128) char dyn[];

#define G(p) "l"(__cvta_generic_to_global(p))
__device__ __forceinline__ void stWeak(void* p, u32 v) { asm volatile("st.global.u32 [%0], %1;" :: G(p), "r"(v) : "memory"); }
__device__ __forceinline__ void stRlx(void* p, u32 v) { asm volatile("st.relaxed.sys.global.u32 [%0], %1;" :: G(p), "r"(v) : "memory"); }
__device__ __forceinline__ u32 ldWeak(void* p) { u32 v; asm volatile("ld.global.u32 %0, [%1];" : "=r"(v) : G(p) : "memory"); return v; }
__device__ __forceinline__ u32 ldRlx(void* p) { u32 v; asm volatile("ld.relaxed.sys.global.u32 %0, [%1];" : "=r"(v) : G(p) : "memory"); return v; }
__device__ __forceinline__ u32 ldAcq(void* p) { u32 v; asm volatile("ld.acquire.sys.global.u32 %0, [%1];" : "=r"(v) : G(p) : "memory"); return v; }
__device__ __forceinline__ void redRlx(void* p, u32 v) { asm volatile("red.relaxed.sys.global.add.u32 [%0], %1;" :: G(p), "r"(v) : "memory"); }
__device__ __forceinline__ u32 atomAdd(void* p, u32 v) { u32 o; asm volatile("atom.relaxed.sys.global.add.u32 %0, [%1], %2;" : "=r"(o) : G(p), "r"(v) : "memory"); return o; }
__device__ __forceinline__ void trigger() { asm volatile("griddepcontrol.launch_dependents;" ::: "memory"); }
__device__ __forceinline__ void prerequisites() { asm volatile("griddepcontrol.wait;" ::: "memory"); }
__device__ __forceinline__ u32 sm() { u32 v; asm volatile("mov.u32 %0, %%smid;" : "=r"(v)); return v & 255; }
__device__ __forceinline__ u32 mix(u32 x) { x ^= x >> 16; x *= 0x7feb352du; x ^= x >> 15; x *= 0x846ca68bu; return x ^ (x >> 16); }
__device__ __forceinline__ bool until(void* p, u32 v, bool acq) {
    const u64 t = clock64();
    while ((acq ? ldAcq(p) : ldRlx(p)) != v) if (clock64() - t > LIMIT) return false;
    return true;
}
__device__ __forceinline__ char* line(char* rows, u32 i) { return rows + (sm() * LANES * EACH + i * LANES + threadIdx.x) * LINE; }  // a lane's lines, those of its SM

// Two words of each of a lane's lines, weakly; how many lines are still old.
__device__ __forceinline__ u32 look(char* rows, u32 old) {
    u32 x[EACH], y[EACH], n = 0;
#pragma unroll
    for (int i = 0; i < EACH; ++i) { x[i] = ldWeak(line(rows, i)); y[i] = ldWeak(line(rows, i) + 64); }
#pragma unroll
    for (int i = 0; i < EACH; ++i) n += x[i] == old || y[i] == old;
    return n;
}

// The steps a kernel of GPU 0 may take before its own work, the first warp only: read P's rows, say so, wait for P's flag.
__device__ __forceinline__ void steps(const Args& a, Out* o) {
    u32 old = 0;
    if (a.how & PRIME) { old = look(a.rows, a.round - 1); o->early += old; }
    if (a.how & PRIMEOWN) { old = look(a.mine, a.round - 1); o->early += old; }
    const int all = __any_sync(~0u, old + a.zero > 100);                     // 0, but waits for every lane's values
    if (threadIdx.x == 0) {
        if (a.how & TELL) redRlx(a.gate, 1 + all);
        if (a.how & (HEAR | HEARACQ)) if (!until(a.flag, a.heard, a.how & HEARACQ)) ++o->timeouts;
    }
    __syncwarp();
}

// P and W: stores beside the rows (lever 1: to lines all over; 2: reductions onto four lines; 8: onto another word of one of the
// rows), then the rows, scattered over the grid's threads.
__device__ __forceinline__ void write(const Args& a, char* rows) {
    const u32 n = gridDim.x * blockDim.x, g = blockIdx.x * blockDim.x + threadIdx.x; u32 x = mix(g + a.seed);
    for (u32 i = 0; i < a.stores; ++i) {
        if (a.lever & 1) { x = x * 1664525 + 1013904223; stWeak(a.flood + (x >> 11) * LINE, x); }
        if (a.lever & 10) asm volatile("red.relaxed.gpu.global.add.u32 [%0], 1;" :: G(a.lever & 8 ? rows + (mix(a.round) & (LINES - 1)) * LINE + 32 : a.flood + (i & 3) * LINE) : "memory");
    }
    for (u32 k = g; k < LINES; k += n) { char* d = rows + ((k * 40503u) & (LINES - 1)) * LINE; stWeak(d, a.round); stWeak(d + 64, a.round); }
}
extern "C" __global__ void p(Args a) {
    if (a.dry) return;
    if (threadIdx.x == 0) until(a.gate, a.met, false);
    __syncthreads();
    write(a, a.rows);
    __syncthreads();                                                         // every thread's stores before the flag
    if (threadIdx.x) return;
    if (a.how & RELAXED) redRlx(a.flag, 1); else asm volatile("red.release.sys.global.add.u32 [%0], 1;" :: G(a.flag) : "memory");
}

// K1: CTA 0 hears; the others only leave the old rows in their L1s.
extern "C" __global__ void h(Args a) {
    if (a.dry) return;
    if (blockIdx.x) a.how &= ~(HEAR | HEARACQ);
    steps(a, (Out*)a.out + blockIdx.x * LANES + threadIdx.x);
}

template <Trigger T> __device__ __forceinline__ void writer(Args& a) {
    if (blockIdx.x == 0 && threadIdx.x == 0) stRlx(a.mark + 256 * LINE, a.round);
    if (threadIdx.x < LANES) steps(a, (Out*)a.out + blockIdx.x * LANES + threadIdx.x);
    __syncthreads();
    if (T == EARLY) trigger();
    write(a, a.mine);
    if (T == LAST) trigger();
}
#define W(t) extern "C" __global__ void w_##t(Args a) { if (!a.dry) writer<t>(a); }
W(NEVER) W(EARLY) W(LAST)

template <bool WAIT, Read R> __device__ __forceinline__ void reader(const Args& a) {
    Out* o = (Out*)a.out + blockIdx.x * LANES + threadIdx.x; const u32 me = threadIdx.x, old = a.round - 1;
    char *mark = a.mark + sm() * LINE, *dst = dyn + 128; u64* bar = (u64*)dyn; const u32 m = (u32)__cvta_generic_to_shared(bar);
    if (R == COPY && me == 0) {
        asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(m) : "memory");
        asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
    }
    if (me == 0) stRlx(mark, a.round * 2);
    __syncwarp();
    steps(a, o);
    const u64 t = clock64();
    if (WAIT) prerequisites();
    const u32 took = (u32)(clock64() - t);
    u32 x[2][EACH], y[2][EACH]; char* rows[2] = {a.rows, a.mine};
    if (R == COPY) {
        if (me == 0) {
            asm volatile("fence.proxy.async.global;" ::: "memory");
#pragma unroll
            for (int s = 0; s < 2; ++s)
                asm volatile("cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes.L2::cache_hint [%0], [%1], %2, [%3], %4;"
                    :: "r"((u32)__cvta_generic_to_shared(dst + s * LANES * EACH * LINE)), G(line(rows[s], 0)), "r"((u32)LANES * EACH * LINE), "r"(m), "l"(1364590687093260288ull) : "memory");
            asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _, [%0], %1;" :: "r"(m), "r"((u32)2 * LANES * EACH * LINE) : "memory");
        }
        u32 done = 0;
        while (!done) asm volatile("{ .reg .pred p; mbarrier.try_wait.parity.shared::cta.b64 p, [%1], 0; selp.u32 %0, 1, 0, p; }" : "=r"(done) : "r"(m) : "memory");
    }
#pragma unroll
    for (int s = 0; s < 2; ++s)
#pragma unroll
        for (int i = 0; i < EACH; ++i) {
            char* q = R == COPY ? dst + ((s * EACH + i) * LANES + me) * LINE : line(rows[s], i);
            if (R == LD) { x[s][i] = ldWeak(q); y[s][i] = ldWeak(q + 64); }
            if (R == ATOM) { x[s][i] = atomAdd(q, a.zero); y[s][i] = atomAdd(q + 64, a.zero); }
            if (R == COPY) { x[s][i] = *(volatile u32*)q; y[s][i] = *(volatile u32*)(q + 64); }
        }
    u32 stale[2] = {0, 0}, odd = 0;
#pragma unroll
    for (int s = 0; s < 2; ++s)
#pragma unroll
        for (int i = 0; i < EACH; ++i) { const bool b = x[s][i] == old || y[s][i] == old; stale[s] += b; odd += !b && (x[s][i] != a.round || y[s][i] != a.round); }
    __syncwarp();
    const int all = __any_sync(~0u, stale[0] + stale[1] + odd + a.zero > 100);
    if (me == 0) { stRlx(mark, a.round * 2 + 1 + all); redRlx(a.mark + 257 * LINE, 1); }
    o->lines += EACH; o->heardOld += stale[0]; o->ownOld += stale[1]; o->odd += odd; o->cycles += took; o->sm = sm();
}
#define K(n, wait, r) extern "C" __global__ void n(Args a) { if (!a.dry) reader<wait, r>(a); }
K(k_WAIT_LD, true, LD) K(k_WAIT_COPY, true, COPY) K(k_WAIT_ATOM, true, ATOM) K(k_NOWAIT_LD, false, LD) K(k_NOWAIT_COPY, false, COPY) K(k_NOWAIT_ATOM, false, ATOM)

// B: reads its SM's lines again and again; at the first look begun after each phase was seen, counts the lines looked at and those still old.
extern "C" __global__ void b(Args a) {
    if (a.dry) return;
    Out* o = (Out*)a.out + blockIdx.x * LANES + threadIdx.x; int last = -1; const u64 t = clock64();
    steps(a, o);
    char* mark = a.mark + sm() * LINE;
    while (last != DONE) {
        int now = -1;
        if (threadIdx.x == 0) {
            const u32 k = ldRlx(mark);
            now = ldRlx(a.mark + 257 * LINE) == a.done ? DONE : k == a.round * 2 + 1 ? KREAD : k == a.round * 2 ? KSTART : -1;
            if (now < 0) { const bool w = ldRlx(a.mark + 256 * LINE) == a.round, p = ldRlx(a.flag) == a.heard; now = w && p ? BOTH : w ? WSTART : p ? TOLD : -1; }
            if (clock64() - t > LIMIT) { ++o->timeouts; now = DONE; }
        }
        now = __shfl_sync(~0u, now, 0);
        const u32 old = look(a.rows, a.round - 1);
        if (now != last) { o->phase[now][0] += EACH; o->phase[now][1] += old; last = now; }
    }
}
