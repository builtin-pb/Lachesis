// A tensor map kept in global memory and edited again and again between tile copies. In step k a warp issues N copies through the
// map as edit k left it, waits or not, and the map is edited for step k + 1. Every edit names another tensor, and the words of a
// copied tile say which: a load's words are their own addresses, a store's rows are looked for where each edit would put them.
// So each copy tells the edit it read: its own (fresh), an earlier one (stale: the new map was not there yet) or a later one
// (ahead: the edit overtook the copy).
#include <cstdint>
struct alignas(64) __nv_bulk_map { unsigned long long opaque[16]; };
typedef uint32_t u32; typedef uint64_t u64;

enum { STEPS = 4, COLS = 32, LIMIT = 400000000, REGIONS = 128, REGION = 131072, SLOTS = 4, BULK = 8192, TILES = 131072 };  // at most 128 edits a launch, each with a region of its own
enum Op { LOAD, STORE };
enum Order { ISSUED, DONE, READ, GROUP };  // before the edit: nothing; the copies' completion seen (mbarrier; a store: wait_group 0); commit_group and wait_group.read 0; and wait_group 0
enum Fence { NONE, RELEASE, ACQUIRE, BOTH };   // the tensormap proxy's fences around the edit
enum Who { SELF, WARP, PEER };             // who edits: the lane that copies, a lane of another warp, a thread of another CTA (another SM)
enum Form { INPLACE, FUSED };              // tensormap.replace on the global map; on a copy in shared memory, then tensormap.cp_fenceproxy
enum Fields { ADDRESS = 1, DIM = 4, ALL = 7 };  // one field, or production's ten edits
enum Noise { RENEW = 1, TRAFFIC = 2, PREFETCH = 4, ALTERNATE = 8 };  // warp 2: acquires of the same maps; warp 3: loads and stores all over; prefetch.tensormap after the acquire, as production; no copies in odd steps, so that with PREFETCH an edit follows a bare prefetch

struct Args {
    char *words, *stores, *slots, *flags, *noise, *out;  // loads' source, stores' destination, the maps, the peers' hand-offs, other lines, results
    u32 trials, copies, maps, ahead, gap, seed, how, dry;
};
struct Out { u64 copies, fresh, stale, ahead, mixed, torn, split, timeouts, waited, trials, sm; };

struct Shared {
    __align__(128) char tile[TILES];
    __align__(128) char map[SLOTS][128];
    __align__(128) char bulk[BULK];
    __align__(8) u64 bar[STEPS]; u64 bulkBar;
    volatile u32 over;
};
extern __shared__ __align__(128) char dyn[];

#define G(p) "l"((u64)(p))
#define S(p) "r"((u32)__cvta_generic_to_shared(p))
#define ASM(...) asm volatile(__VA_ARGS__ : "memory")
__device__ __forceinline__ u32 mix(u32 x) { x ^= x >> 16; x *= 0x7feb352du; x ^= x >> 15; x *= 0x846ca68bu; return x ^ (x >> 16); }
__device__ __forceinline__ u32 ldGlobal(const void* p) { u32 v; asm volatile("ld.relaxed.gpu.global.u32 %0, [%1];" : "=r"(v) : G(p) : "memory"); return v; }
__device__ __forceinline__ u32 ldShared(const void* p) { u32 v; asm volatile("ld.shared.u32 %0, [%1];" : "=r"(v) : S(p) : "memory"); return v; }
__device__ __forceinline__ void warps2() { ASM("barrier.cta.sync.aligned 1, 64;" ::); }

// Edit k's tensor: region k of the CTA's 128, rows 128, 192 or 256 bytes apart, a half, three quarters or all of a tile's in bounds
// (the others: zeros in a load, dropped by a store), a plane for each copy. F: the fields the edits change.
__device__ __forceinline__ u32 strideOf(int f, u32 k) { return f & 2 ? 128 + 64 * (k % 3) : 128; }
template <int R> __device__ __forceinline__ u32 rowsOf(int f, u32 k) { return f & 4 ? R / 4 * (2 + k % 3) : R; }
template <int R> struct Tile { enum { BYTES = R * COLS * 4, PLANE = R * 256, COPIES = TILES / STEPS / BYTES, PLANES = REGION / PLANE };
    __device__ static u32 plane(u32 k, u32 j) { return k % 2 * PLANES / 2 + j; }   // a step's planes are not the next's, so a copy gone ahead is not covered
};

#define REPLACE(field, ss, type, args, ...) ASM("tensormap.replace.tile." field "." ss ".b1024." type " [%0], " args ";" :: __VA_ARGS__)
#define EDITS(ss, at) do { \
    if (W & 1) REPLACE("global_address", ss, "b64", "%1", at, "l"((u64)base)); \
    if (W == ALL) REPLACE("global_dim", ss, "b32", "0, %1", at, "r"(COLS)); \
    if (W & 4) REPLACE("global_dim", ss, "b32", "1, %1", at, "r"(rowsOf<R>(F, k))); \
    if (W & 2) REPLACE("global_stride", ss, "b64", "0, %1", at, "l"((u64)strideOf(F, k))); \
    if (W == ALL) { \
        REPLACE("global_dim", ss, "b32", "2, %1", at, "r"((u32)Tile<R>::PLANES)); REPLACE("global_stride", ss, "b64", "1, %1", at, "l"((u64)Tile<R>::PLANE)); \
        REPLACE("global_dim", ss, "b32", "3, %1", at, "r"(1)); REPLACE("global_stride", ss, "b64", "2, %1", at, "l"((u64)0)); \
        REPLACE("global_dim", ss, "b32", "4, %1", at, "r"(1)); REPLACE("global_stride", ss, "b64", "3, %1", at, "l"((u64)0)); \
    } } while (0)

// The warp makes the maps edit k's: as CuTe's TensorMapManager and CUTLASS's grouped GEMM do, less the wait before it.
// W: the fields written, all at first.
template <int R, int W, int F, int FEN, int FORM> __device__ __forceinline__ void edit(const Args& a, Shared* s, char* slots, char* base, u32 k) {
    __syncwarp();
    if (threadIdx.x % 32 == 0) for (u32 m = 0; m < a.maps; ++m) { if (FORM == INPLACE) EDITS("global", G(slots + m * 128)); else EDITS("shared::cta", S(s->map[m])); }
    __syncwarp();
    if (FORM == INPLACE) { if (FEN & RELEASE) ASM("fence.proxy.tensormap::generic.release.gpu;" ::); }
    else for (u32 m = 0; m < a.maps; ++m) ASM("tensormap.cp_fenceproxy.global.shared::cta.tensormap::generic.release.gpu.sync.aligned [%0], [%1], 128;" :: G(slots + m * 128), S(s->map[m]));
}
__device__ __forceinline__ u32 issues(const Args& a, u32 k) { return a.how & ALTERNATE && k % 2 ? 0 : a.copies; }   // step k's copies
template <int FEN> __device__ __forceinline__ void acquire(const Args& a, char* slots) {
    if (FEN & ACQUIRE) for (u32 m = 0; m < a.maps; ++m) {
        ASM("fence.proxy.tensormap::generic.acquire.gpu [%0], 128;" :: G(slots + m * 128));
        if (a.how & PREFETCH) ASM("prefetch.tensormap [%0];" :: G(slots + m * 128));
    }
}
__device__ __forceinline__ bool phase(u64* bar, u32 parity) {
    const u64 t = clock64();
    for (;;) {
        u32 ok; asm volatile("{ .reg .pred p; mbarrier.try_wait.parity.shared::cta.b64 p, [%1], %2; selp.u32 %0, 1, 0, p; }" : "=r"(ok) : S(bar), "r"(parity) : "memory");
        if (ok) return true;
        if (clock64() - t > LIMIT) return false;
    }
}
__device__ __forceinline__ bool hear(char* flag, u32 v) {
    const u64 t = clock64();
    for (;;) { u32 x; asm volatile("ld.acquire.gpu.global.u32 %0, [%1];" : "=r"(x) : G(flag) : "memory"); if ((int)(x - v) >= 0) return true; if (clock64() - t > LIMIT) return false; }
}
__device__ __forceinline__ void tell(char* flag, u32 v, bool release) { if (release) ASM("st.release.gpu.global.u32 [%0], %1;" :: G(flag), "r"(v)); else ASM("st.relaxed.gpu.global.u32 [%0], %1;" :: G(flag), "r"(v)); }

template <int OP> __device__ __forceinline__ void copy(char* tile, char* slot, u32 plane, u64* bar) {
    if (OP == LOAD) ASM("cp.async.bulk.tensor.3d.shared::cta.global.tile.mbarrier::complete_tx::bytes [%0], [%1, {%2, %2, %3}], [%4];" :: S(tile), G(slot), "r"(0), "r"(plane), S(bar));
    else ASM("cp.async.bulk.tensor.3d.global.shared::cta.tile.bulk_group [%1, {%2, %2, %3}], [%0];" :: S(tile), G(slot), "r"(0), "r"(plane));
}
__device__ __forceinline__ u32 tag(u32 k, u32 j, u32 row, u32 lane) { return ((k * 64 + j) * 64 + row) * COLS + lane + 1; }

// Which edit a copy of step k read, from the tile it moved: 0 its own, 1 an earlier one, 2 a later one, 3 fields of several.
template <int F> __device__ __forceinline__ u32 judge(u32 k, int region, int stride, int rows) {
    const int d = F & 1 ? region - (int)k : ((F & 4 ? rows : stride) - (int)(k % 3) + 4) % 3 - 1;   // later by d
    const int third = (int)((k + d + REGIONS * 3) % 3);
    if ((F & 2 && stride != third) || (F & 4 && rows != third)) return 3;
    return d == 0 ? 0 : d < 0 ? 1 : 2;
}
// 4: no one tile. 5: a store whose rows went by several edits.
template <int OP, int R, int F> __device__ __forceinline__ u32 which(const Args& a, Shared* s, u32 k, u32 j) {
    typedef Tile<R> T; const u32 lane = threadIdx.x % 32, id = blockIdx.x; int region = 0, stride = 0, rows = 0, same; bool ok = true;
    if (OP == LOAD) {
        auto word = [&](u32 r) { return ldShared(s->tile + (k % STEPS * T::COPIES + j) * T::BYTES + (r * COLS + lane) * 4); };
        const u32 w0 = word(0), w1 = word(1), first = (w0 - 1 - lane) * 4 - id * REGIONS * REGION - T::plane(k, j) * T::PLANE, apart = (w1 - w0) * 4;
        region = first / REGION; stride = (apart - 128) / 64; rows = word(R - 1) ? 2 : word(R / 2) ? 1 : 0;
        ok = first % REGION == 0 && region < REGIONS && apart % 64 == 0 && apart >= 128 && apart <= 256;
        for (u32 r = 2; r < R; ++r) ok &= word(r) == (r < R / 4 * (2 + rows) ? w0 + r * apart / 4 : 0);
        __match_all_sync(~0u, (u32)(ok << 20 | region << 8 | stride << 4 | rows), &same);
        return same && ok ? judge<F>(k, region, stride, rows) : 4;
    }
    auto at = [&](u32 c, u32 d, u32 r, u32 col) { return a.stores + ((u64)id * REGIONS + c) * REGION + T::plane(k, j) * T::PLANE + r * (128 + 64 * d) + col * 4; };
    region = F & 1 ? k : 0; stride = F & 2 ? k % 3 : 0; u32 many = 0;
    for (int pass = 0; pass < 2; ++pass) {                                   // its own edit's place first
        if (pass) {                                                          // then every edit's: where is the first row, where the second, where the last that must be there?
            int found[3];
            for (int r = 0; r < 3; ++r) {
                const u32 row = r < 2 ? r : R / 2 - 1; int hit = -1;
                for (u32 e = lane; e < REGIONS * 3; e += 32) if ((row || e % 3 == 0) && ldGlobal(at(e / 3, e % 3, row, 0)) == tag(k, j, row, 0)) hit = e;
                const u32 lanes = __ballot_sync(~0u, hit >= 0); found[r] = lanes ? __shfl_sync(~0u, hit, __ffs(lanes) - 1) : -1;
            }
            many = found[0] >= 0 && found[1] >= 0 && found[2] >= 0 && (found[0] / 3 != found[1] / 3 || (R > 4 && found[2] != found[1]));
            if (found[1] < 0) return 4;
            region = found[1] / 3; stride = found[1] % 3;
        }
        u32 n = 0, order = 1;                                                // the rows there, and that they are the first n
        for (u32 r = 0; r < R; ++r) { const bool here = ldGlobal(at(region, stride, r, lane)) == tag(k, j, r, lane); order &= !here || n == r; n += here; }
        rows = (int)n / (R / 4) - 2; __match_all_sync(~0u, order << 8 | n, &same);
        ok = same && order && n % (R / 4) == 0 && rows >= 0;
        const u32 code = ok ? judge<F>(k, region, stride, rows) : 4;
        if (code == 0 || (pass && code < 4)) return code;
    }
    return many ? 5 : 4;
}

// The noise of warps 2 and 3, until the warp that copies is done.
__device__ __forceinline__ void noise(const Args& a, Shared* s, char* slots) {
    u32 x = mix(a.seed + blockIdx.x * 128 + threadIdx.x), sum = 0;
    const bool renew = threadIdx.x / 32 == 2;
    if (!(a.how & (renew ? RENEW : TRAFFIC))) return;
    while (!s->over) {
        if (renew) { if (threadIdx.x % 32 == 0) for (u32 m = 0; m < a.maps; ++m) ASM("fence.proxy.tensormap::generic.acquire.gpu [%0], 128;" :: G(slots + m * 128)); }
        else for (int i = 0; i < 8; ++i) { x = x * 1664525 + 1013904223; char* p = a.noise + (x >> 9) * 128ull % (1ull << 28); if (i & 1) *(volatile u32*)p = x; else sum += *(volatile u32*)p; }
    }
    if (sum == 0x5a5a5a5b) s->map[0][0] = 1;
}

template <int OP, int R, int ORD, int FEN, int WHO, int FORM, int F> __device__ __forceinline__ void run(const Args& a, const __nv_bulk_map& map) {
    if (a.dry) return;
    typedef Tile<R> T; Shared* s = (Shared*)dyn; const u32 warp = threadIdx.x / 32, lane = threadIdx.x % 32, id = blockIdx.x;
    if (WHO == PEER && (id ^ 1) >= gridDim.x) return;
    const bool copies = WHO != PEER || id % 2 == 0;                          // of a pair the even CTA copies, the odd one edits its maps
    const u32 loader = WHO == PEER ? id & ~1u : id;
    char *slots = a.slots + loader * SLOTS * 128, *flags = a.flags + loader * 128, *bases = OP == LOAD ? a.words : a.stores;
    auto base = [&](u32 k) { return bases + ((u64)loader * REGIONS + (F & 1 ? k % REGIONS : 0)) * REGION; };
    if (threadIdx.x == 0) {                                                  // the maps as edit 0 leaves them, from the parameter
        s->over = 0;
        for (int i = 0; i < STEPS; ++i) ASM("mbarrier.init.shared::cta.b64 [%0], 1;" :: S(&s->bar[i]));
        ASM("mbarrier.init.shared::cta.b64 [%0], 1;" :: S(&s->bulkBar));
        for (u32 m = 0; m < a.maps; ++m) for (int i = 0; i < 16; ++i) { const u64 w = ((const u64*)&map)[i]; if (copies) ((u64*)(slots + m * 128))[i] = w; ((u64*)s->map[m])[i] = w; }
    }
    __syncthreads();
    if (warp == 0) { const u32 k = 0; edit<R, ALL, F, BOTH, FUSED>(a, s, copies ? slots : a.slots + id * SLOTS * 128, base(k), 0); acquire<BOTH>(a, slots); }
    __syncthreads();
    if (warp >= 2) { noise(a, s, slots); return; }
    u32 count[6] = {}, timeouts = 0; u64 waited = 0;
    if (WHO == WARP ? warp == 1 : WHO == PEER && !copies && warp == 0) {     // another warp, or another CTA's, edits
        for (u32 k = 0; k < a.trials * STEPS && !timeouts; ++k) {
            if (WHO == WARP) { warps2(); if (OP == LOAD && ORD == DONE && lane == 0 && issues(a, k)) timeouts += !phase(&s->bar[k % STEPS], k / STEPS & 1); }
            else { if (lane == 0) timeouts += !hear(flags, k + 1); __syncwarp(); }
            edit<R, F, F, FEN, FORM>(a, s, slots, base(k + 1), k + 1);
            if (WHO == WARP) warps2(); else if (lane == 0) tell(flags + 64, k + 1, true);
            timeouts = __any_sync(~0u, timeouts);
        }
    } else if (warp == 0 && copies) {
        for (u32 t = 0; t < a.trials && !timeouts; ++t) {
            if (OP == STORE) { for (u32 i = 0; i < STEPS; ++i) for (u32 j = 0; j < a.copies; ++j) for (u32 r = 0; r < R; ++r) *(volatile u32*)(s->tile + (i * T::COPIES + j) * T::BYTES + (r * COLS + lane) * 4) = tag(t * STEPS + i, j, r, lane); __syncwarp(); ASM("fence.proxy.async;" ::); }
            if (lane == 0 && a.ahead) ASM("mbarrier.arrive.expect_tx.shared::cta.b64 _, [%0], %1;" :: S(&s->bulkBar), "r"(a.ahead * STEPS * BULK));
            __syncwarp();
#pragma unroll 1
            for (u32 i = 0; i < STEPS; ++i) {
                const u32 k = t * STEPS + i; u64 t0 = clock64();
                if (lane == 0) {
                    for (u32 n = 0; n < a.ahead; ++n) ASM("cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [%0], [%1], 8192, [%2];" :: S(s->bulk), G(a.noise + (mix(a.seed + k * 64 + n + id * 65537) & 32767) * 8192ull), S(&s->bulkBar));
                    if (OP == LOAD && issues(a, k)) ASM("mbarrier.arrive.expect_tx.shared::cta.b64 _, [%0], %1;" :: S(&s->bar[i]), "r"(a.copies * T::BYTES));
#pragma unroll 1
                    for (u32 j = 0; j < issues(a, k); ++j) copy<OP>(s->tile + (i * T::COPIES + j) * T::BYTES, slots + j % a.maps * 128, T::plane(k, j), &s->bar[i]);
                    if (ORD == DONE && OP == LOAD && WHO != WARP && issues(a, k)) timeouts += !phase(&s->bar[i], t & 1);
                    if (OP == STORE || ORD == READ || ORD == GROUP) ASM("cp.async.bulk.commit_group;" ::);
                    if (ORD == READ) ASM("cp.async.bulk.wait_group.read 0;" ::);
                    if (ORD == GROUP || (OP == STORE && ORD == DONE)) ASM("cp.async.bulk.wait_group 0;" ::);
                    waited += clock64() - t0;
                    if (a.gap) { t0 = clock64(); while (clock64() - t0 < a.gap) ; }
                }
                if (WHO == SELF) edit<R, F, F, FEN, FORM>(a, s, slots, base(k + 1), k + 1);
                else if (WHO == WARP) { warps2(); warps2(); }                // the copies are issued; the maps are edited
                else { __syncwarp(); if (lane == 0) { tell(flags, k + 1, ORD != ISSUED); timeouts += !hear(flags + 64, k + 1); } __syncwarp(); }
                acquire<FEN>(a, slots);
            }
            if (OP == STORE) { if (lane == 0) ASM("cp.async.bulk.wait_group 0;" ::); }
            else if (lane == 0) for (int i = 0; i < STEPS; ++i) if (issues(a, i)) timeouts += !phase(&s->bar[i], t & 1);
            if (lane == 0 && a.ahead) timeouts += !phase(&s->bulkBar, t & 1);
            __syncwarp(); ASM("fence.acq_rel.gpu;" ::);
            timeouts = __any_sync(~0u, timeouts); if (timeouts) break;
            for (u32 i = 0; i < STEPS; ++i) for (u32 j = 0; j < issues(a, i); ++j) ++count[which<OP, R, F>(a, s, t * STEPS + i, j)];
        }
        if (lane == 0) {
            Out* o = (Out*)a.out + id; u32 v; asm volatile("mov.u32 %0, %%smid;" : "=r"(v)); o->sm = v; o->trials += a.trials;
            for (u32 c : count) o->copies += c; o->fresh += count[0]; o->stale += count[1]; o->ahead += count[2]; o->mixed += count[3]; o->torn += count[4]; o->split += count[5]; o->waited += waited;
        }
    }
    __syncwarp();
    if (lane == 0) { if (timeouts) ((Out*)a.out + id)->timeouts += timeouts; if (warp == 0) { s->over = 1; } }
}

#define K(name, ...) extern "C" __global__ void name(Args a, const __grid_constant__ __nv_bulk_map map) { run<__VA_ARGS__>(a, map); }
#include "arms.inc"
