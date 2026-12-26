// T1476 peer-engine-cta-wait (ours), grown from T1475's harness: a peer CTA's asynchronous copy delivers a tile into
// this CTA's shared memory and completes on this CTA's barrier; this CTA waits with a .cta-scoped wait and reads the tile
// with its own engines (a cta_group::1 tcgen05.mma, a bulk store) or ordinary loads, no proxy fence. Is a byte ever stale?
//
// Cluster of two CTAs, one per SM (dynamic shared memory). Rank 0 (issuer) delivers tile it (value v(it) = it % 4 + 1 in
// both f16 halves of every word) into rank 1's tile and rank 1's full barrier; rank 1 arms full (expect_tx), waits, reads,
// then hands the buffer back on rank 0's free barrier (arrive.release.cluster, waited .acquire.cluster).
// Ranks 0 and 1 are the two-CTA cluster default; with cluster size K (argument 9) rank r issues to rank r ^ (K - 1) for
// r < K/2 (the mirror rank K - 1 - r), every CTA in a pair, and each line reports the pairs sharing smid >> 1 and the pairs' smid gaps.
// Template axes:
//   C copy:  0 g  cp.async.bulk.shared::cluster.global (source: a fresh 64 KiB tile of a 268 MB pool per iteration)
//            1 s  cp.async.bulk.shared::cluster.shared::cta (source: rank 0's own tile, filled by its warp, proxy-fenced)
//            2 t  cp.async.bulk.tensor.2d.shared::cluster.global (same pool, 2D u32 map, box S bytes)
//            3 m  cp.async.bulk.shared::cluster.global.multicast::cluster, mask 0b11 (rank 0 receives too, own barrier)
//            4 r  cp.reduce.async.bulk.shared::cluster.shared::cta...add.u32 from rank 0's own tile, filled by its warp
//                 with wval(v) - wval(vold) per word (mod 2^32) and proxy-fenced, so rank 1's tile steps from the old
//                 value to the new one (not in the default plan: select it with copies "r")
//            5 w  t's copy with 128-byte swizzle (c70's TMA form): the pool viewed as 128-byte rows, box {32, rows}, at
//                 most 256 rows (32 KiB) per box, so 64 KiB tiles take two boxes, both completing on full (copies "w")
//   W wait:  0 def  mbarrier.try_wait.parity.shared::cta.b64 loop (no .sem/.scope)
//            1 acq  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 loop
//            2 rlx  mbarrier.try_wait.parity.relaxed.cta.shared::cta.b64 loop, then fence.acquire.cta
//            3 hnt  the kernels' spelling (CUTLASS's ClusterBarrier::wait, c70:674-682, fa4): try_wait.parity.shared::cta.b64
//                   with suspend-time hint 10000000, @P bra DONE; bra LAB_WAIT
//   R reader (each reads the tile tail first):
//            0 ld   warp 0's ld.volatile.shared of every word, each lane from the end down; lane 0 also reads the
//                   negative words (below) first
//            1 mma  warp 0 lane 0: tcgen05.fence::after_thread_sync (c70's shape), then one tcgen05.mma.cta_group::1
//                   .kind::f16 (M128 N16 K16) per 4 KiB chunk of the tile as A, last chunk first, B = ones, accumulating;
//                   commit to a local barrier; warps 0-3 tcgen05.ld row m and compare with v * (elements of row m copied)
//            2 bst  warp 0 lane 0: cp.async.bulk.global.shared::cta.bulk_group of the tile in 4 KiB pieces, last first,
//                   commit, wait_group 0; then the warp reads the global copy (ld.global.cg)
// Runtime: S bytes (16 .. 65536); flood 0 none, 1 rank 1's warp 4 keeps 16 KiB bulk copies from global into its own
// shared memory in flight (two barriers of four copies, one half reissued while the other lands: T1054's lever), 2 that
// and rank 0's warp 1 streaming weak st.shared::cluster.v4 stores into an 8 KiB region of rank 1 (the cluster network
// the peer copy uses). Mode 0 question; mode 1 calibration: the issuer sends a relaxed remote arrive to rank 1's iss
// barrier right after issuing the copy (dly >= 0) or -dly cycles before issuing it (dly < 0), and rank 1 runs the same
// wait loop on iss instead of full, spins dly cycles (dly > 0), reads, and only then waits on full, recording the cycles
// from its read's start to full's completion (gap; its floor is the reader's own issue time). Mode 2 negative (ld
// rows): before the copy the issuer stores it+1 with a weak st.shared::cluster to a word of rank 1 and a weak st.global
// to a word rank 1 read (L1-allocating ld.global.ca) before its wait; rank 1 reads both right after the wait, then the
// tile. PTX orders neither store behind the copy's completion. Mode 3 poll (mma, bst rows; diagnostic): no wait; warp
// 0 polls every tile word with ld.volatile.shared, tail first, until it reads the copy's value, then the engine reads.
// A tile is mixed when it holds both stale and fresh units (or an MMA row sums a mixture): a read inside the landing.
#include <cuda.h>
#include <cuda_runtime.h>
#include <cstdio>
#include <cstdint>
#include <cstring>
#include <cstdlib>
#include <vector>
#define CK(x) do { cudaError_t e = (x); if (e != cudaSuccess) { printf("CUDA error %s at line %d\n", cudaGetErrorString(e), __LINE__); exit(1); } } while (0)
constexpr int TILE = 65536, BONES = 1024, FLOODB = 16384, FLOODN = 8, DSMB = 8192;
constexpr int DYN = TILE + BONES + FLOODN * FLOODB + DSMB;     // 205,824 bytes: one CTA per SM
constexpr int POOLT = 4092;                                     // pool tiles (multiple of 4), 268 MB
constexpr int FPOOL = 64 << 20;                                 // flood source bytes
constexpr int NBIN = 10, NRES = 18 + 2 * NBIN;
// res: 0 tiles, 1 stale tiles (previous value seen), 2 stale units (words or rows), 3 other-mismatch tiles,
// 4 neg shared stale, 5 neg global stale, 6 neg reads, 7 flood rounds, 8 sink, 9 gap sum, 10 gap count,
// 11 min gap of a stale tile, 12 calibration trials with gap < 64, 13 mixed tiles,
// 15 pairs whose two SMs share smid >> 1, 16.. histogram of all trials by gap bin, 16+NBIN.. histogram of stale trials
// by gap bin, 16+2NBIN min and 17+2NBIN max |smid difference| of a pair
__host__ __device__ inline uint32_t hval(uint32_t v) { return v == 0 ? 0u : v == 1 ? 0x3C00u : v == 2 ? 0x4000u : v == 3 ? 0x4200u : 0x4400u; }
__host__ __device__ inline uint32_t wval(uint32_t v) { uint32_t h = hval(v); return h | (h << 16); }
#if defined(__CUDA_ARCH__)
#if __CUDA_ARCH__ >= 1000
#define TC(...) asm volatile(__VA_ARGS__)
#else
#define TC(...) do { } while (0)   // sm_90a (H200): no tcgen05; main refuses the mma reader there
#endif
__device__ __forceinline__ uint32_t sa(const void* p) { return (uint32_t)__cvta_generic_to_shared(p); }
__device__ __forceinline__ uint32_t mapa(uint32_t a, uint32_t r) { uint32_t x; asm volatile("mapa.shared::cluster.u32 %0,%1,%2;" : "=r"(x) : "r"(a), "r"(r)); return x; }
__device__ __forceinline__ uint64_t desc(uint32_t p) { return ((p & 0x3ffffu) >> 4) | (uint64_t(128 >> 4) << 16) | (uint64_t(256 >> 4) << 32) | (uint64_t(1) << 46); }
#define WAITS(a, par, q) asm volatile("{.reg .pred p; LAB_WAIT: mbarrier.try_wait.parity" q ".shared::cta.b64 p,[%0],%1; @!p bra LAB_WAIT;}" :: "r"(a), "r"(par) : "memory")
template <int W> __device__ __forceinline__ void qwait(uint32_t a, uint32_t par) {
  if constexpr (W == 0) WAITS(a, par, "");
  if constexpr (W == 1) WAITS(a, par, ".acquire.cta");
  if constexpr (W == 2) { WAITS(a, par, ".relaxed.cta"); asm volatile("fence.acquire.cta;" ::: "memory"); }
  if constexpr (W == 3)
    asm volatile("{.reg .pred P1; LAB_WAIT: mbarrier.try_wait.parity.shared::cta.b64 P1,[%0],%1,%2; @P1 bra DONE; bra LAB_WAIT; DONE: }"
                 :: "r"(a), "r"(par), "r"(10000000) : "memory");
}
__device__ __forceinline__ int bin(long long g) { int b = 0; long long e = 32; while (b < NBIN - 1 && g >= e) { b++; e <<= 1; } return b; }
#endif

template <int C, int W, int R>
__global__ void __launch_bounds__(160, 1)
kern(const __grid_constant__ CUtensorMap tmap, int S, int iters, int mode, int dly, int flood, const uint32_t* pool,
     const uint8_t* fpool, uint32_t* gout, uint32_t* gneg, unsigned long long* res) {
#if defined(__CUDA_ARCH__)
  extern __shared__ __align__(1024) uint8_t dyn[];
  uint32_t* tile = (uint32_t*)dyn;
  uint16_t* bones = (uint16_t*)(dyn + TILE);
  uint8_t* fbuf = dyn + TILE + BONES;
  uint8_t* dsm = fbuf + FLOODN * FLOODB;
  __shared__ __align__(8) uint64_t full, freeb, iss, mmab, floodb[2];
  __shared__ uint32_t slot, negs, rowbad[4], rowoth[4], rowfr[4];
  __shared__ volatile int stop;
  __shared__ uint32_t mysm;
  uint32_t rank, nr; asm volatile("mov.u32 %0,%%cluster_ctarank;" : "=r"(rank)); asm volatile("mov.u32 %0,%%cluster_nctarank;" : "=r"(nr));
  const uint32_t tid = threadIdx.x, warp = tid >> 5, lane = tid & 31;
  // pairs: rank r and its partner r ^ (nr - 1) = nr - 1 - r, the mirror rank; the lower one issues, the upper one receives
  const uint32_t partner = rank ^ (nr - 1), isr = rank < partner;
  const uint32_t cl = (blockIdx.x / nr) * (nr >> 1) + (isr ? rank : partner);
  if (sa(dyn) & 1023) __trap();
  for (uint32_t i = tid; i < TILE / 4; i += blockDim.x) tile[i] = 0;
  for (uint32_t i = tid; i < BONES / 2; i += blockDim.x) bones[i] = 0x3C00;
  if (tid == 0) {
    negs = 0; stop = 0; slot = 0; asm volatile("mov.u32 %0,%%smid;" : "=r"(mysm));
    asm volatile("mbarrier.init.shared::cta.b64 [%0],1;" :: "r"(sa(&full)) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0],1;" :: "r"(sa(&freeb)) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0],1;" :: "r"(sa(&iss)) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0],1;" :: "r"(sa(&mmab)) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0],1;" :: "r"(sa(&floodb[0])) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0],1;" :: "r"(sa(&floodb[1])) : "memory");
  }
  asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
  asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  __syncthreads();
  if (R == 1 && !isr && warp == 0) {
    TC("tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [%0],32;" :: "r"(sa(&slot)) : "memory");
    TC("tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;" ::: "memory");
  }
  TC("tcgen05.fence::before_thread_sync;" ::: "memory");
  asm volatile("barrier.cluster.arrive.release.aligned; barrier.cluster.wait.acquire.aligned;" ::: "memory");
  TC("tcgen05.fence::after_thread_sync;" ::: "memory");
  if (!isr && tid == 0) {                                          // placement: the pair's two SMs, after the cluster barrier
    uint32_t ps; asm volatile("ld.shared::cluster.u32 %0,[%1];" : "=r"(ps) : "r"(mapa(sa(&mysm), partner)) : "memory");
    const unsigned long long d = ps > mysm ? ps - mysm : mysm - ps;
    if ((ps >> 1) == (mysm >> 1)) atomicAdd(&res[15], 1ull);
    atomicMin(&res[16 + 2 * NBIN], d); atomicMax(&res[17 + 2 * NBIN], d);
  }
  const uint32_t tmem = slot;
  const uint32_t words = (uint32_t)S / 4;
  if (isr) {
    if (warp == 0) {                                                // issuer
      const uint32_t peer_tile = mapa(sa(tile), partner), peer_full = mapa(sa(&full), partner), peer_iss = mapa(sa(&iss), partner);
      const uint32_t peer_negs = mapa(sa(&negs), partner);
      uint32_t* gn = gneg + cl * 64;
      for (int it = 0; it < iters; it++) {
        if (it > 0) { WAITS(sa(&freeb), (uint32_t)((it - 1) & 1), ".acquire.cluster"); __syncwarp(); }
        const uint32_t v = (uint32_t)(it & 3) + 1, w = wval(v);
        const uint32_t ti = 4u * ((cl * 977u + (uint32_t)it) % (POOLT / 4)) + (uint32_t)(it & 3);
        if (C == 1 || C == 4) {
          const uint32_t x = C == 1 ? w : w - wval(it == 0 ? 0u : (uint32_t)((it - 1) & 3) + 1);
          for (uint32_t i = lane; i < words; i += 32) tile[i] = x;
          asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
          __syncwarp();
        }
        if (lane == 0) {
          if (mode == 1 && dly < 0) {                               // signal first, issue -dly cycles later
            asm volatile("mbarrier.arrive.relaxed.cluster.shared::cluster.b64 _,[%0];" :: "r"(peer_iss) : "memory");
            const long long t0 = clock64(); while (clock64() - t0 < -dly) {}
          }
          if (mode == 2) {
            asm volatile("st.shared::cluster.u32 [%0],%1;" :: "r"(peer_negs), "r"((uint32_t)it + 1) : "memory");
            asm volatile("st.global.u32 [%0],%1;" :: "l"(__cvta_generic_to_global(gn)), "r"((uint32_t)it + 1) : "memory");
          }
          const uint32_t* src = pool + (size_t)ti * (TILE / 4);
          if (C == 0)
            asm volatile("cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [%0],[%1],%2,[%3];"
                         :: "r"(peer_tile), "l"(__cvta_generic_to_global(src)), "r"(S), "r"(peer_full) : "memory");
          if (C == 1)
            asm volatile("cp.async.bulk.shared::cluster.shared::cta.mbarrier::complete_tx::bytes [%0],[%1],%2,[%3];"
                         :: "r"(peer_tile), "r"(sa(tile)), "r"(S), "r"(peer_full) : "memory");
          if (C == 4)
            asm volatile("cp.reduce.async.bulk.shared::cluster.shared::cta.mbarrier::complete_tx::bytes.add.u32 [%0],[%1],%2,[%3];"
                         :: "r"(peer_tile), "r"(sa(tile)), "r"(S), "r"(peer_full) : "memory");
          if (C == 5)
            for (uint32_t b = 0; b < ((uint32_t)S + 32767) / 32768; b++)
              asm volatile("cp.async.bulk.tensor.2d.shared::cluster.global.mbarrier::complete_tx::bytes [%0],[%1,{%2,%3}],[%4];"
                           :: "r"(peer_tile + b * 32768), "l"((uint64_t)&tmap), "r"(0), "r"((int)(ti * 512 + b * 256)), "r"(peer_full) : "memory");
          if (C == 2)
            asm volatile("cp.async.bulk.tensor.2d.shared::cluster.global.mbarrier::complete_tx::bytes [%0],[%1,{%2,%3}],[%4];"
                         :: "r"(peer_tile), "l"((uint64_t)&tmap), "r"(0), "r"((int)(ti * 64)), "r"(peer_full) : "memory");
          if (C == 3) {
            asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _,[%0],%1;" :: "r"(sa(&full)), "r"(S) : "memory");
            asm volatile("cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes.multicast::cluster [%0],[%1],%2,[%3],%4;"
                         :: "r"(sa(tile)), "l"(__cvta_generic_to_global(src)), "r"(S), "r"(sa(&full)), "h"((uint16_t)((1u << rank) | (1u << partner))) : "memory");
          }
          if (mode == 1 && dly >= 0) asm volatile("mbarrier.arrive.relaxed.cluster.shared::cluster.b64 _,[%0];" :: "r"(peer_iss) : "memory");
        }
        if (C == 3) WAITS(sa(&full), (uint32_t)(it & 1), ".acquire.cta");   // rank 0's own multicast destination
      }
      WAITS(sa(&freeb), (uint32_t)((iters - 1) & 1), ".acquire.cluster");
      if (lane == 0) stop = 1;
    } else if (warp == 1 && flood == 2) {                           // cluster-network flood into rank 1's dsm region
      const uint32_t pd = mapa(sa(dsm), partner);
      uint32_t k = 0;
      for (;;) {
        if (__shfl_sync(0xffffffffu, stop, 0)) break;
        for (uint32_t j = 0; j < DSMB / 512; j++)
          asm volatile("st.shared::cluster.v4.u32 [%0],{%1,%1,%1,%1};" :: "r"(pd + j * 512 + lane * 16), "r"(k) : "memory");
        k++;
      }
      if (lane == 0) atomicAdd(&res[14], (unsigned long long)k);
    }
  } else if (warp == 4) {                                           // flood: rank 1's own bulk copies into its shared memory
    if (flood) {
      // round r fills half r & 1 (four 16 KiB copies) on floodb[r & 1], phase (r >> 1) & 1; one half lands while the
      // other is reissued, so copies stay in flight until the stop
      auto issue = [&](uint32_t r) {
        if (lane == 0) {
          const uint32_t h = r & 1;
          asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _,[%0],%1;" :: "r"(sa(&floodb[h])), "r"(FLOODN / 2 * FLOODB) : "memory");
          for (int q = 0; q < FLOODN / 2; q++) {
            const uint8_t* fs = fpool + ((size_t)(cl * 131u + r * (FLOODN / 2) + q) % (FPOOL / FLOODB)) * FLOODB;
            asm volatile("cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [%0],[%1],%2,[%3];"
                         :: "r"(sa(fbuf + (h * (FLOODN / 2) + q) * FLOODB)), "l"(__cvta_generic_to_global(fs)), "r"(FLOODB), "r"(sa(&floodb[h])) : "memory");
          }
        }
      };
      issue(0); issue(1);
      uint32_t k = 2;
      for (;;) {
        WAITS(sa(&floodb[k & 1]), ((k - 2) >> 1) & 1, ".acquire.cta");   // round k - 2 landed
        if (__shfl_sync(0xffffffffu, stop, 0)) { WAITS(sa(&floodb[(k - 1) & 1]), ((k - 1) >> 1) & 1, ".acquire.cta"); break; }
        issue(k); k++;
      }
      if (lane == 0) atomicAdd(&res[7], (unsigned long long)k);
    }
  } else if (warp == 0 || R == 1) {                                 // receiver: warp 0, and warps 0-3 for the MMA readout
    const uint32_t peer_free = mapa(sa(&freeb), partner);
    uint32_t* gn = gneg + cl * 64;
    uint32_t* go = gout + (size_t)cl * 2 * (TILE / 4);
    unsigned long long tiles = 0, stiles = 0, sunits = 0, otiles = 0, negss = 0, neggs = 0, negn = 0, sink = 0;
    unsigned long long gsum = 0, gcnt = 0, early = 0, mixed = 0, mingap = ~0ull, hall[NBIN], hst[NBIN];
    for (int b = 0; b < NBIN; b++) hall[b] = hst[b] = 0;
    const uint32_t J = ((uint32_t)S + 4095) / 4096;                // 4 KiB chunks (MMA) or pieces (bulk store)
    // elements of row m (this thread's TMEM lane) among the first S bytes of the chunked K-major layout
    uint32_t cnt = 0;
    if (R == 1) {
      const uint32_t m = tid;                                       // warps 0-3: rows 0-127
      for (uint32_t g = 0; g < (uint32_t)S / 16; g++) { const uint32_t o = g & 255, c = o >> 3, r = o & 7; if (8 * (c >> 1) + r == m) cnt += 8; }
    }
    for (int it = 0; it < iters; it++) {
      const uint32_t v = (uint32_t)(it & 3) + 1, vold = it == 0 ? 0u : (uint32_t)((it - 1) & 3) + 1;
      const uint32_t want = wval(v), old = wval(vold);
      unsigned bad = 0, oth = 0, fr = 0;
      long long tread = 0, gap = -1;
      const bool late = mode == 1 || mode == 3;                     // full is waited after the read
      if (warp == 0) {
        if (lane == 0) asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _,[%0],%1;" :: "r"(sa(&full)), "r"(S) : "memory");
        uint32_t prime = 0;
        if (R == 0 && mode == 2 && lane == 0) { asm volatile("ld.global.ca.u32 %0,[%1];" : "=r"(prime) : "l"(__cvta_generic_to_global(gn)) : "memory"); sink += prime; }
        if (mode == 3) {
          for (int i = (int)words - 1 - (int)lane; i >= 0; i -= 32) {
            uint32_t x; do { asm volatile("ld.volatile.shared.u32 %0,[%1];" : "=r"(x) : "r"(sa(tile + i)) : "memory"); } while (x != want);
          }
          __syncwarp();
          tread = clock64();
        } else {
          qwait<W>(mode == 1 ? sa(&iss) : sa(&full), (uint32_t)(it & 1));
          if (mode == 1) { const long long t0 = clock64(); while (clock64() - t0 < dly) {} tread = clock64(); }   // dly < 0: no spin
        }
        if (R == 0) {
          if (mode == 2 && lane == 0) {
            uint32_t a, b;
            asm volatile("ld.volatile.shared.u32 %0,[%1];" : "=r"(a) : "r"(sa(&negs)) : "memory");
            asm volatile("ld.global.ca.u32 %0,[%1];" : "=r"(b) : "l"(__cvta_generic_to_global(gn)) : "memory");
            negss += (a != (uint32_t)it + 1); neggs += (b != (uint32_t)it + 1); negn++;
          }
          for (int i = (int)words - 1 - (int)lane; i >= 0; i -= 32) {
            uint32_t x; asm volatile("ld.volatile.shared.u32 %0,[%1];" : "=r"(x) : "r"(sa(tile + i)) : "memory");
            bad += (x == old && x != want); oth += (x != old && x != want); fr += (x == want);
          }
          if (late) { qwait<0>(sa(&full), (uint32_t)(it & 1)); gap = clock64() - tread; }
        }
        if (R == 1) {
          if (lane == 0) {
            TC("tcgen05.fence::after_thread_sync;" ::: "memory");
            for (int j = (int)J - 1; j >= 0; j--) {
              const uint64_t ad = desc(sa(dyn + j * 4096)), bd = desc(sa(bones));
              TC("{.reg .pred p; setp.ne.u32 p,%4,0; tcgen05.mma.cta_group::1.kind::f16 [%0],%1,%2,%3,p;}"
                           :: "r"(tmem), "l"(ad), "l"(bd), "r"(0x08040010u), "r"((uint32_t)(j != (int)J - 1)) : "memory");
            }
            TC("tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [%0];" :: "r"(sa(&mmab)) : "memory");
            if (late) { qwait<0>(sa(&full), (uint32_t)(it & 1)); gap = clock64() - tread; }
          }
        }
        if (R == 2) {
          if (lane == 0) {
            uint32_t* dst = go + (it & 1) * (TILE / 4);
            for (int j = (int)J - 1; j >= 0; j--) {
              const uint32_t n = (uint32_t)S < 4096u ? (uint32_t)S : 4096u;
              asm volatile("cp.async.bulk.global.shared::cta.bulk_group [%0],[%1],%2;"
                           :: "l"(__cvta_generic_to_global(dst + j * 1024)), "r"(sa(dyn + j * 4096)), "r"(n) : "memory");
            }
            asm volatile("cp.async.bulk.commit_group;" ::: "memory");
            if (late) { qwait<0>(sa(&full), (uint32_t)(it & 1)); gap = clock64() - tread; }
            asm volatile("cp.async.bulk.wait_group 0;" ::: "memory");
            asm volatile("fence.proxy.async.global;" ::: "memory");
          }
          __syncwarp();
          for (int i = (int)words - 1 - (int)lane; i >= 0; i -= 32) {   // previous slot value is v(it-2): "other"
            const uint32_t x = __ldcg(go + (it & 1) * (TILE / 4) + i);
            bad += (x == old && x != want); oth += (x != old && x != want); fr += (x == want);
          }
        }
      }
      if (R == 1) {                                                 // warps 0-3 read the accumulator
        qwait<0>(sa(&mmab), (uint32_t)(it & 1));
        TC("tcgen05.fence::after_thread_sync;" ::: "memory");
        uint32_t r = 0;
        TC("tcgen05.ld.sync.aligned.32x32b.x1.b32 {%0},[%1];" : "=r"(r) : "r"(tmem + ((warp * 32u) << 16)) : "memory");
        TC("tcgen05.wait::ld.sync.aligned;" ::: "memory");
        const float f = __uint_as_float(r), e = (float)(v * cnt), eo = (float)(vold * cnt);
        const unsigned rb = __reduce_add_sync(0xffffffffu, (f != e && f == eo) ? 1u : 0u);   // row reads the old tile
        const unsigned ro = __reduce_add_sync(0xffffffffu, (f != e && f != eo) ? 1u : 0u);   // row reads a mixture
        const unsigned rf = __reduce_add_sync(0xffffffffu, (f == e && cnt != 0) ? 1u : 0u);  // row reads the copy
        if (lane == 0) { rowbad[warp] = rb + ro; rowoth[warp] = ro; rowfr[warp] = rf; }
        TC("tcgen05.fence::before_thread_sync;" ::: "memory");
        asm volatile("bar.sync 1,128;" ::: "memory");
        TC("tcgen05.fence::after_thread_sync;" ::: "memory");
        bad = lane == 0 ? rowbad[0] + rowbad[1] + rowbad[2] + rowbad[3] : 0u;   // every mismatching row is a stale unit
        oth = lane == 0 ? rowoth[0] + rowoth[1] + rowoth[2] + rowoth[3] : 0u;
        fr = lane == 0 ? rowfr[0] + rowfr[1] + rowfr[2] + rowfr[3] : 0u;
        asm volatile("bar.sync 1,128;" ::: "memory");               // rowbad read before the next iteration writes it
      }
      if (warp == 0) {
        const unsigned b = __reduce_add_sync(0xffffffffu, bad), o = __reduce_add_sync(0xffffffffu, oth);
        const unsigned fz = __reduce_add_sync(0xffffffffu, fr);
        if (lane == 0) {
          tiles++; stiles += (b != 0); sunits += b; otiles += (o != 0); mixed += (b != 0 && (fz != 0 || (R == 1 && o != 0)));
          if (late) {
            const int bi = bin(gap); hall[bi]++; gsum += (unsigned long long)gap; gcnt++; early += (gap < 64);
            if (b) { hst[bi]++; if ((unsigned long long)gap < mingap) mingap = (unsigned long long)gap; }
          }
          asm volatile("mbarrier.arrive.release.cluster.shared::cluster.b64 _,[%0];" :: "r"(peer_free) : "memory");
        }
        __syncwarp();
      }
    }
    if (warp == 0 && lane == 0) {
      stop = 1;
      atomicAdd(&res[0], tiles); atomicAdd(&res[1], stiles); atomicAdd(&res[2], sunits); atomicAdd(&res[3], otiles);
      atomicAdd(&res[4], negss); atomicAdd(&res[5], neggs); atomicAdd(&res[6], negn); atomicAdd(&res[8], sink);
      atomicAdd(&res[9], gsum); atomicAdd(&res[10], gcnt); atomicMin(&res[11], mingap); atomicAdd(&res[12], early);
      atomicAdd(&res[13], mixed);
      for (int b = 0; b < NBIN; b++) { atomicAdd(&res[16 + b], hall[b]); atomicAdd(&res[16 + NBIN + b], hst[b]); }
    }
  }
  if (!isr && warp == 0 && lane == 0) stop = 1;
  TC("tcgen05.fence::before_thread_sync;" ::: "memory");
  __syncthreads();
  asm volatile("barrier.cluster.arrive.release.aligned; barrier.cluster.wait.acquire.aligned;" ::: "memory");
  TC("tcgen05.fence::after_thread_sync;" ::: "memory");
  if (R == 1 && !isr && warp == 0) TC("tcgen05.dealloc.cta_group::1.sync.aligned.b32 %0,32;" :: "r"(tmem) : "memory");
#endif
}

typedef CUresult (*Encode)(CUtensorMap*, CUtensorMapDataType, cuuint32_t, void*, const cuuint64_t*, const cuuint64_t*,
                           const cuuint32_t*, const cuuint32_t*, CUtensorMapInterleave, CUtensorMapSwizzle,
                           CUtensorMapL2promotion, CUtensorMapFloatOOBfill);
struct Ctx { uint32_t* pool; uint8_t* fpool; uint32_t* gout; uint32_t* gneg; unsigned long long* res; int clusters; int K; Encode enc; };
static const char* CN[6] = { "g", "s", "t", "m", "r", "w" };
static const char* WN[4] = { "def", "acq", "rlx", "hnt" };
static const char* RN[3] = { "ld", "mma", "bst" };
static const char* MN[4] = { "q", "cal", "neg", "poll" };

template <int C, int W, int R>
static void row(Ctx& x, int S, int iters, int mode, int dly, int flood) {
  auto k = kern<C, W, R>;
  CK(cudaFuncSetAttribute(k, cudaFuncAttributeMaxDynamicSharedMemorySize, DYN));
  CK(cudaFuncSetAttribute(k, cudaFuncAttributeNonPortableClusterSizeAllowed, 1));
  cudaLaunchConfig_t cfg = {}; cudaLaunchAttribute at[1];
  at[0].id = cudaLaunchAttributeClusterDimension; at[0].val.clusterDim.x = x.K; at[0].val.clusterDim.y = 1; at[0].val.clusterDim.z = 1;
  cfg.blockDim = dim3(160); cfg.dynamicSmemBytes = DYN; cfg.attrs = at; cfg.numAttrs = 1; cfg.gridDim = dim3(x.K);
  int maxc = 0; CK(cudaOccupancyMaxActiveClusters(&maxc, (void*)k, &cfg));
  const int ncl = maxc * x.K <= 2 * x.clusters ? maxc : 2 * x.clusters / x.K;   // co-resident clusters, <= 74 pairs
  if (ncl < 1) { printf("no cluster of %d fits\n", x.K); exit(1); }
  cfg.gridDim = dim3(ncl * x.K);
  CUtensorMap map; memset(&map, 0, sizeof(map));
  if (C == 2) {
    cuuint64_t dims[2] = { 256, (cuuint64_t)POOLT * 64 }, strides[1] = { 1024 };
    cuuint32_t box[2] = { S < 1024 ? (cuuint32_t)(S / 4) : 256u, S < 1024 ? 1u : (cuuint32_t)(S / 1024) }, es[2] = { 1, 1 };
    CUresult rc = x.enc(&map, CU_TENSOR_MAP_DATA_TYPE_UINT32, 2, x.pool, dims, strides, box, es, CU_TENSOR_MAP_INTERLEAVE_NONE,
                        CU_TENSOR_MAP_SWIZZLE_NONE, CU_TENSOR_MAP_L2_PROMOTION_NONE, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE);
    if (rc != CUDA_SUCCESS) { printf("ENCODE_ERROR %d S=%d\n", (int)rc, S); exit(1); }
  }
  if (C == 5) {                                                     // 128-byte rows, 128-byte swizzle, <= 256 rows a box
    cuuint64_t dims[2] = { 32, (cuuint64_t)POOLT * 512 }, strides[1] = { 128 };
    cuuint32_t box[2] = { S < 128 ? (cuuint32_t)(S / 4) : 32u, S < 128 ? 1u : (cuuint32_t)(S / 128 < 256 ? S / 128 : 256) }, es[2] = { 1, 1 };
    CUresult rc = x.enc(&map, CU_TENSOR_MAP_DATA_TYPE_UINT32, 2, x.pool, dims, strides, box, es, CU_TENSOR_MAP_INTERLEAVE_NONE,
                        CU_TENSOR_MAP_SWIZZLE_128B, CU_TENSOR_MAP_L2_PROMOTION_NONE, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE);
    if (rc != CUDA_SUCCESS) { printf("ENCODE_ERROR %d S=%d\n", (int)rc, S); exit(1); }
  }
  unsigned long long h[NRES]; memset(h, 0, sizeof(h)); h[11] = ~0ull; h[16 + 2 * NBIN] = ~0ull;
  CK(cudaMemcpy(x.res, h, sizeof(h), cudaMemcpyHostToDevice));
  CK(cudaMemset(x.gneg, 0, (size_t)x.clusters * 256));
  CK(cudaLaunchKernelEx(&cfg, k, map, S, iters, mode, dly, flood, (const uint32_t*)x.pool, (const uint8_t*)x.fpool, x.gout, x.gneg, x.res));
  CK(cudaGetLastError()); CK(cudaDeviceSynchronize());
  CK(cudaMemcpy(h, x.res, sizeof(h), cudaMemcpyDeviceToHost));
  printf("C=%s W=%s R=%s S=%d flood=%d mode=%s dly=%d tiles=%llu stale_tiles=%llu stale_units=%llu other_tiles=%llu mixed_tiles=%llu",
         CN[C], WN[W], RN[R], S, flood, MN[mode], dly, h[0], h[1], h[2], h[3], h[13]);
  if (mode == 2) printf(" negS=%llu negG=%llu negN=%llu", h[4], h[5], h[6]);
  if (flood) printf(" flood_rounds=%llu", h[7]);
  if (flood == 2) printf(" dsm_rounds=%llu", h[14]);
  if (mode == 1 || mode == 3) {
    printf(" gap_mean=%.1f gap_lt64=%llu min_stale_gap=%lld hist_all=", h[10] ? (double)h[9] / h[10] : 0.0, h[12], h[11] == ~0ull ? -1LL : (long long)h[11]);
    for (int b = 0; b < NBIN; b++) printf("%s%llu", b ? "," : "", h[16 + b]);
    printf(" hist_stale=");
    for (int b = 0; b < NBIN; b++) printf("%s%llu", b ? "," : "", h[16 + NBIN + b]);
  }
  if (x.K != 2) printf(" K=%d pairs=%d same_tpc_pairs=%llu dsmid_min=%llu dsmid_max=%llu", x.K, ncl * x.K / 2, h[15], h[16 + 2 * NBIN], h[17 + 2 * NBIN]);
  else printf(" same_tpc_pairs=%llu dsmid_min=%llu dsmid_max=%llu", h[15], h[16 + 2 * NBIN], h[17 + 2 * NBIN]);
  printf("\n"); fflush(stdout);
}

typedef void (*RowFn)(Ctx&, int, int, int, int, int);
#define E(C, W) &row<C, W, 0>, &row<C, W, 1>, &row<C, W, 2>
#define F(C) { { E(C, 0) }, { E(C, 1) }, { E(C, 2) }, { E(C, 3) } }
static RowFn table[6][4][3] = { F(0), F(1), F(2), F(3), F(4), F(5) };

// usage: test ITERS_Q ITERS_CAL [copies] [waits] [readers] [sizes,comma] [floods] [dlys,comma] [cluster size]
//   copies from "gstmrw" (default "gstm"), waits from "darh" (def acq rlx hnt; default "dar"), cluster size 2 (default) to 16, readers from "lmb" (ld mma bst); dlys: calibration delays, run for
//   every wait at 0 and -256 and for the default wait at every delay; then the negative (ld) or poll (mma, bst, default
//   wait) row
int main(int argc, char** argv) {
  const int iq = argc > 1 ? atoi(argv[1]) : 4000, ic = argc > 2 ? atoi(argv[2]) : 1000;
  const char* cs = argc > 3 ? argv[3] : "gstm"; const char* ws = argc > 4 ? argv[4] : "dar"; const char* rs = argc > 5 ? argv[5] : "lmb";
  std::vector<int> sizes = { 16, 1024, 4096, 16384, 65536 }, floods = { 0, 1, 2 }, dlys = { -512, -256, -128, -64, 0, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384 };
  auto parse = [](const char* a, std::vector<int>& v) { v.clear(); char b[512]; strncpy(b, a, 511); b[511] = 0; for (char* t = strtok(b, ","); t; t = strtok(nullptr, ",")) v.push_back(atoi(t)); };
  if (argc > 6) parse(argv[6], sizes);
  if (argc > 7) parse(argv[7], floods);
  if (argc > 8) parse(argv[8], dlys);
  const int K = argc > 9 ? atoi(argv[9]) : 2;
  if (K < 2 || K > 16 || (K & (K - 1))) { printf("cluster size %d: 2, 4, 8 or 16\n", K); return 2; }
  cudaDeviceProp p; CK(cudaGetDeviceProperties(&p, 0));
  if (p.major < 10 && strchr(rs, 'm')) { printf("the mma reader needs tcgen05 (sm_100 or later): pass readers lb\n"); return 2; }
  int drv = 0; CK(cudaDriverGetVersion(&drv));
  Ctx x; x.clusters = p.multiProcessorCount / 2; x.K = K;
  void* fn = nullptr; cudaDriverEntryPointQueryResult q;
  CK(cudaGetDriverEntryPointByVersion("cuTensorMapEncodeTiled", &fn, 12000, cudaEnableDefault, &q));
  if (!fn) { printf("NO tensor-map encoder\n"); return 1; }
  x.enc = (Encode)fn;
  CK(cudaMalloc(&x.pool, (size_t)POOLT * TILE));
  { std::vector<uint32_t> hp((size_t)TILE / 4);
    for (int t = 0; t < POOLT; t++) { const uint32_t w = wval((uint32_t)(t & 3) + 1); for (auto& e : hp) e = w;
      CK(cudaMemcpy(x.pool + (size_t)t * (TILE / 4), hp.data(), TILE, cudaMemcpyHostToDevice)); } }
  CK(cudaMalloc(&x.fpool, FPOOL)); CK(cudaMemset(x.fpool, 0x5A, FPOOL));
  CK(cudaMalloc(&x.gout, (size_t)x.clusters * 2 * TILE)); CK(cudaMemset(x.gout, 0xFF, (size_t)x.clusters * 2 * TILE));
  CK(cudaMalloc(&x.gneg, (size_t)x.clusters * 256));
  CK(cudaMalloc(&x.res, NRES * 8));
  printf("device %s SMs %d clusters %d driver %d runtime %d iters_q %d iters_cal %d\n", p.name, p.multiProcessorCount, x.clusters, drv, CUDART_VERSION, iq, ic);
  for (int c = 0; c < 6; c++) if (strchr(cs, "gstmrw"[c]))
    for (int w = 0; w < 4; w++) if (strchr(ws, "darh"[w]))
      for (int r = 0; r < 3; r++) if (strchr(rs, "lmb"[r]))
        for (int S : sizes) for (int f : floods) {
          table[c][w][r](x, S, iq, 0, 0, f);
          for (int d : dlys) if (w == 0 || d == 0 || d == -256) table[c][w][r](x, S, ic, 1, d, f);
          if (r == 0) table[c][w][r](x, S, ic, 2, 0, f);
          if (r != 0 && w == 0) table[c][w][r](x, S, ic, 3, 0, f);
        }
  printf("done\n");
  return 0;
}
