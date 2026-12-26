// ours (T1542): are two overlapping accesses with different starting addresses ordered as two at one address
// (D160, `PPBase`)? T1480 decided it across two CTAs only; its one-thread rows had no control and its one-CTA message
// rows' controls hardly fired. Here, in one harness:
// One thread (kernel `one`, 128 threads per CTA, two CTAs per SM, TRIALS fresh slots per thread): a pair of accesses,
//   back to back, PAIR 0: `u64` at x against `u32` at x+4; PAIR 1: `v4.b32` at x against `v2.b32` at x+8. ORDER: SL
//   (store, then load), LS (load, then store), SS (two stores; the slot checked after the launch, or for shared memory
//   after a CTA barrier). FIRST: the narrow access first, or the wide one. SPACE: .global (cvta.to.global address),
//   .shared, generic to global, generic to shared. CACHE (global and generic-global): H, the slot's line loaded into L1
//   first (ld.global.ca, then a 2,000-cycle spin); M, not (a fresh line: for LS the load misses while the store
//   issues, the pending miss on one part). The slot's offset in its 128-byte line cycles over four positions (P64: 0,
//   40, 72, 120; P128: 0, 48, 80, 112), one in each 32-byte sector, both ends of a line included (each access stays
//   in one sector). Runs before run 5 used 0, 24, 56, 120 and 0, 16, 48, 112 (sector 2 never).
//   The check, at the overlapping bytes: SL: the load returns the store's bytes; LS: the load returns the old bytes;
//   SS: memory ends with the second store's bytes (reread by the thread after __syncthreads and __threadfence; global
//   through ld.relaxed.gpu). "wrong" counts a violation there; "other" any other unexpected byte (a non-overlapping
//   byte not old, or not the first store's).
//   Compiled order: the second access's address adds a zero loaded at run time, so ptxas can neither forward a store's
//   value to the load (run 2's build folded the v2 load after a v4 store) nor prove the accesses apart; LS rows store
//   the loaded words (a generic st.v4, which may alias the slot, so it stays after the measured store) and check them
//   after the loop (run 2's build compared them before the measured store, which then waited on the load). audit.py
//   shows each row's pair in the SASS.
// Calibrations in the same harness:
//   alias  (SL, either first, global and generic-global, H; run 4: narrow first, global only): the load goes through a second virtual mapping of the same physical memory (VA2,
//          its line primed in L1 through VA2), the store through VA1: the nearby shape known to read stale (T1062:
//          100%), distinct addresses of the same bytes without fence.proxy.alias.
//   plant  (every space, pair, order and first; global and generic-global M and H): warps 2-3 write (atom.exch) into the
//          narrow bytes of warps 0-1's slots throughout, until their measured thread is done, the value a reordering
//          would leave there: SL a foreign word (0xf00df00d); LS the later store's bytes (so the load reads them); SS
//          the earlier store's bytes (so the slot ends with them). A racing write on purpose: it shows each detector
//          sees the outcome it counts. In SL plant rows a 200-cycle spin separates the measured store and load, so a
//          racing store can fall between them; in LS plant rows one precedes the pair, so the planters get ahead. The done words are in shared memory (at 0 for global rows, after
//          the slots for shared ones), so global plant rows run with 512 bytes of dynamic shared memory.
//   (Run 4's plant rows were SL, narrow first, global M and shared, with FOREIGN only, the done words after 130 KiB;
//   runs 5 and 6 had no generic-global H plant rows and cleared the done words without a barrier before the planters;
//   runs 5-7 wrote by plain stores, which run 7's build placed after the measured loop, out of audit.py's reach.)
// Two warps of one CTA (kernel `mp`, 64 threads per CTA): writer warp 0, lane i, and reader warp 1, lane i; per trial a
//   fresh slot; the reader first loads the slot (old; for global its L1 holds the line), both meet at bar.sync 1, 64,
//   the writer spins (hash % 1024) cycles, stores the payload (u32 at x+4 or u64 at x) and the flag; the reader polls
//   the flag, then loads the other width at the other start. FLAG: ra (st.release.cta / ld.acquire.cta), rx (relaxed:
//   st.volatile / ld.volatile), ff (the flag stored BEFORE the payload, relaxed), ffd (ff with a 300-cycle spin between
//   the flag and the payload: the planted error, a payload that truly lands after the flag). Payload in global (flag in
//   shared) or shared. alias (global, ra): the reader's first load and its measured load go through VA2, the writer's
//   store through VA1 (the nearby shape known to read stale, T1062's other-warp form). Stale: the reader's overlapping
//   bytes old.
// Build: nvcc -O3 -gencode arch=compute_103a,code=sm_103a test.cu -lcuda (code=compute_103a for the driver's JIT).
// Run:   ./test <launches> [row-substring]
#include <cuda.h>
#include <cuda_runtime.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

#define CK(x)                                                                                          \
  do {                                                                                                 \
    cudaError_t e_ = (x);                                                                              \
    if (e_ != cudaSuccess) {                                                                           \
      printf("CUDA error %s at line %d\n", cudaGetErrorString(e_), __LINE__);                          \
      exit(1);                                                                                         \
    }                                                                                                  \
  } while (0)
#define CU(x)                                                                                          \
  do {                                                                                                 \
    CUresult r_ = (x);                                                                                 \
    if (r_ != CUDA_SUCCESS) {                                                                          \
      const char* s_;                                                                                  \
      cuGetErrorString(r_, &s_);                                                                       \
      printf("CU error %s at line %d\n", s_, __LINE__);                                                \
      exit(1);                                                                                         \
    }                                                                                                  \
  } while (0)

#ifndef TRIALS
#define TRIALS 64
#endif
#define THREADS 128
#define LINE 128
#define SOFF(t, tid) (((t) * THREADS + (tid)) * 16 + (PAIR ? 0 : 8 * ((t) & 1)))  // a thread's shared slot
#define FLAGS (130 * 1024)  // the planters' done words in shared rows (after the slots); at 0 in global rows
#define DYN_ONE (FLAGS + 4 * THREADS)
enum Space { G, S, GG, GS };  // .global, .shared, generic to global, generic to shared
enum Order { SL, LS, SS };
enum Cal { NONE, ALIAS, PLANT };

__host__ __device__ inline uint32_t mix(uint32_t x) {
  x ^= x >> 16;
  x *= 0x7feb352du;
  x ^= x >> 15;
  x *= 0x846ca68bu;
  x ^= x >> 16;
  return x;
}
__host__ __device__ inline uint32_t oldw(uint32_t slot, int i) { return mix(slot * 4u + i) | 0x01010101u; }
__host__ __device__ inline uint32_t wideW(uint32_t slot, int i) { return 0xB0000000u | ((slot * 4u + i) & 0x0fffffffu); }
__host__ __device__ inline uint32_t narrowW(uint32_t slot, int i) { return 0xA0000000u | ((slot * 4u + i) & 0x0fffffffu); }
#define FOREIGN 0xF00DF00Du
__host__ __device__ inline uint32_t offs(int pair, uint32_t t) {
  const uint32_t o64[4] = {0, 40, 72, 120}, o128[4] = {0, 48, 80, 112};  // one in each 32-byte sector
  return pair ? o128[t & 3] : o64[t & 3];
}

// Accesses. A is a 64-bit address (global or generic) or a 32-bit shared address widened.
template <int SP> struct Acc;
#define ACC(SP, Q, T, A)                                                                                          \
  template <> struct Acc<SP> {                                                                                     \
    static __device__ __forceinline__ void st32(uint64_t a, uint32_t v) {                                          \
      asm volatile("st" Q ".u32 [%0], %1;" ::T(A), "r"(v) : "memory");                                             \
    }                                                                                                              \
    static __device__ __forceinline__ void st64(uint64_t a, uint32_t v0, uint32_t v1) {                           \
      asm volatile("st" Q ".v2.u32 [%0], {%1, %2};" ::T(A), "r"(v0), "r"(v1) : "memory");                          \
    }                                                                                                              \
    static __device__ __forceinline__ void st64w(uint64_t a, uint32_t v0, uint32_t v1) {                          \
      const uint64_t v = ((uint64_t)v1 << 32) | v0;                                                                \
      asm volatile("st" Q ".u64 [%0], %1;" ::T(A), "l"(v) : "memory");                                             \
    }                                                                                                              \
    static __device__ __forceinline__ void st128(uint64_t a, uint32_t v0, uint32_t v1, uint32_t v2, uint32_t v3) { \
      asm volatile("st" Q ".v4.b32 [%0], {%1, %2, %3, %4};" ::T(A), "r"(v0), "r"(v1), "r"(v2), "r"(v3) : "memory"); \
    }                                                                                                              \
    /* the planters' writes: atomic exchanges, so no planter write passes for a measured access in the SASS */   \
    static __device__ __forceinline__ void xch32(uint64_t a, uint32_t v) {                                         \
      uint32_t o;                                                                                                  \
      asm volatile("atom" Q ".exch.b32 %0, [%1], %2;" : "=r"(o) : T(A), "r"(v) : "memory");                       \
    }                                                                                                              \
    static __device__ __forceinline__ void xch64(uint64_t a, uint32_t v0, uint32_t v1) {                          \
      uint64_t o;                                                                                                  \
      const uint64_t v = ((uint64_t)v1 << 32) | v0;                                                                \
      asm volatile("atom" Q ".exch.b64 %0, [%1], %2;" : "=l"(o) : T(A), "l"(v) : "memory");                       \
    }                                                                                                              \
    static __device__ __forceinline__ uint32_t ld32(uint64_t a) {                                                  \
      uint32_t v;                                                                                                  \
      asm volatile("ld" Q ".u32 %0, [%1];" : "=r"(v) : T(A) : "memory");                                          \
      return v;                                                                                                    \
    }                                                                                                              \
    static __device__ __forceinline__ void ld64(uint64_t a, uint32_t& v0, uint32_t& v1) {                         \
      uint64_t v;                                                                                                  \
      asm volatile("ld" Q ".u64 %0, [%1];" : "=l"(v) : T(A) : "memory");                                           \
      v0 = (uint32_t)v;                                                                                            \
      v1 = (uint32_t)(v >> 32);                                                                                    \
    }                                                                                                              \
    static __device__ __forceinline__ void ld64v(uint64_t a, uint32_t& v0, uint32_t& v1) {                        \
      asm volatile("ld" Q ".v2.b32 {%0, %1}, [%2];" : "=r"(v0), "=r"(v1) : T(A) : "memory");                       \
    }                                                                                                              \
    static __device__ __forceinline__ void ld128(uint64_t a, uint32_t& v0, uint32_t& v1, uint32_t& v2, uint32_t& v3) { \
      asm volatile("ld" Q ".v4.b32 {%0, %1, %2, %3}, [%4];" : "=r"(v0), "=r"(v1), "=r"(v2), "=r"(v3) : T(A) : "memory"); \
    }                                                                                                              \
  };
ACC(G, ".global", "l", a)
ACC(S, ".shared", "r", (uint32_t)a)
ACC(GG, "", "l", a)
ACC(GS, "", "l", a)

__device__ __forceinline__ unsigned long long clk() {
  unsigned long long c;
  asm volatile("mov.u64 %0, %%clock64;" : "=l"(c)::"memory");
  return c;
}
__device__ __forceinline__ void spin(unsigned d) {
  const unsigned long long s = clk();
  while (clk() - s < d) {
  }
}
__device__ __forceinline__ uint32_t ldca(uint64_t a) {
  uint32_t v;
  asm volatile("ld.global.ca.u32 %0, [%1];" : "=r"(v) : "l"(a) : "memory");
  return v;
}

// cnt: [checked, wrong, other, firstwrong]
template <int SP, int PAIR, int ORDER, int NFIRST, int HIT, int CAL>
__global__ void __launch_bounds__(THREADS) one(char* g1, char* g2, unsigned long long* cnt, uint32_t* res,
                                                const uint32_t* zp) {
  extern __shared__ __align__(128) char sm[];
  constexpr bool SH = SP == S || SP == GS;
  const uint32_t tid = threadIdx.x;
  const uint32_t gt = blockIdx.x * THREADS + tid;
  // z: a zero the compiler cannot see, added to the second access's address, so ptxas can neither forward a store's
  // value to the load (it did, for v4-then-v2) nor prove the two accesses apart
  const uint32_t z = *(volatile const uint32_t*)zp;
  const uint32_t fl = SH ? FLAGS : 0;  // the planters' done words
  // the measured threads clear their planter's done word before the barrier the planters pass (shared memory keeps
  // an earlier CTA's bytes, so a leftover 1 would retire a planter at once)
  if (CAL == PLANT && tid < 64) *(volatile uint32_t*)(sm + fl + 4 * tid) = 0;
  // shared slots: 16 bytes per (thread, trial), the pair at offset 0 (P128) or 0 / 8 by trial (P64)
  if (SH) {
    for (uint32_t t = 0; t < TRIALS; ++t) {
      const uint32_t slot = gt * TRIALS + t;
      uint32_t* p = (uint32_t*)(sm + SOFF(t, tid));
      for (int i = 0; i < (PAIR ? 4 : 2); ++i) p[i] = oldw(slot, i);
    }
  }
  if (SH || CAL == PLANT) __syncthreads();
  const bool planter = CAL == PLANT && tid >= 64;
  const uint32_t mt = planter ? tid - 64 : tid;  // the measured thread a planter targets
  uint32_t wrong = 0, other = 0, checked = 0, first = 0, sink = 0;
  if (planter) {
    // store FOREIGN into the narrow bytes of thread mt's slots, round after round, until mt is done (flag in shared)
    volatile uint32_t* done = (volatile uint32_t*)(sm + fl + 4 * mt);
    uint32_t r = gt;
    while (*done == 0) {
      for (uint32_t t = 0; t < TRIALS && *done == 0; ++t) {
        r = mix(r);
        const uint32_t slot = (blockIdx.x * THREADS + mt) * TRIALS + t;
        uint64_t x;
        if (SH) x = (SP == S ? (uint64_t)__cvta_generic_to_shared(sm) : (uint64_t)sm) + SOFF(t, mt);
        else x = (uint64_t)(g1 + (uint64_t)slot * LINE + offs(PAIR, t));
        if (SP == G) x = (uint64_t)__cvta_generic_to_global((void*)x);
        // the value a reordering would leave in the narrow bytes: SL a foreign word; LS the later store's; SS the
        // earlier store's
        const int k0 = PAIR ? 2 : 1;
        uint32_t v0 = FOREIGN, v1 = FOREIGN;
        if (ORDER == LS) {
          v0 = NFIRST ? wideW(slot, k0) : narrowW(slot, 0);
          v1 = NFIRST ? wideW(slot, k0 + 1) : narrowW(slot, 1);
        }
        if (ORDER == SS) {
          v0 = NFIRST ? narrowW(slot, 0) : wideW(slot, k0);
          v1 = NFIRST ? narrowW(slot, 1) : wideW(slot, k0 + 1);
        }
        if (PAIR == 0) Acc<SP>::xch32(x + 4, v0);
        else Acc<SP>::xch64(x + 8, v0, v1);
        spin(r & 255);
      }
    }
    return;
  }
#pragma unroll 1
  for (uint32_t t = 0; t < TRIALS; ++t) {
    const uint32_t slot = gt * TRIALS + t;
    uint64_t x, x2;
    if (SH) {
      const uint32_t o = SOFF(t, tid);
      x = (SP == S ? (uint64_t)__cvta_generic_to_shared(sm) : (uint64_t)sm) + o;
      x2 = x;
    } else {
      x = (uint64_t)(g1 + (uint64_t)slot * LINE + offs(PAIR, t));
      x2 = (uint64_t)(g2 + (uint64_t)slot * LINE + offs(PAIR, t));
      if (HIT) {
        sink += ldca((uint64_t)__cvta_generic_to_global((void*)(CAL == ALIAS ? x2 : x)));
        spin(2000);
      }
      if (SP == G) {
        x = (uint64_t)__cvta_generic_to_global((void*)x);
        x2 = (uint64_t)__cvta_generic_to_global((void*)x2);
      }
    }
    const uint64_t xl = CAL == ALIAS ? x2 : x;  // the load's mapping
    uint32_t o[4] = {oldw(slot, 0), oldw(slot, 1), oldw(slot, 2), oldw(slot, 3)};
    uint32_t w[4] = {wideW(slot, 0), wideW(slot, 1), wideW(slot, 2), wideW(slot, 3)};
    uint32_t n[2] = {narrowW(slot, 0), narrowW(slot, 1)};
    const int nw = PAIR ? 4 : 2;           // words of the wide access
    const int k0 = PAIR ? 2 : 1, kn = PAIR ? 2 : 1;  // the narrow access: words k0 .. k0 + kn - 1
    uint32_t r[4] = {0, 0, 0, 0};
    bool bad = false, odd = false;
    if (ORDER == SL) {
      if (NFIRST) {
        if (PAIR == 0) {
          Acc<SP>::st32(x + 4, n[0]);
          if (CAL == PLANT) spin(200);
          Acc<SP>::ld64(xl + z, r[0], r[1]);
        } else {
          Acc<SP>::st64(x + 8, n[0], n[1]);
          if (CAL == PLANT) spin(200);
          Acc<SP>::ld128(xl + z, r[0], r[1], r[2], r[3]);
        }
        for (int i = 0; i < nw; ++i) {
          const bool ov = i >= k0 && i < k0 + kn;
          if (ov && r[i] != n[i - k0]) bad = true;
          if (!ov && r[i] != o[i]) odd = true;
        }
      } else {
        if (PAIR == 0) {
          Acc<SP>::st64w(x, w[0], w[1]);
          if (CAL == PLANT) spin(200);
          r[1] = Acc<SP>::ld32(xl + 4 + z);
        } else {
          Acc<SP>::st128(x, w[0], w[1], w[2], w[3]);
          if (CAL == PLANT) spin(200);
          Acc<SP>::ld64v(xl + 8 + z, r[2], r[3]);
        }
        for (int i = k0; i < k0 + kn; ++i)
          if (r[i] != w[i]) bad = true;
      }
    } else if (ORDER == LS) {
      if (CAL == PLANT) spin(200);  // before the pair: lets the planters, slower per slot, get ahead (run 5's shared LS
                                    // plant rows, without it, fired in 0-0.02%)
      if (NFIRST) {
        if (PAIR == 0) {
          r[1] = Acc<SP>::ld32(x + 4);
          Acc<SP>::st64w(x + z, w[0], w[1]);
        } else {
          Acc<SP>::ld64v(x + 8, r[2], r[3]);
          Acc<SP>::st128(x + z, w[0], w[1], w[2], w[3]);
        }
      } else {
        if (PAIR == 0) {
          Acc<SP>::ld64(x, r[0], r[1]);
          Acc<SP>::st32(x + 4 + z, n[0]);
        } else {
          Acc<SP>::ld128(x, r[0], r[1], r[2], r[3]);
          Acc<SP>::st64(x + 8 + z, n[0], n[1]);
        }
      }
      // the loaded words' only use in the loop: a generic store after the measured store (it may alias it, so ptxas
      // keeps it after); a compare here was scheduled before the measured store, which then waited on the load
      const uint64_t rs = (uint64_t)(res + (uint64_t)slot * 4) + z;
      asm volatile("st.v4.u32 [%0], {%1, %2, %3, %4};" ::"l"(rs), "r"(r[0]), "r"(r[1]), "r"(r[2]), "r"(r[3]) : "memory");
    } else {  // SS: checked after the launch (global) or after the barrier (shared)
      if (NFIRST) {
        if (PAIR == 0) {
          Acc<SP>::st32(x + 4, n[0]);
          Acc<SP>::st64w(x + z, w[0], w[1]);
        } else {
          Acc<SP>::st64(x + 8, n[0], n[1]);
          Acc<SP>::st128(x + z, w[0], w[1], w[2], w[3]);
        }
      } else {
        if (PAIR == 0) {
          Acc<SP>::st64w(x, w[0], w[1]);
          Acc<SP>::st32(x + 4 + z, n[0]);
        } else {
          Acc<SP>::st128(x, w[0], w[1], w[2], w[3]);
          Acc<SP>::st64(x + 8 + z, n[0], n[1]);
        }
      }
    }
    if (ORDER == SL) {
      ++checked;
      if (bad) {
        ++wrong;
        if (!first) first = r[k0];
      }
      if (odd) ++other;
    }
  }
  if (CAL == PLANT) *(volatile uint32_t*)(sm + fl + 4 * tid) = 1;
  if (ORDER == LS) {  // the loaded words, checked after the loop
    for (uint32_t t = 0; t < TRIALS; ++t) {
      const uint32_t slot = gt * TRIALS + t;
      const uint32_t* r = res + (uint64_t)slot * 4;
      const int nw = PAIR ? 4 : 2, k0 = PAIR ? 2 : 1, kn = PAIR ? 2 : 1;
      bool bad = false, odd = false;
      for (int i = 0; i < nw; ++i) {
        const bool ov = i >= k0 && i < k0 + kn;
        if (NFIRST && !ov) continue;  // the narrow load read only the overlapping words
        const uint32_t nv = NFIRST ? wideW(slot, i) : (ov ? narrowW(slot, i - k0) : 0);
        if (ov && r[i] == nv) bad = true;
        else if (r[i] != oldw(slot, i)) odd = true;
      }
      ++checked;
      if (bad) {
        ++wrong;
        if (!first) first = r[k0];
      }
      if (odd) ++other;
    }
  }
  if (ORDER == SS) {  // memory's final state: shared reread volatile, global from L2 (ld.relaxed.gpu)
    __syncthreads();
    __threadfence();
    for (uint32_t t = 0; t < TRIALS; ++t) {
      const uint32_t slot = gt * TRIALS + t;
      const int nw = PAIR ? 4 : 2, k0 = PAIR ? 2 : 1, kn = PAIR ? 2 : 1;
      bool bad = false, odd = false;
      for (int i = 0; i < nw; ++i) {
        uint32_t v;
        if (SH) v = ((volatile const uint32_t*)(sm + SOFF(t, tid)))[i];
        else asm volatile("ld.relaxed.gpu.global.u32 %0, [%1];" : "=r"(v) : "l"(__cvta_generic_to_global(g1 + (uint64_t)slot * LINE + offs(PAIR, t) + 4 * i)) : "memory");
        const bool ov = i >= k0 && i < k0 + kn;
        const uint32_t want = ov ? (NFIRST ? wideW(slot, i) : narrowW(slot, i - k0)) : wideW(slot, i);
        const uint32_t loser = ov ? (NFIRST ? narrowW(slot, i - k0) : wideW(slot, i)) : 0;
        if (v != want) {
          if (ov && v == loser) bad = true;
          else odd = true;
        }
      }
      ++checked;
      if (bad) ++wrong;
      if (odd) ++other;
    }
  }
  atomicAdd(cnt + 0, (unsigned long long)checked);
  atomicAdd(cnt + 1, (unsigned long long)wrong);
  atomicAdd(cnt + 2, (unsigned long long)other);
  if (first) atomicCAS(cnt + 3, 0ull, (unsigned long long)first);
  if (sink == 0x12345678u) atomicAdd(cnt + 4, 1ull);
}

// Two warps: writer warp 0 lane i, reader warp 1 lane i. FL 0 ra, 1 rx, 2 ff. PG: payload global (1) or shared (0).
// NF: the writer stores the narrow u32 at x+4 and the reader loads the u64 at x (1), or the reverse (0).
template <int PG, int FL, int NF, int AL>
__global__ void __launch_bounds__(64) mp(char* g1, char* g2, unsigned long long* cnt) {
  extern __shared__ __align__(128) char sm[];
  const uint32_t tid = threadIdx.x, lane = tid & 31, warp = tid >> 5;
  const uint32_t flagb = (uint32_t)__cvta_generic_to_shared(sm) + 64 * 1024;
  const uint32_t pair = blockIdx.x * 32 + lane;
  uint32_t checked = 0, stale = 0, other = 0;
  for (uint32_t t = 0; t < TRIALS; ++t) {
    const uint32_t slot = pair * TRIALS + t;
    const uint32_t fa = flagb + (t * 32 + lane) * 4;
    uint64_t x;
    uint64_t xr;  // the reader's mapping
    if (PG) x = (uint64_t)__cvta_generic_to_global(g1 + (uint64_t)slot * LINE + offs(0, t));
    else x = (uint64_t)__cvta_generic_to_shared(sm) + (t * 32 + lane) * 16 + 8 * (t & 1);  // 32 KiB of slots
    xr = AL ? (uint64_t)__cvta_generic_to_global(g2 + (uint64_t)slot * LINE + offs(0, t)) : x;
    if (!PG && warp == 0) {
      Acc<S>::st64w(x, oldw(slot, 0), oldw(slot, 1));
      asm volatile("st.shared.u32 [%0], 0;" ::"r"(fa) : "memory");
    }
    if (PG && warp == 0) asm volatile("st.shared.u32 [%0], 0;" ::"r"(fa) : "memory");
    asm volatile("bar.sync 1, 64;" ::: "memory");
    uint32_t pre0 = 0, pre1 = 0;
    if (warp == 1) {  // the reader's first load of the slot (old)
      if (PG) Acc<G>::ld64(xr, pre0, pre1);
      else Acc<S>::ld64(x, pre0, pre1);
    }
    asm volatile("bar.sync 1, 64;" ::: "memory");
    if (warp == 0) {
      spin(mix(slot) & 1023);
      if (FL == 2 || FL == 3) asm volatile("st.volatile.shared.u32 [%0], 1;" ::"r"(fa) : "memory");
      if (FL == 3) spin(300);
      if (NF) {
        if (PG) Acc<G>::st32(x + 4, narrowW(slot, 0));
        else Acc<S>::st32(x + 4, narrowW(slot, 0));
      } else {
        if (PG) Acc<G>::st64w(x, wideW(slot, 0), wideW(slot, 1));
        else Acc<S>::st64w(x, wideW(slot, 0), wideW(slot, 1));
      }
      if (FL == 0) asm volatile("st.release.cta.shared.u32 [%0], 1;" ::"r"(fa) : "memory");
      if (FL == 1) asm volatile("st.volatile.shared.u32 [%0], 1;" ::"r"(fa) : "memory");
    } else {
      uint32_t f = 0;
      do {
        if (FL == 0) asm volatile("ld.acquire.cta.shared.u32 %0, [%1];" : "=r"(f) : "r"(fa) : "memory");
        else asm volatile("ld.volatile.shared.u32 %0, [%1];" : "=r"(f) : "r"(fa) : "memory");
      } while (f == 0);
      uint32_t r0 = 0, r1 = 0;
      if (NF) {
        if (PG) Acc<G>::ld64(xr, r0, r1);
        else Acc<S>::ld64(x, r0, r1);
      } else {
        r1 = PG ? Acc<G>::ld32(xr + 4) : Acc<S>::ld32(x + 4);
      }
      ++checked;
      const uint32_t want = NF ? narrowW(slot, 0) : wideW(slot, 1);
      if (r1 == oldw(slot, 1)) ++stale;
      else if (r1 != want) ++other;
      // both words of each 64-bit load are used, so ptxas keeps them 64-bit (run 3's build narrowed the reader's
      // u64 at x to a u32 at x+4, the same start as the writer's)
      if (NF && r0 != oldw(slot, 0)) ++other;
      if ((pre0 ^ pre1) == 0x12345678u) ++other;
    }
  }
  if (warp == 1) {
    atomicAdd(cnt + 0, (unsigned long long)checked);
    atomicAdd(cnt + 1, (unsigned long long)stale);
    atomicAdd(cnt + 2, (unsigned long long)other);
  }
}

template <int PAIR> __global__ void init(char* g1, uint32_t nslots) {
  for (uint32_t s = blockIdx.x * blockDim.x + threadIdx.x; s < nslots; s += gridDim.x * blockDim.x) {
    uint32_t* p = (uint32_t*)(g1 + (uint64_t)s * LINE + offs(PAIR, s % TRIALS));
    for (int i = 0; i < (PAIR ? 4 : 2); ++i) p[i] = oldw(s, i);  // the pair's bytes only (P64 at 120 ends the line)
  }
}

typedef void (*OneK)(char*, char*, unsigned long long*, uint32_t*, const uint32_t*);
typedef void (*MpK)(char*, char*, unsigned long long*);
struct Row {
  std::string name;
  OneK one;
  MpK mp;
  int pair, sh;
};
static std::vector<Row> rows;
static const char* kSp[4] = {"g", "s", "gen_g", "gen_s"};
static const char* kOrd[3] = {"sl", "ls", "ss"};
template <int SP, int PAIR, int ORDER, int NF, int HIT, int CAL> static void addOne() {
  std::string n = std::string(CAL == ALIAS ? "cal_alias_" : CAL == PLANT ? "cal_plant_" : "q_") + kSp[SP] + "_" +
                  (PAIR ? "v4v2_" : "u64u32_") + kOrd[ORDER] + (NF ? "_nfirst" : "_wfirst") +
                  ((SP == G || SP == GG) ? (HIT ? "_hit" : "_miss") : "");
  rows.push_back({n, one<SP, PAIR, ORDER, NF, HIT, CAL>, nullptr, PAIR, SP == S || SP == GS});
}
template <int SP, int PAIR, int ORDER, int NF> static void addCache() {
  if (SP == G || SP == GG) {
    addOne<SP, PAIR, ORDER, NF, 1, NONE>();
    addOne<SP, PAIR, ORDER, NF, 0, NONE>();
  } else {
    addOne<SP, PAIR, ORDER, NF, 0, NONE>();
  }
}
template <int SP, int PAIR> static void addOrders() {
  addCache<SP, PAIR, SL, 1>();
  addCache<SP, PAIR, SL, 0>();
  addCache<SP, PAIR, LS, 1>();
  addCache<SP, PAIR, LS, 0>();
  addCache<SP, PAIR, SS, 1>();
  addCache<SP, PAIR, SS, 0>();
}
template <int SP> static void addPairs() {
  addOrders<SP, 0>();
  addOrders<SP, 1>();
}
template <int SP, int PAIR> static void addPlants() {  // every order and first; global and generic-global also hit
  addOne<SP, PAIR, SL, 1, 0, PLANT>();
  addOne<SP, PAIR, SL, 0, 0, PLANT>();
  addOne<SP, PAIR, LS, 1, 0, PLANT>();
  addOne<SP, PAIR, LS, 0, 0, PLANT>();
  addOne<SP, PAIR, SS, 1, 0, PLANT>();
  addOne<SP, PAIR, SS, 0, 0, PLANT>();
  if (SP == G || SP == GG) {
    addOne<SP, PAIR, SL, 1, 1, PLANT>();
    addOne<SP, PAIR, SL, 0, 1, PLANT>();
    addOne<SP, PAIR, LS, 1, 1, PLANT>();
    addOne<SP, PAIR, LS, 0, 1, PLANT>();
    addOne<SP, PAIR, SS, 1, 1, PLANT>();
    addOne<SP, PAIR, SS, 0, 1, PLANT>();
  }
}
template <int PG, int FL, int NF, int AL = 0> static void addMp() {
  const char* fl[4] = {"ra", "rx", "ff", "ffd"};
  std::string n = std::string(FL == 0 && !AL ? "q_mp_" : "cal_mp_") + (AL ? "alias_" : "") + (PG ? "g_" : "s_") + fl[FL] +
                  (NF ? "_nfirst" : "_wfirst");
  rows.push_back({n, nullptr, mp<PG, FL, NF, AL>, 0, !PG});
}

int main(int argc, char** argv) {
  const int launches = argc > 1 ? atoi(argv[1]) : 4;
  const char* only = argc > 2 ? argv[2] : nullptr;
  CU(cuInit(0));
  CK(cudaFree(0));
  CUdevice dev;
  CU(cuCtxGetDevice(&dev));
  int sms = 0;
  CK(cudaDeviceGetAttribute(&sms, cudaDevAttrMultiProcessorCount, 0));
  cudaDeviceProp pr;
  CK(cudaGetDeviceProperties(&pr, 0));
  const int grid = 2 * sms;
  const uint32_t nslots = grid * THREADS * TRIALS;
  // Two virtual mappings (VA1 = g1, VA2 = g2) of one physical allocation.
  CUmemAllocationProp prop = {};
  prop.type = CU_MEM_ALLOCATION_TYPE_PINNED;
  prop.location.type = CU_MEM_LOCATION_TYPE_DEVICE;
  prop.location.id = dev;
  size_t gran = 0;
  CU(cuMemGetAllocationGranularity(&gran, &prop, CU_MEM_ALLOC_GRANULARITY_MINIMUM));
  size_t bytes = ((size_t)nslots * LINE + gran - 1) / gran * gran;
  CUmemGenericAllocationHandle h;
  CU(cuMemCreate(&h, bytes, &prop, 0));
  CUdeviceptr va1, va2;
  CU(cuMemAddressReserve(&va1, bytes, 0, 0, 0));
  CU(cuMemAddressReserve(&va2, bytes, 0, 0, 0));
  CU(cuMemMap(va1, bytes, 0, h, 0));
  CU(cuMemMap(va2, bytes, 0, h, 0));
  CUmemAccessDesc acc = {};
  acc.location = prop.location;
  acc.flags = CU_MEM_ACCESS_FLAGS_PROT_READWRITE;
  CU(cuMemSetAccess(va1, bytes, &acc, 1));
  CU(cuMemSetAccess(va2, bytes, &acc, 1));
  char* g1 = (char*)va1;
  char* g2 = (char*)va2;
  {  // the alias check: a word written through VA1 read through VA2
    uint32_t v = 0x5eed5eed, r = 0;
    CK(cudaMemcpy(g1, &v, 4, cudaMemcpyHostToDevice));
    CK(cudaMemcpy(&r, g2, 4, cudaMemcpyDeviceToHost));
    printf("device %s sms %d grid %d threads %d trials %d slots %u bytes %zu aliased %d\n", pr.name, sms, grid, THREADS,
           TRIALS, nslots, bytes, r == v);
  }
  unsigned long long* cnt;
  CK(cudaMalloc(&cnt, 8 * sizeof(unsigned long long)));
  uint32_t *res, *zp;  // the LS rows' loaded words (16 bytes per slot); a zero word
  CK(cudaMalloc(&res, (size_t)nslots * 16));
  CK(cudaMalloc(&zp, 4));
  CK(cudaMemset(zp, 0, 4));
  addPairs<G>();
  addPairs<S>();
  addPairs<GG>();
  addPairs<GS>();
  addOne<G, 0, SL, 1, 1, ALIAS>();
  addOne<G, 1, SL, 1, 1, ALIAS>();
  addOne<G, 0, SL, 0, 1, ALIAS>();
  addOne<G, 1, SL, 0, 1, ALIAS>();
  addOne<GG, 0, SL, 1, 1, ALIAS>();
  addOne<GG, 1, SL, 1, 1, ALIAS>();
  addOne<GG, 0, SL, 0, 1, ALIAS>();
  addOne<GG, 1, SL, 0, 1, ALIAS>();
  addPlants<G, 0>();
  addPlants<G, 1>();
  addPlants<S, 0>();
  addPlants<S, 1>();
  addPlants<GG, 0>();
  addPlants<GG, 1>();
  addPlants<GS, 0>();
  addPlants<GS, 1>();
  addMp<1, 0, 1>();
  addMp<1, 1, 1>();
  addMp<1, 2, 1>();
  addMp<1, 3, 1>();
  addMp<1, 0, 1, 1>();
  addMp<1, 0, 0>();
  addMp<1, 1, 0>();
  addMp<1, 2, 0>();
  addMp<1, 3, 0>();
  addMp<1, 0, 0, 1>();
  addMp<0, 0, 1>();
  addMp<0, 1, 1>();
  addMp<0, 2, 1>();
  addMp<0, 3, 1>();
  addMp<0, 0, 0>();
  addMp<0, 1, 0>();
  addMp<0, 2, 0>();
  addMp<0, 3, 0>();
  for (auto& r : rows) {
    if (only && !strstr(r.name.c_str(), only)) continue;
    unsigned long long tot[5] = {0, 0, 0, 0, 0};
    if (r.one) {
      const int dyn = r.sh ? DYN_ONE : strstr(r.name.c_str(), "plant") ? 4 * THREADS : 0;
      CK(cudaFuncSetAttribute(r.one, cudaFuncAttributeMaxDynamicSharedMemorySize, DYN_ONE));
      for (int L = 0; L < launches; ++L) {
        if (!r.sh) {
          if (r.pair) init<1><<<4 * sms, 256>>>(g1, nslots);
          else init<0><<<4 * sms, 256>>>(g1, nslots);
        }
        CK(cudaMemset(cnt, 0, 8 * sizeof(unsigned long long)));
        r.one<<<grid, THREADS, dyn>>>(g1, g2, cnt, res, zp);
        CK(cudaGetLastError());
        CK(cudaDeviceSynchronize());
        unsigned long long hc[5];
        CK(cudaMemcpy(hc, cnt, sizeof(hc), cudaMemcpyDeviceToHost));
        for (int i = 0; i < 3; ++i) tot[i] += hc[i];
        if (!tot[3] && hc[3]) tot[3] = hc[3];
      }
    } else {
      const int dyn = 72 * 1024;
      CK(cudaFuncSetAttribute(r.mp, cudaFuncAttributeMaxDynamicSharedMemorySize, dyn));
      for (int L = 0; L < launches; ++L) {
        init<0><<<4 * sms, 256>>>(g1, nslots);
        CK(cudaMemset(cnt, 0, 8 * sizeof(unsigned long long)));
        r.mp<<<2 * sms, 64, dyn>>>(g1, g2, cnt);
        CK(cudaGetLastError());
        CK(cudaDeviceSynchronize());
        unsigned long long hc[5];
        CK(cudaMemcpy(hc, cnt, sizeof(hc), cudaMemcpyDeviceToHost));
        for (int i = 0; i < 3; ++i) tot[i] += hc[i];
      }
    }
    printf("row %-32s launches %d checked %llu wrong %llu other %llu first_wrong 0x%llx\n", r.name.c_str(), launches,
           tot[0], tot[1], tot[2], tot[3]);
    fflush(stdout);
  }
  printf("done\n");
  return 0;
}
