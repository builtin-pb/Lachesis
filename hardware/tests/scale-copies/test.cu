// scale-copies: does a tcgen05.cp still pending at the same thread's next tcgen05.mma land before that MMA's reads of its
// scale factors (or of an A in Tensor Memory) when the copy's address is none of the MMA's operand addresses? PTX pipelines
// the pair at "same N and address" (S:41183). B300 (sm_103a). Built on T918's test (64 copies, then the MMA at once; the
// same MMA from another warp as the calibration) and mma-blockscale's block-scaled forms and layout (T1570).
//
// A trial: every scale (or A) cell is set to its old value by copies that are waited for; then a queue; then the copies of
// the new values; then the MMA, N 256, not accumulating, whose D says for each cell which values it read.
//   KIND 0: kind::mxf8f6f4.block_scale (UE8M0), 1: kind::mxf4nvf4.block_scale.block16 (UE4M3), 2: kind::f16, A in Tensor Memory
//   KIND 3: kind::mxf4.block_scale.block32, 4: kind::mxf4nvf4.block_scale.block32 (UE8M0), 5: kind::tf32, A in Tensor Memory
//   PLACE (the copies, in order; sfa and sfb are the MMA's operand addresses, scale_B is 8 columns wide):
//     0: [sfa], [sfb], [sfb+4], .32x128b.warpx4 (FlashInfer's per-MMA copies)     1: [sfa], [sfb+4], [sfb]
//     2: [sfb+4] alone            3: [sfa-4], .128x256b (holds the operand's address, is not at it)
//     4: [sfb], .32x128b.warpx4, then [sfb+4], .128x256b (a copy of eight times the bytes, so longer in flight)
//     5: [a], [a+4], .128x128b (KINDs 2, 5)     6, 7: [sfb], [sfb+4], .64x128b.warpx2::02_13, ::01_23
//   MODE 0: the MMA at once (the question)     6: the same with a clock read after the last copy and after the MMA (the offset, an upper bound, binned)
//        1: commit and wait before the MMA (control: every cell new)     2: the MMA first (detector: every cell old)
//        5: warp 1 issues the MMA, after a flag (set 8 queued copies, or all 8 queued MMAs, before the copies) and a spin (calibration)
//        7: no MMA; the issuing warp loads the last copy's columns at once (are the copies pending at the next instruction?)
//   QT 0: a queue of 60 copies .128x256b to other columns     1: of 8 MMAs (N 128) on other columns and old scales     2: none
//      3: of 16 such MMAs, then 12 such copies
#include <cuda_runtime.h>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { printf("CUDA_ERROR %s at %s:%d\n", cudaGetErrorString(e_), __FILE__, __LINE__); exit(2); } } while (0)

typedef unsigned long long u64;
constexpr int NB = 9;            // offset bins, SM cycles from a clock read after the last copy's issue to one after the MMA's, in both clocked modes
constexpr int NC = 5;            // cell counts: 0 all new, 1 stale scale_A, 2 stale first half (scale_B's or A's first 4 columns), 3 stale second half, 4 other
constexpr int NCNT = NB * (NC + 1);
constexpr uint32_t SR = 256;     // the scale region, columns 256..287
constexpr uint32_t SQ = 256, SFA = 268, SFB = 276, AT = 272;   // operand addresses; SQ: the queue MMAs' (old) scales
constexpr uint32_t JUNK = 288;   // columns 288..511: the queue's

__device__ __forceinline__ uint32_t sa(const void* p) { return (uint32_t)__cvta_generic_to_shared(p); }
__device__ __forceinline__ uint64_t desc(uint32_t a, uint32_t lbo, uint32_t sbo) {
  return (uint64_t)((a & 0x3ffffu) >> 4) | ((uint64_t)((lbo >> 4) & 0x3fffu) << 16) | ((uint64_t)((sbo >> 4) & 0x3fffu) << 32) | ((uint64_t)1 << 46);
}
__device__ __forceinline__ long long clk() { long long c; asm volatile("mov.u64 %0, %%clock64;" : "=l"(c) :: "memory"); return c; }

#define CPG(SHAPE) do { if constexpr (G == 1) asm volatile("tcgen05.cp.cta_group::1." SHAPE " [%0], %1;" :: "r"(t), "l"(d) : "memory"); \
  else asm volatile("tcgen05.cp.cta_group::2." SHAPE " [%0], %1;" :: "r"(t), "l"(d) : "memory"); } while (0)
template <int G> __device__ __forceinline__ void cp256(uint32_t t, uint64_t d) { CPG("128x256b"); }
template <int G> __device__ __forceinline__ void cp128(uint32_t t, uint64_t d) { CPG("128x128b"); }
template <int G> __device__ __forceinline__ void cp64a(uint32_t t, uint64_t d) { CPG("64x128b.warpx2::02_13"); }
template <int G> __device__ __forceinline__ void cp64b(uint32_t t, uint64_t d) { CPG("64x128b.warpx2::01_23"); }
template <int G> __device__ __forceinline__ void cp32(uint32_t t, uint64_t d) { CPG("32x128b.warpx4"); }

template <int G, int KIND>
__device__ __forceinline__ void mma(uint32_t d, uint64_t da, uint32_t ta, uint64_t db, uint32_t id, uint32_t sfa, uint32_t sfb) {
  if constexpr (KIND == 0 && G == 1) asm volatile("tcgen05.mma.cta_group::1.kind::mxf8f6f4.block_scale [%0], %1, %2, %3, [%4], [%5], 0;" :: "r"(d), "l"(da), "l"(db), "r"(id), "r"(sfa), "r"(sfb) : "memory");
  if constexpr (KIND == 0 && G == 2) asm volatile("tcgen05.mma.cta_group::2.kind::mxf8f6f4.block_scale [%0], %1, %2, %3, [%4], [%5], 0;" :: "r"(d), "l"(da), "l"(db), "r"(id), "r"(sfa), "r"(sfb) : "memory");
  if constexpr (KIND == 1 && G == 1) asm volatile("tcgen05.mma.cta_group::1.kind::mxf4nvf4.block_scale.block16 [%0], %1, %2, %3, [%4], [%5], 0;" :: "r"(d), "l"(da), "l"(db), "r"(id), "r"(sfa), "r"(sfb) : "memory");
  if constexpr (KIND == 1 && G == 2) asm volatile("tcgen05.mma.cta_group::2.kind::mxf4nvf4.block_scale.block16 [%0], %1, %2, %3, [%4], [%5], 0;" :: "r"(d), "l"(da), "l"(db), "r"(id), "r"(sfa), "r"(sfb) : "memory");
  if constexpr (KIND == 2 && G == 1) asm volatile("tcgen05.mma.cta_group::1.kind::f16 [%0], [%1], %2, %3, 0;" :: "r"(d), "r"(ta), "l"(db), "r"(id) : "memory");
  if constexpr (KIND == 2 && G == 2) asm volatile("tcgen05.mma.cta_group::2.kind::f16 [%0], [%1], %2, %3, 0;" :: "r"(d), "r"(ta), "l"(db), "r"(id) : "memory");
  if constexpr (KIND == 3 && G == 1) asm volatile("tcgen05.mma.cta_group::1.kind::mxf4.block_scale.block32 [%0], %1, %2, %3, [%4], [%5], 0;" :: "r"(d), "l"(da), "l"(db), "r"(id), "r"(sfa), "r"(sfb) : "memory");
  if constexpr (KIND == 3 && G == 2) asm volatile("tcgen05.mma.cta_group::2.kind::mxf4.block_scale.block32 [%0], %1, %2, %3, [%4], [%5], 0;" :: "r"(d), "l"(da), "l"(db), "r"(id), "r"(sfa), "r"(sfb) : "memory");
  if constexpr (KIND == 4 && G == 1) asm volatile("tcgen05.mma.cta_group::1.kind::mxf4nvf4.block_scale.block32 [%0], %1, %2, %3, [%4], [%5], 0;" :: "r"(d), "l"(da), "l"(db), "r"(id), "r"(sfa), "r"(sfb) : "memory");
  if constexpr (KIND == 4 && G == 2) asm volatile("tcgen05.mma.cta_group::2.kind::mxf4nvf4.block_scale.block32 [%0], %1, %2, %3, [%4], [%5], 0;" :: "r"(d), "l"(da), "l"(db), "r"(id), "r"(sfa), "r"(sfb) : "memory");
  if constexpr (KIND == 5 && G == 1) asm volatile("tcgen05.mma.cta_group::1.kind::tf32 [%0], [%1], %2, %3, 0;" :: "r"(d), "r"(ta), "l"(db), "r"(id) : "memory");
  if constexpr (KIND == 5 && G == 2) asm volatile("tcgen05.mma.cta_group::2.kind::tf32 [%0], [%1], %2, %3, 0;" :: "r"(d), "r"(ta), "l"(db), "r"(id) : "memory");
}
template <int G> __device__ __forceinline__ void commit(uint32_t b) {
  if constexpr (G == 1) asm volatile("tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [%0];" :: "r"(b) : "memory");
  else asm volatile("tcgen05.commit.cta_group::2.mbarrier::arrive::one.shared::cluster.multicast::cluster.b64 [%0], %1;" :: "r"(b), "h"((unsigned short)3) : "memory");
}
__device__ __forceinline__ void waitbar(uint32_t b, uint32_t phase) {
  u64 t0, t1; asm volatile("mov.u64 %0, %%globaltimer;" : "=l"(t0));
  for (;;) {
    uint32_t r;
    asm volatile("{ .reg .pred p; mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 p, [%1], %2; selp.u32 %0, 1, 0, p; }" : "=r"(r) : "r"(b), "r"(phase) : "memory");
    if (r) break;
    asm volatile("mov.u64 %0, %%globaltimer;" : "=l"(t1));
    if (t1 - t0 > 1000000000ull) asm volatile("trap;");
  }
  asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
}
#define W32(v) "=r"(v[0]), "=r"(v[1]), "=r"(v[2]), "=r"(v[3]), "=r"(v[4]), "=r"(v[5]), "=r"(v[6]), "=r"(v[7]), \
  "=r"(v[8]), "=r"(v[9]), "=r"(v[10]), "=r"(v[11]), "=r"(v[12]), "=r"(v[13]), "=r"(v[14]), "=r"(v[15]), \
  "=r"(v[16]), "=r"(v[17]), "=r"(v[18]), "=r"(v[19]), "=r"(v[20]), "=r"(v[21]), "=r"(v[22]), "=r"(v[23]), \
  "=r"(v[24]), "=r"(v[25]), "=r"(v[26]), "=r"(v[27]), "=r"(v[28]), "=r"(v[29]), "=r"(v[30]), "=r"(v[31])
__device__ __forceinline__ void tld32(uint32_t a, uint32_t (&v)[32]) {
  asm volatile("tcgen05.ld.sync.aligned.32x32b.x32.b32 {%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15,%16,%17,%18,%19,%20,%21,%22,%23,%24,%25,%26,%27,%28,%29,%30,%31}, [%32];\n"
    "tcgen05.wait::ld.sync.aligned;" : W32(v) : "r"(a) : "memory");
}
__device__ __forceinline__ void tld4(uint32_t a, uint32_t (&v)[4]) {
  asm volatile("tcgen05.ld.sync.aligned.32x32b.x4.b32 {%0,%1,%2,%3}, [%4];\ntcgen05.wait::ld.sync.aligned;" : "=r"(v[0]), "=r"(v[1]), "=r"(v[2]), "=r"(v[3]) : "r"(a) : "memory");
}
__device__ __forceinline__ int binOf(long long d) {
  const long long e[NB - 1] = {0, 16, 32, 48, 64, 96, 128, 256};
  int b = 0; while (b < NB - 1 && d >= e[b]) ++b; return b;
}

// Which scales the MMA is expected to read new, by PLACE.
__host__ __device__ constexpr bool newA(int P) { return P == 0 || P == 1 || P == 3; }
__host__ __device__ constexpr bool newB1(int P) { return P != 2 && P != 3; }
__host__ __device__ constexpr bool newB2(int P) { return P != 3; }

template <int G> __device__ __forceinline__ void sync_all() {
  if constexpr (G == 1) __syncthreads();
  else asm volatile("barrier.cluster.arrive.release.aligned;\n\tbarrier.cluster.wait.acquire.aligned;" ::: "memory");
}

template <int G, int KIND, int PLACE, int MODE, int QT>
__global__ void __launch_bounds__(128) probe(u64* counts, int* bins, int iterations, int spin) {
  __shared__ __align__(1024) uint32_t sOld[1024], sNewA[1024], sNewB[1024];
  __shared__ __align__(1024) uint32_t A[1024], B[2048];
  __shared__ __align__(8) u64 bar, bar2;
  __shared__ uint32_t allocated;
  __shared__ long long tCopy, tMma;
  __shared__ volatile int flag;
  __shared__ int sBin;
  const int tid = threadIdx.x, warp = tid >> 5;
  uint32_t rank = 0, cluster = 0;
  if constexpr (G == 2) { asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(rank)); asm volatile("mov.u32 %0, %%clusterid.x;" : "=r"(cluster)); }
  else cluster = blockIdx.x;
  // UE8M0: 1, 4, 2 = 7F, 81, 80. UE4M3: 38, 48, 40. KIND 2: A's halves 1.0 (old) and 2.0 (new).
  // KIND 5: A's tf32 cells 1.0 and 2.0.
  constexpr bool E8 = KIND == 0 || KIND == 3 || KIND == 4, TA = KIND == 2 || KIND == 5;
  const uint32_t vOld = E8 ? 0x7F7F7F7Fu : KIND == 1 ? 0x38383838u : KIND == 2 ? 0x3C003C00u : 0x3F800000u;
  const uint32_t vA = E8 ? 0x81818181u : KIND == 1 ? 0x48484848u : KIND == 2 ? 0x40004000u : 0x40000000u;
  const uint32_t vB = E8 ? 0x80808080u : KIND == 1 ? 0x40404040u : KIND == 2 ? 0x40004000u : 0x40000000u;
  const uint32_t one = KIND == 0 ? 0x38383838u : 0x22222222u;    // E4M3 1.0; E2M1 1.0 twice a byte
  for (int i = tid; i < 1024; i += 128) { sOld[i] = vOld; sNewA[i] = vA; sNewB[i] = vB; A[i] = one; }
  // B: every element 1.0; for KINDs 2 and 5 the later half of K (the second 16-byte granule of a column, 128 bytes on) are 2.0.
  for (int i = tid; i < 2048; i += 128) B[i] = !TA ? one : (i / 32) % 2 ? vB : vOld;
  if (tid == 0) {
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(sa(&bar)) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 2;" :: "r"(sa(&bar2)) : "memory");
    tCopy = 0; tMma = 0; flag = 0; sBin = 0;
  }
  asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
  __syncthreads();
  if (warp == 0) {
    if constexpr (G == 1) {
      asm volatile("tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [%0], 512;" :: "r"(sa(&allocated)) : "memory");
      asm volatile("tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;" ::: "memory");
    } else {
      asm volatile("tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [%0], 512;" :: "r"(sa(&allocated)) : "memory");
      asm volatile("tcgen05.relinquish_alloc_permit.cta_group::2.sync.aligned;" ::: "memory");
    }
  }
  asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
  sync_all<G>();
  asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
  const uint32_t T = allocated, mb = sa(&bar), mb2 = sa(&bar2);
  const uint32_t M = G == 2 ? 2u : 1u;
  const uint32_t idb = KIND == 0 ? 0x00800000u : KIND == 1 ? 0x480u : KIND == 2 ? 0x10u : KIND == 5 ? 0x910u : 0x00800480u;
  const uint32_t id = idb | (M << 27) | (32u << 17), idq = idb | (M << 27) | (16u << 17);     // N 256; the queue's N 128
  const uint64_t dA = desc(sa(A), 128, 256), dB = desc(sa(B), 128, 256);
  const uint64_t cOld = desc(sa(sOld), 128, 256), cA = desc(sa(sNewA), 128, 256), cB = desc(sa(sNewB), 128, 256);
  const uint64_t nA = desc(sa(sNewA), 0, 128), nB = desc(sa(sNewB), 0, 128);
  const uint32_t lanes = (uint32_t)(32 * warp) << 16;
  uint32_t phase = 0, phase2 = 0;
  u64 cnt[NCNT]; for (int i = 0; i < NCNT; ++i) cnt[i] = 0;

  auto queue = [&](bool sig, int v) {
    if constexpr (QT == 0) {
#pragma unroll
      for (int c = 0; c < 52; ++c) cp256<G>(T + JUNK + 8 * (c % 28), cOld);
      if (sig) flag = v;
#pragma unroll
      for (int c = 52; c < 60; ++c) cp256<G>(T + JUNK + 8 * (c % 28), cOld);
    } else if constexpr (QT == 1) {
      if (sig) flag = v;
#pragma unroll
      for (int c = 0; c < 8; ++c) mma<G, KIND>(T + JUNK, dA, T + SQ, dB, idq, T + SQ, T + SQ);
    } else if constexpr (QT == 3) {
#pragma unroll
      for (int c = 0; c < 16; ++c) mma<G, KIND>(T + JUNK, dA, T + SQ, dB, idq, T + SQ, T + SQ);
#pragma unroll
      for (int c = 0; c < 4; ++c) cp256<G>(T + JUNK + 128 + 8 * c, cOld);
      if (sig) flag = v;
#pragma unroll
      for (int c = 4; c < 12; ++c) cp256<G>(T + JUNK + 128 + 8 * c, cOld);
    } else if (sig) flag = v;
  };
  auto copies = [&]() {
    if constexpr (PLACE == 0) { cp32<G>(T + SFA, nA); cp32<G>(T + SFB, nB); cp32<G>(T + SFB + 4, nB); }
    if constexpr (PLACE == 1) { cp32<G>(T + SFA, nA); cp32<G>(T + SFB + 4, nB); cp32<G>(T + SFB, nB); }
    if constexpr (PLACE == 2) cp32<G>(T + SFB + 4, nB);
    if constexpr (PLACE == 3) cp256<G>(T + SFA - 4, cA);
    if constexpr (PLACE == 4) { cp32<G>(T + SFB, nB); cp256<G>(T + SFB + 4, cB); }
    if constexpr (PLACE == 5) { cp128<G>(T + AT, cB); cp128<G>(T + AT + 4, cB); }
    if constexpr (PLACE == 6) { cp64a<G>(T + SFB, nB); cp64a<G>(T + SFB + 4, nB); }
    if constexpr (PLACE == 7) { cp64b<G>(T + SFB, nB); cp64b<G>(T + SFB + 4, nB); }
  };
  auto question = [&]() { mma<G, KIND>(T, dA, T + AT, dB, id, T + SFA, T + SFB); };

  for (int it = 0; it < iterations; ++it) {
    if (tid == 0 && rank == 0) {
#pragma unroll
      for (int c = 0; c < 4; ++c) cp256<G>(T + SR + 8 * c, cOld);
      commit<G>(mb);
    }
    waitbar(mb, phase); phase ^= 1;
    sync_all<G>();
    uint32_t probe4[4];
    if constexpr (MODE == 5) {
      if (tid == 0 && rank == 0) { queue(true, it + 1); copies(); const long long t = clk(); commit<G>(mb2); tCopy = t; }
      if (tid == 32 && rank == 0) {
        while (flag != it + 1) {}
        const long long t0 = clk(); while (clk() - t0 < spin) {}
        question(); const long long t = clk(); commit<G>(mb2); tMma = t;
      }
      waitbar(mb2, phase2); phase2 ^= 1;
    } else {
      if (tid == 0 && rank == 0) {
        if constexpr (MODE == 0) { queue(false, 0); copies(); question(); commit<G>(mb); }
        if constexpr (MODE == 6) { queue(false, 0); copies(); const long long t = clk(); question(); const long long t2 = clk(); commit<G>(mb); tCopy = t; tMma = t2; }
        if constexpr (MODE == 1) { queue(false, 0); copies(); commit<G>(mb); }
        if constexpr (MODE == 2) { queue(false, 0); question(); copies(); commit<G>(mb); }
        if constexpr (MODE == 7) { queue(false, 0); copies(); }
      }
      if constexpr (MODE == 7) {
        if (warp == 0) tld4(T + (PLACE == 5 ? AT + 4 : SFB + 4), probe4);
        if (tid == 0 && rank == 0) commit<G>(mb);
      }
      waitbar(mb, phase); phase ^= 1;
      if constexpr (MODE == 1) {
        sync_all<G>();
        if (tid == 0 && rank == 0) { question(); commit<G>(mb); }
        waitbar(mb, phase); phase ^= 1;
      }
    }
    __syncthreads();
    int bin = 0;
    if constexpr (MODE == 5 || MODE == 6) {
      if constexpr (G == 1) bin = binOf(tMma - tCopy);
      else {
        if (tid == 0 && rank == 0) atomicExch(bins + cluster, binOf(tMma - tCopy));
        sync_all<G>();
        if (tid == 0) sBin = atomicAdd(bins + cluster, 0);
        __syncthreads();
        bin = sBin;
      }
    }
    if (tid == 0) ++cnt[NB * NC + bin];
    if constexpr (MODE == 7) {
      if (warp == 0) for (int j = 0; j < 4; ++j) ++cnt[bin * NC + (probe4[j] == vB ? 0 : probe4[j] == vOld ? 3 : 4)];
    } else {
      for (int q = 0; q < 8; ++q) {
        uint32_t v[32];
        tld32(T + lanes + 32 * q, v);
        for (int j = 0; j < 32; ++j) {
          const float f = __uint_as_float(v[j]);
          int k;
          if constexpr (TA) { const float h = f * (KIND == 2 ? 1.f / 8 : 1.f / 4); k = h == 6.f ? 0 : h == 5.f ? 2 : h == 4.f ? 3 : h == 3.f ? 5 : 4; }   // 5: both halves old
          else {
            const float d = f * (KIND == 0 ? 1.f / 32 : 1.f / 64);
            const bool hi = q >= 4, nb = hi ? newB2(PLACE) : newB1(PLACE), na = newA(PLACE);
            const float want = (na ? 4.f : 1.f) * (nb ? 2.f : 1.f);
            const int b = hi ? 3 : 2;
            k = d == want ? 0 : (na && nb && d == 1.f) ? 5 : (na && 4.f * d == want) ? 1 : (nb && 2.f * d == want) ? b : 4;
            if (k == 5) { ++cnt[bin * NC + 1]; k = b; }
          }
          if (k == 5) { ++cnt[bin * NC + 2]; k = 3; }
          ++cnt[bin * NC + k];
        }
      }
    }
    sync_all<G>();
  }
  for (int i = 0; i < NCNT; ++i) if (cnt[i]) atomicAdd(counts + rank * NCNT + i, cnt[i]);
  asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
  sync_all<G>();
  asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
  if (warp == 0) {
    if constexpr (G == 1) asm volatile("tcgen05.dealloc.cta_group::1.sync.aligned.b32 %0, 512;" :: "r"(T) : "memory");
    else asm volatile("tcgen05.dealloc.cta_group::2.sync.aligned.b32 %0, 512;" :: "r"(T) : "memory");
  }
}

static int g_blocks, g_iter = 1024, g_spin_step = 16;
static u64* g_counts; static int* g_bins;
static const char* binName[NB] = {"<0", "0-15", "16-31", "32-47", "48-63", "64-95", "96-127", "128-255", ">=256"};

template <int G, int KIND, int PLACE, int MODE, int QT> void launch(int spin, u64* agg) {
  CK(cudaMemset(g_counts, 0, 2 * NCNT * sizeof(u64)));
  const int blocks = g_blocks / G * G;
  if constexpr (G == 1) { probe<G, KIND, PLACE, MODE, QT><<<blocks, 128>>>(g_counts, g_bins, g_iter, spin); CK(cudaGetLastError()); }
  else {
    cudaLaunchConfig_t lc; memset(&lc, 0, sizeof lc);
    lc.gridDim = dim3(blocks); lc.blockDim = dim3(128);
    cudaLaunchAttribute at[1]; at[0].id = cudaLaunchAttributeClusterDimension;
    at[0].val.clusterDim.x = G; at[0].val.clusterDim.y = 1; at[0].val.clusterDim.z = 1;
    lc.attrs = at; lc.numAttrs = 1;
    CK(cudaLaunchKernelEx(&lc, probe<G, KIND, PLACE, MODE, QT>, g_counts, g_bins, g_iter, spin));
  }
  CK(cudaDeviceSynchronize());
  u64 h[2 * NCNT]; CK(cudaMemcpy(h, g_counts, sizeof h, cudaMemcpyDeviceToHost));
  for (int i = 0; i < 2 * NCNT; ++i) agg[i] += h[i];
}

// One row: counts per CTA rank, summed over bins, then per bin for the clocked modes.
static void report(const char* name, const char* mode, int G, const u64* agg, bool perBin) {
  for (int r = 0; r < G; ++r) {
    const u64* a = agg + r * NCNT;
    u64 s[NC] = {0}, tr = 0;
    for (int b = 0; b < NB; ++b) { for (int k = 0; k < NC; ++k) s[k] += a[b * NC + k]; tr += a[NB * NC + b]; }
    printf("ROW %s %s rank=%d trials=%llu new=%llu staleA=%llu stale1=%llu stale2=%llu other=%llu\n", name, mode, r, tr, s[0], s[1], s[2], s[3], s[4]);
    if (perBin) for (int b = 0; b < NB; ++b) if (a[NB * NC + b])
      printf("BIN %s %s rank=%d off=%-7s trials=%llu new=%llu staleA=%llu stale1=%llu stale2=%llu other=%llu\n", name, mode, r, binName[b],
             a[NB * NC + b], a[b * NC], a[b * NC + 1], a[b * NC + 2], a[b * NC + 3], a[b * NC + 4]);
  }
  fflush(stdout);
}

template <int G, int KIND, int PLACE, int QT> void config() {
  static const char* kn[6] = {"mxf8f6f4", "mxf4nvf4.b16", "f16-tmemA", "mxf4.b32", "mxf4nvf4.b32", "tf32-tmemA"};
  static const char* pn[8] = {"A,B,B+4", "A,B+4,B", "B+4", "A-4x8", "B,B+4x8", "a,a+4", "B,B+4x64a", "B,B+4x64b"};
  static const char* qn[4] = {"cpq", "mmaq", "noq", "mmacpq"};
  char name[96]; snprintf(name, sizeof name, "g%d/%s/%s/%s", G, kn[KIND], pn[PLACE], qn[QT]);
  u64 a[2 * NCNT];
#define ONE(MODE, L, PB) memset(a, 0, sizeof a); launch<G, KIND, PLACE, MODE, QT>(0, a); report(name, L, G, a, PB)
  ONE(1, "waited", false); ONE(2, "mma-first", false);
  if constexpr (PLACE != 3) { ONE(7, "probe-ld", false); }
  ONE(0, "at-once", false); ONE(6, "clocked", true);
  memset(a, 0, sizeof a);
  for (int s = 0; s <= 640; s += g_spin_step) launch<G, KIND, PLACE, 5, QT>(s, a);
  report(name, "other-warp", G, a, true);
  ONE(0, "at-once-again", false);
#undef ONE
}

int main(int argc, char** argv) {
  if (argc > 1) g_iter = atoi(argv[1]);
  if (argc > 2) g_spin_step = atoi(argv[2]);
  cudaDeviceProp p; CK(cudaGetDeviceProperties(&p, 0));
  g_blocks = p.multiProcessorCount;
  printf("DEVICE %s SMs=%d iterations=%d spin 0..640 step %d\n", p.name, g_blocks, g_iter, g_spin_step);
  if (p.major < 10) { printf("SKIP requires tcgen05\n"); return 0; }
  CK(cudaMalloc(&g_counts, 2 * NCNT * sizeof(u64))); CK(cudaMalloc(&g_bins, g_blocks * sizeof(int)));
  CK(cudaMemset(g_bins, 0, g_blocks * sizeof(int)));
#ifdef MORE
  config<2, 3, 0, 0>(); config<2, 4, 0, 0>(); config<2, 3, 2, 0>(); config<2, 4, 2, 0>(); config<2, 3, 3, 0>(); config<2, 4, 3, 0>();
  config<1, 3, 2, 0>(); config<1, 4, 2, 0>(); config<1, 3, 3, 0>(); config<1, 4, 3, 0>();
  config<2, 5, 5, 0>(); config<1, 5, 5, 0>();
  config<2, 1, 6, 0>(); config<2, 0, 6, 0>(); config<1, 1, 6, 0>(); config<1, 0, 6, 0>();
  config<2, 1, 7, 0>(); config<2, 0, 7, 0>(); config<1, 1, 7, 0>(); config<1, 0, 7, 0>();
  config<2, 1, 0, 3>(); config<2, 0, 0, 3>(); config<2, 3, 0, 3>(); config<1, 1, 0, 3>(); config<2, 2, 5, 3>(); config<1, 2, 5, 3>();
#elif !defined(SMOKE)
  config<2, 1, 0, 0>(); config<2, 0, 0, 0>(); config<1, 1, 0, 0>(); config<1, 0, 0, 0>();
  config<2, 1, 1, 0>(); config<2, 0, 1, 0>(); config<1, 1, 1, 0>(); config<1, 0, 1, 0>();
  config<2, 1, 2, 0>(); config<2, 0, 2, 0>(); config<1, 1, 2, 0>(); config<1, 0, 2, 0>();
  config<2, 1, 3, 0>(); config<2, 0, 3, 0>(); config<1, 1, 3, 0>(); config<1, 0, 3, 0>();
  config<2, 1, 4, 0>(); config<2, 0, 4, 0>(); config<1, 1, 4, 0>(); config<1, 0, 4, 0>();
  config<2, 2, 5, 0>(); config<1, 2, 5, 0>();
  config<1, 1, 0, 1>(); config<1, 0, 0, 1>(); config<1, 1, 1, 1>(); config<1, 0, 1, 1>(); config<1, 1, 2, 1>(); config<1, 0, 2, 1>();
  config<2, 1, 0, 1>(); config<2, 0, 0, 1>(); config<2, 2, 5, 1>(); config<1, 2, 5, 1>(); config<2, 1, 0, 2>(); config<1, 1, 0, 2>();
#else
  config<2, 1, 0, 0>(); config<1, 1, 0, 1>(); config<1, 1, 3, 0>();
#endif
  printf("DONE\n");
  return 0;
}
