// T1475 peer-copy-cta-wait (ours), from T070's harness: does a .cta-scoped wait on a CTA's own mbarrier order the
// generic reads after it behind a bulk copy the peer CTA issued into this CTA's shared memory, completing on this
// barrier, and does this harness show a stale read where nothing orders the reads (the calibration, T114's shape)?
// Rank 0 (producer) fills a 4 KiB tile and hands it to rank 1 (consumer) on rank 1's full barrier; rank 1 waits on
// parity it & 1, checks every word with ordinary loads, then hands the buffer back on rank 0's free barrier
// (mbarrier.arrive.release.cluster, waited .acquire.cluster). Rows (argv[1]):
//   q      bulk copy (cp.async.bulk.shared::cluster.shared::cta ... complete_tx), rank 1's try_wait.parity.acquire.cta loop
//   qdef   the same with the default try_wait.parity (no .sem/.scope: .acquire.cta), the in-scope kernels' spelling
//   qg     the same as q with the copy's source in global memory (cp.async.bulk.shared::cluster.global), T105's form
//   cal    calibration: rank 0's lane 0 stores word 0 of rank 1's tile with a weak st.shared::cluster and completes rank
//          1's phase by its own bare remote mbarrier.arrive.relaxed.cluster (no release: T021's and T114b's shape, one
//          word, where T114's eight words never fired); rank 1's try_wait.parity.acquire.cta loop, then lane 0's load of
//          word 0. Nothing orders the store before the load.
//   rel    PTX control for cal: the same with mbarrier.arrive.release.cluster (S:29488-29491, S:7101-7103)
//   early  q with rank 1's loads before its wait (detector: bytes not yet landed)
//   qt     q with rank 1's loads tail first (each lane from the tile's end down), the last-landing bytes read first
//   iss    calibration of the landing window: qg's copy (global source, so landing waits on memory), after which rank
//          0's lane 0 arrives on rank 1's iss barrier with mbarrier.arrive.relaxed.cluster (a .release arrive compiles to
//          MEMBAR.ALL.GPU first, which held every copy landed: 0 of 7,400,000); rank 1 waits on iss (.acquire.cta), loads the
//          tile tail first with no wait on full, then waits on full before the handback. A stale word here is a copy
//          issued but not yet landed: the reads q, qdef, qg and qt make after their wait would see it unordered.
#include <cstdio>
#include <cstdint>
#include <cstring>
#define CHECK(x) do { cudaError_t e = (x); if (e != cudaSuccess) { printf("CUDA error %s at line %d\n", cudaGetErrorString(e), __LINE__); return 1; } } while (0)
#define WORDS 1024
#define BYTES (WORDS * 4)
__device__ __forceinline__ uint32_t saddr(const void* p) { return (uint32_t)__cvta_generic_to_shared(p); }
__device__ __forceinline__ uint32_t mapa(uint32_t a, uint32_t r) { uint32_t x; asm volatile("mapa.shared::cluster.u32 %0,%1,%2;" : "=r"(x) : "r"(a), "r"(r)); return x; }
#define WAIT(a, par, q) asm volatile("{.reg .pred p; LAB_WAIT: mbarrier.try_wait.parity" q ".shared::cta.b64 p,[%0],%1; @!p bra LAB_WAIT;}" :: "r"(a), "r"(par) : "memory")
enum { Q = 0, QDEF = 1, QG = 2, CAL = 3, REL = 4, EARLY = 5, QT = 6, ISS = 7 };
__global__ void __cluster_dims__(2, 1, 1) peer(int row, int iters, const uint32_t* gsrc, unsigned long long* res) {
  extern __shared__ __align__(16) uint8_t pad[];             // dynamic shared memory forcing one CTA per SM
  __shared__ __align__(128) uint32_t src[WORDS];             // rank 0
  __shared__ __align__(128) uint32_t dst[WORDS];             // rank 1
  __shared__ __align__(8) uint64_t full_bar;                 // rank 1
  __shared__ __align__(8) uint64_t free_bar;                 // rank 0
  __shared__ __align__(8) uint64_t iss_bar;                  // rank 1 (row iss)
  uint32_t rank; asm volatile("mov.u32 %0,%%cluster_ctarank;" : "=r"(rank));
  const uint32_t lane = threadIdx.x;
  const bool copy = row != CAL && row != REL;
  const bool tail = row == QT || row == ISS;
  if (lane == 0) {
    pad[0] = 0;
    asm volatile("mbarrier.init.shared::cta.b64 [%0],1;" :: "r"(saddr(&full_bar)) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0],1;" :: "r"(saddr(&free_bar)) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0],1;" :: "r"(saddr(&iss_bar)) : "memory");
  }
  for (int w = lane; w < WORDS; w += 32) dst[w] = 0;
  asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
  asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  __syncwarp();
  asm volatile("barrier.cluster.arrive.release.aligned; barrier.cluster.wait.acquire.aligned;" ::: "memory");
  unsigned long long stale = 0, tiles = 0;
  if (rank == 0) {                                           // producer
    const uint32_t peer_dst = mapa(saddr(dst), 1), peer_full = mapa(saddr(&full_bar), 1), peer_iss = mapa(saddr(&iss_bar), 1);
    for (int it = 0; it < iters; it++) {
      if (it > 0) { WAIT(saddr(&free_bar), (uint32_t)((it - 1) & 1), ".acquire.cluster"); __syncwarp(); }
      if (copy) {
        if (row == QG || row == ISS) {
          if (lane == 0) {
            asm volatile("cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [%0],[%1],%2,[%3];"
                         :: "r"(peer_dst), "l"(gsrc + (size_t)it * WORDS), "r"(BYTES), "r"(peer_full) : "memory");
            if (row == ISS) asm volatile("mbarrier.arrive.relaxed.cluster.shared::cluster.b64 _,[%0];" :: "r"(peer_iss) : "memory");
          }
        } else {
          for (int w = lane; w < WORDS; w += 32) src[w] = (uint32_t)(it + 1);
          __syncwarp();
          if (lane == 0) {
            asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
            asm volatile("cp.async.bulk.shared::cluster.shared::cta.mbarrier::complete_tx::bytes [%0],[%1],%2,[%3];"
                         :: "r"(peer_dst), "r"(saddr(src)), "r"(BYTES), "r"(peer_full) : "memory");
          }
        }
      } else {
        if (lane == 0) {                                     // T021's sensitive shape: one word, the writer's own arrive
          asm volatile("st.shared::cluster.u32 [%0],%1;" :: "r"(peer_dst), "r"((uint32_t)(it + 1)) : "memory");
          if (row == CAL) asm volatile("mbarrier.arrive.relaxed.cluster.shared::cluster.b64 _,[%0];" :: "r"(peer_full) : "memory");
          else asm volatile("mbarrier.arrive.release.cluster.shared::cluster.b64 _,[%0];" :: "r"(peer_full) : "memory");
        }
      }
    }
    WAIT(saddr(&free_bar), (uint32_t)((iters - 1) & 1), ".acquire.cluster");   // last tile consumed
  } else {                                                   // consumer
    const uint32_t peer_free = mapa(saddr(&free_bar), 0);
    for (int it = 0; it < iters; it++) {
      const uint32_t want = (uint32_t)(it + 1);
      unsigned bad = 0;
      if (copy && lane == 0) asm volatile("{.reg .b64 st; mbarrier.arrive.expect_tx.shared::cta.b64 st,[%0],%1;}" :: "r"(saddr(&full_bar)), "r"(BYTES) : "memory");
      if (row == EARLY) for (int w = lane; w < WORDS; w += 32) bad += (((volatile uint32_t*)dst)[w] != want);
      if (row == ISS) WAIT(saddr(&iss_bar), (uint32_t)(it & 1), ".acquire.cta");
      else if (row == QDEF) WAIT(saddr(&full_bar), (uint32_t)(it & 1), "");
      else if (row != EARLY) WAIT(saddr(&full_bar), (uint32_t)(it & 1), ".acquire.cta");
      if (tail) for (int w = WORDS - 1 - lane; w >= 0; w -= 32) bad += (((volatile uint32_t*)dst)[w] != want);
      else if (row != EARLY) for (int w = lane; w < (copy ? WORDS : 1); w += 32) bad += (((volatile uint32_t*)dst)[w] != want);
      if (row == EARLY || row == ISS) WAIT(saddr(&full_bar), (uint32_t)(it & 1), ".acquire.cta");
      bad = __reduce_add_sync(0xffffffffu, bad);
      if (lane == 0) { tiles++; stale += (bad != 0); }
      __syncwarp();
      if (lane == 0) asm volatile("mbarrier.arrive.release.cluster.shared::cluster.b64 _,[%0];" :: "r"(peer_free) : "memory");
    }
    if (lane == 0) { atomicAdd(&res[0], tiles); atomicAdd(&res[1], stale); }
  }
  __syncwarp();
  asm volatile("barrier.cluster.arrive.release.aligned; barrier.cluster.wait.acquire.aligned;" ::: "memory");
}

int main(int argc, char** argv) {
  const char* names[8] = { "q", "qdef", "qg", "cal", "rel", "early", "qt", "iss" };
  int row = -1;
  for (int i = 0; i < 8 && argc > 1; i++) if (!strcmp(argv[1], names[i])) row = i;
  if (row < 0) { printf("usage: test q|qdef|qg|cal|rel|early|qt|iss [iters]\n"); return 2; }
  const int iters = argc > 2 ? atoi(argv[2]) : 100000;
  cudaDeviceProp prop; CHECK(cudaGetDeviceProperties(&prop, 0));
  const int clusters = prop.multiProcessorCount / 2;
  const int padBytes = (int)(prop.sharedMemPerMultiprocessor / 2) + 4096;   // two CTAs cannot share an SM
  CHECK(cudaFuncSetAttribute(peer, cudaFuncAttributeMaxDynamicSharedMemorySize, padBytes));
  unsigned long long* res; CHECK(cudaMalloc(&res, 2 * 8));
  uint32_t* gsrc = nullptr;
  if (row == QG || row == ISS) {                              // iteration it's tile holds it + 1 in every word
    const size_t n = (size_t)iters * WORDS;
    CHECK(cudaMalloc(&gsrc, n * 4));
    uint32_t* h = (uint32_t*)malloc(n * 4);
    for (size_t i = 0; i < n; i++) h[i] = (uint32_t)(i / WORDS + 1);
    CHECK(cudaMemcpy(gsrc, h, n * 4, cudaMemcpyHostToDevice)); free(h);
  }
  CHECK(cudaMemset(res, 0, 2 * 8));
  peer<<<2 * clusters, 32, padBytes>>>(row, iters, gsrc, res);
  CHECK(cudaGetLastError()); CHECK(cudaDeviceSynchronize());
  unsigned long long h[2]; CHECK(cudaMemcpy(h, res, 2 * 8, cudaMemcpyDeviceToHost));
  printf("device %s clusters %d iterations %d tile %d bytes row %s tiles %llu tiles-with-a-stale-word %llu\n",
         prop.name, clusters, iters, BYTES, names[row], h[0], h[1]);
  return 0;
}
