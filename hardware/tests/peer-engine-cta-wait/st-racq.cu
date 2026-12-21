// T1680 st-racq (TRISTASYNC1), T1477's st-red harness for the cluster softmax hand-off: rank 0's warp writes N words of
// rank 1's shared memory with st.async.shared::cluster.mbarrier::complete_tx::bytes.b32, each completing on rank 1's full
// barrier; rank 1 arms full for 4N bytes, waits, and reads every word tail first with ld.shared.u32, then hands the buffer
// back on rank 0's free barrier (arrive.release.cluster, waited .acquire.cluster). Is a word, or the sender's earlier
// word, ever stale? Value v(it) = it % 4 + 1 in both halves (stale: the previous iteration's value).
//   W (rank 1's wait on full)
//     0 rcr  the kernels' spelling: try_wait.parity.relaxed.cluster loop with suspend-time hint 10000000, then
//            fence.acquire.sync_restrict::shared::cluster.cluster
//     1 rcn  the same loop, no fence
//     2 acl  the same loop with .acquire.cluster, no fence
//     3 rly  rcr, then lane 0's st.release.cta.shared::cta.u32 of a flag; warp 2, spinning ld.acquire.cta.shared::cta.u32
//            on it, reads the buffer and hands its counts back the same way (prefix none only)
//   P (rank 0's writing warp, each iteration before its st.async; rank 1's lane 0 reads the extra word right after its
//      wait, before the buffer; stale: less than it + 1)
//     0 none
//     1 srr  lane 0 st.shared.u32 of it + 1 to a word of rank 0's own shared memory, __syncwarp, every lane
//            fence.release.sync_restrict::shared::cta.cluster; rank 1 reads it with ld.shared::cluster.u32 (mapa)
//     2 snf  srr without the fence
//     3 sg   srr with the word in global memory (weak st.global, the fence kept); rank 1's lane 0 loads it with
//            ld.global.ca before its wait (into L1) and again after
// Runtime: N words (1, 32, 1024); flood 0-2 as T1477 (1: rank 1's warp 1 keeps 16 KiB bulk copies into its own shared
// memory in flight; 2: that and rank 0's warp 1 streaming weak st.shared::cluster.v4 stores into an 8 KiB region of rank 1),
// 3: flood 2 with rank 0's warp 1 also streaming st.shared.v4 into its own 8 KiB region (the sender's shared memory, where
// srr's and snf's word sits), 4: flood 3 and, in each iteration right before its prefix, the writing warp's eight 32-way
// bank-conflicted st.shared.u32 per lane into its own memory (T837's own-shared flood, which let a relaxed cluster arrive
// overtake the writer's own st.shared), 5: flood 4 with 32 such stores per lane (st.volatile, so none merge); mode 0 question, mode 1 calibration (as T1477: rank 0 arrives relaxed on rank 1's iss barrier
// after its warp's writes, dly >= 0, or -dly cycles before its prefix and writes, dly < 0; rank 1 waits on iss with the
// row's wait, spins dly, reads, then waits on full and records the gap). Cluster size K (argument 8) as T1477.
#include <cuda_runtime.h>
#include <cstdio>
#include <cstdint>
#include <cstring>
#include <cstdlib>
#include <vector>
#define CK(x) do { cudaError_t e = (x); if (e != cudaSuccess) { printf("CUDA error %s at line %d\n", cudaGetErrorString(e), __LINE__); exit(1); } } while (0)
constexpr int MAXW = 1024, FLOODB = 16384, FLOODN = 8, FPOOL = 64 << 20, DSMB = 8192, OWNB = 32768, GWS = 64, GWP = 128;
constexpr int DYN = FLOODN * FLOODB + DSMB + OWNB + 4096 * 6;     // forces one CTA per SM with the static buffer
constexpr int NBIN = 10, NRES = 18 + 2 * NBIN;   // 4 extra stale, 5 extra other, 6 sink, 8 extra reads; 15 same-TPC pairs
__host__ __device__ inline uint32_t wval(uint32_t v) { const uint32_t h = v == 0 ? 0u : 0x3C00u + v; return h | (h << 16); }
#if defined(__CUDA_ARCH__)
__device__ __forceinline__ uint32_t sa(const void* p) { return (uint32_t)__cvta_generic_to_shared(p); }
__device__ __forceinline__ uint32_t mapa(uint32_t a, uint32_t r) { uint32_t x; asm volatile("mapa.shared::cluster.u32 %0,%1,%2;" : "=r"(x) : "r"(a), "r"(r)); return x; }
#define WAITS(a, par, q) asm volatile("{.reg .pred p; LAB_WAIT: mbarrier.try_wait.parity" q ".shared::cta.b64 p,[%0],%1; @!p bra LAB_WAIT;}" :: "r"(a), "r"(par) : "memory")
#define KWAIT(a, par, q) asm volatile("{ .reg .pred P1; WAIT: mbarrier.try_wait.parity" q ".shared::cta.b64 P1, [%0], %1, 10000000; @P1 bra.uni DONE; bra.uni WAIT; DONE: }" :: "r"(a), "r"(par) : "memory")
template <int W> __device__ __forceinline__ void qwait(uint32_t a, uint32_t par) {
  if constexpr (W == 2) KWAIT(a, par, ".acquire.cluster");
  else KWAIT(a, par, ".relaxed.cluster");
  if constexpr (W == 0 || W == 3) asm volatile("fence.acquire.sync_restrict::shared::cluster.cluster;" ::: "memory");
}
__device__ __forceinline__ int bin(long long g) { int b = 0; long long e = 32; while (b < NBIN - 1 && g >= e) { b++; e <<= 1; } return b; }
__device__ __forceinline__ void spin(long long d) { const long long t0 = clock64(); while (clock64() - t0 < d) {} }
__device__ __forceinline__ uint32_t ldacq(uint32_t a) { uint32_t v; asm volatile("ld.acquire.cta.shared::cta.u32 %0,[%1];" : "=r"(v) : "r"(a) : "memory"); return v; }
__device__ __forceinline__ void strel(uint32_t a, uint32_t v) { asm volatile("st.release.cta.shared::cta.u32 [%0],%1;" :: "r"(a), "r"(v) : "memory"); }
// reads the buffer tail first: stale (the old value), other, fresh words over the warp
__device__ __forceinline__ void readbuf(const uint32_t* buf, int N, uint32_t lane, uint32_t want, uint32_t old, unsigned& b, unsigned& o, unsigned& fz) {
  unsigned bad = 0, oth = 0, fr = 0;
  for (int i = N - 1 - (int)lane; i >= 0; i -= 32) {
    uint32_t x; asm volatile("ld.shared.u32 %0,[%1];" : "=r"(x) : "r"(sa(buf + i)) : "memory");
    bad += (x == old && x != want); oth += (x != old && x != want); fr += (x == want);
  }
  b = __reduce_add_sync(0xffffffffu, bad); o = __reduce_add_sync(0xffffffffu, oth); fz = __reduce_add_sync(0xffffffffu, fr);
}
#endif

template <int W, int P>
__global__ void __launch_bounds__(96, 1)
kst(int N, int iters, int mode, int dly, int flood, const uint8_t* fpool, unsigned long long* res, uint32_t* gw) {
#if defined(__CUDA_ARCH__)
  extern __shared__ __align__(1024) uint8_t fbuf[];
  uint8_t* dsm = fbuf + FLOODN * FLOODB;                        // rank 1's region for rank 0's remote flood
  uint8_t* own = dsm + DSMB;                                    // rank 0's region for its own local floods (3, 4)
  __shared__ __align__(16) uint32_t buf[MAXW];
  __shared__ __align__(8) uint64_t full, freeb, iss, floodb[2];
  __shared__ __align__(128) uint32_t xw;                       // srr's and snf's word, in rank 0
  __shared__ __align__(128) uint32_t rflag, rdone;              // rly's relay flags, in rank 1
  __shared__ volatile uint32_t rcnt[3];
  __shared__ volatile int stop;
  __shared__ uint32_t mysm;
  uint32_t rank, nr; asm volatile("mov.u32 %0,%%cluster_ctarank;" : "=r"(rank)); asm volatile("mov.u32 %0,%%cluster_nctarank;" : "=r"(nr));
  const uint32_t partner = rank ^ (nr - 1), isr = rank < partner;   // the lower rank of a pair writes, the upper one reads
  const uint32_t tid = threadIdx.x, warp = tid >> 5, lane = tid & 31;
  const uint32_t cl = (blockIdx.x / nr) * (nr >> 1) + (isr ? rank : partner);
  uint32_t* const gwp = gw + cl * GWS;                          // the pair's global word (sg), 256 bytes apart
  for (uint32_t i = tid; i < MAXW; i += blockDim.x) buf[i] = 0;
  if (tid == 0) {
    stop = 0; xw = 0; rflag = 0; rdone = 0; asm volatile("mov.u32 %0,%%smid;" : "=r"(mysm));
    asm volatile("mbarrier.init.shared::cta.b64 [%0],1;" :: "r"(sa(&full)) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0],1;" :: "r"(sa(&freeb)) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0],1;" :: "r"(sa(&iss)) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0],1;" :: "r"(sa(&floodb[0])) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0],1;" :: "r"(sa(&floodb[1])) : "memory");
  }
  asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  __syncthreads();
  asm volatile("barrier.cluster.arrive.release.aligned; barrier.cluster.wait.acquire.aligned;" ::: "memory");
  if (!isr && tid == 0) {                                          // placement: the pair's two SMs
    uint32_t ps; asm volatile("ld.shared::cluster.u32 %0,[%1];" : "=r"(ps) : "r"(mapa(sa(&mysm), partner)) : "memory");
    const unsigned long long d = ps > mysm ? ps - mysm : mysm - ps;
    if ((ps >> 1) == (mysm >> 1)) atomicAdd(&res[15], 1ull);
    atomicMin(&res[16 + 2 * NBIN], d); atomicMax(&res[17 + 2 * NBIN], d);
  }
  if (isr && warp == 0) {                                     // issuer
    const uint32_t pbuf = mapa(sa(buf), partner), pfull = mapa(sa(&full), partner), piss = mapa(sa(&iss), partner);
    for (int it = 0; it < iters; it++) {
      if (it > 0) { WAITS(sa(&freeb), (uint32_t)((it - 1) & 1), ".acquire.cluster"); __syncwarp(); }
      const uint32_t w = wval((uint32_t)(it & 3) + 1);
      if (mode == 1 && dly < 0 && lane == 0) { asm volatile("mbarrier.arrive.relaxed.cluster.shared::cluster.b64 _,[%0];" :: "r"(piss) : "memory"); spin(-dly); }
      __syncwarp();
      if (flood == 4)                                          // 32-way conflicts: every lane's word in bank 0
        for (uint32_t b = 0; b < 8; b++) asm volatile("st.shared.u32 [%0],%1;" :: "r"(sa(own) + 128u * (lane * 8 + b)), "r"((uint32_t)it) : "memory");
      if (flood == 5)
        for (uint32_t b = 0; b < 32; b++) asm volatile("st.volatile.shared.u32 [%0],%1;" :: "r"(sa(own) + 128u * (lane * 8 + (b & 7))), "r"((uint32_t)it) : "memory");
      if constexpr (P != 0) {                                  // the sender's prefix
        if (lane == 0) {
          if constexpr (P == 3) asm volatile("st.global.u32 [%0],%1;" :: "l"(__cvta_generic_to_global(gwp)), "r"((uint32_t)it + 1) : "memory");
          else asm volatile("st.shared.u32 [%0],%1;" :: "r"(sa(&xw)), "r"((uint32_t)it + 1) : "memory");
        }
        __syncwarp();
        if constexpr (P != 2) asm volatile("fence.release.sync_restrict::shared::cta.cluster;" ::: "memory");
      }
      for (int i = N - 1 - (int)lane; i >= 0; i -= 32)              // last words first
        asm volatile("st.async.shared::cluster.mbarrier::complete_tx::bytes.b32 [%0],%1,[%2];" :: "r"(pbuf + 4u * i), "r"(w), "r"(pfull) : "memory");
      __syncwarp();
      if (mode == 1 && dly >= 0 && lane == 0) asm volatile("mbarrier.arrive.relaxed.cluster.shared::cluster.b64 _,[%0];" :: "r"(piss) : "memory");
    }
    WAITS(sa(&freeb), (uint32_t)((iters - 1) & 1), ".acquire.cluster");
    if (lane == 0) stop = 1;
  } else if (isr && warp == 1 && flood >= 2) {                // cluster-network flood into rank 1's dsm region (3: and its own)
    const uint32_t pd = mapa(sa(dsm), partner), od = sa(own);
    uint32_t k = 0;
    for (;;) {
      if (__shfl_sync(0xffffffffu, stop, 0)) break;
      for (uint32_t j = 0; j < DSMB / 512; j++) {
        asm volatile("st.shared::cluster.v4.u32 [%0],{%1,%1,%1,%1};" :: "r"(pd + j * 512 + lane * 16), "r"(k) : "memory");
        if (flood >= 3) asm volatile("st.shared.v4.u32 [%0],{%1,%1,%1,%1};" :: "r"(od + j * 512 + lane * 16), "r"(k) : "memory");
      }
      k++;
    }
    if (lane == 0) atomicAdd(&res[14], (unsigned long long)k);
  } else if (!isr && warp == 1) {                              // flood (as T1476: two halves, one in flight)
    if (flood) {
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
        WAITS(sa(&floodb[k & 1]), ((k - 2) >> 1) & 1, ".acquire.cta");
        if (__shfl_sync(0xffffffffu, stop, 0)) { WAITS(sa(&floodb[(k - 1) & 1]), ((k - 1) >> 1) & 1, ".acquire.cta"); break; }
        issue(k); k++;
      }
      if (lane == 0) atomicAdd(&res[7], (unsigned long long)k);
    }
  } else if (W == 3 && !isr && warp == 2) {                    // rly's reader: acquires the flag, reads, hands back
    for (int it = 0; it < iters; it++) {
      const uint32_t want = wval((uint32_t)(it & 3) + 1), old = it == 0 ? 0u : wval((uint32_t)((it - 1) & 3) + 1);
      while (ldacq(sa(&rflag)) != (uint32_t)it + 1) {}
      unsigned b, o, fz;
      readbuf(buf, N, lane, want, old, b, o, fz);
      if (lane == 0) { rcnt[0] = b; rcnt[1] = o; rcnt[2] = fz; strel(sa(&rdone), (uint32_t)it + 1); }
      __syncwarp();
    }
  } else if (!isr && warp == 0) {                              // receiver
    const uint32_t pfree = mapa(sa(&freeb), partner), pxw = mapa(sa(&xw), partner);
    unsigned long long tiles = 0, stiles = 0, sunits = 0, otiles = 0, mixed = 0, gsum = 0, gcnt = 0, early = 0, mingap = ~0ull, hall[NBIN], hst[NBIN];
    unsigned long long xst = 0, xoth = 0, xrd = 0, sink = 0;
    for (int b = 0; b < NBIN; b++) hall[b] = hst[b] = 0;
    for (int it = 0; it < iters; it++) {
      const uint32_t want = wval((uint32_t)(it & 3) + 1), old = it == 0 ? 0u : wval((uint32_t)((it - 1) & 3) + 1);
      long long tread = 0, gap = -1;
      if (P == 3 && lane == 0) { uint32_t v; asm volatile("ld.global.ca.u32 %0,[%1];" : "=r"(v) : "l"(__cvta_generic_to_global(gwp)) : "memory"); sink += v; }
      if (lane == 0) asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _,[%0],%1;" :: "r"(sa(&full)), "r"(4 * N) : "memory");
      qwait<W>(mode ? sa(&iss) : sa(&full), (uint32_t)(it & 1));
      if (mode) { spin(dly); tread = clock64(); }
      uint32_t xs = 0, xo = 0;
      if (P != 0 && lane == 0) {                               // the sender's earlier word
        uint32_t x;
        if (P == 3) asm volatile("ld.global.ca.u32 %0,[%1];" : "=r"(x) : "l"(__cvta_generic_to_global(gwp)) : "memory");
        else asm volatile("ld.shared::cluster.u32 %0,[%1];" : "=r"(x) : "r"(pxw) : "memory");
        xs = x < (uint32_t)it + 1; xo = x > (uint32_t)it + 1;
      }
      unsigned b, o, fz;
      if (W != 3) readbuf(buf, N, lane, want, old, b, o, fz);
      else {                                                    // relay to warp 2
        if (lane == 0) {
          strel(sa(&rflag), (uint32_t)it + 1);
          while (ldacq(sa(&rdone)) != (uint32_t)it + 1) {}
        }
        __syncwarp();
        b = rcnt[0]; o = rcnt[1]; fz = rcnt[2];
      }
      if (mode) { WAITS(sa(&full), (uint32_t)(it & 1), ""); gap = clock64() - tread; }
      if (lane == 0) {
        tiles++; stiles += (b != 0); sunits += b; otiles += (o != 0); mixed += (b != 0 && fz != 0);
        xst += xs; xoth += xo; xrd += (P != 0);
        if (mode) {
          const int bi = bin(gap); hall[bi]++; gsum += (unsigned long long)gap; gcnt++; early += (gap < 64);
          if (b) { hst[bi]++; if ((unsigned long long)gap < mingap) mingap = (unsigned long long)gap; }
        }
        asm volatile("mbarrier.arrive.release.cluster.shared::cluster.b64 _,[%0];" :: "r"(pfree) : "memory");
      }
      __syncwarp();
    }
    if (lane == 0) {
      stop = 1;
      atomicAdd(&res[0], tiles); atomicAdd(&res[1], stiles); atomicAdd(&res[2], sunits); atomicAdd(&res[3], otiles);
      atomicAdd(&res[4], xst); atomicAdd(&res[5], xoth); atomicAdd(&res[6], sink); atomicAdd(&res[8], xrd);
      atomicAdd(&res[13], mixed); atomicAdd(&res[9], gsum); atomicAdd(&res[10], gcnt); atomicMin(&res[11], mingap); atomicAdd(&res[12], early);
      for (int b = 0; b < NBIN; b++) { atomicAdd(&res[16 + b], hall[b]); atomicAdd(&res[16 + NBIN + b], hst[b]); }
    }
  }
  if (!isr && tid == 0) stop = 1;
  __syncthreads();
  asm volatile("barrier.cluster.arrive.release.aligned; barrier.cluster.wait.acquire.aligned;" ::: "memory");
#endif
}

static const char* WN[4] = { "rcr", "rcn", "acl", "rly" };
static const char* PN[4] = { "none", "srr", "snf", "sg" };
struct Ctx { uint8_t* fpool; unsigned long long* res; uint32_t* gw; int clusters; int K; };
template <int W, int P>
static void row(Ctx& x, int N, int iters, int mode, int dly, int flood) {
  auto k = kst<W, P>;
  CK(cudaFuncSetAttribute(k, cudaFuncAttributeMaxDynamicSharedMemorySize, DYN));
  CK(cudaFuncSetAttribute(k, cudaFuncAttributeNonPortableClusterSizeAllowed, 1));
  cudaLaunchConfig_t cfg = {}; cudaLaunchAttribute at[1];
  at[0].id = cudaLaunchAttributeClusterDimension; at[0].val.clusterDim.x = x.K; at[0].val.clusterDim.y = 1; at[0].val.clusterDim.z = 1;
  cfg.blockDim = dim3(W == 3 ? 96 : 64); cfg.dynamicSmemBytes = DYN; cfg.attrs = at; cfg.numAttrs = 1; cfg.gridDim = dim3(x.K);
  int maxc = 0; CK(cudaOccupancyMaxActiveClusters(&maxc, (void*)k, &cfg));
  const int ncl = maxc * x.K <= 2 * x.clusters ? maxc : 2 * x.clusters / x.K;   // co-resident clusters, <= 74 pairs
  if (ncl < 1 || ncl * x.K / 2 > GWP) { printf("no cluster of %d fits\n", x.K); exit(1); }
  cfg.gridDim = dim3(ncl * x.K);
  unsigned long long h[NRES]; memset(h, 0, sizeof(h)); h[11] = ~0ull; h[16 + 2 * NBIN] = ~0ull;
  CK(cudaMemcpy(x.res, h, sizeof(h), cudaMemcpyHostToDevice));
  CK(cudaMemset(x.gw, 0, GWP * GWS * 4));
  CK(cudaLaunchKernelEx(&cfg, k, N, iters, mode, dly, flood, (const uint8_t*)x.fpool, x.res, x.gw));
  CK(cudaGetLastError()); CK(cudaDeviceSynchronize());
  CK(cudaMemcpy(h, x.res, sizeof(h), cudaMemcpyDeviceToHost));
  printf("OP=st W=%s R=ld P=%s N=%d flood=%d mode=%s dly=%d tiles=%llu stale_tiles=%llu stale_units=%llu other_tiles=%llu mixed_tiles=%llu x_reads=%llu x_stale=%llu x_other=%llu",
         WN[W], PN[P], N, flood, mode ? "cal" : "q", dly, h[0], h[1], h[2], h[3], h[13], h[8], h[4], h[5]);
  if (flood) printf(" flood_rounds=%llu", h[7]);
  if (flood >= 2) printf(" dsm_rounds=%llu", h[14]);
  if (mode) {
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
#define G(W) { &row<W, 0>, &row<W, 1>, &row<W, 2>, &row<W, 3> }
static RowFn table[4][4] = { G(0), G(1), G(2), { &row<3, 0>, nullptr, nullptr, nullptr } };
// usage: st-racq ITERS_Q ITERS_CAL [waits from "rnay" (rcr rcn acl rly)] [prefixes from "nrfg" (none srr snf sg)] [N,comma]
//        [floods 0-5,comma] [dlys,comma] [cluster size 2-16]; every row's calibrations run every dly
int main(int argc, char** argv) {
  const int iq = argc > 1 ? atoi(argv[1]) : 4000, ic = argc > 2 ? atoi(argv[2]) : 1000;
  const char* ws = argc > 3 ? argv[3] : "rnay"; const char* ps = argc > 4 ? argv[4] : "nrfg";
  std::vector<int> ns = { 1, 32, 1024 }, floods = { 0, 1, 2, 3, 4, 5 }, dlys = { -512, -256, -128, -64, 0, 64, 128, 256, 512, 1024, 2048, 4096 };
  auto parse = [](const char* a, std::vector<int>& v) { v.clear(); char b[512]; strncpy(b, a, 511); b[511] = 0; for (char* t = strtok(b, ","); t; t = strtok(nullptr, ",")) v.push_back(atoi(t)); };
  if (argc > 5) parse(argv[5], ns);
  if (argc > 6) parse(argv[6], floods);
  if (argc > 7) parse(argv[7], dlys);
  const int K = argc > 8 ? atoi(argv[8]) : 2;
  if (K < 2 || K > 16 || (K & (K - 1))) { printf("cluster size %d: 2, 4, 8 or 16\n", K); return 2; }
  cudaDeviceProp p; CK(cudaGetDeviceProperties(&p, 0));
  int drv = 0; CK(cudaDriverGetVersion(&drv));
  Ctx x; x.clusters = p.multiProcessorCount / 2; x.K = K;
  CK(cudaMalloc(&x.fpool, FPOOL)); CK(cudaMemset(x.fpool, 0x5A, FPOOL));
  CK(cudaMalloc(&x.res, NRES * 8)); CK(cudaMalloc(&x.gw, GWP * GWS * 4));
  printf("device %s SMs %d clusters %d driver %d runtime %d iters_q %d iters_cal %d\n", p.name, p.multiProcessorCount, x.clusters, drv, CUDART_VERSION, iq, ic);
  for (int w = 0; w < 4; w++) if (strchr(ws, "rnay"[w]))
    for (int q = 0; q < 4; q++) if (strchr(ps, "nrfg"[q]) && table[w][q])
      for (int N : ns) for (int f : floods) {
        table[w][q](x, N, iq, 0, 0, f);
        for (int d : dlys) table[w][q](x, N, ic, 1, d, f);
      }
  printf("done\n");
  return 0;
}
