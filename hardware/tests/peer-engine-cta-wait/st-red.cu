// T1477 st-red (ours), T1476's harness for st.async and red.async: rank 0's warp writes N words of rank 1's shared
// memory with st.async (or adds 1 to each with red.async.relaxed.cluster), each completing on rank 1's full barrier
// (mbarrier::complete_tx::bytes); rank 1 arms full for 4N bytes, waits with a .cta-scoped wait, and reads every word
// tail first with ordinary loads (R ld) or with atom.relaxed.cta.shared::cta.add.u32 of 0 (R atom), then hands the buffer
// back on rank 0's free barrier (arrive.release.cluster, waited .acquire.cluster). Is a word ever stale?
//   OP 0 st   st.async.shared::cluster.mbarrier::complete_tx::bytes.u32, value v(it) = it % 4 + 1 in both halves
//   OP 1 red  red.async.relaxed.cluster.shared::cluster.mbarrier::complete_tx::bytes.add.u32 of 1: word = it + 1 after it
//   W    as T1476: 0 default try_wait.parity, 1 .acquire.cta, 2 .relaxed.cta loop then fence.acquire.cta, 3 the default
//        with the kernels' suspend-time hint; 4 the .relaxed.cta loop alone (no fence: PTX orders nothing after it)
// Runtime: N words (1, 32, 1024); flood 0 none, 1 rank 1's warp 1 keeps 16 KiB bulk copies into its own shared memory in
// flight (two barriers of four, as T1476), 2 that and rank 0's warp 1 streaming weak st.shared::cluster.v4 stores into an
// 8 KiB region of rank 1 (the cluster network st.async and red.async use); a tile is mixed when it holds both stale and
// fresh words; mode 0 question, mode 1 calibration (as T1476: rank 0 arrives relaxed on rank 1's iss barrier after its warp's
// writes, dly >= 0, or -dly cycles before them, dly < 0; rank 1 waits on iss, spins dly, reads, then waits on full).
// Waits: def, acq, rlx (then fence.acquire.cta) and hnt, the kernels' spelling with suspend-time hint 10000000 (as T1476).
// Ranks 0 and 1 are the two-CTA cluster default; with cluster size K (argument 9) rank r writes to rank r ^ (K - 1) for
// r < K/2 (the mirror rank K - 1 - r), every CTA in a pair, and each line reports the pairs sharing smid >> 1 and the smid gaps.
#include <cuda_runtime.h>
#include <cstdio>
#include <cstdint>
#include <cstring>
#include <cstdlib>
#include <vector>
#define CK(x) do { cudaError_t e = (x); if (e != cudaSuccess) { printf("CUDA error %s at line %d\n", cudaGetErrorString(e), __LINE__); exit(1); } } while (0)
constexpr int MAXW = 1024, FLOODB = 16384, FLOODN = 8, FPOOL = 64 << 20, DSMB = 8192;
constexpr int DYN = FLOODN * FLOODB + DSMB + 4096 * 6;         // forces one CTA per SM with the static buffer
constexpr int NBIN = 10, NRES = 18 + 2 * NBIN;   // 15 same-TPC pairs; 16+2NBIN, 17+2NBIN min, max smid gap
__host__ __device__ inline uint32_t wval(uint32_t v) { const uint32_t h = v == 0 ? 0u : 0x3C00u + v; return h | (h << 16); }
#if defined(__CUDA_ARCH__)
__device__ __forceinline__ uint32_t sa(const void* p) { return (uint32_t)__cvta_generic_to_shared(p); }
__device__ __forceinline__ uint32_t mapa(uint32_t a, uint32_t r) { uint32_t x; asm volatile("mapa.shared::cluster.u32 %0,%1,%2;" : "=r"(x) : "r"(a), "r"(r)); return x; }
#define WAITS(a, par, q) asm volatile("{.reg .pred p; LAB_WAIT: mbarrier.try_wait.parity" q ".shared::cta.b64 p,[%0],%1; @!p bra LAB_WAIT;}" :: "r"(a), "r"(par) : "memory")
template <int W> __device__ __forceinline__ void qwait(uint32_t a, uint32_t par) {
  if constexpr (W == 0) WAITS(a, par, "");
  if constexpr (W == 1) WAITS(a, par, ".acquire.cta");
  if constexpr (W == 2) { WAITS(a, par, ".relaxed.cta"); asm volatile("fence.acquire.cta;" ::: "memory"); }
  if constexpr (W == 4) WAITS(a, par, ".relaxed.cta");
  if constexpr (W == 3)
    asm volatile("{.reg .pred P1; LAB_WAIT: mbarrier.try_wait.parity.shared::cta.b64 P1,[%0],%1,%2; @P1 bra DONE; bra LAB_WAIT; DONE: }"
                 :: "r"(a), "r"(par), "r"(10000000) : "memory");
}
__device__ __forceinline__ int bin(long long g) { int b = 0; long long e = 32; while (b < NBIN - 1 && g >= e) { b++; e <<= 1; } return b; }
__device__ __forceinline__ void spin(long long d) { const long long t0 = clock64(); while (clock64() - t0 < d) {} }
#endif

template <int OP, int W, int R>
__global__ void __launch_bounds__(64, 1)
kst(int N, int iters, int mode, int dly, int flood, const uint8_t* fpool, unsigned long long* res) {
#if defined(__CUDA_ARCH__)
  extern __shared__ __align__(1024) uint8_t fbuf[];
  uint8_t* dsm = fbuf + FLOODN * FLOODB;
  __shared__ __align__(16) uint32_t buf[MAXW];
  __shared__ __align__(8) uint64_t full, freeb, iss, floodb[2];
  __shared__ volatile int stop;
  __shared__ uint32_t mysm;
  uint32_t rank, nr; asm volatile("mov.u32 %0,%%cluster_ctarank;" : "=r"(rank)); asm volatile("mov.u32 %0,%%cluster_nctarank;" : "=r"(nr));
  const uint32_t partner = rank ^ (nr - 1), isr = rank < partner;   // the lower rank of a pair writes, the upper one reads
  const uint32_t tid = threadIdx.x, warp = tid >> 5, lane = tid & 31;
  const uint32_t cl = (blockIdx.x / nr) * (nr >> 1) + (isr ? rank : partner);
  for (uint32_t i = tid; i < MAXW; i += blockDim.x) buf[i] = 0;
  if (tid == 0) {
    stop = 0; asm volatile("mov.u32 %0,%%smid;" : "=r"(mysm));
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
      for (int i = N - 1 - (int)lane; i >= 0; i -= 32) {             // last words first
        if (OP == 0) asm volatile("st.async.shared::cluster.mbarrier::complete_tx::bytes.u32 [%0],%1,[%2];" :: "r"(pbuf + 4u * i), "r"(w), "r"(pfull) : "memory");
        if (OP == 1) asm volatile("red.async.relaxed.cluster.shared::cluster.mbarrier::complete_tx::bytes.add.u32 [%0],%1,[%2];" :: "r"(pbuf + 4u * i), "r"(1u), "r"(pfull) : "memory");
      }
      __syncwarp();
      if (mode == 1 && dly >= 0 && lane == 0) asm volatile("mbarrier.arrive.relaxed.cluster.shared::cluster.b64 _,[%0];" :: "r"(piss) : "memory");
    }
    WAITS(sa(&freeb), (uint32_t)((iters - 1) & 1), ".acquire.cluster");
    if (lane == 0) stop = 1;
  } else if (isr && warp == 1 && flood == 2) {                // cluster-network flood into rank 1's dsm region
    const uint32_t pd = mapa(sa(dsm), partner);
    uint32_t k = 0;
    for (;;) {
      if (__shfl_sync(0xffffffffu, stop, 0)) break;
      for (uint32_t j = 0; j < DSMB / 512; j++)
        asm volatile("st.shared::cluster.v4.u32 [%0],{%1,%1,%1,%1};" :: "r"(pd + j * 512 + lane * 16), "r"(k) : "memory");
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
  } else if (!isr && warp == 0) {                              // receiver
    const uint32_t pfree = mapa(sa(&freeb), partner);
    unsigned long long tiles = 0, stiles = 0, sunits = 0, otiles = 0, mixed = 0, gsum = 0, gcnt = 0, early = 0, mingap = ~0ull, hall[NBIN], hst[NBIN];
    for (int b = 0; b < NBIN; b++) hall[b] = hst[b] = 0;
    for (int it = 0; it < iters; it++) {
      const uint32_t want = OP == 0 ? wval((uint32_t)(it & 3) + 1) : (uint32_t)it + 1;
      const uint32_t old = OP == 0 ? (it == 0 ? 0u : wval((uint32_t)((it - 1) & 3) + 1)) : (uint32_t)it;
      unsigned bad = 0, oth = 0, fr = 0;
      long long tread = 0, gap = -1;
      if (lane == 0) asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _,[%0],%1;" :: "r"(sa(&full)), "r"(4 * N) : "memory");
      qwait<W>(mode ? sa(&iss) : sa(&full), (uint32_t)(it & 1));
      if (mode) { spin(dly); tread = clock64(); }
      for (int i = N - 1 - (int)lane; i >= 0; i -= 32) {
        uint32_t x;
        if (R == 0) asm volatile("ld.volatile.shared.u32 %0,[%1];" : "=r"(x) : "r"(sa(buf + i)) : "memory");
        if (R == 1) asm volatile("atom.relaxed.cta.shared::cta.add.u32 %0,[%1],0;" : "=r"(x) : "r"(sa(buf + i)) : "memory");
        bad += (x == old && x != want); oth += (x != old && x != want); fr += (x == want);
      }
      if (mode) { qwait<0>(sa(&full), (uint32_t)(it & 1)); gap = clock64() - tread; }
      const unsigned b = __reduce_add_sync(0xffffffffu, bad), o = __reduce_add_sync(0xffffffffu, oth), fz = __reduce_add_sync(0xffffffffu, fr);
      if (lane == 0) {
        tiles++; stiles += (b != 0); sunits += b; otiles += (o != 0); mixed += (b != 0 && fz != 0);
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
      atomicAdd(&res[13], mixed); atomicAdd(&res[9], gsum); atomicAdd(&res[10], gcnt); atomicMin(&res[11], mingap); atomicAdd(&res[12], early);
      for (int b = 0; b < NBIN; b++) { atomicAdd(&res[16 + b], hall[b]); atomicAdd(&res[16 + NBIN + b], hst[b]); }
    }
  }
  if (!isr && tid == 0) stop = 1;
  __syncthreads();
  asm volatile("barrier.cluster.arrive.release.aligned; barrier.cluster.wait.acquire.aligned;" ::: "memory");
#endif
}

static const char* ON[2] = { "st", "red" };
static const char* WN[5] = { "def", "acq", "rlx", "hnt", "rx" };
static const char* RN[2] = { "ld", "atom" };
struct Ctx { uint8_t* fpool; unsigned long long* res; int clusters; int K; };
template <int OP, int W, int R>
static void row(Ctx& x, int N, int iters, int mode, int dly, int flood) {
  auto k = kst<OP, W, R>;
  CK(cudaFuncSetAttribute(k, cudaFuncAttributeMaxDynamicSharedMemorySize, DYN));
  CK(cudaFuncSetAttribute(k, cudaFuncAttributeNonPortableClusterSizeAllowed, 1));
  cudaLaunchConfig_t cfg = {}; cudaLaunchAttribute at[1];
  at[0].id = cudaLaunchAttributeClusterDimension; at[0].val.clusterDim.x = x.K; at[0].val.clusterDim.y = 1; at[0].val.clusterDim.z = 1;
  cfg.blockDim = dim3(64); cfg.dynamicSmemBytes = DYN; cfg.attrs = at; cfg.numAttrs = 1; cfg.gridDim = dim3(x.K);
  int maxc = 0; CK(cudaOccupancyMaxActiveClusters(&maxc, (void*)k, &cfg));
  const int ncl = maxc * x.K <= 2 * x.clusters ? maxc : 2 * x.clusters / x.K;   // co-resident clusters, <= 74 pairs
  if (ncl < 1) { printf("no cluster of %d fits\n", x.K); exit(1); }
  cfg.gridDim = dim3(ncl * x.K);
  unsigned long long h[NRES]; memset(h, 0, sizeof(h)); h[11] = ~0ull; h[16 + 2 * NBIN] = ~0ull;
  CK(cudaMemcpy(x.res, h, sizeof(h), cudaMemcpyHostToDevice));
  CK(cudaLaunchKernelEx(&cfg, k, N, iters, mode, dly, flood, (const uint8_t*)x.fpool, x.res));
  CK(cudaGetLastError()); CK(cudaDeviceSynchronize());
  CK(cudaMemcpy(h, x.res, sizeof(h), cudaMemcpyDeviceToHost));
  printf("OP=%s W=%s R=%s N=%d flood=%d mode=%s dly=%d tiles=%llu stale_tiles=%llu stale_units=%llu other_tiles=%llu mixed_tiles=%llu",
         ON[OP], WN[W], RN[R], N, flood, mode ? "cal" : "q", dly, h[0], h[1], h[2], h[3], h[13]);
  if (flood) printf(" flood_rounds=%llu", h[7]);
  if (flood == 2) printf(" dsm_rounds=%llu", h[14]);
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
#define G(O, W) { &row<O, W, 0>, &row<O, W, 1> }
static RowFn table[2][5][2] = { { G(0, 0), G(0, 1), G(0, 2), G(0, 3), G(0, 4) }, { G(1, 0), G(1, 1), G(1, 2), G(1, 3), G(1, 4) } };
// usage: st-red ITERS_Q ITERS_CAL [ops "sr"] [waits from "darhx", default "dar"] [readers "la"] [N,comma] [floods] [dlys,comma] [cluster size 2-16]
int main(int argc, char** argv) {
  const int iq = argc > 1 ? atoi(argv[1]) : 4000, ic = argc > 2 ? atoi(argv[2]) : 1000;
  const char* os = argc > 3 ? argv[3] : "sr"; const char* ws = argc > 4 ? argv[4] : "dar"; const char* rs = argc > 5 ? argv[5] : "la";
  std::vector<int> ns = { 1, 32, 1024 }, floods = { 0, 1, 2 }, dlys = { -512, -256, -128, -64, 0, 64, 128, 256, 512, 1024, 2048, 4096 };
  auto parse = [](const char* a, std::vector<int>& v) { v.clear(); char b[512]; strncpy(b, a, 511); b[511] = 0; for (char* t = strtok(b, ","); t; t = strtok(nullptr, ",")) v.push_back(atoi(t)); };
  if (argc > 6) parse(argv[6], ns);
  if (argc > 7) parse(argv[7], floods);
  if (argc > 8) parse(argv[8], dlys);
  const int K = argc > 9 ? atoi(argv[9]) : 2;
  if (K < 2 || K > 16 || (K & (K - 1))) { printf("cluster size %d: 2, 4, 8 or 16\n", K); return 2; }
  cudaDeviceProp p; CK(cudaGetDeviceProperties(&p, 0));
  int drv = 0; CK(cudaDriverGetVersion(&drv));
  Ctx x; x.clusters = p.multiProcessorCount / 2; x.K = K;
  CK(cudaMalloc(&x.fpool, FPOOL)); CK(cudaMemset(x.fpool, 0x5A, FPOOL));
  CK(cudaMalloc(&x.res, NRES * 8));
  printf("device %s SMs %d clusters %d driver %d runtime %d iters_q %d iters_cal %d\n", p.name, p.multiProcessorCount, x.clusters, drv, CUDART_VERSION, iq, ic);
  for (int o = 0; o < 2; o++) if (strchr(os, "sr"[o]))
    for (int w = 0; w < 5; w++) if (strchr(ws, "darhx"[w]))
      for (int r = 0; r < 2; r++) if (strchr(rs, "la"[r]))
        for (int N : ns) for (int f : floods) {
          table[o][w][r](x, N, iq, 0, 0, f);
          for (int d : dlys) if (w == 0 || d == 0 || d == -256) table[o][w][r](x, N, ic, 1, d, f);
        }
  printf("done\n");
  return 0;
}
