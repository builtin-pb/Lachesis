// Load buffering through restricted fences, with the access between them varied (T1750). Two threads:
//   A: r0 = ld.relaxed [g]; ACQ; MIDDLE; REL; st.relaxed [f], 1.     B: r1 = ld.relaxed [f]; ACQ; REL; st.relaxed [g], 1.
//   ACQ = fence.acquire.sync_restrict::shared::cluster.cluster, REL = fence.release.sync_restrict::shared::cta.cluster.
// (r0, r1) = (1, 1) is load buffering. Each thread is one asm statement, the litmus thread's instructions in its order.
//   F: 0 no fence (calibration), 1 ACQ only, 2 REL only, 3 both (the question), in both threads.
//   M: 0 nothing, 1 ld.shared, 2 st.shared, 3 st.global, in A only.
// GEO 0: A and B in two CTAs of one four-CTA cluster on two SMs (ranks r and r + 2, one CTA per SM by shared memory),
//        flags of .cluster scope. GEO 1: warps 0 and 1 of one CTA, flags of .cta scope (the litmus files' placement).
// LEV: 0 lines resident in L2; 1 g evicted from L2 before each launch; 2 evicted, with six warps of each CTA streaming
//      relaxed global stores and loads. Per trial: fresh lines, f and g in separate allocations, a rendezvous, then a
//      pseudo-random 0-511 cycles on each side (the lever and flood of T952).
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cuda_runtime.h>
#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { \
  printf("CUDA error %s line %d\n", cudaGetErrorString(e_), __LINE__); exit(1); } } while (0)
constexpr unsigned THREADS = 256, ITERS = 512, LINE = 32;

#define ACQ "fence.acquire.sync_restrict::shared::cluster.cluster;\n\t"
#define REL "fence.release.sync_restrict::shared::cta.cluster;\n\t"
#define BODY(SC, A_, MID, R_)                                                                                       \
  asm volatile("ld.relaxed." SC ".global.u32 %0, [%2];\n\t" A_ MID R_ "st.relaxed." SC ".global.u32 [%3], 1;"       \
               : "=&r"(r), "+r"(m) : "l"(rd), "l"(wr), "r"(sx), "l"(gx) : "memory")
#define FENCED(SC, MID)                                                                                             \
  do { if constexpr (F == 0) BODY(SC, "", MID, ""); else if constexpr (F == 1) BODY(SC, ACQ, MID, "");              \
       else if constexpr (F == 2) BODY(SC, "", MID, REL); else BODY(SC, ACQ, MID, REL); } while (0)
#define MIDDLE(SC)                                                                                                  \
  do { if constexpr (M == 0) FENCED(SC, ""); else if constexpr (M == 1) FENCED(SC, "ld.shared.u32 %1, [%4];\n\t");  \
       else if constexpr (M == 2) FENCED(SC, "st.shared.u32 [%4], 1;\n\t");                                         \
       else FENCED(SC, "st.global.u32 [%5], 1;\n\t"); } while (0)
template <int GEO, int F, int M>
__device__ __forceinline__ unsigned probe(unsigned* rd, unsigned* wr, unsigned sx, unsigned* gx, unsigned& m) {
  unsigned r;
  if constexpr (GEO == 0) MIDDLE("cluster"); else MIDDLE("cta");
  return r;
}
__device__ __forceinline__ unsigned ldr(const unsigned* p) {
  unsigned v;
  asm volatile("ld.relaxed.gpu.global.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory");
  return v;
}

// One thread's trials. A role is its own loop, so ptxas predicates neither measured block.
template <int GEO, int F, int M, int ROLE>
__device__ __forceinline__ void trials(unsigned* gf, unsigned* gg, unsigned* gx, unsigned* rv, unsigned* res,
                                       unsigned sbase, unsigned pair, unsigned rng) {
#pragma unroll 1
  for (unsigned i = 0; i < ITERS; ++i) {
    const size_t t = (size_t)pair * ITERS + i;
    unsigned* f = (unsigned*)__cvta_generic_to_global(gf + t * LINE);
    unsigned* g = (unsigned*)__cvta_generic_to_global(gg + t * LINE);
    unsigned* x = (unsigned*)__cvta_generic_to_global(gx + t * LINE);
    atomicAdd(&rv[t * LINE], 1u);
    while (ldr(&rv[t * LINE]) < 2u) { }
    rng = rng * 1664525u + 1013904223u;
    const long long d = (rng >> 23) & 511, t1 = clock64();
    while (clock64() - t1 < d) { }
    unsigned m = 0;
    const unsigned r = probe<GEO, F, ROLE == 0 ? M : 0>(ROLE == 0 ? g : f, ROLE == 0 ? f : g, sbase + 4 * i, x, m);
    res[t * 4 + ROLE] = r;
    res[t * 4 + 2 + ROLE] = m;
  }
}

template <int GEO, int F, int M, int FLOOD>
__global__ void __launch_bounds__(THREADS, 1) __cluster_dims__(GEO == 0 ? 4 : 1)
ring(unsigned* gf, unsigned* gg, unsigned* gx, unsigned* rv, unsigned* res, unsigned* scratch, unsigned* sms,
     unsigned seed) {
  extern __shared__ unsigned pad[];  // pad[0]: done; pad[64 + i]: the trial's shared word
  const unsigned tid = threadIdx.x, warp = tid >> 5, lane = tid & 31;
  for (unsigned i = tid; i < 64 + ITERS; i += THREADS) pad[i] = i < 64 ? 0 : 7;
  __syncthreads();
  const unsigned rank = blockIdx.x & 3, role = GEO == 0 ? rank >> 1 : warp;
  const unsigned pair = GEO == 0 ? (blockIdx.x >> 2) * 2 + (rank & 1) : blockIdx.x;
  if (lane == 0 && (GEO == 0 ? warp == 0 : warp < 2)) {
    unsigned smid;
    asm volatile("mov.u32 %0, %%smid;" : "=r"(smid));
    sms[pair * 2 + role] = smid + 1;
    const unsigned rng = seed * 747796405u + blockIdx.x * 2891336453u + role * 0x9E3779B9u;
    const unsigned sbase = (unsigned)__cvta_generic_to_shared(pad + 64);
    if (role == 0) trials<GEO, F, M, 0>(gf, gg, gx, rv, res, sbase, pair, rng);
    else trials<GEO, F, M, 1>(gf, gg, gx, rv, res, sbase, pair, rng);
    atomicAdd(&pad[0], 1u);
  } else if (FLOOD && warp >= 2) {
    unsigned* mine = scratch + ((size_t)blockIdx.x * THREADS + tid) * LINE;
    unsigned acc = 0;
    for (unsigned k = 0; k < ITERS * 400 && *(volatile unsigned*)&pad[0] < (GEO == 0 ? 1u : 2u); ++k) {
      asm volatile("st.relaxed.gpu.global.u32 [%0], %1;" ::"l"(mine + (k & 7) * 4), "r"(k) : "memory");
      acc += ldr(mine + ((k + 3) & 7) * 4);
    }
    mine[LINE - 1] = acc;
  }
}

struct Bufs { unsigned *f, *g, *x, *rv, *res, *scratch, *sms; unsigned char* evict; size_t eb; };
static int nsm;
static unsigned seed0 = 1;
static const char* FN[4] = {"none", "acq", "rel", "acq+rel"};
static const char* MN[4] = {"none", "ld.shared", "st.shared", "st.global"};
template <int GEO, int F, int M, int LEV> void row(const Bufs& b, int launches) {
  const auto k = ring<GEO, F, M, LEV == 2>;
  CK(cudaFuncSetAttribute(k, cudaFuncAttributeMaxDynamicSharedMemorySize, 124928));
  const unsigned blocks = GEO == 0 ? 128 : (unsigned)nsm, pairs = GEO == 0 ? blocks / 2 : blocks;
  const size_t T = (size_t)pairs * ITERS, B = T * LINE * 4;
  std::vector<unsigned> res(T * 4), sm(pairs * 2);
  unsigned long long c[4] = {}, bad = 0, same = 0, tpc = 0, mid = 0;
  for (int l = 0; l < launches; ++l) {
    CK(cudaMemset(b.g, 0, B));
    if (LEV) CK(cudaMemset(b.evict, l & 255, b.eb));
    CK(cudaMemset(b.f, 0, B)); CK(cudaMemset(b.x, 0, B)); CK(cudaMemset(b.rv, 0, B));
    CK(cudaMemset(b.res, 0xff, T * 16));
    k<<<blocks, THREADS, 124928>>>(b.f, b.g, b.x, b.rv, b.res, b.scratch, b.sms, seed0++);
    CK(cudaGetLastError());
    CK(cudaMemcpy(res.data(), b.res, T * 16, cudaMemcpyDeviceToHost));
    CK(cudaMemcpy(sm.data(), b.sms, pairs * 8, cudaMemcpyDeviceToHost));
    for (size_t t = 0; t < T; ++t) {
      const unsigned a = res[t * 4], z = res[t * 4 + 1];
      if (a > 1 || z > 1) { ++bad; continue; }
      ++c[a * 2 + z];
      mid += M == 1 && res[t * 4 + 2] != 7;
    }
    for (unsigned p = 0; p < pairs; ++p) { same += sm[2*p] == sm[2*p+1]; tpc += (sm[2*p]-1)/2 == (sm[2*p+1]-1)/2; }
  }
  printf("ROW geo=%s fences=%-7s middle=%-9s lever=%d trials=%llu 00=%llu 01=%llu 10=%llu LB11=%llu bad=%llu "
         "middle_not7=%llu same_sm=%llu same_tpc=%llu of %llu\n", GEO == 0 ? "clu" : "cta", FN[F], MN[M], LEV,
         (unsigned long long)T * launches, c[0], c[1], c[2], c[3], bad, mid, same, tpc,
         (unsigned long long)pairs * launches);
  fflush(stdout);
}
template <int GEO, int F, int LEV> void mids(const Bufs& b, int n) {
  row<GEO, F, 0, LEV>(b, n); row<GEO, F, 1, LEV>(b, n); row<GEO, F, 2, LEV>(b, n); row<GEO, F, 3, LEV>(b, n);
}
template <int GEO, int LEV> void lever(const Bufs& b, int n, int q) {
  mids<GEO, 0, LEV>(b, n);            // calibration, before the question
  mids<GEO, 3, LEV>(b, n * q);        // the question
  mids<GEO, 2, LEV>(b, n);            // the release alone: the question less the acquire
  mids<GEO, 1, LEV>(b, n);            // the acquire alone
  row<GEO, 0, 0, LEV>(b, n);          // calibration, after it
}
int main(int argc, char** argv) {
  const int n = argc > 1 ? atoi(argv[1]) : 60, q = argc > 2 ? atoi(argv[2]) : 10;  // launches a row; the question's factor
  cudaDeviceProp p; CK(cudaGetDeviceProperties(&p, 0)); nsm = p.multiProcessorCount;
  int drv; CK(cudaDriverGetVersion(&drv));
  printf("%s SMs=%d driver_api=%d L2=%d\n", p.name, nsm, drv, p.l2CacheSize);
  Bufs b; const size_t B = (size_t)nsm * ITERS * LINE * 4;
  CK(cudaMalloc(&b.f, B)); CK(cudaMalloc(&b.g, B)); CK(cudaMalloc(&b.x, B)); CK(cudaMalloc(&b.rv, B));
  CK(cudaMalloc(&b.res, (size_t)nsm * ITERS * 16)); CK(cudaMalloc(&b.scratch, (size_t)nsm * THREADS * LINE * 4));
  CK(cudaMalloc(&b.sms, 8192)); b.eb = 2 * (size_t)p.l2CacheSize; CK(cudaMalloc(&b.evict, b.eb));
  lever<0, 0>(b, n, 1); lever<0, 1>(b, n, 1); lever<0, 2>(b, n, q);
  lever<1, 0>(b, n, 1); lever<1, 1>(b, n, 1); lever<1, 2>(b, n, 1);
  printf("DONE\n");
}
