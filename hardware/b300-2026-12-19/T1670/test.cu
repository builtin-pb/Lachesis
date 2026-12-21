// T1670: litmus/fences/restricted-acquire-relayed-by-global-release-shared-store-races.litmus on the B300 (D-RACQ's
// looser half). Writer W stores x in its CTA's shared memory, runs fence.release.sync_restrict::shared::cta.cluster and
// arrives relaxed on the barrier B; acquirer A waits relaxed on B, runs fence.acquire.sync_restrict::shared::cluster.cluster
// and stores g with st.release.cta.global; reader R spins ld.acquire.cta.global on g, then reads x. PTX applies the
// restricted acquire only to A's later .shared::cluster operations (S:27052-27054), so the relay through g carries nothing
// and R's read races; the model (D-RACQ) continues the path from the acquire, so R never reads x stale.
//
// Two placements, each run with the row's fences (F):
//   Q the litmus program; N no restricted fence on either side (calibration: nothing orders the store before the arrive);
//   R the restricted release only (the acquire dropped); T Q with R reading x before its spin on g (timing calibration:
//   the reader sees the store missing when nothing orders its read).
// cta (kcta): the litmus file's own placement, one CTA: lane 0 of warps 0 (W), 1 (A), 2 (R); per trial its own barrier
//   word and x (shared) and g (a 128-byte global line), a rendezvous by barrier.sync 1, 96 (the litmus file's
//   barrier.sync 0 with block 96), W spinning d = 256 * (hash mod 16) cycles before its store.
// clu (kclu): a two-CTA cluster, one CTA per SM (T1483's c2 placement and flood): W is lane 0 of warp 0 of rank 1 and
//   arrives remotely (mapa, .shared::cluster) on B in rank 0; A and R are lanes 0 of warps 1 and 2 of rank 0, and R
//   reads W's x through mapa with ld.shared::cluster. Values v = i + 1 per trial, x and g reused; R signals W's start
//   barrier S once per trial before its spin, so W never runs ahead of R. Every wait is bounded (2^20 polls; aborts).
// Flood: FL = 1, warps 3..8 of W's CTA (288 threads) store continuously (cta: into their own CTA's shared memory; clu:
//   into rank 0's shared memory with st.shared::cluster, T370's and T1483's) until W finishes; FL = 2 the same from warps
//   3..31 (1024 threads); FL = 0 none (288 threads).
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <string>
#include <vector>
#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { fprintf(stderr, "%s:%d %s: %s\n", __FILE__, __LINE__, #x, cudaGetErrorString(e_)); exit(2); } } while (0)
#define LIMIT "1048576"

enum { Q = 0, N = 1, R = 2, T = 3 };
constexpr int TMAX = 256, STRIDE = 32, NBIN = 16, NFL = 3;
__host__ __device__ constexpr int nth(int fl) { return fl == 2 ? 1024 : 288; }

__host__ __device__ inline unsigned mix(unsigned a, unsigned b, unsigned c) {
  unsigned h = a * 0x9E3779B1u ^ (b + 0x7F4A7C15u) * 0x85EBCA77u ^ (c + 0x165667B1u) * 0xC2B2AE3Du;
  h ^= h >> 15; h *= 0x2C1B3C6Du; h ^= h >> 12; h *= 0x297A2D39u; h ^= h >> 15; return h;
}
__device__ __forceinline__ unsigned saddr(const void *p) { return (unsigned)__cvta_generic_to_shared(p); }
__device__ __forceinline__ unsigned mapa(unsigned a, unsigned r) {
  unsigned x; asm volatile("mapa.shared::cluster.u32 %0, %1, %2;" : "=r"(x) : "r"(a), "r"(r)); return x;
}
__device__ __forceinline__ unsigned crank() { unsigned r; asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(r)); return r; }
__device__ __forceinline__ unsigned smid() { unsigned r; asm volatile("mov.u32 %0, %%smid;" : "=r"(r)); return r; }

// ---------------------------------------------------------------- cta: the litmus file's placement
template <int F, int FL>
__global__ void __launch_bounds__(nth(FL)) kcta(unsigned *G, unsigned *out, int Tn, unsigned launch) {
  __shared__ __align__(8) unsigned long long mb[TMAX];
  __shared__ unsigned xs[TMAX];
  __shared__ unsigned fl[29 * 32 * 4];
  __shared__ volatile unsigned stop;
  const int tid = threadIdx.x, warp = tid >> 5, lane = tid & 31;
  if (tid == 0) stop = 0;
  __syncthreads();
  if (warp >= 3) {
    if (FL) {
      unsigned v = 0; const unsigned a = saddr(&fl[(warp - 3) * 128 + lane]);
      while (stop == 0) {
#pragma unroll
        for (int k = 0; k < 64; k++) asm volatile("st.shared.u32 [%0], %1;" :: "r"(a + 128 * (k & 3)), "r"(++v) : "memory");
      }
    }
    return;
  }
#pragma unroll 1
  for (int t = 0; t < Tn; t++) {
    const size_t i = (size_t)blockIdx.x * Tn + t;
    const unsigned long long g = (unsigned long long)__cvta_generic_to_global(G + i * STRIDE);
    const unsigned m = saddr(&mb[t]), x = saddr(&xs[t]);
    if (tid == 0) {
      xs[t] = 0;
      asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(m) : "memory");
    }
    asm volatile("barrier.sync 1, 96;" ::: "memory");
    if (lane == 0) {
      if (warp == 0) {  // W
        const unsigned long long d = 256ull * (mix(launch, blockIdx.x, t) % NBIN);
        asm volatile("{\n\t.reg .u64 c0, c1, dc;\n\t.reg .pred pd;\n\t"
                     "mov.u64 c0, %%clock64;\n"
                     "DL_%=:\n\tmov.u64 c1, %%clock64;\n\tsub.u64 dc, c1, c0;\n\tsetp.lt.u64 pd, dc, %2;\n\t@pd bra DL_%=;\n\t}"
                     :: "r"(x), "r"(m), "l"(d) : "memory");
        if (F == N)
          asm volatile("st.shared.u32 [%0], 1;\n\t"
                       "mbarrier.arrive.relaxed.cluster.shared::cta.b64 _, [%1];" :: "r"(x), "r"(m) : "memory");
        else
          asm volatile("st.shared.u32 [%0], 1;\n\t"
                       "fence.release.sync_restrict::shared::cta.cluster;\n\t"
                       "mbarrier.arrive.relaxed.cluster.shared::cta.b64 _, [%1];" :: "r"(x), "r"(m) : "memory");
      } else if (warp == 1) {  // A
        if (F == Q || F == T)
          asm volatile("{\n\t.reg .pred p1;\n"
                       "L_%=:\n\tmbarrier.try_wait.parity.relaxed.cluster.shared::cta.b64 p1, [%0], 0;\n\t@!p1 bra L_%=;\n\t"
                       "fence.acquire.sync_restrict::shared::cluster.cluster;\n\t"
                       "st.release.cta.global.u32 [%1], 1;\n\t}" :: "r"(m), "l"(g) : "memory");
        else
          asm volatile("{\n\t.reg .pred p1;\n"
                       "L_%=:\n\tmbarrier.try_wait.parity.relaxed.cluster.shared::cta.b64 p1, [%0], 0;\n\t@!p1 bra L_%=;\n\t"
                       "st.release.cta.global.u32 [%1], 1;\n\t}" :: "r"(m), "l"(g) : "memory");
      } else {  // R
        unsigned r1;
        if (F == T)
          asm volatile("{\n\t.reg .u32 r0;\n\t.reg .pred p0;\n\t"
                       "ld.shared.u32 %0, [%2];\n"
                       "L2_%=:\n\tld.acquire.cta.global.u32 r0, [%1];\n\tsetp.eq.u32 p0, r0, 0;\n\t@p0 bra L2_%=;\n\t}"
                       : "=r"(r1) : "l"(g), "r"(x) : "memory");
        else
          asm volatile("{\n\t.reg .u32 r0;\n\t.reg .pred p0;\n"
                       "L2_%=:\n\tld.acquire.cta.global.u32 r0, [%1];\n\tsetp.eq.u32 p0, r0, 0;\n\t@p0 bra L2_%=;\n\t"
                       "ld.shared.u32 %0, [%2];\n\t}" : "=r"(r1) : "l"(g), "r"(x) : "memory");
        out[i] = r1;
      }
    }
  }
  asm volatile("barrier.sync 1, 96;" ::: "memory");
  if (tid == 0) stop = 1;
}

// ---------------------------------------------------------------- clu: a two-CTA cluster, W in rank 1
#define WAITB(res, a, par, semsc)                                                                   \
  asm volatile("{\n\t.reg .pred q;\n\t.reg .u32 n;\n\tmov.u32 n, 0;\n\t"                            \
               "LW:\n\tmbarrier.try_wait.parity." semsc ".shared::cta.b64 q, [%1], %2;\n\t"         \
               "@q bra LD;\n\tadd.u32 n, n, 1;\n\tsetp.lt.u32 q, n, " LIMIT ";\n\t@q bra LW;\n\t"   \
               "mov.u32 %0, 1;\n\tbra LE;\n\tLD:\n\tmov.u32 %0, 0;\n\tLE:\n\t}"                     \
               : "=r"(res) : "r"(a), "r"(par) : "memory")

template <int F, int FL>
__global__ void __launch_bounds__(nth(FL), 1) kclu(int iters, unsigned *G, unsigned long long *out) {
  extern __shared__ __align__(16) unsigned long long smem[];  // [0] B [1] S [2] x [3] stop
  unsigned *xs = (unsigned *)&smem[2];
  volatile unsigned *stop = (volatile unsigned *)&smem[3];
  const unsigned me = crank(), warp = threadIdx.x / 32, lane = threadIdx.x % 32, cid = blockIdx.x / 2;
  if (threadIdx.x == 0) {
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(saddr(&smem[0])) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(saddr(&smem[1])) : "memory");
    *xs = 0; *stop = 0;
  }
  asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  __syncthreads();
  asm volatile("barrier.cluster.arrive.release.aligned; barrier.cluster.wait.acquire.aligned;" ::: "memory");
  unsigned long long *o = out + 8ull * blockIdx.x;
  if (threadIdx.x == 0) o[7] = smid();
  if (FL && me == 1 && warp >= 3) {
    unsigned v = 0;
    const unsigned far = mapa(saddr(&smem[512 + 64 * warp]), 0) + 4 * lane;
    while (*stop == 0) {
#pragma unroll
      for (int k = 0; k < 64; k++) asm volatile("st.shared::cluster.u32 [%0], %1;" :: "r"(far), "r"(++v) : "memory");
    }
  }
  unsigned long long g;
  asm volatile("cvta.to.global.u64 %0, %1;" : "=l"(g) : "l"(G + (size_t)cid * 64));
  const unsigned b0 = saddr(&smem[0]), s0 = saddr(&smem[1]), x0 = saddr(xs);
  if (me == 1 && threadIdx.x == 0) {  // W
    const unsigned b = mapa(b0, 0);
    unsigned long long ab = 0;
    for (int i = 0; i < iters; i++) {
      const unsigned v = (unsigned)(i + 1);
      unsigned t;
      WAITB(t, s0, (unsigned)(i & 1), "relaxed.cta");
      if (t) { ab++; break; }
      if (F == N)
        asm volatile("st.shared.u32 [%0], %1;\n\t"
                     "mbarrier.arrive.relaxed.cluster.shared::cluster.b64 _, [%2];" :: "r"(x0), "r"(v), "r"(b) : "memory");
      else
        asm volatile("st.shared.u32 [%0], %1;\n\t"
                     "fence.release.sync_restrict::shared::cta.cluster;\n\t"
                     "mbarrier.arrive.relaxed.cluster.shared::cluster.b64 _, [%2];" :: "r"(x0), "r"(v), "r"(b) : "memory");
    }
    o[5] = ab;
    *stop = 1;
  } else if (me == 0 && threadIdx.x == 32) {  // A
    unsigned long long ab = 0;
    for (int i = 0; i < iters; i++) {
      const unsigned v = (unsigned)(i + 1);
      unsigned t;
      WAITB(t, b0, (unsigned)(i & 1), "relaxed.cluster");
      if (t) { ab++; break; }
      if (F == Q || F == T)
        asm volatile("fence.acquire.sync_restrict::shared::cluster.cluster;\n\t"
                     "st.release.cta.global.u32 [%0], %1;" :: "l"(g), "r"(v) : "memory");
      else
        asm volatile("st.release.cta.global.u32 [%0], %1;" :: "l"(g), "r"(v) : "memory");
    }
    o[4] = ab;
  } else if (me == 0 && threadIdx.x == 64) {  // R
    const unsigned s = mapa(s0, 1), xr = mapa(x0, 1);
    unsigned long long stale = 0, other = 0, tot = 0, ab = 0;
    for (int i = 0; i < iters; i++) {
      const unsigned v = (unsigned)(i + 1);
      unsigned r = 0, t = 0;
      asm volatile("mbarrier.arrive.relaxed.cluster.shared::cluster.b64 _, [%0];" :: "r"(s) : "memory");
      if (F == T)
        asm volatile("{\n\t.reg .u32 r0, n, tt;\n\t.reg .pred p0, p1;\n\tmov.u32 n, 0;\n\tmov.u32 tt, 0;\n\t"
                     "ld.shared::cluster.u32 %0, [%3];\n"
                     "L2_%=:\n\tld.acquire.cta.global.u32 r0, [%2];\n\tsetp.lt.u32 p0, r0, %4;\n\t@!p0 bra LX_%=;\n\t"
                     "add.u32 n, n, 1;\n\tsetp.lt.u32 p1, n, " LIMIT ";\n\t@p1 bra L2_%=;\n\tmov.u32 tt, 1;\n"
                     "LX_%=:\n\tmov.u32 %1, tt;\n\t}"
                     : "=r"(r), "=r"(t) : "l"(g), "r"(xr), "r"(v) : "memory");
      else
        asm volatile("{\n\t.reg .u32 r0, n, tt;\n\t.reg .pred p0, p1;\n\tmov.u32 n, 0;\n\tmov.u32 tt, 0;\n"
                     "L2_%=:\n\tld.acquire.cta.global.u32 r0, [%2];\n\tsetp.lt.u32 p0, r0, %4;\n\t@!p0 bra LX_%=;\n\t"
                     "add.u32 n, n, 1;\n\tsetp.lt.u32 p1, n, " LIMIT ";\n\t@p1 bra L2_%=;\n\tmov.u32 tt, 1;\n"
                     "LX_%=:\n\tld.shared::cluster.u32 %0, [%3];\n\tmov.u32 %1, tt;\n\t}"
                     : "=r"(r), "=r"(t) : "l"(g), "r"(xr), "r"(v) : "memory");
      if (t) { ab++; break; }
      stale += (r < v); other += (r > v); tot++;
    }
    o[0] = stale; o[1] = other; o[2] = tot; o[3] = ab;
  }
  __syncthreads();
  asm volatile("barrier.cluster.arrive.release.aligned; barrier.cluster.wait.acquire.aligned;" ::: "memory");
}

// ---------------------------------------------------------------- host
static const char *FN[4] = {"Q", "N", "R", "T"};
static const char *ROLE[4] = {"question: the litmus program", "calibration: no restricted fence",
                              "the restricted release only", "timing calibration: R reads x before its spin on g"};
typedef void (*KC)(unsigned *, unsigned *, int, unsigned);
typedef void (*KL)(int, unsigned *, unsigned long long *);

int main(int argc, char **argv) {
  // usage: test <label> <cta launches per row> <clu iters> <clu launches per row> [cta|clu]
  if (argc < 5) { fprintf(stderr, "usage: test <label> <cta launches> <clu iters> <clu launches> [cta|clu]\n"); return 2; }
  const char *label = argv[1];
  const int La = atoi(argv[2]), iters = atoi(argv[3]), Lc = atoi(argv[4]);
  const std::string only = argc > 5 ? argv[5] : "";
#define K3(k, F) {k<F, 0>, k<F, 1>, k<F, 2>}
  KC kc[4][NFL] = {K3(kcta, Q), K3(kcta, N), K3(kcta, R), K3(kcta, T)};
  KL kl[4][NFL] = {K3(kclu, Q), K3(kclu, N), K3(kclu, R), K3(kclu, T)};
  cudaDeviceProp p; CK(cudaGetDeviceProperties(&p, 0)); int drv; CK(cudaDriverGetVersion(&drv));
  for (int f = 0; f < 4; f++) for (int fl = 0; fl < NFL; fl++) {
    cudaFuncAttributes a; CK(cudaFuncGetAttributes(&a, kc[f][fl])); CK(cudaFuncGetAttributes(&a, kl[f][fl]));
  }
  printf("T1670 %s device=%s sms=%d cc=%d.%d driver=%d\n", label, p.name, p.multiProcessorCount, p.major, p.minor, drv);
  if (only != "clu") {
    int occ = 0; CK(cudaOccupancyMaxActiveBlocksPerMultiprocessor(&occ, kc[0][1], nth(1), 0));
    const int nblk = occ * p.multiProcessorCount, Tn = TMAX; const size_t n = (size_t)nblk * Tn;
    int occ2 = 0; CK(cudaOccupancyMaxActiveBlocksPerMultiprocessor(&occ2, kc[0][2], nth(2), 0));
    printf("cta: grid=%d CTAs (%d per SM at 288 threads, %d at 1024) trials/CTA=%d launches/row=%d trials/row=%zu\n", nblk, occ, occ2, Tn, La, n * La);
    unsigned *G, *out; CK(cudaMalloc(&G, n * STRIDE * 4)); CK(cudaMalloc(&out, n * 4));
    std::vector<unsigned> h(n);
    unsigned long long st[4][NFL][NBIN] = {}, fr[4][NFL][NBIN] = {}, ot[4][NFL] = {};
    for (int L = 0; L < La; L++)
      for (int f = 0; f < 4; f++) for (int fl = 0; fl < NFL; fl++) {
        const unsigned launch = (unsigned)((L * 4 + f) * NFL + fl);
        CK(cudaMemset(G, 0, n * STRIDE * 4)); CK(cudaMemset(out, 0xFF, n * 4));
        kc[f][fl]<<<nblk, nth(fl)>>>(G, out, Tn, launch);
        CK(cudaGetLastError()); CK(cudaDeviceSynchronize());
        CK(cudaMemcpy(h.data(), out, n * 4, cudaMemcpyDeviceToHost));
        for (int b = 0; b < nblk; b++) for (int t = 0; t < Tn; t++) {
          const unsigned v = h[(size_t)b * Tn + t], bin = mix(launch, b, t) % NBIN;
          if (v == 0) st[f][fl][bin]++; else if (v == 1) fr[f][fl][bin]++; else ot[f][fl]++;
        }
      }
    for (int f = 0; f < 4; f++) for (int fl = 0; fl < NFL; fl++) {
      unsigned long long s = 0, q = 0;
      for (int b = 0; b < NBIN; b++) { s += st[f][fl][b]; q += fr[f][fl][b]; }
      printf("ROW cta_%s_f%d trials %llu stale %llu fresh %llu other %llu  # %s\n", FN[f], fl, s + q + ot[f][fl], s, q, ot[f][fl], ROLE[f]);
      printf("    stale by W's delay (cycles):");
      for (int b = 0; b < NBIN; b++) printf(" %d:%llu/%llu", b * 256, st[f][fl][b], st[f][fl][b] + fr[f][fl][b]);
      printf("\n");
    }
    fflush(stdout);
    CK(cudaFree(G)); CK(cudaFree(out));
  }
  if (only != "cta") {
    const size_t dyn = p.sharedMemPerBlockOptin - 1024;  // one CTA per SM
    const int maxcl = 128;
    unsigned *G; unsigned long long *out;
    CK(cudaMalloc(&G, (size_t)maxcl * 64 * 4)); CK(cudaMalloc(&out, (size_t)8 * maxcl * 2 * 8));
    std::vector<unsigned long long> h(8 * maxcl * 2);
    for (int f = 0; f < 4; f++) for (int fl = 0; fl < NFL; fl++) {
      KL k = kl[f][fl];
      CK(cudaFuncSetAttribute(k, cudaFuncAttributeMaxDynamicSharedMemorySize, (int)dyn));
      cudaLaunchAttribute at[1]; at[0].id = cudaLaunchAttributeClusterDimension;
      at[0].val.clusterDim.x = 2; at[0].val.clusterDim.y = 1; at[0].val.clusterDim.z = 1;
      cudaLaunchConfig_t q = {}; q.gridDim = dim3(2, 1, 1); q.blockDim = dim3(nth(fl), 1, 1); q.dynamicSmemBytes = dyn; q.attrs = at; q.numAttrs = 1;
      int ncl = 0; CK(cudaOccupancyMaxActiveClusters(&ncl, (void *)k, &q));
      if (ncl <= 0 || ncl > maxcl) { printf("clu_%s_f%d: cluster capacity %d\n", FN[f], fl, ncl); return 1; }
      unsigned long long stale = 0, other = 0, tot = 0, ab = 0, same_tpc = 0, pairs = 0;
      for (int L = 0; L < Lc; L++) {
        CK(cudaMemset(G, 0, (size_t)maxcl * 64 * 4)); CK(cudaMemset(out, 0, h.size() * 8));
        cudaLaunchConfig_t cfg = q; cfg.gridDim = dim3(2 * ncl, 1, 1);
        CK(cudaLaunchKernelEx(&cfg, k, iters, G, out)); CK(cudaDeviceSynchronize());
        CK(cudaMemcpy(h.data(), out, h.size() * 8, cudaMemcpyDeviceToHost));
        for (int c = 0; c < ncl; c++) {
          const unsigned long long *r0 = &h[8 * (2 * c)], *r1 = &h[8 * (2 * c + 1)];
          stale += r0[0]; other += r0[1]; tot += r0[2]; ab += r0[3] + r0[4] + r1[5];
          same_tpc += (r0[7] / 2 == r1[7] / 2); pairs++;
        }
      }
      printf("ROW clu_%s_f%d clusters %d trials %llu stale %llu other %llu aborts %llu same_tpc %llu/%llu  # %s\n",
             FN[f], fl, ncl, tot, stale, other, ab, same_tpc, pairs, ROLE[f]);
      fflush(stdout);
    }
  }
  return 0;
}
