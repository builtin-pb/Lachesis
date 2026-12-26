// fence-cta-arrive (ours, T1483): does an owner's .acquire.cluster wait on its mbarrier see data a remote thread
// stored before a cluster-scope release fence and a relaxed .cta remote arrive that completed the phase?
//
// PTX: the fence and the wait cover each other, but the .cta arrive's scope does not include the owner's thread, so
// the arrive and the wait are not morally strong (S:7099-7108) and no release pattern reaches the wait (S:7247-7257,
// S:7278-7280); the arrive is relaxed, so the phase rule gives nothing (S:29956-29965). Form U (ours) synchronizes
// the fence with the wait. litmus/mbarrier/remote-cta-arrive-after-cluster-release-fence is this program.
//
// Threads, lane 0 of their warp: C (rank 0 warp 0) owns FULL, a count-one mbarrier in rank 0; A (rank CLUSTER-1 warp 0)
// stores and arrives. SIG_A (A's CTA) carries C's relaxed start signal to A once per trial, so A never runs ahead of
// what C has observed (T573, T630). Trial i: C signals A, waits FULL parity i&1 with
// mbarrier.try_wait.parity.acquire.cluster, reads the data; A waits SIG_A, stores v = i + 1, runs the row's fence, and
// arrives on FULL through mapa (.shared::cluster) with the row's .sem and .scope. C counts a read below v as stale.
//
// Fence spellings (F): FN none (calibration); FR fence.release.cluster; FA fence.acq_rel.cluster; FX
// fence.release.sync_restrict::shared::cta.cluster (orders A's own shared::cta accesses only: data `a` rows); AR no
// fence, A's arrive .release.cluster (PTX's phase rule grants it: control).
// Arrive scope (S): .cta (the question's) or .cluster (with a fence, PTX grants the order: control).
// Data (D): `g` a global word per cluster (1 KiB apart; A's st.relaxed.cluster.global, as T1460: ptxas sinks a weak
// st.global past a relaxed remote arrive; C's weak ld.global); `s` a word of C's shared memory (A's st.shared::cluster,
// C's ld.shared); `a` a word of A's own shared memory (A's st.shared, C's ld.shared::cluster through mapa).
// Flood (warps 3..8 of A's CTA, until A finishes): 0 none; 1 st.shared::cluster stores into C's CTA (T370's).
// Every wait is bounded (2^20 polls); a timeout ends that thread's trials and is counted (`aborts`, row void).
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

#define LIMIT "1048576"

__device__ __forceinline__ unsigned saddr(const void* p) { return (unsigned)__cvta_generic_to_shared(p); }
__device__ __forceinline__ unsigned mapa(unsigned a, unsigned r) {
  unsigned x; asm volatile("mapa.shared::cluster.u32 %0, %1, %2;" : "=r"(x) : "r"(a), "r"(r)); return x;
}
__device__ __forceinline__ unsigned crank() { unsigned r; asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(r)); return r; }
__device__ __forceinline__ unsigned smid() { unsigned r; asm volatile("mov.u32 %0, %%smid;" : "=r"(r)); return r; }

#define WAITB(res, a, par, semsc)                                                                   \
  asm volatile("{\n\t.reg .pred q;\n\t.reg .u32 n;\n\tmov.u32 n, 0;\n\t"                            \
               "LW:\n\tmbarrier.try_wait.parity." semsc ".shared::cta.b64 q, [%1], %2;\n\t"         \
               "@q bra LD;\n\tadd.u32 n, n, 1;\n\tsetp.lt.u32 q, n, " LIMIT ";\n\t@q bra LW;\n\t"   \
               "mov.u32 %0, 1;\n\tbra LE;\n\tLD:\n\tmov.u32 %0, 0;\n\tLE:\n\t}"                     \
               : "=r"(res) : "r"(a), "r"(par) : "memory")

enum { FN = 0, FR = 1, FA = 2, FX = 3, AR = 4 };
enum { DG = 0, DS = 1, DA = 2 };

template <int F, bool CTA, int D, int FLOOD>
__global__ void __launch_bounds__(288, 1)
probe(int iters, unsigned csize, unsigned arank, unsigned* gdata, unsigned long long* out) {
  extern __shared__ __align__(16) unsigned long long smem[];  // [0] FULL [1] SIG_A [2] data [3] stop
  unsigned* sdata = (unsigned*)&smem[2];
  volatile unsigned* stop = (volatile unsigned*)&smem[3];
  const unsigned me = crank(), warp = threadIdx.x / 32, lane = threadIdx.x % 32;
  const unsigned cid = blockIdx.x / csize;
  if (threadIdx.x == 0) {
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(saddr(&smem[0])) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(saddr(&smem[1])) : "memory");
    *sdata = 0; *stop = 0;
  }
  asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  __syncthreads();
  asm volatile("barrier.cluster.arrive.release.aligned; barrier.cluster.wait.acquire.aligned;" ::: "memory");
  unsigned long long* o = out + 8ull * blockIdx.x;
  if (threadIdx.x == 0) o[7] = smid();

  if (FLOOD && me == arank && warp >= 3) {
    unsigned x = 0;
    const unsigned far_remote = mapa(saddr(&smem[512 + 64 * warp]), 0) + 4 * lane;  // C's CTA
    while (*stop == 0) {
      #pragma unroll
      for (int k = 0; k < 64; k++) asm volatile("st.shared::cluster.u32 [%0], %1;" :: "r"(far_remote), "r"(++x) : "memory");
    }
  }

  unsigned long long d;
  asm volatile("cvta.to.global.u64 %0, %1;" : "=l"(d) : "l"(gdata + (size_t)cid * 256));
  const unsigned full0 = saddr(&smem[0]), siga0 = saddr(&smem[1]);

  if (me == 0 && threadIdx.x == 0) {  // C
    const unsigned siga = mapa(siga0, arank), sa = mapa(saddr(sdata), arank);
    unsigned long long stale = 0, other = 0, tot = 0, ab = 0;
    for (int i = 0; i < iters; i++) {
      const unsigned v = (unsigned)(i + 1);
      unsigned r = 0, t = 0;
      asm volatile("mbarrier.arrive.relaxed.cluster.shared::cluster.b64 _, [%0];" :: "r"(siga) : "memory");
      WAITB(t, full0, (unsigned)(i & 1), "acquire.cluster");
      if (D == DG)      asm volatile("ld.global.u32 %0, [%1];" : "=r"(r) : "l"(d) : "memory");
      else if (D == DS) asm volatile("ld.shared.u32 %0, [%1];" : "=r"(r) : "r"(saddr(sdata)) : "memory");
      else              asm volatile("ld.shared::cluster.u32 %0, [%1];" : "=r"(r) : "r"(sa) : "memory");
      if (t) { ab++; break; }
      stale += (r < v); other += (r > v); tot++;
    }
    o[0] = stale; o[1] = other; o[2] = tot; o[3] = ab;
  } else if (me == arank && threadIdx.x == 0) {  // A
    const unsigned full = mapa(full0, 0), sd = mapa(saddr(sdata), 0);
    unsigned long long ab = 0;
    for (int i = 0; i < iters; i++) {
      const unsigned v = (unsigned)(i + 1);
      unsigned t;
      WAITB(t, siga0, (unsigned)(i & 1), "relaxed.cta");
      if (t) { ab++; break; }
      if (D == DG)      asm volatile("st.relaxed.cluster.global.u32 [%0], %1;" :: "l"(d), "r"(v) : "memory");
      else if (D == DS) asm volatile("st.shared::cluster.u32 [%0], %1;" :: "r"(sd), "r"(v) : "memory");
      else              asm volatile("st.shared.u32 [%0], %1;" :: "r"(saddr(sdata)), "r"(v) : "memory");
      if (F == FR) asm volatile("fence.release.cluster;" ::: "memory");
      if (F == FA) asm volatile("fence.acq_rel.cluster;" ::: "memory");
      if (F == FX) asm volatile("fence.release.sync_restrict::shared::cta.cluster;" ::: "memory");
      if (F == AR)   asm volatile("mbarrier.arrive.release.cluster.shared::cluster.b64 _, [%0];" :: "r"(full) : "memory");
      else if (CTA)  asm volatile("mbarrier.arrive.relaxed.cta.shared::cluster.b64 _, [%0];" :: "r"(full) : "memory");
      else           asm volatile("mbarrier.arrive.relaxed.cluster.shared::cluster.b64 _, [%0];" :: "r"(full) : "memory");
    }
    o[5] = ab;
    *stop = 1;
  }
  __syncthreads();
  asm volatile("barrier.cluster.arrive.release.aligned; barrier.cluster.wait.acquire.aligned;" ::: "memory");
}

typedef void (*Kern)(int, unsigned, unsigned, unsigned*, unsigned long long*);
struct Row { std::string name; Kern k; const char* role; };

#define R(F, CTA, D, FL, name, role) rows.push_back({name, probe<F, CTA, D, FL>, role})
static std::vector<Row> table() {
  std::vector<Row> rows;
#define ROWS(D, dn, FL, fl)                                                                                         \
  R(FR, true,  D, FL, "fr_cta_" dn "_f" fl, "question: fence.release.cluster, arrive .relaxed.cta");                \
  R(FA, true,  D, FL, "fa_cta_" dn "_f" fl, "question: fence.acq_rel.cluster, arrive .relaxed.cta");                \
  R(FN, true,  D, FL, "fn_cta_" dn "_f" fl, "calibration: no fence, arrive .relaxed.cta");                         \
  R(FR, false, D, FL, "fr_clu_" dn "_f" fl, "control (PTX grants): fence.release.cluster, arrive .relaxed.cluster"); \
  R(FN, false, D, FL, "fn_clu_" dn "_f" fl, "calibration: no fence, arrive .relaxed.cluster");                     \
  R(AR, false, D, FL, "ar_clu_" dn "_f" fl, "control (PTX grants): arrive .release.cluster")
  ROWS(DG, "g", 1, "1"); ROWS(DS, "s", 1, "1"); ROWS(DA, "a", 1, "1");
  ROWS(DG, "g", 0, "0"); ROWS(DS, "s", 0, "0"); ROWS(DA, "a", 0, "0");
  R(FX, true,  DA, 1, "fx_cta_a_f1", "question: fence.release.sync_restrict::shared::cta.cluster, arrive .relaxed.cta");
  R(FX, false, DA, 1, "fx_clu_a_f1", "control (PTX grants): the restricted fence, arrive .relaxed.cluster");
  R(FX, true,  DA, 0, "fx_cta_a_f0", "question: fence.release.sync_restrict::shared::cta.cluster, arrive .relaxed.cta");
  R(FX, false, DA, 0, "fx_clu_a_f0", "control (PTX grants): the restricted fence, arrive .relaxed.cluster");
  return rows;
}

int main(int argc, char** argv) {
  // usage: test [iters] [launches] [row-prefix ...]; CLUSTER=2..8 (A in rank CLUSTER-1)
  const int iters = argc > 1 ? atoi(argv[1]) : 100000;
  const int launches = argc > 2 ? atoi(argv[2]) : 1;
  const unsigned csize = getenv("CLUSTER") ? (unsigned)atoi(getenv("CLUSTER")) : 2u, arank = csize - 1;
  if (csize < 2 || csize > 8) { printf("CLUSTER must be 2..8\n"); return 2; }
  std::vector<std::string> want;
  for (int a = 3; a < argc; a++) want.push_back(argv[a]);
  cudaDeviceProp pr; cudaGetDeviceProperties(&pr, 0);
  int drv = 0; cudaDriverGetVersion(&drv);
  printf("device=%s sm_count=%d cc=%d.%d driver=%d iters=%d launches=%d cluster=%u a_rank=%u\n", pr.name,
         pr.multiProcessorCount, pr.major, pr.minor, drv, iters, launches, csize, arank);
  const size_t dyn = pr.sharedMemPerBlockOptin - 1024;  // one CTA per SM
  unsigned* gdata; unsigned long long* out;
  const int maxcl = 128;
  cudaMalloc(&gdata, (size_t)maxcl * 256 * 4);
  cudaMalloc(&out, (size_t)8 * maxcl * 8 * 8);
  std::vector<unsigned long long> h(8 * maxcl * 8);
  for (const Row& row : table()) {
    bool on = want.empty();
    for (const auto& w : want) on |= row.name.compare(0, w.size(), w) == 0;
    if (!on) continue;
    cudaFuncSetAttribute(row.k, cudaFuncAttributeMaxDynamicSharedMemorySize, (int)dyn);
    cudaLaunchAttribute at[1]; at[0].id = cudaLaunchAttributeClusterDimension;
    at[0].val.clusterDim.x = csize; at[0].val.clusterDim.y = 1; at[0].val.clusterDim.z = 1;
    cudaLaunchConfig_t q = {}; q.gridDim = dim3(csize, 1, 1); q.blockDim = dim3(288, 1, 1); q.dynamicSmemBytes = dyn; q.attrs = at; q.numAttrs = 1;
    int ncl = 0; cudaOccupancyMaxActiveClusters(&ncl, (void*)row.k, &q);
    if (ncl <= 0 || ncl > maxcl) { printf("%s: cluster capacity %d\n", row.name.c_str(), ncl); return 1; }
    unsigned long long stale = 0, other = 0, tot = 0, ab = 0, pairs_same = 0, pairs_tpc = 0;
    for (int l = 0; l < launches; l++) {
      cudaMemset(gdata, 0, (size_t)maxcl * 256 * 4);
      cudaMemset(out, 0, h.size() * 8);
      cudaLaunchConfig_t cfg = q; cfg.gridDim = dim3(csize * ncl, 1, 1);
      cudaError_t e = cudaLaunchKernelEx(&cfg, row.k, iters, csize, arank, gdata, out);
      if (!e) e = cudaDeviceSynchronize();
      if (e) { printf("%s: CUDA error %s\n", row.name.c_str(), cudaGetErrorString(e)); return 1; }
      cudaMemcpy(h.data(), out, h.size() * 8, cudaMemcpyDeviceToHost);
      for (int c = 0; c < ncl; c++) {
        const unsigned long long* r0 = &h[8 * (csize * c)];
        const unsigned long long* r1 = &h[8 * (csize * c + arank)];
        stale += r0[0]; other += r0[1]; tot += r0[2];
        ab += r0[3] + r1[5];
        pairs_same += (r0[7] == r1[7]);
        pairs_tpc += (r0[7] / 2 == r1[7] / 2);
      }
    }
    printf("ROW %-12s clusters %d trials %llu stale %llu other %llu aborts %llu same_sm %llu same_tpc %llu  # %s\n",
           row.name.c_str(), ncl, tot, stale, other, ab, pairs_same, pairs_tpc, row.role);
    fflush(stdout);
  }
  return 0;
}
