// relay-scope (ours, T1482): does a release reach an acquirer through a relay read-modify-write of .cta scope
// that is morally strong with the writer, with the reader, or with neither?
//
// PTX's observation order relays a write to a read through atomic operations, each hop morally strong (S:7247-7257,
// S:7099-7108). Form U (ours) drops moral strength at every hop and keeps it only between the release and acquire
// patterns' ends (S:7278-7280); form M keeps it between the observed write and the observing read. A stale reread here
// in a fenced row refutes U and M for that shape.
//
// One cluster of 3 CTAs per group, one CTA per SM (dynamic shared memory near the per-SM maximum):
//   rank 0 = X's CTA, rank 1 = a third CTA, rank 2 = Q's CTA; warp 0 lane 0 is each CTA's main thread, warp 1 lane 0
//   the co-located relay. X = rank 0 warp 0; Q = rank 2 warp 0; O = rank 1 warp 0 (P3, third CTA), rank 0 warp 1
//   (PW, the writer's CTA: morally strong with X, not with Q) or rank 2 warp 1 (PR, the reader's CTA: morally strong
//   with Q, not with X).
// Word c (fresh per trial): WG a global word (128 B apart, its own allocation); WS a word of Q's shared memory,
//   reached by X and a remote O through mapa (.shared::cluster) and by Q and an O in Q's CTA through .shared::cta.
// Data d (fresh per trial): DG a global word (own allocation), which Q primes into its L1 (ld.global.ca) before
//   polling and rereads with ld.global.ca (T1053's form); DS a word of Q's shared memory that X stores through
//   st.shared::cluster and Q reads with ld.shared.
// Each trial t: X: hash-varied delay; st d = 1; FENCED: fence.acq_rel.gpu (WG) or .cluster (WS); red.relaxed.gpu
//   (WG) or .cluster (WS) add [c], 1.   O: the row's relay of value 1 to 2 (below).   Q: prime d (DG); poll c with
//   ld.acquire.gpu (WG) or ld.acquire.cluster.shared::cta (WS) until 2; reread d. A reread of 0 after a prime of 0
//   once the poll read 2 is stale (DS: Q reads d before polling too, so eligibility means the same).
// Relays (OP): CAS: atom.relaxed.cta.cas c, 1 -> 2 until it returns 1 (T1053's mode 3); ADD, EXCH, RED: O polls c
//   relaxed at the word's wide scope until 1, then atom.relaxed.cta.add 1 / atom.relaxed.cta.exch 2 /
//   red.relaxed.cta.add 1 (the poll is no hop: only the RMW reads X's write into the chain); GPU: the CAS at the
//   word's wide scope (.gpu or .cluster), every hop morally strong: PTX grants the order (control).
// ENDS (U's other grant, no relay): X stores c = 2 with st.relaxed.cta and Q polls it with ld.relaxed.cta, then
//   fence.acq_rel.gpu (WG) or .cluster (WS) before its reread: the fences cover each other, the flag store and load
//   do not (S:7099-7108). WG polls with ld.relaxed.gpu (still not morally strong with X's .cta store): a .cta poll of
//   a global word from another SM hits its own L1 and never saw the store (smoke run: every poll timed out).
// Flood (FL, warps 2..7 of X's CTA until X finishes): DG rows coalesced st.global streams to a far region, DS rows
//   st.shared::cluster stores into Q's CTA (T370's), each to delay X's data store behind traffic of its own path.
// PO (WG only): O is rank 1 warp 0 of the next cluster, relaying the previous cluster's words, with CAS (.cta) or CLU
//   (atom.relaxed.cluster.cas): a .cluster relay outside X's and Q's cluster is morally strong with neither, so it
//   covers U's class beyond .cta scope.
// Self flood (FL = 2, rows _qs and _cals): X itself issues SELF stores on its data's path (64 KiB of st.global to
//   distinct lines of its own region, or 16 KiB of st.shared::cluster into Q's CTA) just before its data store, so the
//   data store queues behind them while the red may take the other path (added after the first long run, in which no
//   writer-side calibration fired).
// Calibration rows (FENCED = 0) are the same rows without X's fence: the store of d may land after the red, so a
// stale reread shows the window opens in that row's shape. A reader-side calibration (QRLX) polls relaxed.
// Rows are template instantiations; no runtime switch before a probe (failure mode 5).
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <string>
#include <vector>

#define BOUND 4000000ull
#define SELF 512  // X's own stores before its data store in FL == 2 rows (64 KiB global, 16 KiB DSMEM)
enum { CAS = 0, ADD = 1, EXCH = 2, RED = 3, GPU = 4, ENDS = 5, CLU = 6 };
enum { P3 = 0, PW = 1, PR = 2, PO = 3 };

__device__ __forceinline__ unsigned saddr(const void* p) { return (unsigned)__cvta_generic_to_shared(p); }
__device__ __forceinline__ unsigned mapa(unsigned a, unsigned r) {
  unsigned x; asm volatile("mapa.shared::cluster.u32 %0, %1, %2;" : "=r"(x) : "r"(a), "r"(r)); return x;
}
__device__ __forceinline__ unsigned crank() { unsigned r; asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(r)); return r; }
__device__ __forceinline__ unsigned smid() { unsigned r; asm volatile("mov.u32 %0, %%smid;" : "=r"(r)); return r; }

// c's accesses. WS: `ca` is a shared address, a .shared::cluster one when REMOTE, else .shared::cta; WG: a global address.
template <bool WS, bool REMOTE> __device__ __forceinline__ unsigned ld_wide_relaxed(unsigned long long cg, unsigned ca) {
  unsigned v;
  if (!WS) asm volatile("ld.relaxed.gpu.global.u32 %0, [%1];" : "=r"(v) : "l"(cg) : "memory");
  else if (REMOTE) asm volatile("ld.relaxed.cluster.shared::cluster.u32 %0, [%1];" : "=r"(v) : "r"(ca) : "memory");
  else asm volatile("ld.relaxed.cluster.shared::cta.u32 %0, [%1];" : "=r"(v) : "r"(ca) : "memory");
  return v;
}
template <bool WS, bool REMOTE, bool WIDE> __device__ __forceinline__ unsigned cas12(unsigned long long cg, unsigned ca) {
  unsigned v;
  if (!WS) {
    if (WIDE) asm volatile("atom.relaxed.gpu.global.cas.b32 %0, [%1], 1, 2;" : "=r"(v) : "l"(cg) : "memory");
    else      asm volatile("atom.relaxed.cta.global.cas.b32 %0, [%1], 1, 2;" : "=r"(v) : "l"(cg) : "memory");
  } else if (REMOTE) {
    if (WIDE) asm volatile("atom.relaxed.cluster.shared::cluster.cas.b32 %0, [%1], 1, 2;" : "=r"(v) : "r"(ca) : "memory");
    else      asm volatile("atom.relaxed.cta.shared::cluster.cas.b32 %0, [%1], 1, 2;" : "=r"(v) : "r"(ca) : "memory");
  } else {
    if (WIDE) asm volatile("atom.relaxed.cluster.shared::cta.cas.b32 %0, [%1], 1, 2;" : "=r"(v) : "r"(ca) : "memory");
    else      asm volatile("atom.relaxed.cta.shared::cta.cas.b32 %0, [%1], 1, 2;" : "=r"(v) : "r"(ca) : "memory");
  }
  return v;
}
template <bool WS, bool REMOTE> __device__ __forceinline__ unsigned add1_cta(unsigned long long cg, unsigned ca) {
  unsigned v;
  if (!WS) asm volatile("atom.relaxed.cta.global.add.u32 %0, [%1], 1;" : "=r"(v) : "l"(cg) : "memory");
  else if (REMOTE) asm volatile("atom.relaxed.cta.shared::cluster.add.u32 %0, [%1], 1;" : "=r"(v) : "r"(ca) : "memory");
  else asm volatile("atom.relaxed.cta.shared::cta.add.u32 %0, [%1], 1;" : "=r"(v) : "r"(ca) : "memory");
  return v;
}
template <bool WS, bool REMOTE> __device__ __forceinline__ unsigned exch2_cta(unsigned long long cg, unsigned ca) {
  unsigned v;
  if (!WS) asm volatile("atom.relaxed.cta.global.exch.b32 %0, [%1], 2;" : "=r"(v) : "l"(cg) : "memory");
  else if (REMOTE) asm volatile("atom.relaxed.cta.shared::cluster.exch.b32 %0, [%1], 2;" : "=r"(v) : "r"(ca) : "memory");
  else asm volatile("atom.relaxed.cta.shared::cta.exch.b32 %0, [%1], 2;" : "=r"(v) : "r"(ca) : "memory");
  return v;
}
template <bool WS, bool REMOTE> __device__ __forceinline__ void red1_cta(unsigned long long cg, unsigned ca) {
  if (!WS) asm volatile("red.relaxed.cta.global.add.u32 [%0], 1;" :: "l"(cg) : "memory");
  else if (REMOTE) asm volatile("red.relaxed.cta.shared::cluster.add.u32 [%0], 1;" :: "r"(ca) : "memory");
  else asm volatile("red.relaxed.cta.shared::cta.add.u32 [%0], 1;" :: "r"(ca) : "memory");
}

// O's relay of c from 1 to 2; returns 1 on timeout. REMOTE: O is not in Q's CTA (WS only).
template <int OP, bool WS, bool REMOTE> __device__ __forceinline__ unsigned relay(unsigned long long cg, unsigned ca) {
  const unsigned long long s0 = clock64();
  if (OP == CAS || OP == GPU) {
    unsigned old;
    do { old = cas12<WS, REMOTE, OP == GPU>(cg, ca); } while (old != 1 && clock64() - s0 < BOUND);
    return old != 1;
  }
  if (OP == CLU) {  // WG only
    unsigned old;
    do { asm volatile("atom.relaxed.cluster.global.cas.b32 %0, [%1], 1, 2;" : "=r"(old) : "l"(cg) : "memory"); }
    while (old != 1 && clock64() - s0 < BOUND);
    return old != 1;
  }
  unsigned v;
  do { v = ld_wide_relaxed<WS, REMOTE>(cg, ca); } while (v != 1 && clock64() - s0 < BOUND);
  if (v != 1) return 1;
  if (OP == ADD) { unsigned o = add1_cta<WS, REMOTE>(cg, ca); return o != 1; }
  if (OP == EXCH) { unsigned o = exch2_cta<WS, REMOTE>(cg, ca); return o != 1; }
  red1_cta<WS, REMOTE>(cg, ca);
  return 0;
}

// out per CTA (16 words): [0] eligible [1] stale [2] timeouts [3] relay timeouts [4] other (reread > 1) [8] smid
template <int OP, int PL, bool WS, bool DS, bool FENCED, bool QRLX, int FL>
__global__ void __launch_bounds__(256, 1)
probe(int trials, unsigned* gc, unsigned* gd, unsigned* gf, unsigned long long* out) {
  extern __shared__ __align__(16) unsigned smem[];  // [0, trials) c words, [trials, 2 trials) d words (Q's CTA);
                                                     // [2 trials] stop flag; [2 trials + 64, ...) flood targets
  const unsigned me = crank(), warp = threadIdx.x / 32, lane = threadIdx.x % 32;
  const unsigned cl = blockIdx.x / 3, ncl = gridDim.x / 3;
  volatile unsigned* stop = (volatile unsigned*)&smem[2 * trials];
  for (int i = threadIdx.x; i < 2 * trials + 1; i += blockDim.x) smem[i] = 0;
  __syncthreads();
  asm volatile("barrier.cluster.arrive.release.aligned; barrier.cluster.wait.acquire.aligned;" ::: "memory");
  unsigned long long* o = out + 16ull * blockIdx.x;
  if (threadIdx.x == 0) o[8] = smid();
  const unsigned orank = PL == P3 || PL == PO ? 1u : PL == PW ? 0u : 2u, owarp = PL == P3 || PL == PO ? 0u : 1u;
  const bool isX = me == 0 && warp == 0, isQ = me == 2 && warp == 0, isO = OP != ENDS && me == orank && warp == owarp;
  const unsigned clw = PL == PO && isO ? (cl + ncl - 1) % ncl : cl;  // the cluster whose global words this thread uses
  if (FL == 1 && me == 0 && warp >= 2) {  // flood warps of X's CTA
    unsigned x = 0;
    if (DS) {
      const unsigned far_remote = mapa(saddr(&smem[2 * trials + 64 + 2048 * warp]), 2) + 4 * lane;  // Q's CTA
      while (*stop == 0) {
        #pragma unroll
        for (int k = 0; k < 64; k++) asm volatile("st.shared::cluster.u32 [%0], %1;" :: "r"(far_remote + 128 * k), "r"(++x) : "memory");
      }
    } else {
      unsigned long long f;
      asm volatile("cvta.to.global.u64 %0, %1;" : "=l"(f) : "l"(gf + ((size_t)cl * 8 + warp) * 8192 + lane));
      while (*stop == 0) {
        #pragma unroll
        for (int k = 0; k < 64; k++) asm volatile("st.global.u32 [%0], %1;" :: "l"(f + 128ull * k), "r"(++x) : "memory");
      }
    }
  }
  if (lane == 0 && (isX || isQ || isO)) {
    unsigned long long eligible = 0, stale = 0, timeouts = 0, rto = 0, other = 0;
    for (int t = 0; t < trials; t++) {
      unsigned long long cg, dg;
      asm volatile("cvta.to.global.u64 %0, %1;" : "=l"(cg) : "l"(gc + ((size_t)t * ncl + clw) * 32));
      asm volatile("cvta.to.global.u64 %0, %1;" : "=l"(dg) : "l"(gd + ((size_t)t * ncl + clw) * 32));
      const unsigned cs = saddr(&smem[t]), ds = saddr(&smem[trials + t]);  // in Q's CTA once mapped to rank 2
      const unsigned h = (cl * 2654435761u) ^ ((unsigned)t * 40503u);
      if (isX) {
        const unsigned delay = 256 + (h & 2047u);
        const unsigned long long s0 = clock64();
        while (clock64() - s0 < delay) {}
        if (FL == 2) {  // X's own stores on its data's path, just before the data store
          if (DS) {
            const unsigned b = mapa(saddr(&smem[2 * trials + 64]), 2);
            #pragma unroll 16
            for (int k = 0; k < SELF; k++) asm volatile("st.shared::cluster.u32 [%0], %1;" :: "r"(b + 32 * k), "r"(t) : "memory");
          } else {
            unsigned long long f;
            asm volatile("cvta.to.global.u64 %0, %1;" : "=l"(f) : "l"(gf + (size_t)cl * 8 * 8192));
            #pragma unroll 16
            for (int k = 0; k < SELF; k++) asm volatile("st.global.u32 [%0], %1;" :: "l"(f + 128ull * k), "r"(t) : "memory");
          }
        }
        if (DS) asm volatile("st.shared::cluster.u32 [%0], 1;" :: "r"(mapa(ds, 2)) : "memory");
        else    asm volatile("st.global.u32 [%0], 1;" :: "l"(dg) : "memory");
        if (FENCED) {
          if (WS) asm volatile("fence.acq_rel.cluster;" ::: "memory");
          else    asm volatile("fence.acq_rel.gpu;" ::: "memory");
        }
        if (OP == ENDS) {
          if (WS) asm volatile("st.relaxed.cta.shared::cluster.u32 [%0], 2;" :: "r"(mapa(cs, 2)) : "memory");
          else    asm volatile("st.relaxed.cta.global.u32 [%0], 2;" :: "l"(cg) : "memory");
        } else if (WS) asm volatile("red.relaxed.cluster.shared::cluster.add.u32 [%0], 1;" :: "r"(mapa(cs, 2)) : "memory");
        else    asm volatile("red.relaxed.gpu.global.add.u32 [%0], 1;" :: "l"(cg) : "memory");
      } else if (isO) {
        if (WS && me != 2) rto += relay<OP, true, true>(cg, mapa(cs, 2));
        else if (WS)       rto += relay<OP, true, false>(cg, cs);
        else               rto += relay<OP, false, false>(cg, cs);
      } else {  // Q
        unsigned prime = 0, v = 0, r;
        if (DS) asm volatile("ld.shared.u32 %0, [%1];" : "=r"(prime) : "r"(ds) : "memory");
        else    asm volatile("ld.global.ca.u32 %0, [%1];" : "=r"(prime) : "l"(dg) : "memory");
        const unsigned long long s0 = clock64();
        do {
          if (OP == ENDS) {
            if (WS) asm volatile("ld.relaxed.cta.shared::cta.u32 %0, [%1];" : "=r"(v) : "r"(cs) : "memory");
            else    asm volatile("ld.relaxed.gpu.global.u32 %0, [%1];" : "=r"(v) : "l"(cg) : "memory");
          } else if (WS) {
            if (QRLX) asm volatile("ld.relaxed.cluster.shared::cta.u32 %0, [%1];" : "=r"(v) : "r"(cs) : "memory");
            else      asm volatile("ld.acquire.cluster.shared::cta.u32 %0, [%1];" : "=r"(v) : "r"(cs) : "memory");
          } else {
            if (QRLX) asm volatile("ld.relaxed.gpu.global.u32 %0, [%1];" : "=r"(v) : "l"(cg) : "memory");
            else      asm volatile("ld.acquire.gpu.global.u32 %0, [%1];" : "=r"(v) : "l"(cg) : "memory");
          }
        } while (v != 2 && clock64() - s0 < BOUND);
        if (OP == ENDS) {
          if (WS) asm volatile("fence.acq_rel.cluster;" ::: "memory");
          else    asm volatile("fence.acq_rel.gpu;" ::: "memory");
        }
        if (DS) asm volatile("ld.shared.u32 %0, [%1];" : "=r"(r) : "r"(ds) : "memory");
        else    asm volatile("ld.global.ca.u32 %0, [%1];" : "=r"(r) : "l"(dg) : "memory");
        if (v != 2) timeouts++;
        else if (prime == 0) { eligible++; stale += (r == 0); other += (r > 1); }
      }
    }
    if (isQ) { o[0] = eligible; o[1] = stale; o[2] = timeouts; o[4] = other; }  // each role its own slots
    if (isO) o[3] = rto;
    if (isX) *stop = 1;
  }
  __syncthreads();
  asm volatile("barrier.cluster.arrive.release.aligned; barrier.cluster.wait.acquire.aligned;" ::: "memory");
}

typedef void (*Kern)(int, unsigned*, unsigned*, unsigned*, unsigned long long*);
struct Row { std::string name; Kern k; };

#define R1(OP, op, PL, pl, WS, ws, DS, ds)                                                                  \
  rows.push_back({std::string(op "_" pl "_" ws ds "_q"), probe<OP, PL, WS, DS, true, false, false>});     \
  rows.push_back({std::string(op "_" pl "_" ws ds "_cal"), probe<OP, PL, WS, DS, false, false, false>});  \
  rows.push_back({std::string(op "_" pl "_" ws ds "_qf"), probe<OP, PL, WS, DS, true, false, true>});     \
  rows.push_back({std::string(op "_" pl "_" ws ds "_calf"), probe<OP, PL, WS, DS, false, false, 1>});    \
  rows.push_back({std::string(op "_" pl "_" ws ds "_qs"), probe<OP, PL, WS, DS, true, false, 2>});      \
  rows.push_back({std::string(op "_" pl "_" ws ds "_cals"), probe<OP, PL, WS, DS, false, false, 2>})
#define RPL(OP, op, WS, ws, DS, ds) R1(OP, op, P3, "p3", WS, ws, DS, ds); R1(OP, op, PW, "pw", WS, ws, DS, ds); R1(OP, op, PR, "pr", WS, ws, DS, ds)
#define ROPS(WS, ws, DS, ds) RPL(CAS, "cas", WS, ws, DS, ds); RPL(ADD, "add", WS, ws, DS, ds); RPL(EXCH, "exch", WS, ws, DS, ds); \
  RPL(RED, "red", WS, ws, DS, ds); R1(GPU, "wide", P3, "p3", WS, ws, DS, ds);                              \
  rows.push_back({std::string("wide_p3_" ws ds "_qrlx"), probe<GPU, P3, WS, DS, true, true, false>});                \
  R1(ENDS, "ends", P3, "p3", WS, ws, DS, ds)
#define ROPO(DS, ds) R1(CAS, "cas", PO, "po", false, "wg", DS, ds); R1(CLU, "clu", PO, "po", false, "wg", DS, ds)
static std::vector<Row> table() {
  std::vector<Row> rows;
  ROPS(false, "wg", false, "dg");
  ROPO(false, "dg");
  ROPS(false, "wg", true, "ds");
  ROPO(true, "ds");
  ROPS(true, "ws", false, "dg");
  ROPS(true, "ws", true, "ds");
  return rows;
}

int main(int argc, char** argv) {
  // usage: test [trials] [launches] [row-prefix or prefix*suffix ...]
  const int trials = argc > 1 ? atoi(argv[1]) : 4096;
  const int launches = argc > 2 ? atoi(argv[2]) : 4;
  std::vector<std::string> want;
  for (int a = 3; a < argc; a++) want.push_back(argv[a]);
  cudaDeviceProp pr; cudaGetDeviceProperties(&pr, 0);
  int drv = 0; cudaDriverGetVersion(&drv);
  printf("device=%s sm_count=%d cc=%d.%d driver=%d trials=%d launches=%d\n", pr.name, pr.multiProcessorCount, pr.major,
         pr.minor, drv, trials, launches);
  const size_t dyn = pr.sharedMemPerBlockOptin - 1024;  // one CTA per SM
  if ((size_t)(2 * trials + 64 + 2048 * 8 + 32) * 4 > dyn) { printf("too many trials for shared memory\n"); return 2; }
  const int maxcl = 64;
  unsigned *gc, *gd, *gf; unsigned long long* out;
  const size_t words = (size_t)trials * maxcl * 32;
  if (cudaMalloc(&gc, words * 4) || cudaMalloc(&gd, words * 4) || cudaMalloc(&gf, (size_t)maxcl * 8 * 8192 * 4) ||
      cudaMalloc(&out, (size_t)16 * 3 * maxcl * 8)) {
    printf("alloc failed\n"); return 1;
  }
  std::vector<unsigned long long> h(16 * 3 * maxcl);
  for (const Row& row : table()) {
    bool on = want.empty();
    for (const auto& w : want) {  // a prefix, or prefix*suffix
      const size_t star = w.find('*');
      const std::string pre = w.substr(0, star), suf = star == std::string::npos ? "" : w.substr(star + 1);
      on |= row.name.compare(0, pre.size(), pre) == 0 && row.name.size() >= pre.size() + suf.size() &&
            row.name.compare(row.name.size() - suf.size(), suf.size(), suf) == 0;
    }
    if (!on) continue;
    cudaFuncSetAttribute(row.k, cudaFuncAttributeMaxDynamicSharedMemorySize, (int)dyn);
    cudaFuncSetAttribute(row.k, cudaFuncAttributeNonPortableClusterSizeAllowed, 1);
    cudaLaunchAttribute at[1]; at[0].id = cudaLaunchAttributeClusterDimension;
    at[0].val.clusterDim.x = 3; at[0].val.clusterDim.y = 1; at[0].val.clusterDim.z = 1;
    cudaLaunchConfig_t q = {}; q.gridDim = dim3(3, 1, 1); q.blockDim = dim3(256, 1, 1); q.dynamicSmemBytes = dyn; q.attrs = at; q.numAttrs = 1;
    int ncl = 0; cudaOccupancyMaxActiveClusters(&ncl, (void*)row.k, &q);
    if (ncl <= 0) { printf("%s: cluster capacity %d\n", row.name.c_str(), ncl); return 1; }
    if (ncl > maxcl) ncl = maxcl;
    unsigned long long el = 0, st = 0, to = 0, rto = 0, oth = 0, xq_same_tpc = 0, xq_pairs = 0;
    for (int l = 0; l < launches; l++) {
      cudaMemset(gc, 0, words * 4); cudaMemset(gd, 0, words * 4); cudaMemset(out, 0, h.size() * 8);
      cudaLaunchConfig_t cfg = q; cfg.gridDim = dim3(3 * ncl, 1, 1);
      cudaError_t e = cudaLaunchKernelEx(&cfg, row.k, trials, gc, gd, gf, out);
      if (!e) e = cudaDeviceSynchronize();
      if (e) { printf("%s: CUDA error %s\n", row.name.c_str(), cudaGetErrorString(e)); return 1; }
      cudaMemcpy(h.data(), out, h.size() * 8, cudaMemcpyDeviceToHost);
      for (int c = 0; c < ncl; c++) {
        for (int k = 0; k < 3; k++) { const unsigned long long* r = &h[16 * (3 * c + k)]; el += r[0]; st += r[1]; to += r[2]; rto += r[3]; oth += r[4]; }
        const unsigned long long x = h[16 * (3 * c) + 8], qq = h[16 * (3 * c + 2) + 8];
        xq_pairs++; xq_same_tpc += (x / 2 == qq / 2);
      }
    }
    printf("ROW %-16s clusters %d eligible %llu stale %llu other %llu timeouts %llu relay_timeouts %llu xq_same_tpc %llu of %llu\n",
           row.name.c_str(), ncl, el, st, oth, to, rto, xq_same_tpc, xq_pairs);
    fflush(stdout);
  }
  return 0;
}
