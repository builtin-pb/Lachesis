// ours (T1541): does a try_cancel response's observed completion order a THIRD thread's later generic read of the
// response, the third thread acquiring from the observer's release (D-CLCF as `Cross` carries it on, relayed)? T1119's
// relay calibration never fired in a flooded four-CTA harness; this one keeps the relay inside one CTA, unflooded, so
// the hops are short.
// One try_cancel per CTA (non-multicast, .shared::cta, one-CTA clusters), 96 threads: warp 0's lane 0 is the issuer,
// warp 1's lane 0 the observer, warp 2's lane 0 the third thread (whole warps wait, poll and meet; lane 0 acts). Thread 0 writes a 16-byte marker over the slot,
// initializes the response barrier (count 1) and the relay barrier (count 1), clears the flag, fences
// (fence.mbarrier_init, fence.proxy.async.shared::cta) and arms the response barrier with expect_tx 16; __syncthreads;
// every thread reads %clock64 (its start); the issuer issues clusterlaunchcontrol.try_cancel.async.shared::cta
// .mbarrier::complete_tx::bytes.b128 [slot], [bar] and stores ISSUED (st.volatile). By MODE:
//   q_flag   observer: the kernels' wait (try_wait.parity loop, default .acquire.cta), then st.release.cta flag;
//            third: ld.acquire.cta flag until set, then ld.shared.v2.b64 of the slot.            Question.
//   q_bar    observer: the wait, then bar.sync 1, 64; third: bar.sync 1, 64, then the read.     Question.
//   q_mbar   observer: the wait, then mbarrier.arrive (default .release.cta) on the relay barrier; third: try_wait.parity
//            loop on it (default .acquire.cta), then the read.                                   Question.
//   q_self   the issuer is the observer: it waits, then st.release.cta flag; third as q_flag.    Question.
//   c_nowait observer: waits for ISSUED (no wait on the response), then st.release.cta flag; third as q_flag (twin).
//   c_early  the issuer stores the flag (st.release.cta) right after its request; third as q_flag (twin).
//   c_bar    observer: waits for ISSUED, then bar.sync 1, 64; third as q_bar (twin of q_bar).
//   c_mbar   observer: waits for ISSUED, then mbarrier.arrive on the relay barrier; third as q_mbar (twin of q_mbar).
//   c_delay  third: spins `delay` cycles from its start, then the read (no relay; the response's landing profile).
// Then the third thread waits on the response barrier itself, fence.proxy.async.shared::cta, and re-reads the slot
// (ld.volatile.shared.v2.b64): the trial is stale when the first read differs from that reference; a reference still
// equal to the marker (no response landed) is counted apart and must be 0. Each trial's start-to-read lag (to just after
// the first read's dispatch) goes in a 64-cycle bin. Every thread waits on the response barrier before the CTA ends.
// (Two-CTA rows: probe2, below.)
// Build: nvcc -O3 -gencode arch=compute_103a,code=sm_103a test.cu (code=compute_103a for the driver's JIT).
// Run:   ./test <launches> [row-substring]
#include <cuda_runtime.h>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#define CK(x)                                                                                                  \
  do {                                                                                                         \
    cudaError_t e_ = (x);                                                                                      \
    if (e_ != cudaSuccess) {                                                                                   \
      printf("CUDA error %s at line %d: %s\n", cudaGetErrorName(e_), __LINE__, cudaGetErrorString(e_));        \
      std::exit(1);                                                                                            \
    }                                                                                                          \
  } while (0)
constexpr unsigned MARK = 0x5a5a5a5au;
constexpr int NB = 128, NC = 8 + 2 * NB;  // trials, stale, nomark, lagsum, sentinel reads, success responses; bins
enum Mode { Q_FLAG, Q_BAR, Q_MBAR, Q_SELF, C_NOWAIT, C_EARLY, C_BAR, C_DELAY, C_MBAR };
__device__ __forceinline__ unsigned sa(const void* p) { return (unsigned)__cvta_generic_to_shared(p); }
__device__ __forceinline__ void waitk(unsigned b) {  // the kernels' wait loop (fa4-clc-causal:783-787, spelled .shared there)
  asm volatile(
      "{\n\t.reg .pred P1;\nW%=:\n\tmbarrier.try_wait.parity.shared::cta.b64 P1, [%0], 0, 10000000;\n\t@P1 bra "
      "D%=;\n\tbra W%=;\nD%=:\n\t}" ::"r"(b)
      : "memory");
}
__device__ __forceinline__ unsigned ldv(unsigned a) {
  unsigned v;
  asm volatile("ld.volatile.shared.u32 %0, [%1];" : "=r"(v) : "r"(a) : "memory");
  return v;
}
__device__ __forceinline__ unsigned lda(unsigned a) {
  unsigned v;
  asm volatile("ld.acquire.cta.shared.u32 %0, [%1];" : "=r"(v) : "r"(a) : "memory");
  return v;
}
__device__ __forceinline__ void strel(unsigned a, unsigned v) {
  asm volatile("st.release.cta.shared.u32 [%0], %1;" ::"r"(a), "r"(v) : "memory");
}
template <int MODE>
__global__ void __launch_bounds__(96) probe(unsigned delay, unsigned long long* cnt) {
  __shared__ __align__(16) unsigned long long slot[2];
  __shared__ __align__(8) unsigned long long bar, bar2;
  __shared__ unsigned flag, issued;
  const unsigned s = sa(slot), b = sa(&bar), b2 = sa(&bar2), f = sa(&flag), is = sa(&issued), tid = threadIdx.x;
  if (tid == 0) {
    asm volatile(
        "st.shared.v4.u32 [%0], {%3, %3, %3, %3};\n\tst.shared.u32 [%4], 0;\n\tst.shared.u32 [%5], 0;\n\t"
        "mbarrier.init.shared::cta.b64 [%1], 1;\n\tmbarrier.init.shared::cta.b64 [%2], 1;\n\t"
        "fence.mbarrier_init.release.cluster;\n\tfence.proxy.async.shared::cta;\n\t"
        "mbarrier.arrive.expect_tx.shared::cta.b64 _, [%1], 16;" ::"r"(s),
        "r"(b), "r"(b2), "r"(MARK), "r"(f), "r"(is)
        : "memory");
  }
  __syncthreads();
  const unsigned long long start = clock64();
  const unsigned warp = tid >> 5, lane = tid & 31;
  if (warp == 0) {  // issuer: lane 0
    if (lane == 0) {
      asm volatile("clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.b128 [%0], [%1];" ::"r"(s),
                   "r"(b)
                   : "memory");
      asm volatile("st.volatile.shared.u32 [%0], 1;" ::"r"(is) : "memory");
      if (MODE == C_EARLY) strel(f, 1);
    }
    __syncwarp();
    waitk(b);
    if (MODE == Q_SELF && lane == 0) strel(f, 1);
  } else if (warp == 1) {  // observer: lane 0 releases, the whole warp waits and meets
    if (MODE == Q_FLAG || MODE == Q_BAR || MODE == Q_MBAR) waitk(b);
    if (MODE == C_NOWAIT || MODE == C_BAR || MODE == C_MBAR)
      while (ldv(is) == 0) {
      }
    if (lane == 0 && (MODE == Q_FLAG || MODE == C_NOWAIT)) strel(f, 1);
    if (MODE == Q_BAR || MODE == C_BAR) asm volatile("bar.sync 1, 64;" ::: "memory");
    if (lane == 0 && (MODE == Q_MBAR || MODE == C_MBAR)) asm volatile("mbarrier.arrive.shared::cta.b64 _, [%0];" ::"r"(b2) : "memory");
    __syncwarp();
    if (MODE != Q_FLAG && MODE != Q_BAR && MODE != Q_MBAR) waitk(b);
  } else {  // third: lane 0 reads, the whole warp acquires and meets
    if (MODE == Q_FLAG || MODE == Q_SELF || MODE == C_NOWAIT || MODE == C_EARLY)
      while (lda(f) == 0) {
      }
    if (MODE == Q_BAR || MODE == C_BAR) asm volatile("bar.sync 1, 64;" ::: "memory");
    if (MODE == Q_MBAR || MODE == C_MBAR) waitk(b2);
    if (lane == 0) {
      if (MODE == C_DELAY)
        while (clock64() - start < delay) {
          asm volatile("" ::: "memory");
        }
      unsigned long long a0, a1;
      asm volatile("ld.shared.v2.b64 {%0, %1}, [%2];" : "=l"(a0), "=l"(a1) : "r"(s) : "memory");
      const unsigned long long lag = clock64() - start;
      waitk(b);
      asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
      unsigned long long z0, z1;
      asm volatile("ld.volatile.shared.v2.b64 {%0, %1}, [%2];" : "=l"(z0), "=l"(z1) : "r"(s) : "memory");
      const unsigned long long m = ((unsigned long long)MARK << 32) | MARK;
      unsigned bin = (unsigned)(lag / 64);
      if (bin >= NB) bin = NB - 1;
      const unsigned long long d = (a0 != z0 || a1 != z1);
      unsigned ok;
      asm volatile(
          "{\n\t.reg .b128 h;\n\t.reg .pred p;\n\tmov.b128 h, {%1, %2};\n\t"
          "clusterlaunchcontrol.query_cancel.is_canceled.pred.b128 p, h;\n\tselp.u32 %0, 1, 0, p;\n\t}"
          : "=r"(ok)
          : "l"(z0), "l"(z1));
      atomicAdd(cnt + 0, 1ull);
      atomicAdd(cnt + 1, d);
      atomicAdd(cnt + 2, (unsigned long long)(z0 == m && z1 == m));
      atomicAdd(cnt + 3, lag);
      atomicAdd(cnt + 4, (unsigned long long)(a0 == m && a1 == m));
      atomicAdd(cnt + 5, (unsigned long long)ok);
      atomicAdd(cnt + 8 + bin, 1ull);
      atomicAdd(cnt + 8 + NB + bin, d);
    }
    __syncwarp();
    waitk(b);
  }
  __syncthreads();
  if (tid == 0) {
    asm volatile("mbarrier.inval.shared::cta.b64 [%0];" ::"r"(b) : "memory");
    asm volatile("mbarrier.inval.shared::cta.b64 [%0];" ::"r"(b2) : "memory");
  }
}
// Two-CTA clusters (probe2): the issuer (CTA 0 warp 0 lane 0) and the observer (CTA 0 warp 1) as in probe; the third
// warp is CTA 1's warp 2, its lane 0 reading CTA 0's slot remotely (ld.shared::cluster.v2.b64 at the mapa address).
//   x_flag   observer: the wait, then st.release.cluster.shared::cluster to a flag in CTA 1; third: ld.acquire.cluster
//            on that flag (its own shared memory) until set, then the remote read.                  Question.
//   x_bar    observer: the wait, then barrier.cluster.arrive.release and wait.acquire (every thread of the cluster
//            arrives once; the others at once, the issuer's warp before its request); third: the same barrier, then
//            the remote read.                                                                        Question.
//   x_nowait observer: polls ISSUED (no wait), then the flag; third as x_flag.                       Twin of x_flag.
//   x_barnw  observer: polls ISSUED, then the barrier; third as x_bar.                               Twin of x_bar.
//   x_delay  third: spins `delay` cycles from its start (the cluster barrier's exit), then the remote read.
// The reference: after every thread's wait (CTA 0) and a final cluster barrier, the observer's lane 0 reads the slot
// (fence.proxy.async.shared::cta, ld.volatile) and compares the third's read, which CTA 1 stored into CTA 0's
// shared memory before that barrier. Lags are CTA 1's own clock from its start.
enum Mode2 { X_FLAG, X_BAR, X_NOWAIT, X_BARNW, X_DELAY };
__device__ __forceinline__ void carrive() { asm volatile("barrier.cluster.arrive.release.aligned;" ::: "memory"); }
__device__ __forceinline__ void cwait() { asm volatile("barrier.cluster.wait.acquire.aligned;" ::: "memory"); }
__device__ __forceinline__ void csync() {
  carrive();
  cwait();
}
template <int MODE>
__global__ void __launch_bounds__(96) probe2(unsigned delay, unsigned long long* cnt) {
  __shared__ __align__(16) unsigned long long slot[2];
  __shared__ __align__(16) unsigned long long got[2];
  __shared__ __align__(8) unsigned long long bar, lagw;
  __shared__ unsigned flag, issued;
  const unsigned s = sa(slot), b = sa(&bar), f = sa(&flag), is = sa(&issued), tid = threadIdx.x;
  unsigned rank, rslot, rgot, rlag, rflag;
  asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(rank));
  asm volatile("mapa.shared::cluster.u32 %0, %1, 0;" : "=r"(rslot) : "r"(s));
  asm volatile("mapa.shared::cluster.u32 %0, %1, 0;" : "=r"(rgot) : "r"(sa(got)));
  asm volatile("mapa.shared::cluster.u32 %0, %1, 0;" : "=r"(rlag) : "r"(sa(&lagw)));
  asm volatile("mapa.shared::cluster.u32 %0, %1, 1;" : "=r"(rflag) : "r"(f));
  if (tid == 0) {
    asm volatile("st.shared.u32 [%0], 0;" ::"r"(f) : "memory");
    if (rank == 0)
      asm volatile(
          "st.shared.v4.u32 [%0], {%2, %2, %2, %2};\n\tst.shared.u32 [%3], 0;\n\t"
          "mbarrier.init.shared::cta.b64 [%1], 1;\n\tfence.mbarrier_init.release.cluster;\n\t"
          "fence.proxy.async.shared::cta;\n\tmbarrier.arrive.expect_tx.shared::cta.b64 _, [%1], 16;" ::"r"(s),
          "r"(b), "r"(MARK), "r"(is)
          : "memory");
  }
  csync();
  const unsigned long long start = clock64();
  const unsigned warp = tid >> 5, lane = tid & 31;
  const bool barmode = MODE == X_BAR || MODE == X_BARNW;
  if (rank == 0) {
    if (warp == 0) {
      if (barmode) carrive();  // before the request: the barrier's lowering (MEMBAR.ALL.GPU) would wait for it (run 3)
      if (lane == 0) {
        asm volatile("clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.b128 [%0], [%1];" ::"r"(s),
                     "r"(b)
                     : "memory");
        asm volatile("st.volatile.shared.u32 [%0], 1;" ::"r"(is) : "memory");
      }
      __syncwarp();
      if (barmode) cwait();
    } else if (warp == 1) {
      if (MODE == X_FLAG || MODE == X_BAR) waitk(b);
      if (MODE == X_NOWAIT || MODE == X_BARNW)
        while (ldv(is) == 0) {
        }
      if (lane == 0 && (MODE == X_FLAG || MODE == X_NOWAIT))
        asm volatile("st.release.cluster.shared::cluster.u32 [%0], 1;" ::"r"(rflag) : "memory");
      __syncwarp();
      if (barmode) csync();
    } else {
      if (barmode) csync();
    }
    waitk(b);
  } else {
    if (barmode) csync();
    if (warp == 2) {
      if (MODE == X_FLAG || MODE == X_NOWAIT) {
        unsigned v = 0;
        do {
          asm volatile("ld.acquire.cluster.shared::cta.u32 %0, [%1];" : "=r"(v) : "r"(f) : "memory");
        } while (v == 0);
      }
      if (lane == 0) {
        if (MODE == X_DELAY)
          while (clock64() - start < delay) {
            asm volatile("" ::: "memory");
          }
        unsigned long long a0, a1;
        asm volatile("ld.shared::cluster.v2.b64 {%0, %1}, [%2];" : "=l"(a0), "=l"(a1) : "r"(rslot) : "memory");
        const unsigned long long lag = clock64() - start;
        asm volatile("st.shared::cluster.v2.b64 [%0], {%1, %2};\n\tst.shared::cluster.b64 [%3], %4;" ::"r"(rgot), "l"(a0),
                     "l"(a1), "r"(rlag), "l"(lag)
                     : "memory");
      }
      __syncwarp();
    }
  }
  csync();
  if (rank == 0 && tid == 32) {
    asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
    unsigned long long z0, z1;
    asm volatile("ld.volatile.shared.v2.b64 {%0, %1}, [%2];" : "=l"(z0), "=l"(z1) : "r"(s) : "memory");
    const unsigned long long a0 = got[0], a1 = got[1], lag = lagw;
    const unsigned long long m = ((unsigned long long)MARK << 32) | MARK;
    unsigned bin = (unsigned)(lag / 64);
    if (bin >= NB) bin = NB - 1;
    const unsigned long long d = (a0 != z0 || a1 != z1);
    unsigned ok;
    asm volatile(
        "{\n\t.reg .b128 h;\n\t.reg .pred p;\n\tmov.b128 h, {%1, %2};\n\t"
        "clusterlaunchcontrol.query_cancel.is_canceled.pred.b128 p, h;\n\tselp.u32 %0, 1, 0, p;\n\t}"
        : "=r"(ok)
        : "l"(z0), "l"(z1));
    atomicAdd(cnt + 0, 1ull);
    atomicAdd(cnt + 1, d);
    atomicAdd(cnt + 2, (unsigned long long)(z0 == m && z1 == m));
    atomicAdd(cnt + 3, lag);
    atomicAdd(cnt + 4, (unsigned long long)(a0 == m && a1 == m));
    atomicAdd(cnt + 5, (unsigned long long)ok);
    atomicAdd(cnt + 8 + bin, 1ull);
    atomicAdd(cnt + 8 + NB + bin, d);
  }
  if (rank == 0) {
    __syncthreads();
    if (tid == 0) asm volatile("mbarrier.inval.shared::cta.b64 [%0];" ::"r"(b) : "memory");
  }
}
typedef void (*Kern)(unsigned, unsigned long long*);
struct Row {
  const char* name;
  Kern k;
  bool delays;  // run at every delay of the ladder
  unsigned cluster;
};
static const Row rows[] = {{"q_flag", probe<Q_FLAG>, false, 1},       {"q_bar", probe<Q_BAR>, false, 1},
                           {"q_mbar", probe<Q_MBAR>, false, 1},       {"q_self", probe<Q_SELF>, false, 1},
                           {"c_nowait", probe<C_NOWAIT>, false, 1}, {"c_early", probe<C_EARLY>, false, 1},
                           {"c_bar", probe<C_BAR>, false, 1},          {"c_mbar", probe<C_MBAR>, false, 1},
                           {"c_delay", probe<C_DELAY>, true, 1},
                           {"x_flag", probe2<X_FLAG>, false, 2},      {"x_bar", probe2<X_BAR>, false, 2},
                           {"x_nowait", probe2<X_NOWAIT>, false, 2},  {"x_barnw", probe2<X_BARNW>, false, 2},
                           {"x_delay", probe2<X_DELAY>, true, 2}};
int main(int argc, char** argv) {
  const int reps = argc > 1 ? atoi(argv[1]) : 24;
  const char* only = argc > 2 ? argv[2] : nullptr;
  cudaDeviceProp p;
  CK(cudaGetDeviceProperties(&p, 0));
  int drv = 0, rt = 0;
  cudaDriverGetVersion(&drv);
  cudaRuntimeGetVersion(&rt);
  const int grid = 32 * p.multiProcessorCount;
  printf("device=%s sm=%d.%d sms=%d grid=%d reps=%d driver=%d runtime=%d\n", p.name, p.major, p.minor,
         p.multiProcessorCount, grid, reps, drv, rt);
  unsigned long long* d;
  CK(cudaMalloc(&d, NC * sizeof(*d)));
  const unsigned delays[] = {0, 64, 128, 192, 256, 320, 384, 512, 640, 768, 1024, 1280, 1536, 2048, 3072, 4096};
  for (const Row& row : rows) {
    if (only && !strstr(row.name, only)) continue;
    for (unsigned delay : delays) {
      if (!row.delays && delay) continue;
      CK(cudaMemset(d, 0, NC * sizeof(*d)));
      auto t0 = std::chrono::steady_clock::now();
      for (int rep = 0; rep < reps; ++rep) {
        cudaLaunchConfig_t c = {};
        cudaLaunchAttribute at = {};
        at.id = cudaLaunchAttributeClusterDimension;
        at.val.clusterDim.x = row.cluster;
        at.val.clusterDim.y = 1;
        at.val.clusterDim.z = 1;
        c.gridDim = dim3(grid);
        c.blockDim = dim3(96);
        c.attrs = &at;
        c.numAttrs = 1;
        CK(cudaLaunchKernelEx(&c, row.k, delay, d));
      }
      CK(cudaDeviceSynchronize());
      const double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
      unsigned long long h[NC];
      CK(cudaMemcpy(h, d, sizeof(h), cudaMemcpyDeviceToHost));
      printf("row %-9s delay %4u trials %llu stale %llu marker_read %llu nomark %llu canceled %llu meanlag %.0f secs %.2f\n",
             row.name, delay, h[0], h[1], h[4], h[2], h[5], h[0] ? (double)h[3] / h[0] : 0.0, secs);
      for (int k = 0; k < NB; ++k)
        if (h[8 + k])
          printf("bin %-9s delay %4u cycles %d..%d n %llu stale %llu\n", row.name, delay, 64 * k, 64 * k + 63, h[8 + k],
                 h[8 + NB + k]);
    }
  }
  CK(cudaFree(d));
  printf("done\n");
  return 0;
}
