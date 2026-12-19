// T1578 test-b: after a RELAXED .cluster mbarrier query observes a peer CTA's .release.cluster arrive, does
// fence.acquire.cluster order the waiter's later L1-allocating ld.global.ca after the peer's earlier global store?
// PTX's acquire pattern "a strong read on M followed by an acquire memory fence" (S:7184-7186; example S:7192-7194).
// T731's harness (two-CTA clusters; one word per cluster; the waiter's L1 warmed with the old line before each trial;
// the producer, rank 1 thread 0, waits for the consumer's ready arrive, sleeps 0-63 nanosleeps, stores t+1 and arrives
// .release.cluster on the consumer's barrier). Variants (template V), consumer = rank 0 thread 0:
//   0 relaxed .cluster try_wait loop; ld.ca                                 (loop control: stale expected)
//   1 relaxed .cluster try_wait loop; fence.acquire.cluster; ld.ca           (question: loop)
//   2 relaxed .cluster try_wait loop; fence.acquire.cta; ld.ca               (scope control: PTX gives no order)
//   3 spin; relaxed .cluster test_wait; @p fence.acquire.cluster; ld.ca      (question: one-shot, PTX's example form)
//   4 spin; relaxed .cluster test_wait; fence.acquire.cluster; ld.ca         (question: one-shot, unpredicated fence)
//   5 spin; relaxed .cluster test_wait; ld.ca                                (one-shot control)
//   6 .acquire.cluster try_wait loop; ld.ca                                  (reference)
// One-shot rows count only true answers and then drain the phase with a relaxed loop after the measured load.
// Counts: stale_among_true = a true answer's load read any value older than t+1; newer = above t+1 (impossible);
// warmup_old = the warm-up load read older than t, the L1 still holding an earlier trial's line (no invalidate since).
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cuda_runtime.h>

#define TRIALS 100000
#define LINE 64

__device__ __forceinline__ unsigned smem(const void* p) { return (unsigned)__cvta_generic_to_shared(p); }
__device__ __forceinline__ unsigned mapa0(unsigned a, unsigned rank) {
  unsigned r; asm volatile("mapa.shared::cluster.u32 %0, %1, %2;" : "=r"(r) : "r"(a), "r"(rank)); return r;
}
__device__ __forceinline__ void wait_cta(unsigned bar, unsigned parity) {
  asm volatile("{ .reg .pred p; W: mbarrier.try_wait.parity.shared::cta.b64 p, [%0], %1; @!p bra W; }"
               :: "r"(bar), "r"(parity) : "memory");
}
__device__ __forceinline__ void wait_relaxed(unsigned bar, unsigned parity) {
  asm volatile("{ .reg .pred p; W: mbarrier.try_wait.parity.relaxed.cluster.shared::cta.b64 p, [%0], %1; @!p bra W; }"
               :: "r"(bar), "r"(parity) : "memory");
}
__device__ __forceinline__ void spin(unsigned cyc) {
  long long t0 = clock64();
  while (clock64() - t0 < (long long)cyc) {}
}
__device__ __forceinline__ void stg(unsigned* p, unsigned v) {
  asm volatile("st.global.u32 [%0], %1;" :: "l"(p), "r"(v) : "memory");
}
__device__ __forceinline__ unsigned ldca(const unsigned* p) {
  unsigned v; asm volatile("ld.global.ca.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory"); return v;
}

// The measured block: one asm statement each, so the load follows the query and fence as written.
template <int V>
__device__ __forceinline__ unsigned measure(unsigned bar, unsigned par, const unsigned* p, unsigned& x) {
  unsigned ok = 1;
  if (V == 0) {
    asm volatile("{ .reg .pred q; W%=: mbarrier.try_wait.parity.relaxed.cluster.shared::cta.b64 q, [%1], %2; @!q bra W%=;"
                 " ld.global.ca.u32 %0, [%3]; }" : "=r"(x) : "r"(bar), "r"(par), "l"(p) : "memory");
  } else if (V == 1) {
    asm volatile("{ .reg .pred q; W%=: mbarrier.try_wait.parity.relaxed.cluster.shared::cta.b64 q, [%1], %2; @!q bra W%=;"
                 " fence.acquire.cluster; ld.global.ca.u32 %0, [%3]; }" : "=r"(x) : "r"(bar), "r"(par), "l"(p) : "memory");
  } else if (V == 2) {
    asm volatile("{ .reg .pred q; W%=: mbarrier.try_wait.parity.relaxed.cluster.shared::cta.b64 q, [%1], %2; @!q bra W%=;"
                 " fence.acquire.cta; ld.global.ca.u32 %0, [%3]; }" : "=r"(x) : "r"(bar), "r"(par), "l"(p) : "memory");
  } else if (V == 3) {
    asm volatile("{ .reg .pred q; mbarrier.test_wait.parity.relaxed.cluster.shared::cta.b64 q, [%2], %3;"
                 " @q fence.acquire.cluster; ld.global.ca.u32 %1, [%4]; selp.u32 %0, 1, 0, q; }"
                 : "=r"(ok), "=r"(x) : "r"(bar), "r"(par), "l"(p) : "memory");
  } else if (V == 4) {
    asm volatile("{ .reg .pred q; mbarrier.test_wait.parity.relaxed.cluster.shared::cta.b64 q, [%2], %3;"
                 " fence.acquire.cluster; ld.global.ca.u32 %1, [%4]; selp.u32 %0, 1, 0, q; }"
                 : "=r"(ok), "=r"(x) : "r"(bar), "r"(par), "l"(p) : "memory");
  } else if (V == 5) {
    asm volatile("{ .reg .pred q; mbarrier.test_wait.parity.relaxed.cluster.shared::cta.b64 q, [%2], %3;"
                 " ld.global.ca.u32 %1, [%4]; selp.u32 %0, 1, 0, q; }"
                 : "=r"(ok), "=r"(x) : "r"(bar), "r"(par), "l"(p) : "memory");
  } else {
    asm volatile("{ .reg .pred q; W%=: mbarrier.try_wait.parity.acquire.cluster.shared::cta.b64 q, [%1], %2; @!q bra W%=;"
                 " ld.global.ca.u32 %0, [%3]; }" : "=r"(x) : "r"(bar), "r"(par), "l"(p) : "memory");
  }
  return ok;
}

template <int V>
__global__ void __cluster_dims__(2, 1, 1) kern(unsigned* data, unsigned long long* out, unsigned seed0, unsigned spinmax) {
  __shared__ __align__(8) unsigned long long full, ready;
  unsigned rank; asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(rank));
  unsigned cid = blockIdx.x / 2;
  unsigned* d = data + cid * LINE;
  if (threadIdx.x == 0) {
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(smem(&full)));
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(smem(&ready)));
    asm volatile("fence.mbarrier_init.release.cluster;");
  }
  asm volatile("barrier.cluster.arrive.aligned; barrier.cluster.wait.aligned;" ::: "memory");
  bool consumer = rank == 0 && threadIdx.x == 0;
  bool producer = rank == 1 && threadIdx.x == 0;
  unsigned seed = seed0 + cid * 7919u;
  if (consumer) {
    unsigned long long st = 0, tr = 0, odd = 0, pre_off = 0;
    unsigned fullb = smem(&full);
    unsigned readyb = mapa0(smem(&ready), 1);
    for (unsigned t = 0; t < TRIALS; ++t) {
      unsigned pre = ldca(d);  // brings the line into L1 holding t
      if (pre != t) pre_off++;  // the warm-up load itself read an older line (L1 kept one)
      asm volatile("mbarrier.arrive.release.cluster.shared::cluster.b64 _, [%0];" :: "r"(readyb) : "memory");
      seed = seed * 1103515245u + 12345u;
      if (V >= 3 && V <= 5) spin((seed >> 8) % spinmax);
      unsigned x, ok = measure<V>(fullb, t & 1, d, x);
      if (ok) { tr++; if (x != t + 1) { if (x <= t) st++; else odd++; } }  // stale: any older value
      if (V >= 3 && V <= 5) wait_relaxed(fullb, t & 1);  // drain the phase (after the measured load)
    }
    out[4 * cid] = tr; out[4 * cid + 1] = st; out[4 * cid + 2] = odd; out[4 * cid + 3] = pre_off;
  } else if (producer) {
    unsigned readyb = smem(&ready);
    unsigned fullb = mapa0(smem(&full), 0);
    for (unsigned t = 0; t < TRIALS; ++t) {
      wait_cta(readyb, t & 1);
      seed = seed * 1664525u + 1013904223u;
      for (unsigned k = (seed >> 24) & 63; k; --k) asm volatile("nanosleep.u32 0;");
      stg(d, t + 1);
      asm volatile("mbarrier.arrive.release.cluster.shared::cluster.b64 _, [%0];" :: "r"(fullb) : "memory");
    }
  }
  asm volatile("barrier.cluster.arrive.aligned; barrier.cluster.wait.aligned;" ::: "memory");
}

static const char* NAMES[7] = {"V0 relaxed loop; ld.ca (control)", "V1 relaxed loop; fence.acquire.cluster; ld.ca",
                               "V2 relaxed loop; fence.acquire.cta; ld.ca (scope control)",
                               "V3 one-shot relaxed; @p fence.acquire.cluster; ld.ca",
                               "V4 one-shot relaxed; fence.acquire.cluster; ld.ca",
                               "V5 one-shot relaxed; ld.ca (control)", "V6 acquire.cluster loop; ld.ca (reference)"};
unsigned long long TOT[7][5];

template <int V>
void run(int nclusters, unsigned* data, unsigned long long* out, unsigned seed, unsigned spinmax) {
  cudaMemset(data, 0, sizeof(unsigned) * LINE * nclusters);
  cudaMemset(out, 0, sizeof(unsigned long long) * 4 * nclusters);
  kern<V><<<2 * nclusters, 64>>>(data, out, seed, spinmax);
  cudaError_t e = cudaDeviceSynchronize();
  if (e != cudaSuccess) { printf("CUDA_ERROR V%d %s\n", V, cudaGetErrorString(e)); exit(1); }
  static unsigned long long h[4 * 1024];
  cudaMemcpy(h, out, sizeof(unsigned long long) * 4 * nclusters, cudaMemcpyDeviceToHost);
  unsigned long long tr = 0, st = 0, od = 0, pr = 0;
  for (int i = 0; i < nclusters; ++i) { tr += h[4 * i]; st += h[4 * i + 1]; od += h[4 * i + 2]; pr += h[4 * i + 3]; }
  unsigned long long n = (unsigned long long)TRIALS * nclusters;
  printf("%-58s seed %u trials %llu true %llu stale_among_true %llu newer %llu warmup_old %llu\n", NAMES[V], seed, n, tr, st, od, pr);
  TOT[V][0] += n; TOT[V][1] += tr; TOT[V][2] += st; TOT[V][3] += od; TOT[V][4] += pr;
}

int main(int argc, char** argv) {
  int sms = 0; cudaDeviceGetAttribute(&sms, cudaDevAttrMultiProcessorCount, 0);
  int nclusters = sms / 2; if (nclusters > 1024) nclusters = 1024;
  int reps = argc > 1 ? atoi(argv[1]) : 3;
  unsigned spinmax = argc > 2 ? (unsigned)atoi(argv[2]) : 6000;
  printf("clusters %d, trials per cluster per launch %d, reps %d, one-shot spin 0..%u cycles\n", nclusters, TRIALS, reps, spinmax);
  unsigned* data; unsigned long long* out;
  cudaMalloc(&data, sizeof(unsigned) * LINE * nclusters);
  cudaMalloc(&out, sizeof(unsigned long long) * 4 * nclusters);
  for (int r = 0; r < reps; ++r) {
    unsigned s = 12345u + 1000u * r;
    run<0>(nclusters, data, out, s, spinmax); run<1>(nclusters, data, out, s, spinmax);
    run<2>(nclusters, data, out, s, spinmax); run<3>(nclusters, data, out, s, spinmax);
    run<4>(nclusters, data, out, s, spinmax); run<5>(nclusters, data, out, s, spinmax);
    run<6>(nclusters, data, out, s, spinmax);
  }
  for (int v = 0; v < 7; ++v)
    printf("TOTAL %-58s trials %llu true %llu stale_among_true %llu newer %llu warmup_old %llu\n", NAMES[v], TOT[v][0], TOT[v][1], TOT[v][2], TOT[v][3], TOT[v][4]);
  return 0;
}
