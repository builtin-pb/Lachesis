// T1578 test-a: does a true RELAXED mbarrier query followed by fence.acquire.cta order the thread's later ld.shared
// after the data a same-CTA release arrive covers? PTX's acquire pattern "a strong read on M followed by an acquire
// memory fence" (S:7184-7186) and its example `mbarrier.try_wait.relaxed p, [barrier]; @p fence.acquire;`
// (S:7192-7194). T720's harness (same CTA, flood, independent random delays), the fence spelled .acquire.
// Rows (consumer warp 1, every lane):
//   0  relaxed test_wait, ld.shared                              (calibration: T720's R0)
//   1  relaxed test_wait, fence.acquire.cta, ld.shared           (question: one-shot, unpredicated fence)
//   2  relaxed test_wait, @q fence.acquire.cta, ld.shared        (question: PTX's example, predicated fence)
//   3  relaxed try_wait loop, fence.acquire.cta, ld.shared       (question: retry loop)
//   4  relaxed try_wait loop, ld.shared                          (loop control: no fence)
//   5  relaxed test_wait, fence.sc.cta, ld.shared                (T720's R1, the hardware-decided reference)
// Producer warp 0 lane 0: random delay, st.shared [data], t+1; mbarrier.arrive.release.cta [B].
// Warps 2..7 flood the SYNCS unit and shared memory while the consumer queries.
// Stale = query true and r == t (the old value); other = neither old nor new.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cuda_runtime.h>

#define NROWS 6
__device__ unsigned long long g_n[NROWS], g_true[NROWS], g_stale[NROWS], g_odd[NROWS];

__device__ __forceinline__ unsigned hsh(unsigned a, unsigned b, unsigned c) {
  unsigned x = a * 0x9E3779B1u ^ (b + 0x7F4A7C15u) * 0x85EBCA6Bu ^ (c + 0x165667B1u) * 0xC2B2AE35u;
  x ^= x >> 15; x *= 0x2C1B3C6Du; x ^= x >> 12; x *= 0x297A2D39u; x ^= x >> 15;
  return x;
}
__device__ __forceinline__ void spin(unsigned cyc) {
  long long t0 = clock64();
  while (clock64() - t0 < (long long)cyc) {}
}

__global__ void __launch_bounds__(256, 1) kern(int trials, unsigned seed) {
  __shared__ __align__(8) unsigned long long bar;
  __shared__ __align__(8) unsigned long long dummy;
  __shared__ unsigned data[32];
  __shared__ unsigned pad[32 * 32];
  const int tid = threadIdx.x, warp = tid >> 5, lane = tid & 31;
  const unsigned b = (unsigned)__cvta_generic_to_shared(&bar);
  const unsigned d = (unsigned)__cvta_generic_to_shared(&dummy);
  const unsigned da = (unsigned)__cvta_generic_to_shared(&data[0]);
  if (tid == 0) {
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(b) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(d) : "memory");
    data[0] = 0;
  }
  for (int i = tid; i < 32 * 32; i += blockDim.x) pad[i] = i;
  __syncthreads();
  unsigned long long n[NROWS] = {}, nt[NROWS] = {}, ns[NROWS] = {}, no[NROWS] = {};
  unsigned sink = 0;
  for (int t = 0; t < trials; ++t) {
    const int row = t % NROWS;
    const unsigned par = (unsigned)t & 1u;
    const unsigned val = (unsigned)t + 1u;
    const unsigned dp = hsh(seed, blockIdx.x, 2 * t) & 1023u;      // producer delay
    const unsigned dc = hsh(seed, blockIdx.x, 2 * t + 1) & 1023u;  // consumer delay
    __syncthreads();
    if (warp == 0) {
      if (lane == 0) {
        spin(dp);
        asm volatile("st.shared.u32 [%0], %1;" :: "r"(da), "r"(val) : "memory");
        asm volatile("mbarrier.arrive.release.cta.shared::cta.b64 _, [%0];" :: "r"(b) : "memory");
      }
    } else if (warp == 1) {
      spin(dc);
      unsigned p = 0, r = 0;
      if (row == 0) {
        asm volatile("{\n\t.reg .pred q;\n\t"
                     "mbarrier.test_wait.parity.relaxed.cta.shared::cta.b64 q, [%2], %3;\n\t"
                     "ld.shared.u32 %1, [%4];\n\t"
                     "selp.u32 %0, 1, 0, q;\n\t}"
                     : "=r"(p), "=r"(r) : "r"(b), "r"(par), "r"(da) : "memory");
      } else if (row == 1) {
        asm volatile("{\n\t.reg .pred q;\n\t"
                     "mbarrier.test_wait.parity.relaxed.cta.shared::cta.b64 q, [%2], %3;\n\t"
                     "fence.acquire.cta;\n\t"
                     "ld.shared.u32 %1, [%4];\n\t"
                     "selp.u32 %0, 1, 0, q;\n\t}"
                     : "=r"(p), "=r"(r) : "r"(b), "r"(par), "r"(da) : "memory");
      } else if (row == 2) {
        asm volatile("{\n\t.reg .pred q;\n\t"
                     "mbarrier.test_wait.parity.relaxed.cta.shared::cta.b64 q, [%2], %3;\n\t"
                     "@q fence.acquire.cta;\n\t"
                     "ld.shared.u32 %1, [%4];\n\t"
                     "selp.u32 %0, 1, 0, q;\n\t}"
                     : "=r"(p), "=r"(r) : "r"(b), "r"(par), "r"(da) : "memory");
      } else if (row == 3) {
        asm volatile("{\n\t.reg .pred q;\n"
                     "W%=:\n\t"
                     "mbarrier.try_wait.parity.relaxed.cta.shared::cta.b64 q, [%2], %3;\n\t"
                     "@!q bra W%=;\n\t"
                     "fence.acquire.cta;\n\t"
                     "ld.shared.u32 %1, [%4];\n\t"
                     "mov.u32 %0, 1;\n\t}"
                     : "=r"(p), "=r"(r) : "r"(b), "r"(par), "r"(da) : "memory");
      } else if (row == 4) {
        asm volatile("{\n\t.reg .pred q;\n"
                     "W%=:\n\t"
                     "mbarrier.try_wait.parity.relaxed.cta.shared::cta.b64 q, [%2], %3;\n\t"
                     "@!q bra W%=;\n\t"
                     "ld.shared.u32 %1, [%4];\n\t"
                     "mov.u32 %0, 1;\n\t}"
                     : "=r"(p), "=r"(r) : "r"(b), "r"(par), "r"(da) : "memory");
      } else {
        asm volatile("{\n\t.reg .pred q;\n\t"
                     "mbarrier.test_wait.parity.relaxed.cta.shared::cta.b64 q, [%2], %3;\n\t"
                     "fence.sc.cta;\n\t"
                     "ld.shared.u32 %1, [%4];\n\t"
                     "selp.u32 %0, 1, 0, q;\n\t}"
                     : "=r"(p), "=r"(r) : "r"(b), "r"(par), "r"(da) : "memory");
      }
      n[row]++;
      if (p) {
        nt[row]++;
        if (r != val) { if (r == val - 1u) ns[row]++; else no[row]++; }
      }
    } else {
      // flood: SYNCS queries on a barrier that never completes, and 32-way conflicted loads
      spin(dc > 128 ? dc - 128 : 0);
      for (int k = 0; k < 48; ++k) {
        unsigned q;
        asm volatile("{\n\t.reg .pred z;\n\t"
                     "mbarrier.test_wait.parity.shared::cta.b64 z, [%1], 0;\n\t"
                     "selp.u32 %0, 1, 0, z;\n\t}" : "=r"(q) : "r"(d) : "memory");
        sink += q + pad[(lane * 32 + k) & (32 * 32 - 1)];
      }
    }
    __syncthreads();  // the producer has arrived: phase t is complete before trial t+1
  }
  if (warp == 1) {
    for (int i = 0; i < NROWS; ++i) {
      atomicAdd(&g_n[i], n[i]); atomicAdd(&g_true[i], nt[i]);
      atomicAdd(&g_stale[i], ns[i]); atomicAdd(&g_odd[i], no[i]);
    }
  }
  if (sink == 0xFFFFFFFFu) data[1] = sink;  // keep the flood live
}

int main(int argc, char** argv) {
  int dev = 0, sms = 0;
  cudaSetDevice(dev);
  cudaDeviceGetAttribute(&sms, cudaDevAttrMultiProcessorCount, dev);
  const char* names[NROWS] = {"R0 relaxed test_wait, no fence (calibration)",
                              "R1 relaxed test_wait, fence.acquire.cta",
                              "R2 relaxed test_wait, @q fence.acquire.cta",
                              "R3 relaxed try_wait loop, fence.acquire.cta",
                              "R4 relaxed try_wait loop, no fence (control)",
                              "R5 relaxed test_wait, fence.sc.cta (T720 R1)"};
  const int trials = 300000, launches = argc > 1 ? atoi(argv[1]) : 6;
  printf("SMs %d, CTAs %d, trials per CTA per launch %d (rows interleaved), launches %d\n", sms, sms, trials, launches);
  unsigned long long T[NROWS] = {}, TT[NROWS] = {}, TS[NROWS] = {}, TO[NROWS] = {};
  for (int L = 0; L < launches; ++L) {
    unsigned long long z[NROWS] = {};
    cudaMemcpyToSymbol(g_n, z, sizeof z); cudaMemcpyToSymbol(g_true, z, sizeof z);
    cudaMemcpyToSymbol(g_stale, z, sizeof z); cudaMemcpyToSymbol(g_odd, z, sizeof z);
    kern<<<sms, 256>>>(trials, 0x51u + 977u * L);
    cudaError_t e = cudaDeviceSynchronize();
    if (e != cudaSuccess) { printf("CUDA_ERROR %s\n", cudaGetErrorString(e)); return 1; }
    unsigned long long n[NROWS], t[NROWS], s[NROWS], o[NROWS];
    cudaMemcpyFromSymbol(n, g_n, sizeof n); cudaMemcpyFromSymbol(t, g_true, sizeof t);
    cudaMemcpyFromSymbol(s, g_stale, sizeof s); cudaMemcpyFromSymbol(o, g_odd, sizeof o);
    for (int i = 0; i < NROWS; ++i) {
      printf("launch %d %-48s lane-trials %llu true %llu stale_among_true %llu other %llu\n",
             L, names[i], n[i], t[i], s[i], o[i]);
      T[i] += n[i]; TT[i] += t[i]; TS[i] += s[i]; TO[i] += o[i];
    }
  }
  for (int i = 0; i < NROWS; ++i)
    printf("TOTAL %-48s lane-trials %llu true %llu stale_among_true %llu other %llu\n", names[i], T[i], TT[i], TS[i], TO[i]);
  return 0;
}
