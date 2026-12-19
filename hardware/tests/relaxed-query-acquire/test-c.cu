// T1579 test-c: does a relaxed mbarrier query's observation carry to another thread through a release (causality's
// observation arm, S:7356-7366)? Thread T queries barrier B once (relaxed; the answer z is used only after T's flag
// store), then stores a flag; thread W waits for the flag and queries B (z'). X, an independent warp's relaxed arrive,
// completes B's phase. If z = 1 then X preceded T's query in observation order; with the flag a release and W's poll an
// acquire, T's query precedes W's query in base causality (same address, generic proxy), so X precedes W's query in
// causality and W must see X: z' = 1. The weak outcome z = 1, z' = 0 is what the arm forbids and D-COBS allows.
// One CTA of 256 threads per SM; per trial a fresh phase of count-one barrier B (parity t & 1).
//   warp 0 lane 0 (X): random delay, mbarrier.arrive.relaxed.cta [B]
//   warp 1 lane 0 (T): random delay, LQ private queries (its own SYNCS backlog; argv[4], default 8), then in one asm:
//                      test_wait.parity.relaxed.cta q, [B]; <flag store>; selp z, q
//   warp 2 lane 0 (W): row 0-2: poll the flag (bounded), then test_wait.parity.relaxed.cta [B] -> z'
//                      row 3: no poll: an independent random delay, then the query (observability calibration)
//   warps 3-7: SYNCS flood (queries of a never-completing barrier) and 32-way conflicted shared loads
// Rows: 0 st.relaxed.cta flag, ld.relaxed.cta poll        (control: PTX orders nothing)
//       1 st.release.cta flag, ld.acquire.cta poll        (question)
//       2 fence.acq_rel.cta; st.relaxed.cta flag, ld.acquire.cta poll (question, release fence)
//       3 st.relaxed.cta flag, W not waiting                (calibration: the weak outcome is observable)
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cuda_runtime.h>

#define NROWS 4
__device__ unsigned long long g_n[NROWS], g_z[NROWS], g_z2[NROWS], g_weak[NROWS], g_to[NROWS];

__device__ __forceinline__ unsigned hsh(unsigned a, unsigned b, unsigned c) {
  unsigned x = a * 0x9E3779B1u ^ (b + 0x7F4A7C15u) * 0x85EBCA6Bu ^ (c + 0x165667B1u) * 0xC2B2AE35u;
  x ^= x >> 15; x *= 0x2C1B3C6Du; x ^= x >> 12; x *= 0x297A2D39u; x ^= x >> 15;
  return x;
}
__device__ __forceinline__ void spin(unsigned cyc) {
  long long t0 = clock64();
  while (clock64() - t0 < (long long)cyc) {}
}
__device__ __forceinline__ unsigned query(unsigned b, unsigned par) {
  unsigned z;
  asm volatile("{\n\t.reg .pred q;\n\tmbarrier.test_wait.parity.relaxed.cta.shared::cta.b64 q, [%1], %2;\n\t"
               "selp.u32 %0, 1, 0, q;\n\t}" : "=r"(z) : "r"(b), "r"(par) : "memory");
  return z;
}

__global__ void __launch_bounds__(256, 1) kern(int trials, unsigned seed, unsigned dmask, int lq) {
  __shared__ __align__(8) unsigned long long bar;
  __shared__ __align__(8) unsigned long long dummy;
  __shared__ __align__(8) unsigned long long priv;
  __shared__ __align__(128) unsigned flag[32];
  __shared__ unsigned pad[32 * 32];
  const int tid = threadIdx.x, warp = tid >> 5, lane = tid & 31;
  const unsigned b = (unsigned)__cvta_generic_to_shared(&bar);
  const unsigned d = (unsigned)__cvta_generic_to_shared(&dummy);
  const unsigned pv = (unsigned)__cvta_generic_to_shared(&priv);
  const unsigned fa = (unsigned)__cvta_generic_to_shared(&flag[0]);
  if (tid == 0) {
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(b) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(d) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(pv) : "memory");
    flag[0] = 0;
  }
  for (int i = tid; i < 32 * 32; i += blockDim.x) pad[i] = i;
  __syncthreads();
  __shared__ unsigned zs, z2s, tos;
  unsigned long long n[NROWS] = {}, nz[NROWS] = {}, nz2[NROWS] = {}, nw[NROWS] = {}, nto[NROWS] = {};
  unsigned sink = 0;
  for (int t = 0; t < trials; ++t) {
    const int row = t % NROWS;
    const unsigned par = (unsigned)t & 1u;
    const unsigned val = (unsigned)t + 1u;
    const unsigned dx = hsh(seed, blockIdx.x, 3 * t) & dmask;
    const unsigned dt = hsh(seed, blockIdx.x, 3 * t + 1) & dmask;
    const unsigned dw = hsh(seed, blockIdx.x, 3 * t + 2) & dmask;
    __syncthreads();
    if (warp == 0) {
      if (lane == 0) {
        spin(dx);
        asm volatile("mbarrier.arrive.relaxed.cta.shared::cta.b64 _, [%0];" :: "r"(b) : "memory");
      }
    } else if (warp == 1) {
      if (lane == 0) {
        spin(dt);
        for (int k = 0; k < lq; ++k) sink += query(pv, 1);   // T's own SYNCS backlog (the private phase never completes)
        unsigned z;
        if (row == 1) {
          asm volatile("{\n\t.reg .pred q;\n\tmbarrier.test_wait.parity.relaxed.cta.shared::cta.b64 q, [%1], %2;\n\t"
                       "st.release.cta.shared::cta.u32 [%3], %4;\n\tselp.u32 %0, 1, 0, q;\n\t}"
                       : "=r"(z) : "r"(b), "r"(par), "r"(fa), "r"(val) : "memory");
        } else if (row == 2) {
          asm volatile("{\n\t.reg .pred q;\n\tmbarrier.test_wait.parity.relaxed.cta.shared::cta.b64 q, [%1], %2;\n\t"
                       "fence.acq_rel.cta;\n\tst.relaxed.cta.shared::cta.u32 [%3], %4;\n\tselp.u32 %0, 1, 0, q;\n\t}"
                       : "=r"(z) : "r"(b), "r"(par), "r"(fa), "r"(val) : "memory");
        } else {
          asm volatile("{\n\t.reg .pred q;\n\tmbarrier.test_wait.parity.relaxed.cta.shared::cta.b64 q, [%1], %2;\n\t"
                       "st.relaxed.cta.shared::cta.u32 [%3], %4;\n\tselp.u32 %0, 1, 0, q;\n\t}"
                       : "=r"(z) : "r"(b), "r"(par), "r"(fa), "r"(val) : "memory");
        }
        zs = z;
      }
    } else if (warp == 2) {
      if (lane == 0) {
        unsigned to = 0;
        if (row == 3) {
          spin(dw);
        } else {
          unsigned f = 0; int k = 0;
          if (row == 0) {
            do { asm volatile("ld.relaxed.cta.shared::cta.u32 %0, [%1];" : "=r"(f) : "r"(fa) : "memory"); } while (f != val && ++k < (1 << 16));
          } else {
            do { asm volatile("ld.acquire.cta.shared::cta.u32 %0, [%1];" : "=r"(f) : "r"(fa) : "memory"); } while (f != val && ++k < (1 << 16));
          }
          to = f != val;
        }
        z2s = query(b, par);
        tos = to;
      }
    } else {
      spin(dw > 128 ? dw - 128 : 0);
      for (int k = 0; k < 48; ++k) {
        sink += query(d, 0) + pad[(lane * 32 + k) & (32 * 32 - 1)];
      }
    }
    __syncthreads();  // X has arrived: phase t is complete before trial t+1
    if (tid == 0) {
      n[row]++; nz[row] += zs; nz2[row] += z2s; nto[row] += tos;
      nw[row] += (zs == 1 && z2s == 0 && tos == 0);
    }
  }
  if (tid == 0) {
    for (int i = 0; i < NROWS; ++i) {
      atomicAdd(&g_n[i], n[i]); atomicAdd(&g_z[i], nz[i]); atomicAdd(&g_z2[i], nz2[i]);
      atomicAdd(&g_weak[i], nw[i]); atomicAdd(&g_to[i], nto[i]);
    }
  }
  if (sink == 0xFFFFFFFFu) flag[1] = sink;  // keep the flood live
}

int main(int argc, char** argv) {
  int sms = 0;
  cudaDeviceGetAttribute(&sms, cudaDevAttrMultiProcessorCount, 0);
  const char* names[NROWS] = {"R0 relaxed flag, relaxed poll (control)", "R1 st.release.cta flag, ld.acquire.cta poll",
                              "R2 fence.acq_rel.cta + relaxed flag, acquire poll", "R3 W not waiting (calibration)"};
  const int trials = argc > 1 ? atoi(argv[1]) : 100000, launches = argc > 2 ? atoi(argv[2]) : 4;
  const unsigned dmask = argc > 3 ? (unsigned)strtoul(argv[3], 0, 0) : 511u;
  const int lq = argc > 4 ? atoi(argv[4]) : 8;
  printf("SMs %d, CTAs %d, trials per CTA per launch %d (rows interleaved), launches %d, delay mask %u, LQ %d\n",
         sms, sms, trials, launches, dmask, lq);
  unsigned long long T[5][NROWS] = {};
  for (int L = 0; L < launches; ++L) {
    unsigned long long z[NROWS] = {};
    cudaMemcpyToSymbol(g_n, z, sizeof z); cudaMemcpyToSymbol(g_z, z, sizeof z); cudaMemcpyToSymbol(g_z2, z, sizeof z);
    cudaMemcpyToSymbol(g_weak, z, sizeof z); cudaMemcpyToSymbol(g_to, z, sizeof z);
    kern<<<sms, 256>>>(trials, 0x77u + 1009u * L, dmask, lq);
    cudaError_t e = cudaDeviceSynchronize();
    if (e != cudaSuccess) { printf("CUDA_ERROR %s\n", cudaGetErrorString(e)); return 1; }
    unsigned long long a[5][NROWS];
    cudaMemcpyFromSymbol(a[0], g_n, sizeof a[0]); cudaMemcpyFromSymbol(a[1], g_z, sizeof a[1]);
    cudaMemcpyFromSymbol(a[2], g_z2, sizeof a[2]); cudaMemcpyFromSymbol(a[3], g_weak, sizeof a[3]);
    cudaMemcpyFromSymbol(a[4], g_to, sizeof a[4]);
    for (int i = 0; i < NROWS; ++i) {
      printf("launch %d %-50s trials %llu z %llu z2 %llu weak(z=1,z2=0) %llu poll_timeouts %llu\n", L, names[i],
             a[0][i], a[1][i], a[2][i], a[3][i], a[4][i]);
      for (int k = 0; k < 5; ++k) T[k][i] += a[k][i];
    }
  }
  for (int i = 0; i < NROWS; ++i)
    printf("TOTAL %-50s trials %llu z %llu z2 %llu weak(z=1,z2=0) %llu poll_timeouts %llu\n", names[i], T[0][i], T[1][i],
           T[2][i], T[3][i], T[4][i]);
  return 0;
}
