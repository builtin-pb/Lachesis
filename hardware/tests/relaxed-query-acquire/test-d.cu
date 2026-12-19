// T1580 test-d: does a relaxed mbarrier query's observation order a later mbarrier.inval and re-init of the barrier,
// the thread's own or another thread's after a release (causality's observation arm, S:7356-7366)? X, an independent
// warp's relaxed arrive, completes count-one barrier B's phase 0. Thread T queries B once (relaxed; z, used only
// after what follows it in the same asm). If z = 1, X precedes T's query in observation order, and the query precedes
// the invalidation in base causality (same address): T's own (row 4), or W's after T's flag (rows 1 and 2, a release
// and an acquire), so X precedes the inval and init and cannot land on the fresh object. The weak outcome is z = 1
// with the fresh object's phase 0 complete: then the inval and init took effect before T's query was answered and X
// landed after them, on the fresh object, which T's query then saw. One CTA of 256 threads per SM; per trial a fresh
// count-one barrier B (phase 0).
//   warp 0 lane 0 (X): random delay, mbarrier.arrive.relaxed.cta [B]
//   warp 1 lane 0 (T): random delay, LQ private queries (its own SYNCS backlog; argv[4], default 8), then in one asm:
//                      test_wait.parity.relaxed.cta q, [B]; <flag store, or (row 4) inval and init of B>; selp z, q
//   warp 2 lane 0 (W): rows 0-2: poll the flag (bounded), then in one asm mbarrier.inval [B]; mbarrier.init [B], 1
//                      row 3: no poll: an independent random delay, then the inval and init (calibration)
//                      row 4: idle
//   warps 3-7: SYNCS flood (queries of a never-completing barrier) and 32-way conflicted shared loads
//   after the trial: thread 0 spins 4,096 cycles, tests B's phase 0 (fc: complete), stores the answer (so it waits for
//                    it), then invalidates and initializes B
// Rows: 0 st.relaxed.cta flag, ld.relaxed.cta poll, W re-inits        (control: PTX orders nothing)
//       1 st.release.cta flag, ld.acquire.cta poll, W re-inits        (question: through another thread)
//       2 fence.acq_rel.cta; st.relaxed.cta flag, ld.acquire.cta poll (question, release fence)
//       3 st.relaxed.cta flag, W re-inits at its own time              (calibration: the weak outcome is observable)
//       4 T re-inits B itself right after its query, in the same asm   (question: the thread's own inval)
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cuda_runtime.h>

#define NROWS 5
__device__ unsigned long long g_n[NROWS], g_z[NROWS], g_fc[NROWS], g_weak[NROWS], g_to[NROWS];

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
__device__ __forceinline__ void reinit(unsigned b) {
  asm volatile("mbarrier.inval.shared::cta.b64 [%0];\n\tmbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(b) : "memory");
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
  __shared__ unsigned zs, tos;
  unsigned long long n[NROWS] = {}, nz[NROWS] = {}, nfc[NROWS] = {}, nw[NROWS] = {}, nto[NROWS] = {};
  unsigned sink = 0;
  for (int t = 0; t < trials; ++t) {
    const int row = t % NROWS;
    const unsigned val = (unsigned)t + 1u;
    const unsigned dx = hsh(seed, blockIdx.x, 3 * t) & dmask;
    const unsigned dt = hsh(seed, blockIdx.x, 3 * t + 1) & dmask;
    const unsigned dw = hsh(seed, blockIdx.x, 3 * t + 2) & dmask;
    if (tid == 0) tos = 0;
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
          asm volatile("{\n\t.reg .pred q;\n\tmbarrier.test_wait.parity.relaxed.cta.shared::cta.b64 q, [%1], 0;\n\t"
                       "st.release.cta.shared::cta.u32 [%2], %3;\n\tselp.u32 %0, 1, 0, q;\n\t}"
                       : "=r"(z) : "r"(b), "r"(fa), "r"(val) : "memory");
        } else if (row == 2) {
          asm volatile("{\n\t.reg .pred q;\n\tmbarrier.test_wait.parity.relaxed.cta.shared::cta.b64 q, [%1], 0;\n\t"
                       "fence.acq_rel.cta;\n\tst.relaxed.cta.shared::cta.u32 [%2], %3;\n\tselp.u32 %0, 1, 0, q;\n\t}"
                       : "=r"(z) : "r"(b), "r"(fa), "r"(val) : "memory");
        } else if (row == 4) {
          asm volatile("{\n\t.reg .pred q;\n\tmbarrier.test_wait.parity.relaxed.cta.shared::cta.b64 q, [%1], 0;\n\t"
                       "mbarrier.inval.shared::cta.b64 [%1];\n\tmbarrier.init.shared::cta.b64 [%1], 1;\n\t"
                       "selp.u32 %0, 1, 0, q;\n\t}"
                       : "=r"(z) : "r"(b) : "memory");
        } else {
          asm volatile("{\n\t.reg .pred q;\n\tmbarrier.test_wait.parity.relaxed.cta.shared::cta.b64 q, [%1], 0;\n\t"
                       "st.relaxed.cta.shared::cta.u32 [%2], %3;\n\tselp.u32 %0, 1, 0, q;\n\t}"
                       : "=r"(z) : "r"(b), "r"(fa), "r"(val) : "memory");
        }
        zs = z;
      }
    } else if (warp == 2) {
      if (lane == 0 && row != 4) {
        if (row == 3) {
          spin(dw);
        } else {
          unsigned f = 0; int k = 0;
          if (row == 0) {
            do { asm volatile("ld.relaxed.cta.shared::cta.u32 %0, [%1];" : "=r"(f) : "r"(fa) : "memory"); } while (f != val && ++k < (1 << 16));
          } else {
            do { asm volatile("ld.acquire.cta.shared::cta.u32 %0, [%1];" : "=r"(f) : "r"(fa) : "memory"); } while (f != val && ++k < (1 << 16));
          }
          tos = f != val;
        }
        reinit(b);
      }
    } else {
      spin(dw > 128 ? dw - 128 : 0);
      for (int k = 0; k < 48; ++k) {
        sink += query(d, 0) + pad[(lane * 32 + k) & (32 * 32 - 1)];
      }
    }
    __syncthreads();
    if (tid == 0) {
      spin(4096);                       // X's arrive has landed, on the old object or the fresh one
      const unsigned fc = query(b, 0);  // the fresh object's phase 0 complete: X landed on it
      // store the answer before the inval, so the check's answer is in hand before the object is replaced
      asm volatile("st.volatile.shared::cta.u32 [%0], %1;" :: "r"(fa + 64u), "r"(fc) : "memory");
      reinit(b);                        // a fresh object for the next trial
      n[row]++; nz[row] += zs; nfc[row] += fc; nto[row] += tos;
      nw[row] += (zs == 1 && fc == 1 && tos == 0);
    }
  }
  if (tid == 0) {
    for (int i = 0; i < NROWS; ++i) {
      atomicAdd(&g_n[i], n[i]); atomicAdd(&g_z[i], nz[i]); atomicAdd(&g_fc[i], nfc[i]);
      atomicAdd(&g_weak[i], nw[i]); atomicAdd(&g_to[i], nto[i]);
    }
  }
  if (sink == 0xFFFFFFFFu) flag[1] = sink;  // keep the flood live
}

int main(int argc, char** argv) {
  int sms = 0;
  cudaDeviceGetAttribute(&sms, cudaDevAttrMultiProcessorCount, 0);
  const char* names[NROWS] = {"R0 relaxed flag, relaxed poll, W re-inits (control)",
                              "R1 st.release.cta flag, ld.acquire.cta poll, W re-inits",
                              "R2 fence.acq_rel.cta + relaxed flag, acquire poll, W re-inits",
                              "R3 W re-inits at its own time (calibration)", "R4 T re-inits right after its query"};
  const int trials = argc > 1 ? atoi(argv[1]) : 100000, launches = argc > 2 ? atoi(argv[2]) : 4;
  const unsigned dmask = argc > 3 ? (unsigned)strtoul(argv[3], 0, 0) : 511u;
  const int lq = argc > 4 ? atoi(argv[4]) : 8;
  printf("SMs %d, CTAs %d, trials per CTA per launch %d (rows interleaved), launches %d, delay mask %u, LQ %d\n",
         sms, sms, trials, launches, dmask, lq);
  unsigned long long T[5][NROWS] = {};
  for (int L = 0; L < launches; ++L) {
    unsigned long long z[NROWS] = {};
    cudaMemcpyToSymbol(g_n, z, sizeof z); cudaMemcpyToSymbol(g_z, z, sizeof z); cudaMemcpyToSymbol(g_fc, z, sizeof z);
    cudaMemcpyToSymbol(g_weak, z, sizeof z); cudaMemcpyToSymbol(g_to, z, sizeof z);
    kern<<<sms, 256>>>(trials, 0x99u + 1013u * L, dmask, lq);
    cudaError_t e = cudaDeviceSynchronize();
    if (e != cudaSuccess) { printf("CUDA_ERROR %s\n", cudaGetErrorString(e)); return 1; }
    unsigned long long a[5][NROWS];
    cudaMemcpyFromSymbol(a[0], g_n, sizeof a[0]); cudaMemcpyFromSymbol(a[1], g_z, sizeof a[1]);
    cudaMemcpyFromSymbol(a[2], g_fc, sizeof a[2]); cudaMemcpyFromSymbol(a[3], g_weak, sizeof a[3]);
    cudaMemcpyFromSymbol(a[4], g_to, sizeof a[4]);
    for (int i = 0; i < NROWS; ++i) {
      printf("launch %d %-62s trials %llu z %llu fresh_complete %llu weak(z=1,fresh) %llu poll_timeouts %llu\n", L,
             names[i], a[0][i], a[1][i], a[2][i], a[3][i], a[4][i]);
      for (int k = 0; k < 5; ++k) T[k][i] += a[k][i];
    }
  }
  for (int i = 0; i < NROWS; ++i)
    printf("TOTAL %-62s trials %llu z %llu fresh_complete %llu weak(z=1,fresh) %llu poll_timeouts %llu\n", names[i],
           T[0][i], T[1][i], T[2][i], T[3][i], T[4][i]);
  return 0;
}
