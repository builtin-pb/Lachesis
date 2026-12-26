// ours fa4-own: T118's kernel (<hw-outputs>/20261103b/T118/test.cu, lb-through-remote-arrive), copied verbatim
// between the markers below, with a C launcher so run.py can launch it through ctypes in the same process as
// FlashAttention-4. Variant 1 (default .release.cta remote arrive after a fresh ld.relaxed.gpu, default .acquire.cta
// wait, then the peer's store) is the general form T116/T118 broke; variant 2 (.release.cluster / .acquire.cluster)
// is its control. Geometry as T118: one two-CTA cluster per SM pair, 4,096 iterations per launch, 8 rotating regions.
// ---- T118 verbatim begin ----
#include <cstdio>
#include <cstdlib>
#include <chrono>
__device__ __forceinline__ unsigned saddr(const void* p) { return (unsigned)__cvta_generic_to_shared(p); }
__device__ __forceinline__ unsigned mapa(unsigned a, unsigned r) { unsigned x; asm volatile("mapa.shared::cluster.u32 %0,%1,%2;" : "=r"(x) : "r"(a), "r"(r)); return x; }
__device__ __forceinline__ unsigned crank() { unsigned r; asm volatile("mov.u32 %0,%%cluster_ctarank;" : "=r"(r)); return r; }

// variant 0: relaxed.cluster remote arrive, relaxed.cluster wait          (mixed byte/object LB; PTX permits)
// variant 1: default (.release.cta) remote arrive, default (.acquire.cta) wait (c70's form; PTX scope excludes the peer, permits)
// variant 2: release.cluster remote arrive, acquire.cluster wait          (PTX forbids: negative control)
// variant 3: plain global LB between the two CTAs, both directions        (T042b case 14: positive control)
// variant 4: relaxed st.shared::cluster flag instead of an arrive         (byte-only signal, for comparison)
// gdata: one region per launch (rotating, so a line was last written several launches ago and is likely out of L2);
// values are unique epochs, so no per-launch clearing is needed.
__global__ void k(int variant, int iters, unsigned skewMask, unsigned long long* cnt, unsigned* gdata, unsigned* scratch, int stress, unsigned epoch) {
  extern __shared__ __align__(8) unsigned long long bars[];  // [0,iters): one count-1 barrier per iteration
  unsigned* misc = (unsigned*)(bars + iters);                 // 0 rendezvous, 2 result slot, 3 stop flag
  unsigned* cells = misc + 4;                                 // [0,iters): plain flag per iteration (variant 4)
  int tid = threadIdx.x, warp = tid >> 5;
  for (int j = tid; j < iters; j += blockDim.x) { asm volatile("mbarrier.init.shared::cta.b64 [%0],1;" :: "r"(saddr(&bars[j])) : "memory"); cells[j] = 0; }
  if (tid < 4) misc[tid] = 0;
  asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  __syncthreads();
  asm volatile("barrier.cluster.arrive.release.aligned; barrier.cluster.wait.acquire.aligned;" ::: "memory");
  unsigned me = crank();
  unsigned long long loc[9] = {0, 0, 0, 0, 0, 0, 0, 0, 0};   // [0..3] outcomes, [4] timeouts, [5] sum of load latency left after the signal (cycles), [6] >1000, [7] >2000, [8] max
  unsigned rng = blockIdx.x * 2654435761u + 7u;
  if (tid == 0) {
    unsigned align0 = mapa(saddr(&misc[0]), 0);
    size_t nl = (size_t)(gridDim.x / 2) * iters;
    for (int i = 0; i < iters; i++) {
      unsigned v;
      asm volatile("atom.relaxed.cluster.shared::cluster.add.u32 %0,[%1],1;" : "=r"(v) : "r"(align0) : "memory");
      do { asm volatile("ld.relaxed.cluster.shared::cluster.u32 %0,[%1];" : "=r"(v) : "r"(align0) : "memory"); } while (v < 2u * (i + 1));
      rng = rng * 1664525u + 1013904223u; long long t0 = clock64(), sk = (rng >> 8) & skewMask; while (clock64() - t0 < sk) {}
      unsigned* g = gdata + ((size_t)(blockIdx.x / 2) * iters + i) * 32;      // fresh 128-byte line per cluster and iteration
      unsigned ep = epoch + (unsigned)i + 1u, r = 0;
      unsigned x = saddr(&bars[i]), c = saddr(&cells[i]);
      if (variant != 3) {
        if (me == 0) {   // loader
          unsigned px = mapa(x, 1), pc = mapa(c, 1);                                // peer addresses first, so the signal follows the load directly
          asm volatile("ld.relaxed.gpu.global.u32 %0,[%1];" : "=r"(v) : "l"(g) : "memory");
          long long ta;
          asm volatile("mov.u64 %0, %%clock64;" : "=l"(ta) :: "memory");
          if (variant == 0) asm volatile("mbarrier.arrive.relaxed.cluster.shared::cluster.b64 _,[%0];" :: "r"(px) : "memory");
          else if (variant == 1) asm volatile("mbarrier.arrive.shared::cluster.b64 _,[%0];" :: "r"(px) : "memory");
          else if (variant == 2) asm volatile("mbarrier.arrive.release.cluster.shared::cluster.b64 _,[%0];" :: "r"(px) : "memory");
          else asm volatile("st.relaxed.cluster.shared::cluster.u32 [%0],1;" :: "r"(pc) : "memory");
          long long tr; unsigned vv;
          asm volatile("mov.u32 %0,%1;" : "=r"(vv) : "r"(v) : "memory");          // waits for the load's value
          asm volatile("mov.u64 %0, %%clock64;" : "=l"(tr) :: "memory");
          unsigned long long left = (unsigned long long)(tr - ta);
          loc[5] += left; if (left > 1000) loc[6]++; if (left > 2000) loc[7]++; if (left > loc[8]) loc[8] = left;
          loc[vv == ep ? 1 : 0]++;
        } else {         // writer: wait for the signal on its own shared memory, then overwrite the loader's word
          unsigned p = 0; long long ts = clock64();
          do {
            if (variant == 4) asm volatile("ld.relaxed.cluster.shared::cta.u32 %0,[%1];" : "=r"(p) : "r"(c) : "memory");
            else if (variant == 0) asm volatile("{.reg .pred q; mbarrier.test_wait.parity.relaxed.cluster.shared::cta.b64 q,[%1],0; selp.u32 %0,1,0,q;}" : "=r"(p) : "r"(x) : "memory");
            else if (variant == 1) asm volatile("{.reg .pred q; mbarrier.test_wait.parity.shared::cta.b64 q,[%1],0; selp.u32 %0,1,0,q;}" : "=r"(p) : "r"(x) : "memory");
            else asm volatile("{.reg .pred q; mbarrier.test_wait.parity.acquire.cluster.shared::cta.b64 q,[%1],0; selp.u32 %0,1,0,q;}" : "=r"(p) : "r"(x) : "memory");
          } while (!p && clock64() - ts < 2000000LL);
          if (p) asm volatile("st.relaxed.gpu.global.u32 [%0],%1;" :: "l"(g), "r"(ep) : "memory"); else loc[4]++;
        }
      } else {           // plain global LB control (T042b case 14)
        unsigned* gx = g;
        unsigned* gy = gdata + (nl + (size_t)(blockIdx.x / 2) * iters + i) * 32;
        if (me == 0) { asm volatile("ld.relaxed.gpu.global.u32 %0,[%1];" : "=r"(v) : "l"(gx) : "memory"); asm volatile("st.relaxed.gpu.global.u32 [%0],%1;" :: "l"(gy), "r"(ep) : "memory"); }
        else { asm volatile("ld.relaxed.gpu.global.u32 %0,[%1];" : "=r"(v) : "l"(gy) : "memory"); asm volatile("st.relaxed.gpu.global.u32 [%0],%1;" :: "l"(gx), "r"(ep) : "memory"); }
        r = (v == ep);
        unsigned slot0 = mapa(saddr(&misc[2]), 0);
        if (me == 1) asm volatile("st.relaxed.cluster.shared::cluster.u32 [%0],%1;" :: "r"(slot0), "r"(r + 2u + 4u * i) : "memory");
        else { unsigned o; long long ts = clock64();
               do { asm volatile("ld.relaxed.cluster.shared::cluster.u32 %0,[%1];" : "=r"(o) : "r"(slot0) : "memory"); } while (((o >> 2) != (unsigned)i || !(o & 2)) && clock64() - ts < 2000000LL);
               if ((o >> 2) == (unsigned)i && (o & 2)) loc[(r & 1) | ((o & 1) << 1)]++; else loc[4]++; }
      }
    }
  }
  if (tid == 0) *(volatile unsigned*)&misc[3] = 1u;          // stop this CTA's flood warps
  else if (stress && warp >= 1) {                              // store flood on unrelated global lines (T042b)
    unsigned a = blockIdx.x * 7919u + tid * 104729u;
    while (!*(volatile unsigned*)&misc[3]) { a = a * 1664525u + 1013904223u;
      asm volatile("st.global.u32 [%0],%1;" :: "l"(scratch + ((a >> 9) & 0x3ffffu)), "r"(a) : "memory"); }
  }
  __syncwarp();
  if (tid == 0) { for (int q = 0; q < 8; q++) if (loc[q]) atomicAdd(&cnt[q], loc[q]); if (loc[8]) atomicMax(&cnt[8], loc[8]); }
  asm volatile("barrier.cluster.arrive.release.aligned; barrier.cluster.wait.acquire.aligned;" ::: "memory");
}

// ---- T118 verbatim end ----

static unsigned long long* g_cnt; static unsigned* g_gdata; static unsigned* g_scratch;
static size_t g_rwords, g_dyn; static int g_blocks; static unsigned g_launch;
static const int g_iters = 4096, g_regions = 8;

extern "C" int t118_init(void) {
  cudaDeviceProp pr; if (cudaGetDeviceProperties(&pr, 0)) return 1;
  g_blocks = (pr.multiProcessorCount / 2) * 2;
  size_t need = (size_t)g_iters * 8 + (4 + (size_t)g_iters) * 4; g_dyn = need > 120 * 1024 ? need : 120 * 1024;
  if (cudaFuncSetAttribute(k, cudaFuncAttributeMaxDynamicSharedMemorySize, (int)g_dyn)) return 2;
  g_rwords = (size_t)g_blocks * g_iters * 32;
  if (cudaMalloc(&g_cnt, 9 * 8) || cudaMalloc(&g_gdata, g_rwords * 4 * g_regions) || cudaMalloc(&g_scratch, (1u << 18) * 4)) return 3;
  if (cudaMemset(g_gdata, 0, g_rwords * 4 * g_regions)) return 4;
  return cudaDeviceSynchronize() ? 5 : 0;
}

// One launch of T118's kernel; out[0] old, out[1] LB(new), out[4] writer timeouts, out[5..8] load-left statistics.
extern "C" int t118_run(int variant, int stress, unsigned skew, unsigned long long* out) {
  if (cudaMemset(g_cnt, 0, 9 * 8)) return 1;
  cudaLaunchConfig_t cfg = {}; cudaLaunchAttribute at[1];
  at[0].id = cudaLaunchAttributeClusterDimension; at[0].val.clusterDim.x = 2; at[0].val.clusterDim.y = 1; at[0].val.clusterDim.z = 1;
  cfg.attrs = at; cfg.numAttrs = 1; cfg.gridDim = dim3(g_blocks); cfg.blockDim = dim3(128); cfg.dynamicSmemBytes = g_dyn;
  cudaError_t e = cudaLaunchKernelEx(&cfg, k, variant, g_iters, skew > 0 ? skew - 1 : 0u, g_cnt,
                                     g_gdata + (size_t)(g_launch % g_regions) * g_rwords, g_scratch, stress, g_launch * (unsigned)g_iters);
  g_launch++;
  if (!e) e = cudaGetLastError();
  if (!e) e = cudaDeviceSynchronize();
  if (e) return 100 + (int)e;
  return cudaMemcpy(out, g_cnt, 9 * 8, cudaMemcpyDeviceToHost) ? 2 : 0;
}

extern "C" int t118_clusters(void) { return g_blocks / 2; }
