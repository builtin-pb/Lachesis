// cp-column: which Tensor Memory columns may a tcgen05.cp start at? One process per case, since a fault ends the context.
//   ./test SHAPE G COLUMN    SHAPE 0 .128x256b, 1 .4x256b, 2 .128x128b, 3 .64x128b.warpx2::02_13, 4 ::01_23, 5 .32x128b.warpx4
// A 64-column grant is set to ~0 by tcgen05.st; the copy writes distinct words at column COLUMN of it; every cell is read
// back. `placed` counts cells holding the word the shape puts there (T1572, T1661), `kept` untouched cells still ~0,
// `wrong` the rest. A fault prints CUDA_ERROR and its name.
#include <cuda_runtime.h>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { printf("%s CUDA_ERROR %s\n", tag, cudaGetErrorString(e_)); exit(2); } } while (0)
static char tag[96] = "";
__device__ __forceinline__ uint32_t sa(const void* p) { return (uint32_t)__cvta_generic_to_shared(p); }
template <int G> __device__ __forceinline__ void sync_all() {
  if constexpr (G == 1) __syncthreads();
  else asm volatile("barrier.cluster.arrive.release.aligned;\n\tbarrier.cluster.wait.acquire.aligned;" ::: "memory");
}
#define CP(S) do { if constexpr (G == 1) asm volatile("tcgen05.cp.cta_group::1." S " [%0], %1;" :: "r"(t), "l"(d) : "memory"); \
  else asm volatile("tcgen05.cp.cta_group::2." S " [%0], %1;" :: "r"(t), "l"(d) : "memory"); } while (0)
template <int S, int G> __global__ void probe(uint32_t* out, uint32_t col) {
  __shared__ __align__(1024) uint32_t src[1024];
  __shared__ __align__(8) unsigned long long bar;
  __shared__ uint32_t slot;
  const int tid = threadIdx.x, warp = tid >> 5, lane = tid & 31;
  uint32_t rank = 0;
  if constexpr (G == 2) asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(rank));
  for (int i = tid; i < 1024; i += 128) src[i] = 0x10000u * (rank + 1) + i;
  if (tid == 0) asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(sa(&bar)) : "memory");
  asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
  __syncthreads();
  if (warp == 0) {
    if constexpr (G == 1) asm volatile("tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [%0], 64;\ntcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;" :: "r"(sa(&slot)) : "memory");
    else asm volatile("tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [%0], 64;\ntcgen05.relinquish_alloc_permit.cta_group::2.sync.aligned;" :: "r"(sa(&slot)) : "memory");
  }
  asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
  sync_all<G>();
  asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
  const uint32_t T = slot, me = T + ((uint32_t)(warp * 32) << 16);
  for (int c = 0; c < 64; ++c) asm volatile("tcgen05.st.sync.aligned.32x32b.x1.b32 [%0], {%1};" :: "r"(me + c), "r"(0xFFFFFFFFu) : "memory");
  asm volatile("tcgen05.wait::st.sync.aligned;\ntcgen05.fence::before_thread_sync;" ::: "memory");
  sync_all<G>();
  asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
  if (tid == 0 && rank == 0) {
    // rows 16 bytes apart in 8-row core matrices; the second 16 bytes of a 32-byte row 128 bytes on; 8 rows 256 bytes on
    const uint32_t a = sa(src), t = T + col, sbo = S <= 1 ? 256 : 128;
    const uint64_t d = (uint64_t)((a & 0x3FFFFu) >> 4) | ((uint64_t)(128 >> 4) << 16) | ((uint64_t)(sbo >> 4) << 32) | ((uint64_t)1 << 46);
    if constexpr (S == 0) CP("128x256b");
    if constexpr (S == 1) CP("4x256b");
    if constexpr (S == 2) CP("128x128b");
    if constexpr (S == 3) CP("64x128b.warpx2::02_13");
    if constexpr (S == 4) CP("64x128b.warpx2::01_23");
    if constexpr (S == 5) CP("32x128b.warpx4");
    if constexpr (G == 1) asm volatile("tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [%0];" :: "r"(sa(&bar)) : "memory");
    else asm volatile("tcgen05.commit.cta_group::2.mbarrier::arrive::one.shared::cluster.multicast::cluster.b64 [%0], %1;" :: "r"(sa(&bar)), "h"((unsigned short)3) : "memory");
  }
  uint32_t done = 0;
  while (!done) asm volatile("{ .reg .pred p; mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 p, [%1], 0; selp.u32 %0, 1, 0, p; }" : "=r"(done) : "r"(sa(&bar)) : "memory");
  asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
  for (int c = 0; c < 64; ++c) {
    uint32_t v;
    asm volatile("tcgen05.ld.sync.aligned.32x32b.x1.b32 {%0}, [%1];\ntcgen05.wait::ld.sync.aligned;" : "=r"(v) : "r"(me + c) : "memory");
    out[rank * 8192 + (warp * 32 + lane) * 64 + c] = v;
  }
  asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
  sync_all<G>();
  if (warp == 0) {
    if constexpr (G == 1) asm volatile("tcgen05.dealloc.cta_group::1.sync.aligned.b32 %0, 64;" :: "r"(T) : "memory");
    else asm volatile("tcgen05.dealloc.cta_group::2.sync.aligned.b32 %0, 64;" :: "r"(T) : "memory");
  }
}
template <int S, int G> void launch(uint32_t* d, uint32_t col) {
  if constexpr (G == 1) { probe<S, 1><<<1, 128>>>(d, col); CK(cudaGetLastError()); }
  else {
    cudaLaunchConfig_t lc; memset(&lc, 0, sizeof lc); lc.gridDim = dim3(2); lc.blockDim = dim3(128);
    cudaLaunchAttribute at[1]; at[0].id = cudaLaunchAttributeClusterDimension;
    at[0].val.clusterDim.x = 2; at[0].val.clusterDim.y = 1; at[0].val.clusterDim.z = 1; lc.attrs = at; lc.numAttrs = 1;
    CK(cudaLaunchKernelEx(&lc, probe<S, 2>, d, col));
  }
}
int main(int argc, char** argv) {
  const int S = atoi(argv[1]), G = atoi(argv[2]), col = atoi(argv[3]);
  static const char* sn[6] = {".128x256b", ".4x256b", ".128x128b", ".64x128b.02_13", ".64x128b.01_23", ".32x128b.warpx4"};
  snprintf(tag, sizeof tag, "CASE shape=%s g=%d col=%d", sn[S], G, col);
  uint32_t* d; CK(cudaMalloc(&d, 16384 * 4)); CK(cudaMemset(d, 0, 16384 * 4));
#define L(s) if (S == s) { if (G == 1) launch<s, 1>(d, col); else launch<s, 2>(d, col); }
  L(0) L(1) L(2) L(3) L(4) L(5)
  CK(cudaDeviceSynchronize());
  static uint32_t h[16384], e[16384]; CK(cudaMemcpy(h, d, sizeof h, cudaMemcpyDeviceToHost));
  memset(e, 0xFF, sizeof e);
  const int rows = S == 0 || S == 2 ? 128 : S == 1 ? 4 : S == 5 ? 32 : 64, cols = S <= 1 ? 8 : 4, copies = S == 5 ? 4 : S >= 3 ? 2 : 1, sbo = S <= 1 ? 64 : 32;
  for (int r = 0; r < G; ++r) for (int c = 0; c < copies; ++c) for (int i = 0; i < rows; ++i) for (int j = 0; j < cols; ++j) {
    const int l = S == 1 ? 32 * i : S == 3 ? i + 64 * c : S == 4 ? 64 * (i / 32) + 32 * c + i % 32 : S == 5 ? 32 * c + i : i;
    e[r * 8192 + l * 64 + col + j] = 0x10000u * (r + 1) + (i / 8) * sbo + (j / 4) * 32 + (i % 8) * 4 + j % 4;
  }
  int placed = 0, kept = 0, wrong = 0;
  for (int k = 0; k < G * 8192; ++k) (h[k] != e[k] ? wrong : e[k] == 0xFFFFFFFFu ? kept : placed)++;
  printf("%s placed=%d kept=%d wrong=%d\n", tag, placed, kept, wrong);
  return 0;
}
