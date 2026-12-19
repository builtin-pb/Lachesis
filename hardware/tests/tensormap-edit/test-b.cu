// T1582: after CUTLASS's whole-warp publication of a shared tensor map (lane 0 edits the shared copy, bar.warp.sync,
// all 32 lanes tensormap.cp_fenceproxy ... release.gpu into one global slot), does lane 31, acquiring the slot itself
// and then loading through it with no other synchronization, always read the trial's map?
// One trial warp per CTA (one CTA per SM) runs five rows interleaved, each trial pointing the map at another buffer
// B_j and another row count H (both differ from the previous trial's), then loading a 4x32 u32 box at (0, 0):
//   A  lane 31 acquires the slot and loads (question)
//   B  lane 0 acquires and loads (control)
//   C  lane 31 loads with no acquire (calibration: the old map stays cached)
//   D  lane 31 acquires before the copy, loads after it (calibration: the copy's writes against the load's map read)
//   E  all lanes acquire, lane 0 loads (CUTLASS's and T715's shape)
// In every row the loading lane first arms the barrier and prefetches the slot (the old map) before lane 0's edit
// (T976's lever).
// Optional flood warps stream global stores during the trials.
// Usage: ./test ITERS LAUNCHES FLOODWARPS DELAYMASK
#include <cuda.h>
#include <cuda_runtime.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>

#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { \
  printf("CUDA_ERROR line=%d %s\n", __LINE__, cudaGetErrorString(e_)); return 1; } } while (0)

enum { NB = 4, COLS = 4, BUFROWS = 32, BOXR = 32, TILE = COLS * BOXR * 4, NROW = 5, SLOT_STRIDE = 1024 };
static const char *ROWNAME[NROW] = {"A lane31 acquires, lane31 loads (question)", "B lane0 acquires, lane0 loads (control)",
                                    "C lane31 loads, no acquire (calibration)", "D lane31 acquires before the copy (calibration)",
                                    "E all lanes acquire, lane0 loads (CUTLASS shape)"};

struct Bufs { unsigned long long b[NB]; };
struct Counts { unsigned long long trials[NROW], ok[NROW], stale_addr[NROW], stale_dim[NROW], stale_both[NROW], other[NROW]; unsigned long long slow; };

__device__ __forceinline__ unsigned long long clk() { unsigned long long c; asm volatile("mov.u64 %0, %%clock64;" : "=l"(c)); return c; }
__device__ __forceinline__ unsigned xs(unsigned long long &x) { x ^= x << 13; x ^= x >> 7; x ^= x << 17; return (unsigned)(x >> 24); }

template <int ROW>
__device__ __forceinline__ void trial(unsigned lane, unsigned long long g, unsigned long long smap, unsigned sbar, unsigned stile,
                                      const unsigned *tile, unsigned &phase, unsigned long long gaddr, unsigned h, unsigned delay,
                                      unsigned jnew, unsigned hnew, unsigned jold, unsigned hold, unsigned long long *cnt) {
  constexpr unsigned L = (ROW == 1 || ROW == 4) ? 0 : 31;
  { unsigned long long t0 = clk(); while (clk() - t0 < delay) { } }
  // The loading lane arms the barrier first (an arrive after the copy would wait for the copy's stores: its release),
  // then prefetches the slot: the old map, cached.
  if (lane == L) asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _, [%0], %1;\n prefetch.tensormap [%2];"
                              :: "r"(sbar), "r"((unsigned)TILE), "l"(g) : "memory");
  if (lane == 0) {  // CUTLASS: the elected lane edits the shared map (dims past rank 1, strides past rank garbage)
    asm volatile("tensormap.replace.tile.global_address.shared::cta.b1024.b64 [%0], %1;\n"
                 "tensormap.replace.tile.global_dim.shared::cta.b1024.b32 [%0], 0, %2;\n"
                 "tensormap.replace.tile.global_dim.shared::cta.b1024.b32 [%0], 1, %3;\n"
                 "tensormap.replace.tile.global_dim.shared::cta.b1024.b32 [%0], 2, 1;\n"
                 "tensormap.replace.tile.global_dim.shared::cta.b1024.b32 [%0], 3, 1;\n"
                 "tensormap.replace.tile.global_dim.shared::cta.b1024.b32 [%0], 4, 1;\n"
                 "tensormap.replace.tile.global_stride.shared::cta.b1024.b64 [%0], 0, %4;\n"
                 "tensormap.replace.tile.global_stride.shared::cta.b1024.b64 [%0], 1, %0;\n"
                 "tensormap.replace.tile.global_stride.shared::cta.b1024.b64 [%0], 2, %0;\n"
                 "tensormap.replace.tile.global_stride.shared::cta.b1024.b64 [%0], 3, %0;\n"
                 :: "l"(smap), "l"(gaddr), "r"((unsigned)COLS), "r"(h), "l"((unsigned long long)COLS * 4) : "memory");
  }
  asm volatile("bar.warp.sync -1;" ::: "memory");
  if (ROW == 3 && lane == L) asm volatile("fence.proxy.tensormap::generic.acquire.gpu [%0], 128;" :: "l"(g) : "memory");
  asm volatile("tensormap.cp_fenceproxy.global.shared::cta.tensormap::generic.release.gpu.sync.aligned [%0], [%1], 128;"
               :: "l"(g), "l"(smap) : "memory");
  if (ROW == 4) asm volatile("fence.proxy.tensormap::generic.acquire.gpu [%0], 128;" :: "l"(g) : "memory");
  if (lane == L) {
    if (ROW == 0 || ROW == 1)
      asm volatile("fence.proxy.tensormap::generic.acquire.gpu [%0], 128;" :: "l"(g) : "memory");
    asm volatile("cp.async.bulk.tensor.2d.shared::cluster.global.mbarrier::complete_tx::bytes [%1], [%2, {%3, %3}], [%0];"
                 :: "r"(sbar), "r"(stile), "l"(g), "r"(0) : "memory");
    unsigned done = 0;
    do {
      asm volatile("{ .reg .pred P; mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 P, [%1], %2; selp.u32 %0, 1, 0, P; }"
                   : "=r"(done) : "r"(sbar), "r"(phase) : "memory");
    } while (!done);
  }
  phase ^= 1;
  __syncwarp();
  // Row r of the box (lane r): buffer j's word is (j+1)<<24 | r<<8 when r < H, zero fill past H.
  unsigned v = tile[lane * COLS];
  unsigned nz = __ballot_sync(~0u, v != 0);
  unsigned hseen = __popc(nz);
  unsigned tag = __shfl_sync(~0u, v, 0) >> 24;
  bool rowsok = __all_sync(~0u, lane < hseen ? (v & 0xffffffu) == (lane << 8) && (v >> 24) == tag : v == 0);
  if (lane == 0) {
    cnt[0]++;
    bool addr_new = rowsok && tag == jnew + 1, addr_old = rowsok && tag == jold + 1;
    bool dim_new = hseen == hnew, dim_old = hseen == hold;
    if (addr_new && dim_new) cnt[1]++;
    else if (addr_old && dim_new) cnt[2]++;
    else if (addr_new && dim_old) cnt[3]++;
    else if (addr_old && dim_old) cnt[4]++;
    else cnt[5]++;
  }
  asm volatile("fence.proxy.async.shared::cta;" ::: "memory");  // these generic reads before the next copy's writes
  __syncwarp();
}

__global__ void kern(const __grid_constant__ CUtensorMap pmap, Bufs bufs, uint8_t *slots, int iters, unsigned dmask,
                     unsigned long long seed, Counts *out, uint4 *flood, unsigned floodwords) {
  __shared__ __align__(128) uint8_t smap[128];
  __shared__ __align__(1024) unsigned tile[TILE / 4];
  __shared__ __align__(8) unsigned long long bar;
  __shared__ volatile unsigned stop;
  const unsigned lane = threadIdx.x & 31, warp = threadIdx.x >> 5;
  if (threadIdx.x == 0) stop = 0;
  __syncthreads();
  if (warp > 0) {  // flood: stream 16-byte global stores over this warp's region until the trial warp ends
    uint4 *f = flood + ((size_t)blockIdx.x * (blockDim.x / 32 - 1) + (warp - 1)) * floodwords;
    unsigned i = lane, k = 0;
    while (!stop) {
      for (int r = 0; r < 16; r++) { f[i] = make_uint4(k, i, warp, blockIdx.x); i += 32; if (i >= floodwords) i = lane; }
      k++;
    }
    return;
  }
  const unsigned long long g = __cvta_generic_to_global(slots + (size_t)blockIdx.x * SLOT_STRIDE);
  const unsigned long long smap_a = __cvta_generic_to_shared(smap);
  const unsigned sbar = (unsigned)__cvta_generic_to_shared(&bar), stile = (unsigned)__cvta_generic_to_shared(tile);
  if (lane == 0) {  // CUTLASS: the elected lane copies the 128-byte parameter map into shared memory
    asm volatile("{ .reg .b64 p, a0, a1;\n"
                 "cvta.to.param.u64 p, %1;\n"
                 "ld.param.v2.b64 {a0, a1}, [p];     st.shared.v2.b64 [%0], {a0, a1};\n"
                 "ld.param.v2.b64 {a0, a1}, [p+16];  st.shared.v2.b64 [%0+16], {a0, a1};\n"
                 "ld.param.v2.b64 {a0, a1}, [p+32];  st.shared.v2.b64 [%0+32], {a0, a1};\n"
                 "ld.param.v2.b64 {a0, a1}, [p+48];  st.shared.v2.b64 [%0+48], {a0, a1};\n"
                 "ld.param.v2.b64 {a0, a1}, [p+64];  st.shared.v2.b64 [%0+64], {a0, a1};\n"
                 "ld.param.v2.b64 {a0, a1}, [p+80];  st.shared.v2.b64 [%0+80], {a0, a1};\n"
                 "ld.param.v2.b64 {a0, a1}, [p+96];  st.shared.v2.b64 [%0+96], {a0, a1};\n"
                 "ld.param.v2.b64 {a0, a1}, [p+112]; st.shared.v2.b64 [%0+112], {a0, a1}; }\n"
                 :: "l"(smap_a), "l"((unsigned long long)&pmap) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;\n fence.mbarrier_init.release.cluster;" :: "r"(sbar) : "memory");
  }
  __syncwarp();
  // Publish buffer 0 with H = 32 first, so the slot holds a valid map before any trial prefetches it.
  asm volatile("tensormap.cp_fenceproxy.global.shared::cta.tensormap::generic.release.gpu.sync.aligned [%0], [%1], 128;\n"
               "fence.proxy.tensormap::generic.acquire.gpu [%0], 128;" :: "l"(g), "l"(smap_a) : "memory");
  __syncwarp();
  unsigned long long x = seed ^ (0x9E3779B97F4A7C15ull * (blockIdx.x + 1));
  unsigned jold = 0, hold = 32, phase = 0;
  unsigned long long c[NROW][6];
  for (int r = 0; r < NROW; r++) for (int k = 0; k < 6; k++) c[r][k] = 0;
#define STEP(R) { unsigned jn = (jold + 1 + xs(x) % (NB - 1)) % NB, hn = 8 * (1 + ((hold / 8 - 1 + 1 + xs(x) % 3) % 4)); \
                  trial<R>(lane, g, smap_a, sbar, stile, tile, phase, bufs.b[jn], hn, xs(x) & dmask, jn, hn, jold, hold, c[R]); \
                  jold = jn; hold = hn; }
#pragma unroll 1
  for (int i = 0; i < iters; i++) { STEP(0) STEP(1) STEP(2) STEP(3) STEP(4) }
  if (lane == 0) {
    stop = 1;
    for (int r = 0; r < NROW; r++) {
      atomicAdd(&out->trials[r], c[r][0]); atomicAdd(&out->ok[r], c[r][1]); atomicAdd(&out->stale_addr[r], c[r][2]);
      atomicAdd(&out->stale_dim[r], c[r][3]); atomicAdd(&out->stale_both[r], c[r][4]); atomicAdd(&out->other[r], c[r][5]);
    }
  }
}

typedef CUresult (*Encode)(CUtensorMap *, CUtensorMapDataType, cuuint32_t, void *, const cuuint64_t *, const cuuint64_t *,
                           const cuuint32_t *, const cuuint32_t *, CUtensorMapInterleave, CUtensorMapSwizzle,
                           CUtensorMapL2promotion, CUtensorMapFloatOOBfill);

int main(int argc, char **argv) {
  int iters = argc > 1 ? atoi(argv[1]) : 2000, launches = argc > 2 ? atoi(argv[2]) : 4;
  int fw = argc > 3 ? atoi(argv[3]) : 0; unsigned dmask = argc > 4 ? (unsigned)strtoul(argv[4], 0, 0) : 0;
  cudaDeviceProp p; CK(cudaGetDeviceProperties(&p, 0));
  int drv = 0; cudaDriverGetVersion(&drv);
  printf("device=%s cc=%d.%d sms=%d driver=%d iters=%d launches=%d floodwarps=%d delaymask=%u\n", p.name, p.major, p.minor,
         p.multiProcessorCount, drv, iters, launches, fw, dmask);
  void *f = nullptr; cudaDriverEntryPointQueryResult qr;
  CK(cudaGetDriverEntryPointByVersion("cuTensorMapEncodeTiled", &f, 12000, cudaEnableDefault, &qr));
  if (!f || qr != cudaDriverEntryPointSuccess) { printf("NO_ENCODER\n"); return 4; }
  Encode enc = (Encode)f;
  // NB buffers of COLS x BUFROWS u32, each in its own allocation, word (j+1)<<24 | r<<8 | c.
  Bufs bufs; unsigned *b[NB];
  for (int j = 0; j < NB; j++) {
    unsigned h[COLS * BUFROWS];
    for (int r = 0; r < BUFROWS; r++) for (int cc = 0; cc < COLS; cc++) h[r * COLS + cc] = ((unsigned)(j + 1) << 24) | (r << 8) | cc;
    CK(cudaMalloc(&b[j], sizeof h)); CK(cudaMemcpy(b[j], h, sizeof h, cudaMemcpyHostToDevice));
    bufs.b[j] = (unsigned long long)b[j];
  }
  CUtensorMap M; memset(&M, 0, sizeof M);
  cuuint64_t dims[2] = {COLS, BUFROWS}, strides[1] = {COLS * 4};
  cuuint32_t box[2] = {COLS, BOXR}, es[2] = {1, 1};
  if (enc(&M, CU_TENSOR_MAP_DATA_TYPE_UINT32, 2, b[0], dims, strides, box, es, CU_TENSOR_MAP_INTERLEAVE_NONE,
          CU_TENSOR_MAP_SWIZZLE_NONE, CU_TENSOR_MAP_L2_PROMOTION_L2_128B, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE) != CUDA_SUCCESS) {
    printf("ENCODE_FAIL\n"); return 3;
  }
  printf("buffers:"); for (int j = 0; j < NB; j++) printf(" %p", (void *)b[j]); printf("\n");
  const int G = p.multiProcessorCount;
  uint8_t *slots; Counts *dc; uint4 *flood = nullptr; const unsigned FW = 65536;  // 1 MiB per flood warp
  CK(cudaMalloc(&slots, (size_t)G * SLOT_STRIDE)); CK(cudaMemset(slots, 0, (size_t)G * SLOT_STRIDE));
  CK(cudaMalloc(&dc, sizeof(Counts)));
  if (fw > 0) CK(cudaMalloc(&flood, (size_t)G * fw * FW * sizeof(uint4)));
  Counts tot; memset(&tot, 0, sizeof tot);
  for (int l = 0; l < launches; l++) {
    CK(cudaMemset(dc, 0, sizeof(Counts)));
    kern<<<G, 32 * (1 + fw)>>>(M, bufs, slots, iters, dmask, 0x243F6A8885A308D3ull + 7919ull * l + 104729ull * fw, dc, flood, FW);
    CK(cudaGetLastError()); CK(cudaDeviceSynchronize());
    Counts c; CK(cudaMemcpy(&c, dc, sizeof c, cudaMemcpyDeviceToHost));
    printf("launch %d:", l);
    for (int r = 0; r < NROW; r++) {
      printf(" %c %llu/%llu/%llu/%llu/%llu", 'A' + r, c.ok[r], c.stale_addr[r], c.stale_dim[r], c.stale_both[r], c.other[r]);
      tot.trials[r] += c.trials[r]; tot.ok[r] += c.ok[r]; tot.stale_addr[r] += c.stale_addr[r];
      tot.stale_dim[r] += c.stale_dim[r]; tot.stale_both[r] += c.stale_both[r]; tot.other[r] += c.other[r];
    }
    printf("   (ok/stale-address/stale-dim/stale-both/other)\n");
  }
  for (int r = 0; r < NROW; r++)
    printf("TOTAL %-50s trials=%llu current=%llu stale_address=%llu stale_dim=%llu stale_both=%llu other=%llu\n", ROWNAME[r],
           tot.trials[r], tot.ok[r], tot.stale_addr[r], tot.stale_dim[r], tot.stale_both[r], tot.other[r]);
  return 0;
}
