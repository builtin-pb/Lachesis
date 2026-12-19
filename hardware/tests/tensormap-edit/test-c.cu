// T1583: fields past the rank. CUTLASS's grouped GEMM copies the 128-byte rank-2 parameter map whole into shared memory
// (8x ld.param.v2.b64 / st.shared.v2.b64), edits it (global_address; global_dim ords 0..4, those past the rank set to 1;
// global_stride ords 0..3, those past the rank set to the shared address of the map), publishes it with the whole-warp
// tensormap.cp_fenceproxy ... release.gpu, acquires it (all lanes) and loads 2-D tiles through it (one lane).
// Is the tile identical to the load through the unedited map, and through a map with only the in-rank edits?
// Rows (one launch each, in this order; every row loads the same three origins):
//   param      the driver's map itself, as the kernel parameter (reference)
//   copy       copied whole, published, no edit
//   inrank     in-rank fields rewritten with their own values
//   newinrank  in-rank fields changed to another tensor (control that edits take effect)
//   past       in-rank fields rewritten with their own values, past-rank fields as CUTLASS sets them (question)
//   newpast    in-rank fields changed, past-rank fields as CUTLASS sets them
// Usage: ./test
#include <cuda.h>
#include <cuda_runtime.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>

#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { \
  printf("CUDA_ERROR line=%d %s (%s)\n", __LINE__, cudaGetErrorString(e_), cudaGetErrorName(e_)); return 1; } } while (0)

enum { BOX = 64, TILE = BOX * BOX * 2, NO = 3 };
enum Mode { PARAM = 0, COPY = 1, INRANK = 2, PAST = 3 };
struct Edit { unsigned long long addr, stride0; unsigned dim0, dim1; int mode; int cx[NO], cy[NO]; };

__global__ void kern(const __grid_constant__ CUtensorMap pmap, Edit e, void *gslot, uint8_t *out, uint8_t *img, unsigned *timeout) {
  __shared__ __align__(128) uint8_t smap[128];
  __shared__ __align__(1024) uint8_t tile[TILE];
  __shared__ __align__(8) unsigned long long bar;
  const unsigned lane = threadIdx.x;
  const unsigned long long g = __cvta_generic_to_global(gslot), s = __cvta_generic_to_shared(smap);
  const unsigned sbar = (unsigned)__cvta_generic_to_shared(&bar), stile = (unsigned)__cvta_generic_to_shared(tile);
  if (lane == 0) {
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;\n fence.mbarrier_init.release.cluster;" :: "r"(sbar) : "memory");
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
                 :: "l"(s), "l"((unsigned long long)&pmap) : "memory");
    if (e.mode >= INRANK)
      asm volatile("tensormap.replace.tile.global_address.shared::cta.b1024.b64 [%0], %1;\n"
                   "tensormap.replace.tile.global_dim.shared::cta.b1024.b32 [%0], 0, %2;\n"
                   "tensormap.replace.tile.global_dim.shared::cta.b1024.b32 [%0], 1, %3;\n"
                   :: "l"(s), "l"(e.addr), "r"(e.dim0), "r"(e.dim1) : "memory");
    if (e.mode == PAST)
      asm volatile("tensormap.replace.tile.global_dim.shared::cta.b1024.b32 [%0], 2, 1;\n"
                   "tensormap.replace.tile.global_dim.shared::cta.b1024.b32 [%0], 3, 1;\n"
                   "tensormap.replace.tile.global_dim.shared::cta.b1024.b32 [%0], 4, 1;\n" :: "l"(s) : "memory");
    if (e.mode >= INRANK)
      asm volatile("tensormap.replace.tile.global_stride.shared::cta.b1024.b64 [%0], 0, %1;\n" :: "l"(s), "l"(e.stride0) : "memory");
    if (e.mode == PAST)
      asm volatile("tensormap.replace.tile.global_stride.shared::cta.b1024.b64 [%0], 1, %0;\n"
                   "tensormap.replace.tile.global_stride.shared::cta.b1024.b64 [%0], 2, %0;\n"
                   "tensormap.replace.tile.global_stride.shared::cta.b1024.b64 [%0], 3, %0;\n" :: "l"(s) : "memory");
  }
  asm volatile("bar.warp.sync -1;" ::: "memory");
  asm volatile("tensormap.cp_fenceproxy.global.shared::cta.tensormap::generic.release.gpu.sync.aligned [%0], [%1], 128;\n"
               "fence.proxy.tensormap::generic.acquire.gpu [%0], 128;" :: "l"(g), "l"(s) : "memory");
  const unsigned long long map = e.mode == PARAM ? (unsigned long long)&pmap : g;
  for (int o = 0; o < NO; o++) {
    if (lane == 0) {
      asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _, [%0], %1;\n"
                   "cp.async.bulk.tensor.2d.shared::cluster.global.mbarrier::complete_tx::bytes [%2], [%3, {%4, %5}], [%0];"
                   :: "r"(sbar), "r"((unsigned)TILE), "r"(stile), "l"(map), "r"(e.cx[o]), "r"(e.cy[o]) : "memory");
      unsigned done = 0; long long t0 = clock64();
      do {
        asm volatile("{ .reg .pred P; mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 P, [%1], %2; selp.u32 %0, 1, 0, P; }"
                     : "=r"(done) : "r"(sbar), "r"((unsigned)(o & 1)) : "memory");
        if (!done && clock64() - t0 > 4000000000ll) { *(volatile unsigned *)timeout = 1; __threadfence_system(); asm volatile("trap;"); }
      } while (!done);
    }
    __syncwarp();
    for (unsigned i = lane; i < TILE / 16; i += 32) ((uint4 *)(out + (size_t)o * TILE))[i] = ((const uint4 *)tile)[i];
    __syncwarp();
    asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
    __syncwarp();
  }
  ((unsigned *)img)[lane] = __ldcg((const unsigned *)gslot + lane);
}

typedef CUresult (*Encode)(CUtensorMap *, CUtensorMapDataType, cuuint32_t, void *, const cuuint64_t *, const cuuint64_t *,
                           const cuuint32_t *, const cuuint32_t *, CUtensorMapInterleave, CUtensorMapSwizzle,
                           CUtensorMapL2promotion, CUtensorMapFloatOOBfill);
static void words(const char *tag, const uint8_t *b) {
  printf("  %s", tag);
  for (int w = 0; w < 32; w++) { uint32_t v; memcpy(&v, b + 4 * w, 4); printf(" %08x", v); }
  printf("\n");
}

int main() {
  cudaDeviceProp p; CK(cudaGetDeviceProperties(&p, 0));
  int drv = 0; cudaDriverGetVersion(&drv);
  printf("device=%s cc=%d.%d driver=%d\n", p.name, p.major, p.minor, drv);
  void *f = nullptr; cudaDriverEntryPointQueryResult qr;
  CK(cudaGetDriverEntryPointByVersion("cuTensorMapEncodeTiled", &f, 12000, cudaEnableDefault, &qr));
  if (!f || qr != cudaDriverEntryPointSuccess) { printf("NO_ENCODER\n"); return 4; }
  Encode enc = (Encode)f;
  // A: 128 x 128 bf16, pitch 256 bytes (the parameter map's tensor). B: 64 x 100 bf16, pitch 128 bytes (another tensor).
  const unsigned AW = 128, AH = 128, BW = 64, BH = 100;
  uint16_t *ha = (uint16_t *)malloc(AW * AH * 2), *hb = (uint16_t *)malloc(BW * BH * 2);
  for (unsigned i = 0; i < AW * AH; i++) ha[i] = (uint16_t)(0x1000u + 7u * i) | 1u;
  for (unsigned i = 0; i < BW * BH; i++) hb[i] = (uint16_t)(0x8000u + 13u * i) | 1u;
  uint16_t *da, *db; void *gslot; uint8_t *dout, *dimg; unsigned *dto;
  CK(cudaMalloc(&da, AW * AH * 2)); CK(cudaMalloc(&db, BW * BH * 2));
  CK(cudaMemcpy(da, ha, AW * AH * 2, cudaMemcpyHostToDevice)); CK(cudaMemcpy(db, hb, BW * BH * 2, cudaMemcpyHostToDevice));
  CK(cudaMalloc(&gslot, 128)); CK(cudaMalloc(&dout, NO * TILE)); CK(cudaMalloc(&dimg, 128)); CK(cudaMalloc(&dto, 4));
  CUtensorMap M; memset(&M, 0, sizeof M);
  cuuint64_t dims[2] = {AW, AH}, strides[1] = {AW * 2};
  cuuint32_t box[2] = {BOX, BOX}, es[2] = {1, 1};
  if (enc(&M, CU_TENSOR_MAP_DATA_TYPE_BFLOAT16, 2, da, dims, strides, box, es, CU_TENSOR_MAP_INTERLEAVE_NONE,
          CU_TENSOR_MAP_SWIZZLE_128B, CU_TENSOR_MAP_L2_PROMOTION_L2_128B, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE) != CUDA_SUCCESS) {
    printf("ENCODE_FAIL\n"); return 3;
  }
  words("param       ", (const uint8_t *)&M);
  struct Row { const char *name; int mode; bool other; } rows[] = {
    {"param", PARAM, false}, {"copy", COPY, false}, {"inrank", INRANK, false}, {"newinrank", INRANK, true},
    {"past", PAST, false}, {"newpast", PAST, true}};
  const int cx[NO] = {0, 64, 0}, cy[NO] = {0, 64, 96};
  static uint8_t res[6][NO * TILE];
  int failed = 0;
  for (int r = 0; r < 6; r++) {
    Edit e; memset(&e, 0, sizeof e);
    e.mode = rows[r].mode;
    if (rows[r].other) { e.addr = (unsigned long long)db; e.dim0 = BW; e.dim1 = BH; e.stride0 = BW * 2; }
    else { e.addr = (unsigned long long)da; e.dim0 = AW; e.dim1 = AH; e.stride0 = AW * 2; }
    for (int o = 0; o < NO; o++) { e.cx[o] = cx[o]; e.cy[o] = cy[o]; }
    CK(cudaMemset(gslot, 0, 128)); CK(cudaMemset(dout, 0xa5, NO * TILE)); CK(cudaMemset(dimg, 0, 128)); CK(cudaMemset(dto, 0, 4));
    printf("row=%s launching\n", rows[r].name); fflush(stdout);
    kern<<<1, 32>>>(M, e, gslot, dout, dimg, dto);
    cudaError_t le = cudaGetLastError(), se = cudaDeviceSynchronize();
    if (le != cudaSuccess || se != cudaSuccess) {
      printf("RESULT row=%s FAULT launch=%s sync=%s\n", rows[r].name, cudaGetErrorName(le), cudaGetErrorName(se)); return 1;
    }
    uint8_t im[128]; unsigned to = 0;
    CK(cudaMemcpy(res[r], dout, NO * TILE, cudaMemcpyDeviceToHost)); CK(cudaMemcpy(im, dimg, 128, cudaMemcpyDeviceToHost));
    CK(cudaMemcpy(&to, dto, 4, cudaMemcpyDeviceToHost));
    if (rows[r].mode != PARAM) words("published   ", im);
    // Expected tiles from the row's tensor (dense box b -> 128-byte swizzle b ^ (((b >> 7) & 7) << 4)).
    unsigned bad = 0, vsparam = 0, vscopy = 0, vsinrank = 0;
    const uint16_t *src = rows[r].other ? hb : ha; unsigned W = rows[r].other ? BW : AW, H = rows[r].other ? BH : AH;
    for (int o = 0; o < NO; o++) for (unsigned y = 0; y < BOX; y++) for (unsigned x = 0; x < BOX; x++) {
      unsigned b = (y * BOX + x) * 2, sw = b ^ (((b >> 7) & 7u) << 4);
      uint16_t got; memcpy(&got, res[r] + (size_t)o * TILE + sw, 2);
      unsigned gx = cx[o] + x, gy = cy[o] + y;
      uint16_t want = (gx < W && gy < H) ? src[gy * W + gx] : 0;
      bad += got != want;
    }
    if (r >= 1) vsparam = memcmp(res[r], res[0], NO * TILE) != 0;
    if (r >= 2) vscopy = memcmp(res[r], res[1], NO * TILE) != 0;
    if (r == 4) vsinrank = memcmp(res[4], res[2], NO * TILE) != 0;
    if (r == 5) vsinrank = memcmp(res[5], res[3], NO * TILE) != 0;
    printf("RESULT row=%s timeout=%u mismatched_vs_expected=%u of %u%s%s%s\n", rows[r].name, to, bad, NO * BOX * BOX,
           r >= 1 ? (vsparam ? " tiles_differ_from_param" : " tiles_identical_to_param") : "",
           r >= 2 ? (vscopy ? " tiles_differ_from_copy" : " tiles_identical_to_copy") : "",
           r == 4 ? (vsinrank ? " tiles_differ_from_inrank" : " tiles_identical_to_inrank")
                  : r == 5 ? (vsinrank ? " tiles_differ_from_newinrank" : " tiles_identical_to_newinrank") : "");
    failed |= bad != 0;
  }
  printf("DONE %s\n", failed ? "SOME_ROW_WRONG" : "ALL_ROWS_AS_EXPECTED");
  return 0;
}
