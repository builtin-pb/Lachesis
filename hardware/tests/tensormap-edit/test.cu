// T1581: FA4's partial copy of a tensor map. One warp copies only the first 64 bytes of a driver-encoded
// `__grid_constant__` map (4x ld.param.v2.b64, 2x st.global.v4.b64) into a 128-byte global slot whose upper 64 bytes
// the host filled beforehand (the row), then per sequence applies FA4's edits to the slot
// (tensormap.replace.tile.{global_address, global_dim 0..4, global_stride 0..3}.global), releases
// (fence.proxy.tensormap::generic.release.gpu, all lanes), acquires ([slot], 128) and prefetches the slot, and
// loads 64x64 bf16 tiles (box depth 1) through it. Does the load read the upper 64 bytes?
// Usage: ./test ROW   with ROW = whole | zeros | other | ff | random   (one row per process; a fault is a result).
// Build: nvcc -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a test.cu -o test
#include <cuda.h>
#include <cuda_runtime.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>

#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { \
  printf("CUDA_ERROR line=%d %s (%s)\n", __LINE__, cudaGetErrorString(e_), cudaGetErrorName(e_)); return e_; } } while (0)

enum { NSEQ = 4, NLOAD = 2, BOXX = 64, BOXY = 64, TILE = BOXX * BOXY * 2, HEADDIM = 64 };

struct Seq { unsigned long long base; unsigned dim1, dim2; unsigned long long stride0, stride1; int y[NLOAD]; int h[NLOAD]; };
struct Args { Seq s[NSEQ]; };
// Progress in mapped host memory, readable after the context is lost.
struct Status { volatile unsigned stage, seq, load, timeout; };

__device__ __forceinline__ unsigned elect() {
  unsigned p;
  asm volatile("{ .reg .pred P; .reg .b32 r; elect.sync r|P, -1; selp.u32 %0, 1, 0, P; }" : "=r"(p));
  return p;
}
__device__ __forceinline__ void mark(Status *st, unsigned stage, unsigned s, unsigned l) {
  st->stage = stage; st->seq = s; st->load = l; __threadfence_system();
}

__global__ void fa4(const __grid_constant__ CUtensorMap pmap, Args a, void *slotp, uint8_t *out, uint8_t *img, Status *st) {
  __shared__ __align__(1024) uint8_t tile[TILE];
  __shared__ __align__(8) unsigned long long bar;
  const unsigned lane = threadIdx.x;
  const unsigned long long slot = __cvta_generic_to_global(slotp);
  const unsigned sbar = (unsigned)__cvta_generic_to_shared(&bar), stile = (unsigned)__cvta_generic_to_shared(tile);
  if (lane == 0) {
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;\n fence.mbarrier_init.release.cluster;" :: "r"(sbar) : "memory");
    mark(st, 1, 0, 0);
  }
  // FA4: the elected lane copies the first 64 bytes of the parameter map into the slot.
  if (elect()) {
    asm volatile("{ .reg .b64 p, a0, a1, a2, a3, a4, a5, a6, a7;\n"
                 "cvta.to.param.u64 p, %1;\n"
                 "ld.param.v2.b64 {a0, a1}, [p];\n"
                 "ld.param.v2.b64 {a2, a3}, [p+16];\n"
                 "ld.param.v2.b64 {a4, a5}, [p+32];\n"
                 "ld.param.v2.b64 {a6, a7}, [p+48];\n"
                 "st.global.v4.b64 [%0], {a0, a1, a2, a3};\n"
                 "st.global.v4.b64 [%0+32], {a4, a5, a6, a7}; }\n"
                 :: "l"(slot), "l"((unsigned long long)&pmap) : "memory");
  }
  asm volatile("bar.warp.sync -1;\n fence.acq_rel.cta;" ::: "memory");
  unsigned phase = 0;
  for (int s = 0; s < NSEQ; s++) {
    const Seq q = a.s[s];
    if (elect()) asm volatile("cp.async.bulk.commit_group;\n cp.async.bulk.wait_group.read 0;" ::: "memory");
    asm volatile("bar.warp.sync -1;" ::: "memory");
    if (elect()) {  // FA4's edits, in its order (vllm-fa4-mla-ctx-split-fwd.ptx, the varlen K/V map)
      asm volatile("tensormap.replace.tile.global_address.global.b1024.b64 [%0], %1;\n"
                   "tensormap.replace.tile.global_dim.global.b1024.b32 [%0], 0, %2;\n"
                   "tensormap.replace.tile.global_dim.global.b1024.b32 [%0], 1, %3;\n"
                   "tensormap.replace.tile.global_stride.global.b1024.b64 [%0], 0, %4;\n"
                   "tensormap.replace.tile.global_dim.global.b1024.b32 [%0], 2, %5;\n"
                   "tensormap.replace.tile.global_stride.global.b1024.b64 [%0], 1, %6;\n"
                   "tensormap.replace.tile.global_dim.global.b1024.b32 [%0], 3, %7;\n"
                   "tensormap.replace.tile.global_stride.global.b1024.b64 [%0], 2, %8;\n"
                   "tensormap.replace.tile.global_dim.global.b1024.b32 [%0], 4, %7;\n"
                   "tensormap.replace.tile.global_stride.global.b1024.b64 [%0], 3, %8;\n"
                   :: "l"(slot), "l"(q.base), "r"((unsigned)HEADDIM), "r"(q.dim1 > 1 ? q.dim1 : 1u), "l"(q.stride0),
                      "r"(q.dim2), "l"(q.stride1), "r"(1u), "l"(0ull) : "memory");
    }
    asm volatile("bar.warp.sync -1;\n fence.proxy.tensormap::generic.release.gpu;" ::: "memory");
    asm volatile("fence.proxy.tensormap::generic.acquire.gpu [%0], 128;\n prefetch.tensormap [%0];" :: "l"(slot) : "memory");
    for (int l = 0; l < NLOAD; l++) {
      if (lane == 0) {
        mark(st, 2, s, l);
        asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _, [%0], %1;\n"
                     "cp.async.bulk.tensor.3d.shared::cta.global.tile.mbarrier::complete_tx::bytes [%2], [%3, {%4, %5, %6}], [%0];"
                     :: "r"(sbar), "r"((unsigned)TILE), "r"(stile), "l"(slot), "r"(0), "r"(q.y[l]), "r"(q.h[l]) : "memory");
        unsigned done = 0;
        long long t0 = clock64();
        do {
          asm volatile("{ .reg .pred P; mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 P, [%1], %2; selp.u32 %0, 1, 0, P; }"
                       : "=r"(done) : "r"(sbar), "r"(phase) : "memory");
          if (!done && clock64() - t0 > 4000000000ll) {  // about 2 s: the copy never completed its credit
            st->timeout = 1; mark(st, 3, s, l);
            asm volatile("trap;");                         // a pending copy must not outlive the CTA
          }
        } while (!done);
        mark(st, 4, s, l);
      }
      phase ^= 1;
      __syncwarp();
      uint8_t *o = out + (size_t)(s * NLOAD + l) * TILE;
      for (unsigned i = lane; i < TILE / 16; i += 32) ((uint4 *)o)[i] = ((const uint4 *)tile)[i];
      __syncwarp();
      asm volatile("fence.proxy.async.shared::cta;" ::: "memory");  // these generic reads before the next copy's writes
      __syncwarp();
    }
  }
  // The slot as it ended: its upper half is never written by the kernel.
  ((unsigned *)img)[lane] = __ldcg((const unsigned *)slotp + lane);
  if (lane == 0) mark(st, 5, NSEQ, 0);
}

typedef CUresult (*Encode)(CUtensorMap *, CUtensorMapDataType, cuuint32_t, void *, const cuuint64_t *, const cuuint64_t *,
                           const cuuint32_t *, const cuuint32_t *, CUtensorMapInterleave, CUtensorMapSwizzle,
                           CUtensorMapL2promotion, CUtensorMapFloatOOBfill);

static void words(const char *tag, const uint8_t *b) {
  printf("  %s", tag);
  for (int w = 0; w < 32; w++) { uint32_t v; memcpy(&v, b + 4 * w, 4); printf(" %08x", v); }
  printf("\n");
}
static uint16_t val(int buf, int h, int y, int x) {  // nonzero, distinct per buffer/head/row/column within 16 bits mostly
  uint32_t v = (uint32_t)buf * 0x9E3779B1u ^ (uint32_t)h * 0x85EBCA77u ^ (uint32_t)y * 0xC2B2AE3Du ^ (uint32_t)x * 0x27D4EB2Fu;
  v ^= v >> 15; v *= 0x2C1B3C6Du; v ^= v >> 12;
  return (uint16_t)(v | 1u);
}

int main(int argc, char **argv) {
  const char *row = argc > 1 ? argv[1] : "whole";
  int rid = !strcmp(row, "whole") ? 0 : !strcmp(row, "zeros") ? 1 : !strcmp(row, "other") ? 2 : !strcmp(row, "ff") ? 3
          : !strcmp(row, "random") ? 4 : -1;
  if (rid < 0) { printf("usage: test whole|zeros|other|ff|random\n"); return 2; }
  cudaDeviceProp p; CK(cudaGetDeviceProperties(&p, 0));
  int drv = 0, rt = 0; cudaDriverGetVersion(&drv); cudaRuntimeGetVersion(&rt);
  printf("device=%s cc=%d.%d driver=%d runtime=%d row=%s\n", p.name, p.major, p.minor, drv, rt, row);
  void *f = nullptr; cudaDriverEntryPointQueryResult qr;
  CK(cudaGetDriverEntryPointByVersion("cuTensorMapEncodeTiled", &f, 12000, cudaEnableDefault, &qr));
  if (!f || qr != cudaDriverEntryPointSuccess) { printf("NO_ENCODER\n"); return 4; }
  Encode enc = (Encode)f;

  // The parameter map: rank 3 bf16 (headdim 64, 256 rows, 4 heads), box 64x64x1, 128-byte swizzle, L2 128B (CuTe's default).
  const int P_ROWS = 256, P_HEADS = 4;
  const int SEQ_ROWS[NSEQ] = {256, 200, 130, 72}, SEQ_HEADS = 2;
  uint16_t *pbuf, *sbuf[NSEQ];
  size_t pbytes = (size_t)HEADDIM * P_ROWS * P_HEADS * 2;
  CK(cudaMalloc(&pbuf, pbytes));
  {
    uint16_t *h = (uint16_t *)malloc(pbytes);
    for (int hh = 0; hh < P_HEADS; hh++) for (int y = 0; y < P_ROWS; y++) for (int x = 0; x < HEADDIM; x++)
      h[((size_t)hh * P_ROWS + y) * HEADDIM + x] = val(99, hh, y, x);
    CK(cudaMemcpy(pbuf, h, pbytes, cudaMemcpyHostToDevice)); free(h);
  }
  uint16_t *host[NSEQ];
  for (int s = 0; s < NSEQ; s++) {
    size_t b = (size_t)HEADDIM * SEQ_ROWS[s] * SEQ_HEADS * 2;
    CK(cudaMalloc(&sbuf[s], b));
    host[s] = (uint16_t *)malloc(b);
    for (int hh = 0; hh < SEQ_HEADS; hh++) for (int y = 0; y < SEQ_ROWS[s]; y++) for (int x = 0; x < HEADDIM; x++)
      host[s][((size_t)hh * SEQ_ROWS[s] + y) * HEADDIM + x] = val(s, hh, y, x);
    CK(cudaMemcpy(sbuf[s], host[s], b, cudaMemcpyHostToDevice));
  }
  CUtensorMap M; memset(&M, 0, sizeof M);
  {
    cuuint64_t dims[3] = {HEADDIM, (cuuint64_t)P_ROWS, (cuuint64_t)P_HEADS};
    cuuint64_t strides[2] = {HEADDIM * 2, (cuuint64_t)HEADDIM * 2 * P_ROWS};
    cuuint32_t box[3] = {BOXX, BOXY, 1}, es[3] = {1, 1, 1};
    CUresult e = enc(&M, CU_TENSOR_MAP_DATA_TYPE_BFLOAT16, 3, pbuf, dims, strides, box, es, CU_TENSOR_MAP_INTERLEAVE_NONE,
                     CU_TENSOR_MAP_SWIZZLE_128B, CU_TENSOR_MAP_L2_PROMOTION_L2_128B, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE);
    if (e != CUDA_SUCCESS) { printf("ENCODE_FAIL M %d\n", (int)e); return 3; }
  }
  // Another driver map: rank 2 f32, box 32x8, no swizzle, no L2 promotion (its upper half for the `other` row).
  CUtensorMap M2; memset(&M2, 0, sizeof M2);
  {
    cuuint64_t dims[2] = {32, 16}, strides[1] = {128};
    cuuint32_t box[2] = {32, 8}, es[2] = {1, 1};
    CUresult e = enc(&M2, CU_TENSOR_MAP_DATA_TYPE_FLOAT32, 2, pbuf, dims, strides, box, es, CU_TENSOR_MAP_INTERLEAVE_NONE,
                     CU_TENSOR_MAP_SWIZZLE_NONE, CU_TENSOR_MAP_L2_PROMOTION_NONE, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE);
    if (e != CUDA_SUCCESS) { printf("ENCODE_FAIL M2 %d\n", (int)e); return 3; }
  }
  words("param_map   ", (const uint8_t *)&M);
  words("other_map   ", (const uint8_t *)&M2);

  uint8_t upper[64];
  if (rid == 0) memcpy(upper, (const uint8_t *)&M + 64, 64);
  else if (rid == 1) memset(upper, 0, 64);
  else if (rid == 2) memcpy(upper, (const uint8_t *)&M2 + 64, 64);
  else if (rid == 3) memset(upper, 0xff, 64);
  else { uint64_t x = 0x243F6A8885A308D3ull; for (int i = 0; i < 64; i++) { x ^= x << 13; x ^= x >> 7; x ^= x << 17; upper[i] = (uint8_t)(x >> 24); } }

  void *slot; uint8_t *dout, *dimg; Status *st, *dst;
  CK(cudaMalloc(&slot, 128));                     // a fresh allocation, as the workspace slot
  CK(cudaMemset(slot, 0, 128));
  CK(cudaMemcpy((uint8_t *)slot + 64, upper, 64, cudaMemcpyHostToDevice));
  {
    uint8_t pre[128]; CK(cudaMemcpy(pre, slot, 128, cudaMemcpyDeviceToHost)); words("slot_before ", pre);
  }
  CK(cudaMalloc(&dout, (size_t)NSEQ * NLOAD * TILE)); CK(cudaMemset(dout, 0xa5, (size_t)NSEQ * NLOAD * TILE));
  CK(cudaMalloc(&dimg, 128)); CK(cudaMemset(dimg, 0, 128));
  CK(cudaHostAlloc(&st, sizeof(Status), cudaHostAllocMapped)); memset((void *)st, 0, sizeof(Status));
  CK(cudaHostGetDevicePointer(&dst, st, 0));

  Args a; memset(&a, 0, sizeof a);
  for (int s = 0; s < NSEQ; s++) {
    a.s[s].base = (unsigned long long)sbuf[s]; a.s[s].dim1 = SEQ_ROWS[s]; a.s[s].dim2 = SEQ_HEADS;
    a.s[s].stride0 = HEADDIM * 2; a.s[s].stride1 = (unsigned long long)HEADDIM * 2 * SEQ_ROWS[s];
    a.s[s].y[0] = 0; a.s[s].h[0] = s % SEQ_HEADS;                       // in bounds
    a.s[s].y[1] = SEQ_ROWS[s] - 32; a.s[s].h[1] = (s + 1) % SEQ_HEADS;  // rows past dim1 zero-filled
  }
  printf("launching\n"); fflush(stdout);
  fa4<<<1, 32>>>(M, a, slot, dout, dimg, dst);
  cudaError_t le = cudaGetLastError(), se = cudaDeviceSynchronize();
  printf("launch=%s sync=%s (%s) status: stage=%u seq=%u load=%u timeout=%u\n", cudaGetErrorString(le), cudaGetErrorString(se),
         cudaGetErrorName(se), st->stage, st->seq, st->load, st->timeout);
  if (le != cudaSuccess || se != cudaSuccess) { printf("RESULT row=%s FAULT %s\n", row, cudaGetErrorName(se != cudaSuccess ? se : le)); return 1; }
  static uint8_t o[NSEQ * NLOAD * TILE]; uint8_t im[128];
  CK(cudaMemcpy(o, dout, sizeof o, cudaMemcpyDeviceToHost)); CK(cudaMemcpy(im, dimg, 128, cudaMemcpyDeviceToHost));
  words("slot_after  ", im);
  unsigned total_bad = 0;
  for (int s = 0; s < NSEQ; s++) for (int l = 0; l < NLOAD; l++) {
    const uint8_t *t = o + (size_t)(s * NLOAD + l) * TILE;
    int y0 = a.s[s].y[l], hh = a.s[s].h[l];
    unsigned bad = 0, zero = 0, sentinel = 0, paramdata = 0, inb = 0, oob = 0;
    for (int r = 0; r < BOXY; r++) for (int x = 0; x < BOXX; x++) {
      unsigned b = (unsigned)(r * BOXX + x) * 2, sw = b ^ (((b >> 7) & 7u) << 4);
      uint16_t got; memcpy(&got, t + sw, 2);
      int gy = y0 + r;
      uint16_t want = gy < SEQ_ROWS[s] ? host[s][((size_t)hh * SEQ_ROWS[s] + gy) * HEADDIM + x] : 0;
      if (gy < SEQ_ROWS[s]) inb++; else oob++;
      if (got != want) {
        bad++;
        if (got == 0) zero++;
        else if (got == 0xa5a5) sentinel++;
        else if (gy < P_ROWS && got == val(99, hh, gy, x)) paramdata++;
      }
    }
    total_bad += bad;
    printf("tile seq=%d load=%d origin=(0,%d,%d) in_bounds_elems=%u oob_elems=%u mismatched=%u (zero %u, unwritten %u, param-tensor %u)\n",
           s, l, y0, hh, inb, oob, bad, zero, sentinel, paramdata);
  }
  printf("RESULT row=%s %s mismatched_elements=%u of %u\n", row, total_bad ? "WRONG" : "CORRECT", total_bad, NSEQ * NLOAD * BOXX * BOXY);
  return 0;
}
