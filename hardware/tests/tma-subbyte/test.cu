// tma-subbyte: which global bytes a tensor copy moves through a map of 4-bit elements (README.md). One CTA of 128
// threads per launch, one launch per row and arm. Loads: a 16 KiB shared window (1024-aligned) prefilled with 0x5A, the
// copy at the row's offset, the whole window dumped and compared with the reading's. Stores: every 16-bit word of the
// window names its own offset; the global buffer, prefilled with 0x5A, is compared whole.
//
// The tensor: 100 rows of 448 bytes, the 16-bit word at row y, byte 2*xw holding 0x8000 | y<<8 | xw (never zero, never
// the sentinel word). The tensor's width in bytes WB is the row's, at most 448.
//
// Credit: the exact row arms P (mbarrier.arrive.expect_tx) and waits; 200 us later a plain arrive completes phase 1 only
// if no credit was left over. The calibration row arms P + 16: phase 0 must stay open 50 ms, then complete after the
// thread's own mbarrier.complete_tx of 16.
#include <cuda.h>
#include <cuda_runtime.h>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <functional>
#include <string>
#include <thread>
#include <vector>
#include <unistd.h>

#define WIN (16u * 1024u)
#define SENT 0x5Au
enum Kind { L1 = 0, L2 = 1, S1 = 2, S2 = 3, G4 = 4, I4 = 5, S3 = 6, SI = 7 };
struct Params { int32_t crd[5]; uint32_t dst, arm, cal; uint64_t bound_ns; };

__device__ __forceinline__ uint64_t gtime() { uint64_t t; asm volatile("mov.u64 %0, %%globaltimer;" : "=l"(t)); return t; }
__device__ __noinline__ uint32_t wait_bounded(uint32_t bar, uint32_t parity, uint64_t bound) {
  const uint64_t t0 = gtime();
  for (;;) {
    uint32_t ok;
    asm volatile("{ .reg .pred p; mbarrier.try_wait.parity.shared::cta.b64 p, [%1], %2; selp.u32 %0, 1, 0, p; }"
                 : "=r"(ok) : "r"(bar), "r"(parity) : "memory");
    if (ok) return 1;
    if (gtime() - t0 > bound) return 0;
  }
}

template <int K>
__global__ void __launch_bounds__(128) kcopy(const __grid_constant__ CUtensorMap map, Params p, uint32_t* out,
                                             unsigned long long* info) {
  extern __shared__ uint8_t smem[];
  const uint32_t raw = (uint32_t)__cvta_generic_to_shared(smem), win = (raw + 1023u) & ~1023u;
  uint32_t* w32 = reinterpret_cast<uint32_t*>(smem + (win - raw));
  const uint32_t bar = win + WIN, tid = threadIdx.x, at = win + p.dst;
  constexpr bool store = K == S1 || K == S2 || K == S3 || K == SI;
  for (uint32_t i = tid; i < WIN / 4; i += blockDim.x)
    w32[i] = store ? ((0x8000u | (2 * i)) | ((0x8000u | (2 * i + 1)) << 16)) : 0x5A5A5A5Au;
  if (tid == 0) {
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(bar) : "memory");
    asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  }
  asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
  __syncthreads();
  const uint64_t mp = reinterpret_cast<uint64_t>(&map);
  if (store) {
    if (tid == 0) {
      if (K == S1)
        asm volatile("cp.async.bulk.tensor.1d.global.shared::cta.tile.bulk_group [%0, {%1}], [%2];"
                     :: "l"(mp), "r"(p.crd[0]), "r"(at) : "memory");
      else if (K == S3)
        asm volatile("cp.async.bulk.tensor.3d.global.shared::cta.tile.bulk_group [%0, {%1, %2, %3}], [%4];"
                     :: "l"(mp), "r"(p.crd[0]), "r"(p.crd[1]), "r"(p.crd[2]), "r"(at) : "memory");
      else if (K == SI)
        asm volatile("cp.async.bulk.tensor.4d.global.shared::cta.im2col_no_offs.bulk_group [%0, {%1, %2, %3, %4}], [%5];"
                     :: "l"(mp), "r"(p.crd[0]), "r"(p.crd[1]), "r"(p.crd[2]), "r"(p.crd[3]), "r"(at) : "memory");
      else
        asm volatile("cp.async.bulk.tensor.2d.global.shared::cta.tile.bulk_group [%0, {%1, %2}], [%3];"
                     :: "l"(mp), "r"(p.crd[0]), "r"(p.crd[1]), "r"(at) : "memory");
      asm volatile("cp.async.bulk.commit_group;" ::: "memory");
      asm volatile("cp.async.bulk.wait_group 0;" ::: "memory");
      info[0] = 1;
    }
    return;
  }
  if (tid == 0) {
    asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _, [%0], %1;" :: "r"(bar), "r"(p.arm) : "memory");
    if (K == L1)
      asm volatile("cp.async.bulk.tensor.1d.shared::cta.global.tile.mbarrier::complete_tx::bytes [%0], [%1, {%2}], [%3];"
                   :: "r"(at), "l"(mp), "r"(p.crd[0]), "r"(bar) : "memory");
    else if (K == L2)
      asm volatile("cp.async.bulk.tensor.2d.shared::cta.global.tile.mbarrier::complete_tx::bytes [%0], [%1, {%2, %3}], [%4];"
                   :: "r"(at), "l"(mp), "r"(p.crd[0]), "r"(p.crd[1]), "r"(bar) : "memory");
    else if (K == G4)
      asm volatile("cp.async.bulk.tensor.2d.shared::cta.global.tile::gather4.mbarrier::complete_tx::bytes"
                   " [%0], [%1, {%2, %3, %4, %5, %6}], [%7];"
                   :: "r"(at), "l"(mp), "r"(p.crd[0]), "r"(p.crd[1]), "r"(p.crd[2]), "r"(p.crd[3]), "r"(p.crd[4]),
                      "r"(bar) : "memory");
    else
      asm volatile("cp.async.bulk.tensor.4d.shared::cluster.global.im2col.mbarrier::complete_tx::bytes"
                   " [%0], [%1, {%2, %3, %4, %5}], [%6], {%7, %8};"
                   :: "r"(at), "l"(mp), "r"(p.crd[0]), "r"(p.crd[1]), "r"(p.crd[2]), "r"(p.crd[3]), "r"(bar),
                      "h"((uint16_t)0), "h"((uint16_t)0) : "memory");
  }
  const uint32_t done = wait_bounded(bar, 0, p.bound_ns);
  if (tid == 0) info[0] = done;
  __syncthreads();
  if (p.cal) {
    if (tid == 0 && !done) asm volatile("mbarrier.complete_tx.shared::cta.b64 [%0], 16;" :: "r"(bar) : "memory");
    __syncthreads();
    const uint32_t d2 = wait_bounded(bar, 0, 100000000ull);
    if (tid == 0) info[3] = d2;
  }
  __syncthreads();
  for (uint32_t i = tid; i < WIN / 4; i += blockDim.x) out[i] = w32[i];
  if (!p.cal && done && tid == 0) {
    const uint64_t t = gtime();
    while (gtime() - t < 200000) {}
    asm volatile("mbarrier.arrive.shared::cta.b64 _, [%0];" :: "r"(bar) : "memory");
    info[2] = wait_bounded(bar, 1, 5000000ull);
  }
}

// ---------------------------------------------------------------- host
using Bytes = std::vector<uint8_t>;
static const char* g_mode = "setup";
#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { \
  printf("CUDA error %s (%s)\nVERDICT %s FAULT\n", cudaGetErrorString(e_), #x, g_mode); fflush(stdout); _exit(3); } } while (0)
static uint32_t* d_out; static unsigned long long* d_info; static uint8_t* d_buf; static uint8_t* d_t;
static const uint32_t SB = 448, H = 100, GUARD = 4096, NG = SB * H + 2 * GUARD;
static Bytes g_host;  // the buffer with its guards, as loads read it
static long g_rows, g_bad, g_credit, g_creditOk, g_altN, g_altRef, g_edgeN, g_edgeRef;

static void launch(int K, const CUtensorMap& map, Params p, Bytes* win, unsigned long long info[8]) {
  void* fn = K == L1 ? (void*)kcopy<L1> : K == L2 ? (void*)kcopy<L2> : K == S1 ? (void*)kcopy<S1>
           : K == S2 ? (void*)kcopy<S2> : K == G4 ? (void*)kcopy<G4>
           : K == I4 ? (void*)kcopy<I4> : K == S3 ? (void*)kcopy<S3> : (void*)kcopy<SI>;
  CK(cudaMemset(d_out, 0, WIN)); CK(cudaMemset(d_info, 0, 64));
  CUtensorMap m = map;
  void* args[] = {&m, &p, &d_out, &d_info};
  CK(cudaLaunchKernel(fn, dim3(1), dim3(128), args, WIN + 2048, 0));
  const auto t0 = std::chrono::steady_clock::now();
  for (;;) {
    cudaError_t q = cudaStreamQuery(0);
    if (q == cudaSuccess) break;
    if (q != cudaErrorNotReady) CK(q);
    if (std::chrono::steady_clock::now() - t0 > std::chrono::seconds(20)) {
      printf("VERDICT %s FAIL timeout\n", g_mode); fflush(stdout); _exit(3);
    }
    std::this_thread::sleep_for(std::chrono::microseconds(200));
  }
  CK(cudaMemcpy(info, d_info, 64, cudaMemcpyDeviceToHost));
  if (win) { win->resize(WIN); CK(cudaMemcpy(win->data(), d_out, WIN, cudaMemcpyDeviceToHost)); }
}
static uint32_t swz(uint32_t l, uint32_t span) { return span <= 16 ? l : l ^ (((l >> 7) % (span / 16)) << 4); }
static CUtensorMapSwizzle swzEnum(uint32_t s) {
  return s == 32 ? CU_TENSOR_MAP_SWIZZLE_32B : s == 64 ? CU_TENSOR_MAP_SWIZZLE_64B
       : s == 128 ? CU_TENSOR_MAP_SWIZZLE_128B : CU_TENSOR_MAP_SWIZZLE_NONE;
}
static const CUtensorMapDataType U8 = CU_TENSOR_MAP_DATA_TYPE_UINT8, U4 = CU_TENSOR_MAP_DATA_TYPE_16U4_ALIGN8B,
                                 U4P = CU_TENSOR_MAP_DATA_TYPE_16U4_ALIGN16B, U6P = CU_TENSOR_MAP_DATA_TYPE_16U6_ALIGN16B;
static const char* fname(CUtensorMapDataType f) { return f == U8 ? "u8" : f == U4 ? "u4" : f == U4P ? "u4a16" : "u6a16"; }
static CUresult encode(CUtensorMap* m, CUtensorMapDataType f, int rank, uint64_t w, uint32_t bw, uint32_t bh, uint32_t span) {
  const cuuint64_t dims[2] = {w, H}, strides[1] = {SB};
  const cuuint32_t box[2] = {bw, bh}, es[2] = {1, 1};
  return cuTensorMapEncodeTiled(m, f, rank, d_t, dims, strides, box, es, CU_TENSOR_MAP_INTERLEAVE_NONE, swzEnum(span),
                                CU_TENSOR_MAP_L2_PROMOTION_NONE, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE);
}
static long diff(const Bytes& a, const Bytes& b, const char* row, int show) {
  long d = 0;
  for (size_t i = 0; i < a.size(); ++i) if (a[i] != b[i]) {
    if (d < show) printf("DIFF %s byte %zu want %02x got %02x\n", row, i, a[i], b[i]);
    ++d;
  }
  return d;
}

// A row: rows of `rb` bytes by `bh`, at byte xb of row y of a tensor WB bytes wide.
struct Box { uint32_t rb, bh, span, WB, dst; int32_t xb, y; };
static uint32_t pitch(const Box& b) { return b.rb > b.span ? b.rb : b.span; }
// The reading of a map of whole bytes (Tmap.bytes), a load's window.
static Bytes load_image(const Box& b) {
  Bytes w(WIN, SENT);
  for (uint32_t r = 0; r < b.bh; ++r) for (uint32_t k = 0; k < b.rb; ++k) {
    const int32_t x = b.xb + (int32_t)k, y = b.y + (int32_t)r;
    const bool in = 0 <= x && x < (int32_t)b.WB && 0 <= y && y < (int32_t)H;
    w[swz(b.dst + r * pitch(b) + k, b.span)] = in ? g_host[GUARD + y * SB + x] : 0;
  }
  return w;
}
// A store's global bytes: each 16-byte chunk of the box that holds a byte of the tensor is written whole (`exact`: only
// the tensor's bytes, the reading before the first run).
static Bytes store_image(const Box& b, bool exact = false) {
  Bytes g(NG, SENT);
  const int32_t end = exact ? b.WB : (b.WB + 15) / 16 * 16;
  for (uint32_t r = 0; r < b.bh; ++r) for (uint32_t k = 0; k < b.rb; ++k) {
    const int32_t x = b.xb + (int32_t)k, y = b.y + (int32_t)r;
    if (!(0 <= x && x < end && 0 <= y && y < (int32_t)H)) continue;
    const uint32_t s = swz(b.dst + r * pitch(b) + k, b.span);
    const uint16_t v = 0x8000u | (s / 2);
    g[GUARD + y * SB + x] = s & 1 ? v >> 8 : v & 0xFF;
  }
  return g;
}
static void fill() { CK(cudaMemcpy(d_buf, g_host.data(), NG, cudaMemcpyHostToDevice)); }

// The exact and calibration arms; returns the exact arm's window. The credit is exactly P iff `ok`.
static Bytes load(int K, const CUtensorMap& map, Params p, uint32_t P, const char* row, bool* ok) {
  unsigned long long ex[8], ca[8];
  Bytes got, g2;
  p.arm = P; p.cal = 0; p.bound_ns = 500000000ull; launch(K, map, p, &got, ex);
  p.arm = P + 16; p.cal = 1; p.bound_ns = 50000000ull; launch(K, map, p, &g2, ca);
  *ok = ex[0] == 1 && ex[2] == 1 && ca[0] == 0 && ca[3] == 1;
  printf("CREDIT %s P=%u completed=%llu none_left=%llu armed(P+16):completed=%llu after_complete_tx16=%llu %s\n", row, P,
         ex[0], ex[2], ca[0], ca[3], *ok ? "exact" : "NOT-EXACT");
  ++g_credit; g_creditOk += *ok;
  return got;
}
static int verdict() {
  printf("SUM %s: %ld of %ld rows differ; credit exact in %ld of %ld; coordinate-counts-bytes refuted in %ld of %ld rows that separate it\n",
         g_mode, g_bad, g_rows, g_creditOk, g_credit, g_altRef, g_altN);
  if (g_edgeN) printf("SUM %s: a store that keeps every byte past the tensor's edge refuted in %ld of %ld rows that separate it\n", g_mode, g_edgeRef, g_edgeN);
  const bool ok = g_rows > 0 && g_bad == 0 && g_credit == g_creditOk;
  printf("VERDICT %s %s\n", g_mode, ok ? "PASS" : "FAIL");
  return !ok;
}

// Defined tiles (box address and size multiples of 16 bytes), loaded or stored through the 4-bit map (`per` 2 elements a
// byte) or the 8-bit control (`per` 1).
static int tiles(bool store, int rank, CUtensorMapDataType f) {
  const int per = f == U4 ? 2 : 1;
  struct Shape { uint32_t span, rb, bh; };
  const Shape shapes[] = {{16, 16, 3}, {16, 64, 5}, {16, 128, 8}, {32, 16, 4}, {32, 32, 9}, {64, 32, 5}, {64, 64, 9},
                          {128, 32, 3}, {128, 64, 9}, {128, 128, 17}};
  for (Shape s : shapes) for (uint32_t WB : {448u, 434u, 433u}) for (uint32_t dst : {1024u, 1152u}) {
    if (rank == 1) { if (s.span != 16 && s.rb != s.span) continue; s.bh = 1; }
    std::vector<std::pair<int32_t, int32_t>> at = {{0, 0}, {16, 3}, {128, 5}, {432, 1}, {448, 2}};
    at.push_back({(int32_t)(448 - (s.rb / 2 + 15) / 16 * 16), 96});                     // across both upper edges
    if (!store) { at.push_back({-16, 7}); at.push_back({-(int32_t)s.rb, 7}); at.push_back({32, -2}); }
    for (auto [xb, y] : at) {
      if (rank == 1) y = 0;
      CUtensorMap map;
      CK((cudaError_t)encode(&map, f, rank, (uint64_t)WB * per, s.rb * per, s.bh, s.span));
      const Box b{s.rb, s.bh, s.span, WB, dst, xb, y};
      Params p{}; p.crd[0] = xb * per; p.crd[1] = y; p.dst = dst;
      char row[128];
      snprintf(row, sizeof row, "%s.sw%u.box%ux%u.W%u.at%u.{%d,%d}", fname(f), s.span, s.rb * per, s.bh, WB * per, dst, p.crd[0], y);
      Box alt = b; alt.xb = p.crd[0];
      Bytes got, want, wrong;
      if (store) {
        CK(cudaMemset(d_buf, SENT, NG));
        unsigned long long i[8]; launch(rank == 1 ? S1 : S2, map, p, nullptr, i);
        got.resize(NG); CK(cudaMemcpy(got.data(), d_buf, NG, cudaMemcpyDeviceToHost));
        want = store_image(b); wrong = store_image(alt);
        const Bytes ex = store_image(b, true);
        if (ex != want) { ++g_edgeN; g_edgeRef += ex != got; }
      } else {
        bool ok; got = load(rank == 1 ? L1 : L2, map, p, s.rb * s.bh, row, &ok);
        want = load_image(b); wrong = load_image(alt);
      }
      const long d = diff(want, got, row, 8);
      ++g_rows; g_bad += d != 0;
      if (wrong != want) { ++g_altN; g_altRef += wrong != got; }
      printf("ROW %s global_byte=%d differ=%ld of %zu\n", row, xb, d, want.size());
    }
  }
  return verdict();
}

// Where a store through a map of `eb`-byte elements ends, one 2D 64 x 4 byte box at byte 400 of a tensor `WB` bytes wide.
static int edge() {
  struct E { CUtensorMapDataType f; const char* n; uint32_t eb; };
  for (E e : {E{U8, "u8", 1}, E{CU_TENSOR_MAP_DATA_TYPE_UINT16, "u16", 2}, E{CU_TENSOR_MAP_DATA_TYPE_BFLOAT16, "bf16", 2},
              E{CU_TENSOR_MAP_DATA_TYPE_UINT32, "u32", 4}, E{CU_TENSOR_MAP_DATA_TYPE_FLOAT32, "f32", 4}, E{CU_TENSOR_MAP_DATA_TYPE_UINT64, "u64", 8}})
    for (uint32_t WB : {424u, 420u, 418u, 417u, 432u, 408u}) for (uint32_t span : {16u, 128u}) {
      if (WB % e.eb) continue;
      CUtensorMap map; CK((cudaError_t)encode(&map, e.f, 2, WB / e.eb, 64 / e.eb, 4, span));
      const Box b{64, 4, span, WB, 1024, 400, 11};
      Params p{}; p.crd[0] = 400 / e.eb; p.crd[1] = 11; p.dst = 1024;
      CK(cudaMemset(d_buf, SENT, NG));
      unsigned long long i[8]; launch(S2, map, p, nullptr, i);
      Bytes got(NG); CK(cudaMemcpy(got.data(), d_buf, NG, cudaMemcpyDeviceToHost));
      const Bytes want = store_image(b), ex = store_image(b, true);
      int last = 0; for (uint32_t x = 0; x < SB; ++x) if (got[GUARD + 11 * SB + x] != SENT) last = x + 1;
      const long d = diff(want, got, e.n, 4); ++g_rows; g_bad += d != 0;
      if (ex != want) { ++g_edgeN; g_edgeRef += ex != got; }
      printf("ROW edge.%s.sw%u the tensor ends at byte %u of a row, the store at %d; differ=%ld\n", e.n, span, WB, last, d);
    }
  return verdict();
}

// Where the stores `edge` leaves out end (T1721): every swizzle, the 32-byte atom too, at elements of 1, 2, 4 and 8 bytes;
// rank 3; `.im2col_no_offs`; a box across or wholly past an outer axis. The box's pieces along axis 0 are `rb` bytes each,
// from shared offset `sh` to byte `xb` of the row at buffer offset `row`, `in` where that row is in bounds; the row ends at
// byte `end`. `unit`: the store writes on to that multiple (1: it keeps the exact end).
struct Piece { uint32_t sh; int64_t row; bool in; };
static Bytes pieces_image(const std::vector<Piece>& ps, uint32_t xb, uint32_t rb, uint32_t end, uint32_t span, uint32_t atom, uint32_t unit) {
  Bytes g(NG, SENT);
  const uint32_t e = (end + unit - 1) / unit * unit;
  for (const Piece& p : ps) if (p.in) for (uint32_t k = 0; k < rb && xb + k < e; ++k) {
    const uint32_t l = p.sh + k, s = span <= 16 ? l : l ^ ((l >> 7) % (span / atom) * atom);
    const uint16_t v = 0x8000u | (s / 2);
    g[GUARD + p.row + xb + k] = s & 1 ? v >> 8 : v & 0xFF;
  }
  return g;
}
static int ends(int K) {
  struct E { CUtensorMapDataType f; const char* n; uint32_t eb; };
  struct W { CUtensorMapSwizzle s; uint32_t span, atom; };
  const W ws[] = {{CU_TENSOR_MAP_SWIZZLE_NONE, 16, 16}, {CU_TENSOR_MAP_SWIZZLE_32B, 32, 16}, {CU_TENSOR_MAP_SWIZZLE_64B, 64, 16},
                  {CU_TENSOR_MAP_SWIZZLE_128B, 128, 16}, {CU_TENSOR_MAP_SWIZZLE_128B_ATOM_32B, 128, 32}};
  long alt32 = 0, ref32 = 0, outer = 0;
  for (E e : {E{U8, "u8", 1}, E{CU_TENSOR_MAP_DATA_TYPE_BFLOAT16, "bf16", 2}, E{CU_TENSOR_MAP_DATA_TYPE_UINT32, "u32", 4},
              E{CU_TENSOR_MAP_DATA_TYPE_UINT64, "u64", 8}})
    for (W w : ws) for (uint32_t past : {8u, 16u, 20u, 24u, 32u, 48u}) for (int where = 0; where < 3; ++where) {
      // The box's row starts at byte xb and its tensor's row ends `past` bytes in; rows are 448 bytes (im2col: pixels of 64).
      const uint32_t rb = w.span == 32 ? 32 : 64, xb = K == SI ? 0 : 336, end = xb + past;
      if (end % e.eb || past > rb || (K == SI && where)) continue;
      CUtensorMap map; Params p{}; p.dst = 1024; p.crd[0] = xb / e.eb;
      std::vector<Piece> ps;
      const uint32_t pt = rb > w.span ? rb : w.span;
      const cuuint32_t es[4] = {1, 1, 1, 1};
      if (K == S2) {  // 100 rows; the box inside them, across their end, wholly past it
        const cuuint64_t dims[2] = {end / e.eb, H - 1}, st[1] = {SB}; const cuuint32_t box[2] = {rb / e.eb, 4};
        CK((cudaError_t)cuTensorMapEncodeTiled(&map, e.f, 2, d_t, dims, st, box, es, CU_TENSOR_MAP_INTERLEAVE_NONE, w.s,
                                               CU_TENSOR_MAP_L2_PROMOTION_NONE, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE));
        p.crd[1] = where == 0 ? 11 : where == 1 ? H - 3 : H - 1;
        for (uint32_t j = 0; j < 4; ++j) { const int64_t y = p.crd[1] + j; ps.push_back({1024 + j * pt, y * SB, y < H - 1}); }
      } else if (K == S3) {  // 9 planes of 10 rows; the box inside them, across the last plane, wholly past it
        const cuuint64_t dims[3] = {end / e.eb, 10, 9}, st[2] = {SB, 10 * SB}; const cuuint32_t box[3] = {rb / e.eb, 3, 2};
        CK((cudaError_t)cuTensorMapEncodeTiled(&map, e.f, 3, d_t, dims, st, box, es, CU_TENSOR_MAP_INTERLEAVE_NONE, w.s,
                                               CU_TENSOR_MAP_L2_PROMOTION_NONE, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE));
        p.crd[1] = 4; p.crd[2] = where == 0 ? 3 : where == 1 ? 8 : 9;
        for (uint32_t j = 0; j < 6; ++j) { const int64_t y = 4 + j % 3, z = p.crd[2] + j / 3;
          ps.push_back({1024 + j * pt, (z * 10 + y) * SB, z < 9}); }
      } else {  // N 2, H 3, W 7, pixels 64 bytes apart holding `end` bytes of channels: a column of 8 from (0, 0, 0)
        const cuuint64_t dims[4] = {end / e.eb, 7, 3, 2}, st[3] = {64, SB, 3 * SB}; const int z[2] = {0, 0};
        CK((cudaError_t)cuTensorMapEncodeIm2col(&map, e.f, 4, d_t, dims, st, z, z, rb / e.eb, 8, es, CU_TENSOR_MAP_INTERLEAVE_NONE,
                                                w.s, CU_TENSOR_MAP_L2_PROMOTION_NONE, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE));
        for (uint32_t j = 0; j < 8; ++j) ps.push_back({1024 + j * pt, (int64_t)(j / 7) * SB + j % 7 * 64, true});
      }
      CK(cudaMemset(d_buf, SENT, NG));
      unsigned long long i[8]; launch(K, map, p, nullptr, i);
      Bytes got(NG); CK(cudaMemcpy(got.data(), d_buf, NG, cudaMemcpyDeviceToHost));
      auto img = [&](uint32_t u) { return pieces_image(ps, xb, rb, end, w.span, w.atom, u); };
      const Bytes want = img(16), exact = img(1), on32 = img(32);
      char row[96]; snprintf(row, sizeof row, "%s.%s.sw%u.atom%u.%s", g_mode, e.n, w.span, w.atom, where == 0 ? "in" : where == 1 ? "across" : "past");
      const long d = diff(want, got, row, 4); ++g_rows; g_bad += d != 0 || i[0] != 1;
      if (exact != want) { ++g_edgeN; g_edgeRef += exact != got; }
      if (on32 != want) { ++alt32; ref32 += on32 != got; }
      if (where == 2) outer += got == Bytes(NG, SENT);
      printf("ROW %s the row ends %u bytes into the box; differ=%ld\n", row, past, d);
    }
  printf("SUM %s: a store that writes on to a multiple of 32 bytes refuted in %ld of %ld rows that separate it; %ld rows wholly past the outer axis wrote nothing\n",
         g_mode, ref32, alt32, outer);
  return verdict();
}

// The bytes a load gives if its nibble k is the tensor's nibble x + k (low nibble first), a nibble past WN zero.
static Bytes nibbles(int64_t x, int64_t WN, uint32_t rb) {
  Bytes v(rb);
  auto nib = [&](int64_t n) { return n < 0 || n >= WN ? 0 : (g_host[GUARD + n / 2] >> (n % 2 * 4)) & 15; };
  for (uint32_t k = 0; k < rb; ++k) v[k] = nib(x + 2 * k) | nib(x + 2 * k + 1) << 4;
  return v;
}
static void hex(const char* what, const Bytes& v, size_t at, size_t n) {
  printf("%s", what); for (size_t i = 0; i < n; ++i) printf(" %02x", v[at + i]); printf("\n");
}
// A 1D load of 64 bytes whose box does not start on 16 bytes, or whose size W (elements) the driver refuses: which
// start, in nibbles, and which end give what it read.
static int probe(CUtensorMapDataType f, int32_t x, int64_t W) {
  const int per = f == U4 ? 2 : 1;
  CUtensorMap map;
  CUresult e = encode(&map, f, 1, W, 64 * per, 1, 16);
  printf("ENCODE %s W=%lld: CUresult %d\n", fname(f), (long long)W, (int)e);
  if (e != CUDA_SUCCESS) {  // the size is stored less one in one 32-bit word: write it there, as tensormap.replace does
    CUtensorMap a, b; CK((cudaError_t)encode(&a, f, 1, W - 1, 64 * per, 1, 16)); CK((cudaError_t)encode(&b, f, 1, W + 1, 64 * per, 1, 16));
    uint32_t *wa = (uint32_t*)&a, *wb = (uint32_t*)&b; int k = -1, n = 0;
    for (int i = 0; i < 32; ++i) if (wa[i] != wb[i]) { printf("WORD %d: %u, %u\n", i, wa[i], wb[i]); if (wa[i] == W - 2 && wb[i] == W) k = i; ++n; }
    if (k < 0) { printf("VERDICT %s FAIL no size word\n", g_mode); return 1; }
    wa[k] = W - 1; map = a;
  }
  Params p{}; p.crd[0] = x; p.dst = 1024;
  bool ok; Bytes got = load(L1, map, p, 64, g_mode, &ok);
  Bytes box(got.begin() + 1024, got.begin() + 1088);
  hex("GOT ", got, 1024, 64);
  const int nib = 2 / per;
  hex("EXACT", nibbles((int64_t)x * nib, W * nib, 64), 0, 64);
  int hits = 0;
  for (int64_t s = (int64_t)x * nib - 40; s <= (int64_t)x * nib + 40; ++s) for (int64_t w = W * nib - 2; w <= W * nib + 2; ++w)
    if (nibbles(s, w, 64) == box) { printf("READS from nibble %lld (coordinate at nibble %lld), size %lld nibbles (given %lld)\n",
                                          (long long)s, (long long)x * nib, (long long)w, (long long)W * nib); ++hits; }
  printf("VERDICT %s OBSERVED %d readings\n", g_mode, hits);
  return 0;
}

// gather4 and im2col: the 4-bit map's window against the 8-bit map's of the same bytes.
static int modes() {
  for (int K : {G4, I4}) for (uint32_t span : {16u, 128u}) {
    Bytes w[2]; bool ok[2];
    for (int per : {1, 2}) {
      CUtensorMap map; Params p{}; p.dst = 1152;
      const CUtensorMapDataType f = per == 2 ? U4 : U8;
      if (K == G4) {
        CK((cudaError_t)encode(&map, f, 2, SB * per, 64 * per, 1, span));
        p.crd[0] = 32 * per; p.crd[1] = 9; p.crd[2] = 3; p.crd[3] = 100; p.crd[4] = 50;
      } else {  // N 2, H 3, W 7, C 64 bytes: rows of the buffer
        const cuuint64_t dims[4] = {64ull * per, 7, 3, 2}, st[3] = {64, SB, 3 * SB};
        const int lo[2] = {-1, -1}, hi[2] = {-1, -1}; const cuuint32_t es[4] = {1, 1, 1, 1};
        CK((cudaError_t)cuTensorMapEncodeIm2col(&map, f, 4, d_t, dims, st, lo, hi, 32 * per, 32, es, CU_TENSOR_MAP_INTERLEAVE_NONE,
                                                swzEnum(span), CU_TENSOR_MAP_L2_PROMOTION_NONE, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE));
        p.crd[0] = 16 * per; p.crd[1] = 2; p.crd[2] = 0; p.crd[3] = 0;
      }
      char row[64]; snprintf(row, sizeof row, "%s.%s.sw%u", K == G4 ? "gather4" : "im2col", fname(f), span);
      w[per - 1] = load(K, map, p, K == G4 ? 256 : 1024, row, &ok[per - 1]);
    }
    long moved = 0; for (uint8_t c : w[0]) moved += c != SENT;
    const long d = diff(w[0], w[1], K == G4 ? "gather4" : "im2col", 8);
    ++g_rows; g_bad += d != 0 || moved < 200;
    printf("ROW %s.sw%u the 4-bit window against the 8-bit one: differ=%ld, bytes moved %ld\n", K == G4 ? "gather4" : "im2col", span, d, moved);
  }
  return verdict();
}

// The padded formats: 16 elements, `c` packed bytes in global memory, are 16 bytes in shared memory. A 128-element by 4
// box at element 128, row 5; loads: where the packed bytes land and what the gap holds; `store`: 6-bit elements, one a byte.
static int padded(CUtensorMapDataType f, uint32_t c, bool store, int32_t x) {
  CUtensorMap map; CK((cudaError_t)encode(&map, f, 2, SB / c * 16 / 128 * 128, 128, 4, 16));
  Params p{}; p.crd[0] = x; p.crd[1] = 5; p.dst = 1024;
  const uint32_t gx = x / 16 * c;
  if (store) {
    CK(cudaMemset(d_buf, SENT, NG));
    unsigned long long i[8]; launch(S2, map, p, nullptr, i);
    Bytes got(NG), want(NG, SENT); CK(cudaMemcpy(got.data(), d_buf, NG, cudaMemcpyDeviceToHost));
    for (int r = 0; r < 4; ++r) {
      uint8_t* q = &want[GUARD + (5 + r) * SB + gx]; memset(q, 0, 128 / 16 * c);
      for (int k = 0; k < 128; ++k) {
        const uint32_t s = 1024 + r * 128 + k; const uint16_t v = 0x8000u | (s / 2);
        const uint32_t e = (s & 1 ? v >> 8 : v & 0xFF) & 63;
        q[k * 6 / 8] |= e << (k * 6 % 8); if (k * 6 % 8 > 2) q[k * 6 / 8 + 1] |= e >> (8 - k * 6 % 8);
      }
    }
    const long d = diff(want, got, g_mode, 8); ++g_rows; g_bad += d != 0;
    printf("ROW %s x=%d global_byte=%u differ=%ld of %u\n", g_mode, x, gx, d, NG);
    return verdict();
  }
  bool ok; Bytes got = load(L2, map, p, 32 * c, g_mode, &ok);  // the packed bytes (an earlier run armed 512: open)
  long d = 0, gs = 0, gz = 0, go = 0;
  for (int r = 0; r < 4; ++r) for (int k = 0; k < 8; ++k) for (uint32_t b = 0; b < 16; ++b) {
    const uint8_t v = got[1024 + r * 128 + k * 16 + b];
    if (b < c) d += v != g_host[GUARD + (5 + r) * SB + gx + k * c + b];
    else { gs += v == SENT; gz += v == 0; go += v != SENT && v != 0; }
  }
  hex("GOT ", got, 1024, 32); hex("GLOBAL", g_host, GUARD + 5 * SB + gx, 32);
  ++g_rows; g_bad += d != 0;
  printf("ROW %s x=%d global_byte=%u packed bytes differ=%ld; gap bytes: %ld kept, %ld zero, %ld other\n", g_mode, x, gx, d, gs, gz, go);
  return verdict();
}

int main(int argc, char** argv) {
  using F = std::function<int()>;
  std::vector<std::pair<std::string, F>> ms;
  for (CUtensorMapDataType f : {U8, U4}) for (int r : {1, 2}) {
    ms.push_back({std::string("load") + char('0' + r) + "-" + fname(f), [=] { return tiles(false, r, f); }});
    ms.push_back({std::string("store") + char('0' + r) + "-" + fname(f), [=] { return tiles(true, r, f); }});
  }
  ms.push_back({"edge", edge});
  ms.push_back({"ends-2d", [] { return ends(S2); }});
  ms.push_back({"ends-3d", [] { return ends(S3); }});
  ms.push_back({"ends-im2col", [] { return ends(SI); }});
  ms.push_back({"modes", modes});
  for (int x : {64, 65, 66, 72, 80, 95, -1}) ms.push_back({"start-u4-" + std::to_string(x), [=] { return probe(U4, x, 896); }});
  for (int x : {32, 33, 36, 40, -1}) ms.push_back({"start-u8-" + std::to_string(x), [=] { return probe(U8, x, 448); }});
  ms.push_back({"size-u4-865", [] { return probe(U4, 800, 865); }});
  ms.push_back({"size-u8-433", [] { return probe(U8, 400, 433); }});
  ms.push_back({"a16-u4", [] { return padded(U4P, 8, false, 128); }});
  ms.push_back({"a16-u6", [] { return padded(U6P, 12, false, 128); }});
  ms.push_back({"a16-u6-store", [] { return padded(U6P, 12, true, 128); }});
  if (argc < 2) { printf("usage: tmasub <mode>; modes:"); for (auto& m : ms) printf(" %s", m.first.c_str()); printf("\n"); return 2; }
  g_mode = argv[1];
  for (auto& m : ms) if (m.first == argv[1]) {
    CK(cudaMalloc(&d_out, WIN)); CK(cudaMalloc(&d_info, 64)); CK(cudaMalloc(&d_buf, NG)); d_t = d_buf + GUARD;
    g_host.assign(NG, SENT);
    for (uint32_t y = 0; y < H; ++y) for (uint32_t w = 0; w < SB / 2; ++w) {
      const uint16_t v = 0x8000 | (y << 8) | w;
      g_host[GUARD + y * SB + 2 * w] = v & 0xFF; g_host[GUARD + y * SB + 2 * w + 1] = v >> 8;
    }
    fill();
    const int rc = m.second(); fflush(stdout); return rc;
  }
  printf("no mode %s\n", argv[1]); return 2;
}
