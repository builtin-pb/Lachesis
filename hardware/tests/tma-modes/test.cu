// tma-modes: where cp.async.bulk.tensor's .tile::gather4 and .im2col loads put every element and how many bytes each
// credits its mbarrier, and where .im2col_no_offs stores write (README.md). One CTA of 128 threads per launch, one
// launch per row and arm. Loads: a 36 KiB shared window (1024-aligned) prefilled with the sentinel byte 0x5A, the copy
// at the row's destination offset, the whole window dumped and every byte compared with the reading's image. Stores:
// every 16-bit word of the window names its own offset (0x8000 | offset/2); the global tensor and its guards are
// prefilled with 0x5A and every byte compared after the store.
//
// Global labels (each 16-bit word names its place; bit 15 set, so never zero fill, never the sentinel word 0x5A5A):
//   gather4: the word at row y, byte 2*xw of a 448-byte row holds 0x8000 | y<<8 | xw (y < 128, xw < 224), whatever the
//            map's element size;
//   im2col:  the element (n, d, h, w, c) holds 0x8000 | pid<<6 | c, pid = ((n*D + d)*H + h)*W + w (pid < 512, c < 64).
//
// Credit: the exact row arms the predicted count P (mbarrier.arrive.expect_tx), waits for phase 0 (bounded), waits
// 200 us more and makes a plain arrive on phase 1, which completes only if the copy left no further credit (phase 1's
// tx-count zero). The calibration row arms P + 16: phase 0 must not complete within its bound, and must complete at once
// after thread 0's own mbarrier.complete_tx of 16.
#include <cuda.h>
#include <cuda_runtime.h>

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <thread>
#include <vector>
#include <unistd.h>

#define WIN (36u * 1024u)           // the dumped shared window
#define SENT 0x5Au                  // preset byte (loads: shared; stores: global); the word 0x5A5A has bit 15 clear
#define EXACT_BOUND_NS 500000000ull // exact row: phase 0 must complete within 500 ms
#define CAL_BOUND_NS 50000000ull    // calibration row: phase 0 must not complete within 50 ms
#define HOST_WAIT_S 20              // the host abandons a launch after 20 s

enum Kind { G4 = 0, I4 = 1, I5 = 2, S4 = 3, S5 = 4 };

struct Params {
  int32_t crd[5];
  uint16_t off[3];
  uint16_t pad_;
  uint32_t dst;       // the destination (loads) or source (stores) offset within the window
  uint32_t arm;       // expect_tx count
  uint32_t cal;       // 1: the calibration row
  uint64_t bound_ns;  // phase 0's wait bound
};

// ---------------------------------------------------------------- device
__device__ __forceinline__ uint64_t gtime() {
  uint64_t t; asm volatile("mov.u64 %0, %%globaltimer;" : "=l"(t)); return t;
}
__device__ __forceinline__ uint32_t try_wait(uint32_t bar, uint32_t parity) {
  uint32_t ok;
  asm volatile("{ .reg .pred p; mbarrier.try_wait.parity.shared::cta.b64 p, [%1], %2; selp.u32 %0, 1, 0, p; }"
               : "=r"(ok) : "r"(bar), "r"(parity) : "memory");
  return ok;
}
__device__ __noinline__ uint32_t wait_bounded(uint32_t bar, uint32_t parity, uint64_t bound, uint64_t* lat) {
  const uint64_t t0 = gtime();
  for (;;) {
    if (try_wait(bar, parity)) { *lat = gtime() - t0; return 1; }
    if (gtime() - t0 > bound) { *lat = gtime() - t0; return 0; }
  }
}

template <int K>
__global__ void __launch_bounds__(128) kcopy(const __grid_constant__ CUtensorMap map, Params p, uint32_t* out,
                                             unsigned long long* info) {
  extern __shared__ uint8_t smem[];
  const uint32_t raw = (uint32_t)__cvta_generic_to_shared(smem);
  const uint32_t win = (raw + 1023u) & ~1023u;
  uint32_t* w32 = reinterpret_cast<uint32_t*>(smem + (win - raw));
  const uint32_t bar = win + WIN, tid = threadIdx.x;
  constexpr bool store = K == S4 || K == S5;
  for (uint32_t i = tid; i < WIN / 4; i += blockDim.x)
    w32[i] = store ? ((0x8000u | (2 * i)) | ((0x8000u | (2 * i + 1)) << 16)) : 0x5A5A5A5Au;
  if (tid == 0) {
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(bar) : "memory");
    asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  }
  asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
  __syncthreads();
  const uint64_t mp = reinterpret_cast<uint64_t>(&map);
  const uint32_t dst = win + p.dst;
  if (store) {
    if (tid == 0) {
      if (K == S4)
        asm volatile("cp.async.bulk.tensor.4d.global.shared::cta.im2col_no_offs.bulk_group [%0, {%1, %2, %3, %4}], [%5];"
                     :: "l"(mp), "r"(p.crd[0]), "r"(p.crd[1]), "r"(p.crd[2]), "r"(p.crd[3]), "r"(dst) : "memory");
      else
        asm volatile("cp.async.bulk.tensor.5d.global.shared::cta.im2col_no_offs.bulk_group [%0, {%1, %2, %3, %4, %5}], [%6];"
                     :: "l"(mp), "r"(p.crd[0]), "r"(p.crd[1]), "r"(p.crd[2]), "r"(p.crd[3]), "r"(p.crd[4]), "r"(dst)
                     : "memory");
      asm volatile("cp.async.bulk.commit_group;" ::: "memory");
      asm volatile("cp.async.bulk.wait_group 0;" ::: "memory");
      info[0] = 1; info[4] = win;
    }
    return;
  }
  if (tid == 0) {
    asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 _, [%0], %1;" :: "r"(bar), "r"(p.arm) : "memory");
    if (K == G4)
      asm volatile("cp.async.bulk.tensor.2d.shared::cta.global.tile::gather4.mbarrier::complete_tx::bytes"
                   " [%0], [%1, {%2, %3, %4, %5, %6}], [%7];"
                   :: "r"(dst), "l"(mp), "r"(p.crd[0]), "r"(p.crd[1]), "r"(p.crd[2]), "r"(p.crd[3]), "r"(p.crd[4]),
                      "r"(bar) : "memory");
    else if (K == I4)
      asm volatile("cp.async.bulk.tensor.4d.shared::cluster.global.im2col.mbarrier::complete_tx::bytes"
                   " [%0], [%1, {%2, %3, %4, %5}], [%6], {%7, %8};"
                   :: "r"(dst), "l"(mp), "r"(p.crd[0]), "r"(p.crd[1]), "r"(p.crd[2]), "r"(p.crd[3]), "r"(bar),
                      "h"(p.off[0]), "h"(p.off[1]) : "memory");
    else
      asm volatile("cp.async.bulk.tensor.5d.shared::cluster.global.im2col.mbarrier::complete_tx::bytes"
                   " [%0], [%1, {%2, %3, %4, %5, %6}], [%7], {%8, %9, %10};"
                   :: "r"(dst), "l"(mp), "r"(p.crd[0]), "r"(p.crd[1]), "r"(p.crd[2]), "r"(p.crd[3]), "r"(p.crd[4]),
                      "r"(bar), "h"(p.off[0]), "h"(p.off[1]), "h"(p.off[2]) : "memory");
  }
  uint64_t lat;
  uint32_t done = wait_bounded(bar, 0, p.bound_ns, &lat);
  if (tid == 0) { info[0] = done; info[1] = lat; info[4] = win; }
  __syncthreads();
  if (p.cal) {
    if (tid == 0 && !done) asm volatile("mbarrier.complete_tx.shared::cta.b64 [%0], 16;" :: "r"(bar) : "memory");
    __syncthreads();
    uint64_t lat2;
    done = wait_bounded(bar, 0, 100000000ull, &lat2);
    if (tid == 0) { info[3] = done; info[5] = lat2; }
  }
  __syncthreads();
  for (uint32_t i = tid; i < WIN / 4; i += blockDim.x) out[i] = w32[i];
  if (!p.cal && done && tid == 0) {
    const uint64_t t = gtime();
    while (gtime() - t < 200000) {}
    asm volatile("mbarrier.arrive.shared::cta.b64 _, [%0];" :: "r"(bar) : "memory");
    uint64_t lat3;
    info[2] = wait_bounded(bar, 1, 5000000ull, &lat3);
  }
}

// ---------------------------------------------------------------- host: common
static const char* g_mode = "setup";
#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { \
  printf("CUDA error %s at %s:%d (%s)\nVERDICT %s FAIL cuda-error\n", cudaGetErrorString(e_), __FILE__, __LINE__, #x, g_mode); \
  fflush(stdout); _exit(3); } } while (0)

static uint32_t* d_out;
static unsigned long long* d_info;

// One launch; returns the info words and fills `win` (loads) with the dumped window.
static void launch(int K, const CUtensorMap& map, Params p, std::vector<uint8_t>* win, unsigned long long info[8]) {
  void* fn = K == G4 ? (void*)kcopy<G4> : K == I4 ? (void*)kcopy<I4> : K == I5 ? (void*)kcopy<I5>
           : K == S4 ? (void*)kcopy<S4> : (void*)kcopy<S5>;
  CK(cudaMemset(d_out, 0, WIN));
  CK(cudaMemset(d_info, 0, 8 * sizeof(unsigned long long)));
  CUtensorMap m = map;
  void* args[] = {&m, &p, &d_out, &d_info};
  CK(cudaLaunchKernel(fn, dim3(1), dim3(128), args, WIN + 2048, 0));
  CK(cudaGetLastError());
  const auto t0 = std::chrono::steady_clock::now();
  for (;;) {
    cudaError_t q = cudaStreamQuery(0);
    if (q == cudaSuccess) break;
    if (q != cudaErrorNotReady) CK(q);
    if (std::chrono::steady_clock::now() - t0 > std::chrono::seconds(HOST_WAIT_S)) {
      printf("host watchdog: launch still running after %d s\nVERDICT %s FAIL timeout\n", HOST_WAIT_S, g_mode);
      fflush(stdout); _exit(3);
    }
    std::this_thread::sleep_for(std::chrono::microseconds(200));
  }
  CK(cudaMemcpy(info, d_info, 8 * sizeof(unsigned long long), cudaMemcpyDeviceToHost));
  if (win) { win->resize(WIN); CK(cudaMemcpy(win->data(), d_out, WIN, cudaMemcpyDeviceToHost)); }
}

// The model's swizzle (Tmap.bytes): l ^ ((l/128 mod span/16) * 16), at absolute shared addresses; window offsets do as
// well, the window being 1024-aligned. span 16 is no swizzle.
static uint32_t swz(uint32_t l, uint32_t span) { return span <= 16 ? l : l ^ (((l >> 7) % (span / 16)) << 4); }
static CUtensorMapSwizzle swzEnum(uint32_t span) {
  return span == 32 ? CU_TENSOR_MAP_SWIZZLE_32B : span == 64 ? CU_TENSOR_MAP_SWIZZLE_64B
       : span == 128 ? CU_TENSOR_MAP_SWIZZLE_128B : CU_TENSOR_MAP_SWIZZLE_NONE;
}

// An image of the window (loads) or the global buffer (stores): per byte -1 untouched (sentinel), -2 zero fill, else
// the index of the source byte (global byte for loads, window byte for stores).
using Image = std::vector<int64_t>;

// Per mode: counts, alternatives and failures.
struct Tally {
  long rows = 0, rowsBad = 0, bytes = 0, bytesBad = 0, credit = 0, creditOk = 0, rejected = 0;
  std::map<std::string, std::pair<long, long>> alt;  // name -> (distinguishing rows, refuted rows)
  std::map<std::string, long> altBytes;
  std::vector<std::string> fails;
};

static uint8_t expect_byte(int64_t v, const std::vector<uint8_t>& src) {
  return v == -1 ? SENT : v == -2 ? 0 : src[(size_t)v];
}
// Compares an image with measured bytes; returns the differing count and prints up to `show` DIFF lines.
static long compare(const Image& img, const std::vector<uint8_t>& src, const std::vector<uint8_t>& got, int show,
                    const char* row, const char* what) {
  long d = 0;
  for (size_t i = 0; i < img.size(); ++i) {
    const uint8_t e = expect_byte(img[i], src);
    if (e != got[i]) {
      if (d < show) printf("DIFF %s %s byte %zu want 0x%02x (%s%lld) got 0x%02x\n", row, what, i, e,
                           img[i] == -1 ? "sentinel" : img[i] == -2 ? "zero" : "src ", (long long)img[i], got[i]);
      ++d;
    }
  }
  return d;
}
static void judge_alts(Tally& t, const Image& reading, const std::vector<std::pair<std::string, Image>>& alts,
                       const std::vector<uint8_t>& src, const std::vector<uint8_t>& got) {
  for (const auto& a : alts) {
    auto& e = t.alt[a.first];
    bool differs = false;
    for (size_t i = 0; i < reading.size() && !differs; ++i)
      differs = expect_byte(reading[i], src) != expect_byte(a.second[i], src);
    if (!differs) continue;
    ++e.first;
    long d = 0;
    for (size_t i = 0; i < got.size(); ++i) d += expect_byte(a.second[i], src) != got[i];
    if (d) { ++e.second; t.altBytes[a.first] += d; }
  }
}
static void credit_line(Tally& t, const char* row, uint32_t P, const unsigned long long ex[8],
                        const unsigned long long ca[8]) {
  const bool ok = ex[0] == 1 && ex[2] == 1 && ca[0] == 0 && ca[3] == 1;
  printf("CREDIT %s P=%u exact:completed=%llu lat_ns=%llu next_phase_clean=%llu cal(P+16):completed_in_%llums=%llu "
         "completed_after_complete_tx16=%llu %s\n",
         row, P, ex[0], ex[1], ex[2], CAL_BOUND_NS / 1000000ull, ca[0], ca[3], ok ? "exact" : "NOT-EXACT");
  ++t.credit; t.creditOk += ok;
  if (!ok) t.fails.push_back(std::string("credit:") + row);
}
static int verdict(const Tally& t) {
  printf("PRED %s: %ld of %ld bytes differ from the reading over %ld rows (%ld rows differ)\n", g_mode, t.bytesBad,
         t.bytes, t.rows, t.rowsBad);
  if (t.credit) printf("CREDITS %s: %ld of %ld rows exact\n", g_mode, t.creditOk, t.credit);
  if (t.rejected) printf("INFO %s: %ld rows' maps rejected by the encoder (not run)\n", g_mode, t.rejected);
  for (const auto& a : t.alt)
    if (a.second.first == 0) printf("ALT %s %s NOT separated (no row distinguishes it)\n", g_mode, a.first.c_str());
    else printf("ALT %s %s refuted in %ld of %ld distinguishing rows (%ld bytes differ in all)%s\n", g_mode,
                a.first.c_str(), a.second.second, a.second.first, t.altBytes.count(a.first) ? t.altBytes.at(a.first) : 0,
                a.second.second == a.second.first ? "" : "  <- holds in some distinguishing row");
  const bool pass = t.rowsBad == 0 && t.fails.empty() && t.rows > 0;
  printf("VERDICT %s %s", g_mode, pass ? "PASS" : "FAIL");
  if (!pass) { printf(" [%ld rows differ;", t.rowsBad); for (size_t i = 0; i < t.fails.size() && i < 8; ++i) printf(" %s", t.fails[i].c_str()); printf("]"); }
  printf("\n");
  return pass ? 0 : 1;
}

// ---------------------------------------------------------------- gather4
// The tensor: 100 rows of 448 bytes (stride 448), labelled per 16-bit word; its element size is the map's.
static const uint32_t G_WB = 448, G_H = 100;
enum { GA_NOPAD = 1, GA_REL = 2, GA_SORTED = 4 };
// The reading: row i of the 4-row tile is the box at (x, y_i), byte b at dst + i*max(rowBytes, span) + b, swizzled
// as an absolute shared address; out-of-bounds elements zero. GA_NOPAD: pitch rowBytes; GA_REL: the swizzle of the
// offset from dst; GA_SORTED: rows in ascending y.
static Image g4_image(uint32_t rowBytes, uint32_t span, uint32_t dst, int32_t xb, const int32_t y[4], int flags) {
  Image img(WIN, -1);
  int32_t ys[4] = {y[0], y[1], y[2], y[3]};
  if (flags & GA_SORTED) std::sort(ys, ys + 4);
  const uint32_t pitch = (flags & GA_NOPAD) ? rowBytes : std::max(rowBytes, span);
  for (int i = 0; i < 4; ++i)
    for (uint32_t b = 0; b < rowBytes; ++b) {
      const uint32_t l = i * pitch + b;
      const uint32_t s = (flags & GA_REL) ? dst + swz(l, span) : swz(dst + l, span);
      const int64_t x = (int64_t)xb + b;
      const bool in = ys[i] >= 0 && ys[i] < (int32_t)G_H && x >= 0 && x < (int64_t)G_WB;
      img[s] = in ? (int64_t)ys[i] * G_WB + x : -2;
    }
  return img;
}
static std::string g4_decode(const std::vector<uint8_t>& w, uint32_t o) {  // the 16-bit word at window offset o
  const uint16_t v = w[o] | (w[o + 1] << 8);
  char b[32];
  if (v == 0x5A5A) return "S";
  if (v == 0) return "Z";
  if (v & 0x8000) { snprintf(b, sizeof b, "y%u.w%u", (v >> 8) & 0x7F, v & 0xFF); return b; }
  snprintf(b, sizeof b, "?%04x", v); return b;
}

static int run_g4(uint32_t eb) {
  std::vector<uint8_t> host(G_WB * G_H);
  for (uint32_t y = 0; y < G_H; ++y)
    for (uint32_t xw = 0; xw < G_WB / 2; ++xw) {
      const uint16_t v = 0x8000 | (y << 8) | xw;
      host[y * G_WB + 2 * xw] = v & 0xFF; host[y * G_WB + 2 * xw + 1] = v >> 8;
    }
  uint8_t* d_buf;
  CK(cudaMalloc(&d_buf, host.size() + 8192));
  CK(cudaMemset(d_buf, SENT, host.size() + 8192));
  uint8_t* d_t = d_buf + 4096;
  CK(cudaMemcpy(d_t, host.data(), host.size(), cudaMemcpyHostToDevice));
  const CUtensorMapDataType dt = eb == 1 ? CU_TENSOR_MAP_DATA_TYPE_UINT8 : eb == 2 ? CU_TENSOR_MAP_DATA_TYPE_BFLOAT16
                                                                                    : CU_TENSOR_MAP_DATA_TYPE_UINT32;
  struct Combo { uint32_t span, row; };
  const Combo combos[] = {{16, 64}, {16, 128}, {16, 256}, {32, 16}, {32, 32}, {64, 32}, {64, 64},
                          {128, 32}, {128, 64}, {128, 128}};
  struct Set { const char* name; int xkind; int32_t y[4]; };
  const Set sets[] = {{"distinct", 0, {3, 17, 42, 99}}, {"repeat", 0, {5, 9, 5, 77}}, {"desc", 0, {90, 60, 30, 0}},
                      {"past", 0, {98, 99, 100, 140}},   {"neg", 0, {-1, 2, -7, 50}},  {"xright", 1, {1, 2, 3, 4}},
                      {"xleft", 2, {6, 7, 8, 9}}};
  Tally t;
  for (const Combo& c : combos) {
    if (c.row / eb > 256) continue;
    const cuuint64_t dims[2] = {G_WB / eb, G_H}, strides[1] = {G_WB};
    const cuuint32_t box[2] = {c.row / eb, 1}, es[2] = {1, 1};
    CUtensorMap map;
    CUresult r = cuTensorMapEncodeTiled(&map, dt, 2, d_t, dims, strides, box, es, CU_TENSOR_MAP_INTERLEAVE_NONE,
                                        swzEnum(c.span), CU_TENSOR_MAP_L2_PROMOTION_NONE,
                                        CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE);
    if (r != CUDA_SUCCESS) {
      printf("INFO encode-rejected span=%u row=%u elem=%u: CUresult %d\n", c.span, c.row, eb, (int)r);
      t.rejected += 14; continue;
    }
    for (uint32_t dst : {1024u, 1152u})
      for (const Set& s : sets) {
        const int32_t half = (int32_t)std::max(16u, (c.row / 2) & ~15u);
        const int32_t xb = s.xkind == 0 ? 64 : s.xkind == 1 ? (int32_t)G_WB - half : -half;
        char row[96];
        snprintf(row, sizeof row, "sw%u.row%u.dst%u.%s", c.span, c.row, dst, s.name);
        Params p{};
        p.crd[0] = xb / (int32_t)eb;
        for (int i = 0; i < 4; ++i) p.crd[1 + i] = s.y[i];
        p.dst = dst;
        const uint32_t P = 4 * c.row;
        unsigned long long ex[8], ca[8];
        std::vector<uint8_t> got, got2;
        p.arm = P; p.cal = 0; p.bound_ns = EXACT_BOUND_NS;
        launch(G4, map, p, &got, ex);
        p.arm = P + 16; p.cal = 1; p.bound_ns = CAL_BOUND_NS;
        launch(G4, map, p, &got2, ca);
        const Image img = g4_image(c.row, c.span, dst, xb, s.y, 0);
        const long d = compare(img, host, got, 8, row, "window");
        ++t.rows; t.bytes += WIN; t.bytesBad += d; t.rowsBad += d != 0;
        printf("ROW %s x=%d y={%d,%d,%d,%d} P=%u bytes=%u differ=%ld\n", row, p.crd[0], s.y[0], s.y[1], s.y[2], s.y[3],
               P, WIN, d);
        credit_line(t, row, P, ex, ca);
        judge_alts(t, img, {{"no-padding(pitch=rowBytes)", g4_image(c.row, c.span, dst, xb, s.y, GA_NOPAD)},
                            {"swizzle-relative-to-dst", g4_image(c.row, c.span, dst, xb, s.y, GA_REL)},
                            {"rows-in-ascending-y", g4_image(c.row, c.span, dst, xb, s.y, GA_SORTED)}},
                   host, got);
        if (d) {  // the measured map: each 16-byte chunk from dst on that is not the sentinel
          printf("MAP %s:", row);
          int n = 0;
          for (uint32_t o = 0; o < WIN && n < 96; o += 16)
            if (g4_decode(got, o) != "S") { printf(" %u:%s", o, g4_decode(got, o).c_str()); ++n; }
          printf("\n");
        }
      }
  }
  CK(cudaFree(d_buf));
  return verdict(t);
}

// ---------------------------------------------------------------- im2col
// A map: rank 4 (C, W, H, N) or 5 (C, W, H, D, N); spatial arrays in W, H, D order (CUTLASS's
// make_im2col_tma_copy_desc passes its corners and strides so).
struct I2cMap {
  const char* name;
  int rank, C, S[3], N;
  int lo[3], hi[3], t[3];
  int cpp, ppc, span;
  CUtensorMapDataType dt;
};
struct I2cRow {
  const char* name;
  int c, b[3], n;
  int off[3];
  uint32_t dst = 1024;  // the destination's window offset
};
enum { IA_UPPER_INCL = 1, IA_PHASE = 2, IA_NO_IMAGE_CROSS = 4, IA_OFF_X_STRIDE = 8, IA_BOUND_ACCESSED = 16,
       IA_DENSE = 32, IA_CORNERS_DHW = 64, IA_WRAP_TO_START = 128, IA_REL = 256 };
struct Pix { bool in; int a[3], n; int base[3], bn; };
// The reading's walk (README.md): pixel 0 is the start coordinate (w, h, d, n); each next pixel adds t_W to w; past
// the last base position S_W - 1 + hi_W it returns to lo_W and carries t_H into h, likewise h into d and d into n (by
// 1). The accessed pixel is base + offset; out of the image or the batch it is zero filled.
static std::vector<Pix> walk(const I2cMap& m, const I2cRow& r, int flags) {
  const int ns = m.rank - 2;
  int lo[3], hi[3];
  for (int s = 0; s < ns; ++s) {
    const int k = (flags & IA_CORNERS_DHW) ? ns - 1 - s : s;
    lo[s] = m.lo[k]; hi[s] = m.hi[k];
  }
  int b[3] = {r.b[0], r.b[1], r.b[2]}, n = r.n;
  std::vector<Pix> out;
  bool crossed = false;
  for (int j = 0; j < m.ppc; ++j) {
    Pix p{};
    p.bn = n;
    p.in = !crossed && n >= 0 && n < m.N;
    for (int s = 0; s < ns; ++s) {
      p.base[s] = b[s];
      p.a[s] = b[s] + r.off[s] * ((flags & IA_OFF_X_STRIDE) ? m.t[s] : 1);
      p.in = p.in && p.a[s] >= 0 && p.a[s] < m.S[s];
    }
    p.n = n;
    out.push_back(p);
    for (int s = 0; s < ns; ++s) {
      b[s] += m.t[s];
      const int last = m.S[s] - 1 + hi[s] + ((flags & IA_UPPER_INCL) ? 1 : 0);
      const int at = b[s] + ((flags & IA_BOUND_ACCESSED) ? r.off[s] : 0);
      if (at <= last) break;
      b[s] = (flags & IA_WRAP_TO_START) ? r.b[s]
           : lo[s] + ((flags & IA_PHASE) ? (((r.b[s] - lo[s]) % m.t[s]) + m.t[s]) % m.t[s] : 0);
      if (s == ns - 1) { n += 1; if (flags & IA_NO_IMAGE_CROSS) crossed = true; }
    }
  }
  return out;
}
static int64_t elem_index(const I2cMap& m, int n, const int a[3], int c) {
  const int W = m.S[0], H = m.S[1], D = m.rank == 5 ? m.S[2] : 1, d = m.rank == 5 ? a[2] : 0;
  return ((((int64_t)n * D + d) * H + a[1]) * W + a[0]) * m.C + c;
}
static uint32_t row_pitch(const I2cMap& m, int flags) {
  const uint32_t rb = m.cpp * 2;
  return (flags & IA_DENSE) ? rb : std::max<uint32_t>(rb, m.span);
}
// Loads: the window image. Row j at dst + j*pitch, channel k at 2k, each byte swizzled at its absolute address.
static Image i2c_load_image(const I2cMap& m, const I2cRow& r, uint32_t dst, int flags) {
  Image img(WIN, -1);
  const auto px = walk(m, r, flags);
  const uint32_t pitch = row_pitch(m, flags);
  for (int j = 0; j < m.ppc; ++j)
    for (int k = 0; k < m.cpp; ++k) {
      const int c = r.c + k;
      const bool in = px[j].in && c >= 0 && c < m.C;
      const int64_t g = in ? 2 * elem_index(m, px[j].n, px[j].a, c) : -2;
      for (int h = 0; h < 2; ++h) {
        const uint32_t l = j * pitch + 2 * k + h;
        img[(flags & IA_REL) ? dst + swz(l, m.span) : swz(dst + l, m.span)] = in ? g + h : -2;
      }
    }
  return img;
}
// Stores: the global buffer image (guard 4096 bytes on each side): element (pixel j, c + k) <- the window bytes of
// row j, channel k; pixels or channels out of bounds write nothing.
static Image i2c_store_image(const I2cMap& m, const I2cRow& r, uint32_t dst, size_t gbytes, int flags) {
  Image img(gbytes + 8192, -1);
  const auto px = walk(m, r, flags);
  const uint32_t pitch = row_pitch(m, flags);
  for (int j = 0; j < m.ppc; ++j)
    for (int k = 0; k < m.cpp; ++k) {
      const int c = r.c + k;
      if (!(px[j].in && c >= 0 && c < m.C)) continue;
      const int64_t g = 4096 + 2 * elem_index(m, px[j].n, px[j].a, c);
      for (int h = 0; h < 2; ++h) img[g + h] = swz(dst + j * pitch + 2 * k + h, m.span);
    }
  return img;
}
static std::string pix_name(const I2cMap& m, uint16_t v) {
  if (v == 0x5A5A) return "S";
  if (v == 0) return "Z";
  if (!(v & 0x8000)) { char b[16]; snprintf(b, sizeof b, "?%04x", v); return b; }
  int pid = (v >> 6) & 0x1FF, c = v & 0x3F;
  const int W = m.S[0], H = m.S[1], D = m.rank == 5 ? m.S[2] : 1;
  const int w = pid % W, h = (pid / W) % H, d = (pid / W / H) % D, n = pid / W / H / D;
  char b[40];
  if (m.rank == 5) snprintf(b, sizeof b, "%d.%d.%d.%d:%d", n, d, h, w, c);
  else snprintf(b, sizeof b, "%d.%d.%d:%d", n, h, w, c);
  return b;
}
static std::vector<uint8_t> i2c_tensor(const I2cMap& m) {
  const int D = m.rank == 5 ? m.S[2] : 1;
  const size_t elems = (size_t)m.N * D * m.S[1] * m.S[0] * m.C;
  std::vector<uint8_t> h(2 * elems);
  for (size_t e = 0; e < elems; ++e) {
    const uint32_t c = e % m.C, pid = e / m.C;
    const uint16_t v = 0x8000 | (pid << 6) | c;
    h[2 * e] = v & 0xFF; h[2 * e + 1] = v >> 8;
  }
  return h;
}
static bool i2c_encode(const I2cMap& m, void* base, CUtensorMap* map, CUresult* res) {
  const int ns = m.rank - 2;
  cuuint64_t dims[5], strides[4];
  dims[0] = m.C;
  for (int s = 0; s < ns; ++s) dims[1 + s] = m.S[s];
  dims[m.rank - 1] = m.N;
  uint64_t st = (uint64_t)m.C * 2;
  for (int i = 0; i < m.rank - 1; ++i) { strides[i] = st; st *= dims[i + 1]; }
  cuuint32_t es[5] = {1, 1, 1, 1, 1};
  for (int s = 0; s < ns; ++s) es[1 + s] = m.t[s];
  *res = cuTensorMapEncodeIm2col(map, m.dt, m.rank, base, dims, strides, m.lo, m.hi, m.cpp, m.ppc, es,
                                 CU_TENSOR_MAP_INTERLEAVE_NONE, swzEnum(m.span), CU_TENSOR_MAP_L2_PROMOTION_NONE,
                                 CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE);
  return *res == CUDA_SUCCESS;
}
static const std::vector<std::pair<std::string, int>> kI2cAlts = {
    {"upper-corner-inclusive(last=S+hi)", IA_UPPER_INCL},
    {"wrap-keeps-stride-phase", IA_PHASE},
    {"wrap-to-start-coordinate", IA_WRAP_TO_START},
    {"no-crossing-into-next-image", IA_NO_IMAGE_CROSS},
    {"offset-times-traversal-stride", IA_OFF_X_STRIDE},
    {"box-bounds-accessed-pixel", IA_BOUND_ACCESSED},
    {"dense-rows(pitch=cpp*2)", IA_DENSE},
    {"corner-arrays-in-DHW-order", IA_CORNERS_DHW},
    {"swizzle-relative-to-dst", IA_REL}};

static void print_walk(const char* tag, const char* row, const I2cMap& m, const I2cRow& r) {
  const auto px = walk(m, r, 0);
  printf("WALK %s %s:", tag, row);
  for (int j = 0; j < m.ppc; ++j) {
    if (!px[j].in) { printf(" Z"); continue; }
    if (m.rank == 5) printf(" %d.%d.%d.%d", px[j].n, px[j].a[2], px[j].a[1], px[j].a[0]);
    else printf(" %d.%d.%d", px[j].n, px[j].a[1], px[j].a[0]);
  }
  printf("\n");
}

// store: 0 loads; 1 stores with corners 0/0; 2-9 one store each with other corners or its control (below); 10 the 5D
// stores.
static int run_i2c(bool rank5, int store) {
  // The 4D tensor (NHWC) N 2, H 7, W 9, C 64; the 5D (NDHWC) N 2, D 3, H 7, W 9, C 32.
  const CUtensorMapDataType BF = CU_TENSOR_MAP_DATA_TYPE_BFLOAT16, F16 = CU_TENSOR_MAP_DATA_TYPE_FLOAT16;
  std::vector<std::pair<I2cMap, std::vector<I2cRow>>> plan;
  if (!rank5 && !store) {
    // A: PTX example 1, CUTLASS fprop 3x3 pad 1 (lower -1, upper pad - (R-1) = -1).
    plan.push_back({{"A.lo-1.hi-1.t1.cpp64.ppc64.none", 4, 64, {9, 7, 1}, 2, {-1, -1}, {-1, -1}, {1, 1}, 64, 64, 16, BF},
                    {{"Wwrap-HtoN", 0, {5, 4}, 0, {0, 0}}, {"off22-oob", 0, {-1, -1}, 0, {2, 2}},
                     {"past-batch", 0, {3, 5}, 1, {1, 1}}}});
    // B: PTX example 2 (lower 0, upper -2, offsets 2), 64-byte rows under the 128-byte swizzle.
    plan.push_back({{"B.lo0.hi-2.t1.cpp32.ppc32.sw128", 4, 64, {9, 7, 1}, 2, {0, 0}, {-2, -2}, {1, 1}, 32, 32, 128, F16},
                    {{"ex2", 0, {0, 0}, 0, {2, 2}}, {"c32", 32, {4, 3}, 1, {2, 2}}, {"c48-chanoob", 48, {5, 4}, 1, {0, 1}}}});
    // C: PTX example 3 (traversal stride 2, offsets 1), 128-byte rows under the 128-byte swizzle.
    plan.push_back({{"C.lo-1.hi-1.t2.cpp64.ppc32.sw128", 4, 64, {9, 7, 1}, 2, {-1, -1}, {-1, -1}, {2, 2}, 64, 32, 128, BF},
                    {{"ex3", 0, {-1, -1}, 0, {1, 1}}, {"n1", 0, {3, 3}, 1, {0, 2}}, {"phase1", 0, {0, -1}, 0, {1, 1}},
                     {"ex3-dst+128", 0, {-1, -1}, 0, {1, 1}, 1152}}});
    // D: asymmetric corners (W 0..8, H -1..7), 128 pixels, offsets pushing W out.
    plan.push_back({{"D.loW0H-1.hiW0H1.t1.cpp64.ppc128.none", 4, 64, {9, 7, 1}, 2, {0, -1}, {0, 1}, {1, 1}, 64, 128, 16, BF},
                    {{"offW3", 0, {6, -1}, 0, {3, 0}}, {"offH2", 0, {0, 5}, 0, {0, 2}}}});
    // E: W stride 2 only, corners lo (-2, 0), hi (1, -3).
    plan.push_back({{"E.lo-2,0.hi1,-3.t2,1.cpp32.ppc64.none", 4, 64, {9, 7, 1}, 2, {-2, 0}, {1, -3}, {2, 1}, 32, 64, 16, F16},
                    {{"start", 0, {-2, 0}, 0, {1, 0}}, {"c16", 16, {0, 2}, 1, {0, 2}}}});
    // Dg: CUTLASS dgrad, 3x3 filter, dilation 2, padding 2 (lower = pad - (R-1)*dil = -2, upper the same at unit
    // stride), offsets multiples of the dilation.
    plan.push_back({{"Dg.lo-2.hi-2.t1.cpp64.ppc64.sw128", 4, 64, {9, 7, 1}, 2, {-2, -2}, {-2, -2}, {1, 1}, 64, 64, 128, BF},
                    {{"off42", 0, {3, 1}, 0, {4, 2}}, {"off04-n1", 0, {-2, 2}, 1, {0, 4}},
                     {"off42-dst+384", 0, {3, 1}, 0, {4, 2}, 1408}}});
  } else if (rank5 && !store) {
    plan.push_back({{"F.lo-1.hi-1.t1.cpp32.ppc64.none", 5, 32, {9, 7, 3}, 2, {-1, -1, -1}, {-1, -1, -1}, {1, 1, 1}, 32, 64, 16, BF},
                    {{"DtoN", 0, {5, 5, 1}, 0, {0, 0, 0}}, {"off122", 0, {3, 2, 0}, 1, {1, 2, 2}}}});
    plan.push_back({{"G.lo0.hi-1.t2.cpp32.ppc32.sw128", 5, 32, {9, 7, 3}, 2, {0, 0, 0}, {-1, -1, -1}, {2, 2, 2}, 32, 32, 128, F16},
                    {{"off111", 0, {0, 0, 0}, 0, {1, 1, 1}}, {"c16-past", 16, {2, 4, 0}, 1, {0, 0, 2}}}});
    plan.push_back({{"H.lo-2,-1,0.hi0,1,-1.t1,2,1.cpp32.ppc128.sw128", 5, 32, {9, 7, 3}, 2, {-2, -1, 0}, {0, 1, -1}, {1, 2, 1}, 32, 128, 128, BF},
                    {{"asym", 0, {7, 5, 1}, 0, {2, 0, 1}}}});
  } else if (store == 1) {
    // Stores, CUTLASS's no-offset corners (0, 0) (make_im2col_tma_copy with no offsets), so every base position lies
    // in the image: wraps and past the batch, a 128-byte-swizzled source with channel starts 32 and 48 (48 + 32 > C),
    // and a stride.
    plan.push_back({{"SA.lo0.hi0.t1.cpp64.ppc128.none", 4, 64, {9, 7, 1}, 2, {0, 0}, {0, 0}, {1, 1}, 64, 128, 16, BF},
                    {{"wrap-past-batch", 0, {5, 4}, 0, {0, 0}}}});
    plan.push_back({{"SB.lo0.hi0.t1.cpp32.ppc64.sw128", 4, 64, {9, 7, 1}, 2, {0, 0}, {0, 0}, {1, 1}, 32, 64, 128, BF},
                    {{"c32", 32, {5, 4}, 0, {0, 0}}, {"c48-chanoob", 48, {2, 6}, 0, {0, 0}}}});
    plan.push_back({{"SC.lo0.hi0.t2.cpp64.ppc32.none", 4, 64, {9, 7, 1}, 2, {0, 0}, {0, 0}, {2, 2}, 64, 32, 16, BF},
                    {{"stride2", 0, {0, 0}, 0, {0, 0}}}});
  } else if (store >= 2 && store <= 9) {
    // Stores through maps whose corners are not zero, each its own process (the first runs' rows of this form ended
    // their launch with cudaErrorIllegalInstruction). 2 and 4: a column reaching a base position outside the image
    // (w = -1; w = 9 and h = 7); 3, 5, 7, 8, 9: the corners (W, H) given, a column of 8 pixels that stays in the image
    // (7: 0/-2, PTX example 2's; 8: lower +1; 9: lower -1 in H alone); 6: that column with corners 0/0, the control for
    // the shorter column.
    struct V { int lo[2], hi[2], ppc; I2cRow row; };
    const I2cRow in0{"in-image", 32, {0, 0}, 0, {0, 0}}, in1{"in-image", 32, {1, 1}, 0, {0, 0}};
    const V v[] = {{{-1, -1}, {-1, -1}, 64, {"reaches-w-1", 32, {5, 4}, 0, {0, 0}}}, {{-1, -1}, {-1, -1}, 8, in0},
                   {{0, 0}, {1, 1}, 64, {"reaches-w9-h7", 32, {6, 6}, 0, {0, 0}}},   {{0, 0}, {1, 1}, 8, in0},
                   {{0, 0}, {0, 0}, 8, in0}, {{0, 0}, {-2, -2}, 8, in0}, {{1, 1}, {0, 0}, 8, in1},
                   {{0, -1}, {0, 0}, 8, in0}};
    const V& x = v[store - 2];
    char* nm = (char*)malloc(80);
    snprintf(nm, 80, "S.lo%d,%d.hi%d,%d.t1.cpp32.ppc%d.sw128", x.lo[0], x.lo[1], x.hi[0], x.hi[1], x.ppc);
    plan.push_back({{nm, 4, 64, {9, 7, 1}, 2, {x.lo[0], x.lo[1]}, {x.hi[0], x.hi[1]}, {1, 1}, 32, x.ppc, 128, BF}, {x.row}});
  } else {
    plan.push_back({{"SF.lo0.hi0.t1.cpp32.ppc64.none", 5, 32, {9, 7, 3}, 2, {0, 0, 0}, {0, 0, 0}, {1, 1, 1}, 32, 64, 16, BF},
                    {{"HtoD-DtoN-past", 0, {5, 6, 2}, 1, {0, 0, 0}}, {"HtoD", 0, {4, 6, 0}, 0, {0, 0, 0}}}});
  }
  Tally t;
  for (auto& pm : plan) {
    const I2cMap& m = pm.first;
    std::vector<uint8_t> host = i2c_tensor(m);
    const size_t gb = host.size();
    uint8_t* d_buf;
    CK(cudaMalloc(&d_buf, gb + 8192));
    uint8_t* d_t = d_buf + 4096;
    CUtensorMap map;
    CUresult res;
    if (!i2c_encode(m, d_t, &map, &res)) {
      printf("INFO encode-rejected %s: CUresult %d\n", m.name, (int)res);
      t.fails.push_back(std::string("encode:") + m.name);
      CK(cudaFree(d_buf)); continue;
    }
    for (const I2cRow& r : pm.second) {
      char row[128];
      snprintf(row, sizeof row, "%s/%s", m.name, r.name);
      Params p{};
      p.crd[0] = r.c;
      for (int s = 0; s < m.rank - 2; ++s) { p.crd[1 + s] = r.b[s]; p.off[s] = (uint16_t)r.off[s]; }
      p.crd[m.rank - 1] = r.n;
      p.dst = r.dst;
      print_walk("predicted", row, m, r);
      if (!store) {
        CK(cudaMemcpy(d_t, host.data(), gb, cudaMemcpyHostToDevice));
        const uint32_t P = m.ppc * m.cpp * 2;
        unsigned long long ex[8], ca[8];
        std::vector<uint8_t> got, got2;
        p.arm = P; p.cal = 0; p.bound_ns = EXACT_BOUND_NS;
        launch(rank5 ? I5 : I4, map, p, &got, ex);
        p.arm = P + 16; p.cal = 1; p.bound_ns = CAL_BOUND_NS;
        launch(rank5 ? I5 : I4, map, p, &got2, ca);
        const Image img = i2c_load_image(m, r, p.dst, 0);
        const long d = compare(img, host, got, 8, row, "window");
        ++t.rows; t.bytes += WIN; t.bytesBad += d; t.rowsBad += d != 0;
        printf("ROW %s c=%d base=(%d,%d,%d) n=%d off=(%d,%d,%d) P=%u bytes=%u differ=%ld\n", row, r.c, r.b[0], r.b[1],
               r.b[2], r.n, r.off[0], r.off[1], r.off[2], P, WIN, d);
        credit_line(t, row, P, ex, ca);
        std::vector<std::pair<std::string, Image>> alts;
        for (const auto& a : kI2cAlts) alts.push_back({a.first, i2c_load_image(m, r, p.dst, a.second)});
        judge_alts(t, img, alts, host, got);
        // The measured map: per shared row j (the reading's pitch and swizzle), channel 0's and the last channel's word.
        const uint32_t pitch = row_pitch(m, 0);
        printf("MAP %s:", row);
        for (int j = 0; j < m.ppc; ++j) {
          const uint32_t o0 = swz(p.dst + j * pitch, m.span), o1 = swz(p.dst + j * pitch + 2 * (m.cpp - 1), m.span);
          printf(" %s|%s", pix_name(m, got[o0] | (got[o0 + 1] << 8)).c_str(),
                 pix_name(m, got[o1] | (got[o1 + 1] << 8)).c_str());
        }
        printf("\n");
      } else {
        CK(cudaMemset(d_buf, SENT, gb + 8192));
        unsigned long long ex[8];
        launch(rank5 ? S5 : S4, map, p, nullptr, ex);
        std::vector<uint8_t> got(gb + 8192);
        CK(cudaMemcpy(got.data(), d_buf, gb + 8192, cudaMemcpyDeviceToHost));
        // the window's bytes as the kernel labels them: word o/2 holds 0x8000 | o/2
        std::vector<uint8_t> wsrc(WIN);
        for (uint32_t o = 0; o < WIN; o += 2) { const uint16_t v = 0x8000 | (o / 2); wsrc[o] = v & 0xFF; wsrc[o + 1] = v >> 8; }
        const Image img = i2c_store_image(m, r, p.dst, gb, 0);
        const long d = compare(img, wsrc, got, 8, row, "global");
        long written = 0;
        for (size_t i = 0; i < got.size(); i += 2) written += !(got[i] == SENT && got[i + 1] == SENT);
        ++t.rows; t.bytes += got.size(); t.bytesBad += d; t.rowsBad += d != 0;
        printf("ROW %s c=%d base=(%d,%d,%d) n=%d store completed=%llu global_bytes=%zu words_written=%ld differ=%ld\n",
               row, r.c, r.b[0], r.b[1], r.b[2], r.n, ex[0], got.size(), written, d);
        if (ex[0] != 1) t.fails.push_back(std::string("store-incomplete:") + row);
        std::vector<std::pair<std::string, Image>> alts;
        for (const auto& a : kI2cAlts) alts.push_back({a.first, i2c_store_image(m, r, p.dst, gb, a.second)});
        judge_alts(t, img, alts, wsrc, got);
        // The measured map: per shared row j, the global pixel its channel 0 word reached (or '-' nowhere).
        std::map<uint16_t, size_t> where;
        for (size_t i = 4096; i + 1 < 4096 + gb; i += 2) where[got[i] | (got[i + 1] << 8)] = (i - 4096) / 2;
        const uint32_t pitch = row_pitch(m, 0);
        printf("MAP %s:", row);
        for (int j = 0; j < m.ppc; ++j) {
          const uint16_t v = 0x8000 | (swz(p.dst + j * pitch, m.span) / 2);
          auto it = where.find(v);
          if (it == where.end()) { printf(" -"); continue; }
          printf(" %s", pix_name(m, host[2 * it->second] | (host[2 * it->second + 1] << 8)).c_str());
        }
        printf("\n");
      }
    }
    CK(cudaFree(d_buf));
  }
  return verdict(t);
}

// ---------------------------------------------------------------- main
int main(int argc, char** argv) {
  const char* modes[] = {"g4-u8", "g4-bf16", "g4-u32", "i2c-4d", "i2c-5d", "st-4d", "st-5d",
                         "st-4d-zero-ctl", "st-4d-neg-ctl", "st-4d-neg", "st-4d-upper-ctl", "st-4d-upper",
                         "st-4d-hi-2-ctl", "st-4d-lo1-ctl", "st-4d-loH-1-ctl"};
  if (argc != 2) {
    printf("usage: tmamodes <mode>; modes:");
    for (const char* m : modes) printf(" %s", m);
    printf("\n");
    return 2;
  }
  g_mode = argv[1];
  cudaDeviceProp prop;
  CK(cudaGetDeviceProperties(&prop, 0));
  int drv = 0;
  CK(cudaDriverGetVersion(&drv));
  printf("device %s cc %d.%d driver %d\n", prop.name, prop.major, prop.minor, drv);
  if (prop.major != 10 || prop.minor != 3) { printf("SKIP built for sm_103a (B300)\nVERDICT %s FAIL not-a-B300\n", g_mode); return 1; }
  CK(cudaMalloc(&d_out, WIN));
  CK(cudaMalloc(&d_info, 8 * sizeof(unsigned long long)));
  const std::string m = argv[1];
  int rc;
  if (m == "g4-u8") rc = run_g4(1);
  else if (m == "g4-bf16") rc = run_g4(2);
  else if (m == "g4-u32") rc = run_g4(4);
  else if (m == "i2c-4d") rc = run_i2c(false, 0);
  else if (m == "i2c-5d") rc = run_i2c(true, 0);
  else if (m == "st-4d") rc = run_i2c(false, 1);
  else if (m == "st-4d-neg") rc = run_i2c(false, 2);
  else if (m == "st-4d-neg-ctl") rc = run_i2c(false, 3);
  else if (m == "st-4d-upper") rc = run_i2c(false, 4);
  else if (m == "st-4d-upper-ctl") rc = run_i2c(false, 5);
  else if (m == "st-4d-zero-ctl") rc = run_i2c(false, 6);
  else if (m == "st-4d-hi-2-ctl") rc = run_i2c(false, 7);
  else if (m == "st-4d-lo1-ctl") rc = run_i2c(false, 8);
  else if (m == "st-4d-loH-1-ctl") rc = run_i2c(false, 9);
  else if (m == "st-5d") rc = run_i2c(true, 10);
  else { printf("no such mode %s\n", argv[1]); return 2; }
  CK(cudaDeviceSynchronize());
  return rc;
}
