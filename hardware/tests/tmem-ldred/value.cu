// T1881: the reduction register of tcgen05.ld.red, bit for bit. Every thread of a warpgroup stores a row of N words to its own
// lane, loads it with .red, and keeps the registers, the reduction and a software fold (PTX max/min over the same words in
// register order). The host judges each reduction against ref(), PTX's max.f32/min.f32 pseudocode folded over the row.
// All other cells of the warpgroup's Tensor Memory hold a value that would win any reduction it leaked into.
// Usage: value [pairs]    pairs: also print the table of .x2 results over all ordered pairs of special values.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <random>
#include <string>
#include <vector>
#include <cuda_runtime.h>
#include "regs.h"
#define DEV __device__ __forceinline__
#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { printf("CUDA error line %d: %s\n", __LINE__, cudaGetErrorString(e_)); exit(2); } } while (0)

DEV void wait_st() { asm volatile("tcgen05.wait::st.sync.aligned;" ::: "memory"); }
DEV void wait_ld() { asm volatile("tcgen05.wait::ld.sync.aligned;" ::: "memory"); }
DEV void tc_sync() {
  asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
  __syncthreads();
  asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
}

// One tested form: shape, N registers, the operation's PTX suffix, and its parts for the host. SPLIT 0 is .32x32b.
#define DEFOP(NAME, N_, SPLIT_, MAXOP, ABS, NANOP, TY, SUFFIX, STEP)                                                        \
  struct NAME {                                                                                                             \
    static constexpr int N = N_, split = SPLIT_; static constexpr bool isMax = MAXOP, abs = ABS, nan = NANOP;               \
    static constexpr char ty = TY;                                                                                          \
    static const char* suffix() { return SUFFIX; }                                                                          \
    DEV static void ld(uint32_t a, uint32_t* r, uint32_t& red) {                                                            \
      if constexpr (SPLIT_ == 0)                                                                                            \
        asm volatile("tcgen05.ld.red.sync.aligned.32x32b.x" #N_ "." SUFFIX " {" RL##N_ "}, " NR##N_ ", [" NA##N_ "];"       \
                     : RO##N_(0), "=r"(red) : "r"(a) : "memory");                                                           \
      else                                                                                                                  \
        asm volatile("tcgen05.ld.red.sync.aligned.16x32bx2.x" #N_ "." SUFFIX " {" RL##N_ "}, " NR##N_ ", [" NA##N_ "], " #SPLIT_ ";" \
                     : RO##N_(0), "=r"(red) : "r"(a) : "memory");                                                           \
    }                                                                                                                       \
    DEV static void st(uint32_t a, const uint32_t* r) {                                                                     \
      if constexpr (SPLIT_ == 0)                                                                                            \
        asm volatile("tcgen05.st.sync.aligned.32x32b.x" #N_ ".b32 [" NR##N_ "], {" RL##N_ "};" :: RI##N_(0), "r"(a) : "memory"); \
      else                                                                                                                  \
        asm volatile("tcgen05.st.sync.aligned.16x32bx2.x" #N_ ".b32 [" NR##N_ "], " #SPLIT_ ", {" RL##N_ "};" :: RI##N_(0), "r"(a) : "memory"); \
    }                                                                                                                       \
    DEV static uint32_t step(uint32_t x, uint32_t y) { uint32_t d; asm volatile(STEP " %0, %1, %2;" : "=r"(d) : "r"(x), "r"(y)); return d; } \
  };
#define F32S(X, T, N, S)                                                                                                    \
  X(T##max, N, S, true, false, false, 'f', "max.f32", "max.f32") X(T##max_abs, N, S, true, true, false, 'f', "max.abs.f32", "max.f32")  \
  X(T##max_nan, N, S, true, false, true, 'f', "max.NaN.f32", "max.NaN.f32") X(T##max_abs_nan, N, S, true, true, true, 'f', "max.abs.NaN.f32", "max.NaN.f32") \
  X(T##min, N, S, false, false, false, 'f', "min.f32", "min.f32") X(T##min_abs, N, S, false, true, false, 'f', "min.abs.f32", "min.f32")  \
  X(T##min_nan, N, S, false, false, true, 'f', "min.NaN.f32", "min.NaN.f32") X(T##min_abs_nan, N, S, false, true, true, 'f', "min.abs.NaN.f32", "min.NaN.f32")
#define INTS(X, T, N, S)                                                                                                    \
  X(T##max_u, N, S, true, false, false, 'u', "max.u32", "max.u32") X(T##min_u, N, S, false, false, false, 'u', "min.u32", "min.u32") \
  X(T##max_s, N, S, true, false, false, 's', "max.s32", "max.s32") X(T##min_s, N, S, false, false, false, 's', "min.s32", "min.s32")
#define OPS(X) F32S(X, x2_, 2, 0) INTS(X, x2_, 2, 0) F32S(X, x32_, 32, 0) INTS(X, x32_, 32, 0) F32S(X, x128_, 128, 0) INTS(X, x128_, 128, 0) \
  F32S(X, h2_, 2, 2) INTS(X, h2_, 2, 2) F32S(X, h8_, 8, 8) INTS(X, h8_, 8, 8)
OPS(DEFOP)

// in: rows of N words, row b * 128 + tid the row of thread tid in batch b. out: the N data registers, then red, then fold.
template <class OP>
__global__ void __launch_bounds__(128, 1) k(const uint32_t* in, uint32_t* out, int batches, uint32_t winner) {
  __shared__ uint32_t slot;
  constexpr int N = OP::N;
  const uint32_t tid = threadIdx.x, w = tid / 32;
  if (w == 0) {
    asm volatile("tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [%0], 512;" :: "r"((uint32_t)__cvta_generic_to_shared(&slot)) : "memory");
    asm volatile("tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;" ::: "memory");
  }
  tc_sync();
  const uint32_t base = slot, quarter = base + ((32u * w) << 16);
  const uint32_t lane0 = OP::split ? quarter + ((16u * (w & 1u)) << 16) : quarter;
  { uint32_t r[32];
#pragma unroll
    for (int j = 0; j < 32; j++) r[j] = winner;
    for (uint32_t c = 0; c < 512; c += 32) asm volatile("tcgen05.st.sync.aligned.32x32b.x32.b32 [%32], {" RL32 "};" :: RI32(0), "r"(quarter + c) : "memory");
    wait_st(); }
  constexpr uint32_t span = OP::split ? 2 * N : N;
  for (int b = blockIdx.x; b < batches; b += gridDim.x) {
    const size_t row = (size_t)b * 128 + tid;
    const uint32_t a = lane0 + (b * span) % 512;
    uint32_t v[N], r[N], red;
#pragma unroll
    for (int j = 0; j < N; j++) v[j] = in[row * N + j];
    OP::st(a, v); wait_st();
    OP::ld(a, r, red); wait_ld();
    const uint32_t m = OP::abs ? 0x7fffffffu : 0xffffffffu;
    uint32_t f = v[0] & m;
#pragma unroll
    for (int j = 1; j < N; j++) f = OP::step(f, v[j] & m);
    uint32_t* o = out + row * (N + 2);
#pragma unroll
    for (int j = 0; j < N; j++) o[j] = r[j];
    o[N] = red; o[N + 1] = f;
#pragma unroll
    for (int j = 0; j < N; j++) v[j] = winner;
    OP::st(a, v); wait_st();
  }
  tc_sync();
  if (w == 0) asm volatile("tcgen05.dealloc.cta_group::1.sync.aligned.b32 %0, 512;" :: "r"(base) : "memory");
}

// ---------------------------------------------------------------- the reference: S:12500-12600, one step, then the fold
static const uint32_t CANON = 0x7fffffffu;
static float asf(uint32_t x) { float f; memcpy(&f, &x, 4); return f; }
static bool isnanb(uint32_t x) { return (x & 0x7fffffffu) > 0x7f800000u; }
struct Op { int N, split; bool isMax, abs, nan; char ty; };
static uint32_t step(const Op& o, uint32_t x, uint32_t y) {
  if (o.ty == 'u') return (x > y) == o.isMax ? x : y;
  if (o.ty == 's') return ((int32_t)x > (int32_t)y) == o.isMax ? x : y;
  const bool nx = isnanb(x), ny = isnanb(y);
  if (o.nan ? nx || ny : nx && ny) return CANON;
  if (nx) return y;
  if (ny) return x;
  const float fx = asf(x), fy = asf(y);
  const bool gt = fx == fy ? !(x >> 31) && (y >> 31) : fx > fy;   // +0.0 > -0.0; equal values otherwise have equal bits
  return gt == o.isMax ? x : y;
}
static uint32_t ref(const Op& o, const uint32_t* v, int n, bool rev = false) {
  auto at = [&](int j) { return v[rev ? n - 1 - j : j] & (o.abs ? 0x7fffffffu : 0xffffffffu); };
  uint32_t a = at(0);
  for (int j = 1; j < n; j++) a = step(o, a, at(j));
  return a;
}

static const std::vector<uint32_t> SPECIAL = {
  0x00000000, 0x80000000, 0x7f800000, 0xff800000, 0x00000001, 0x80000001, 0x007fffff, 0x807fffff, 0x00400000, 0x80000002,
  0x00800000, 0x80800000, 0x3f800000, 0xbf800000, 0xc0200000, 0x40200000, 0x7f7fffff, 0xff7fffff,
  0x7fc00000, 0xffc00000, 0x7fffffff, 0xffffffff, 0x7f800001, 0xff800001, 0x7fbfffff, 0xffbfffff, 0x7fc12345, 0xffc54321, 0x7f812345 };
static const std::vector<uint32_t> INTS_ = {0, 1, 2, 0x7ffffffe, 0x7fffffff, 0x80000000, 0x80000001, 0xfffffffe, 0xffffffff, 0x12345678, 0xedcba987};
static const char* FCAT[] = {"all ordered pairs of the 29 specials", "random specials", "normal floats, 1 to 3 NaNs", "NaNs, 1 to 3 numbers", "all NaN", "zeros of both signs", "zeros of both signs and NaNs", "subnormals and zeros", "one distinguished value, each column in turn", "random normal floats", "random bits"};
static const char* ICAT[] = {"all ordered pairs of the 11 specials", "random specials", "one distinguished value, each column in turn", "random bits"};

struct Rows { std::vector<uint32_t> v; std::vector<int> cat; int n; };
static Rows rowsF(int N, int per) {
  std::mt19937 g(1881 + N); Rows R; R.n = N;
  std::vector<uint32_t> nans, nums; for (uint32_t s : SPECIAL) (isnanb(s) ? nans : nums).push_back(s);
  auto pick = [&](const std::vector<uint32_t>& t) { return t[g() % t.size()]; };
  auto normal = [&] { return (g() & 0x807fffffu) | ((100 + g() % 56) << 23); };
  auto nan = [&] { return g() % 2 ? pick(nans) : 0x7f800000u | (g() & 0x80000000u) | (1 + g() % 0x7fffff); };
  if (N == 2) for (int rep = 0; rep < 8; rep++) for (uint32_t a : SPECIAL) for (uint32_t b : SPECIAL) { R.v.push_back(a); R.v.push_back(b); R.cat.push_back(0); }
  for (int c = 1; c <= 10; c++) for (int i = 0; i < per; i++) {
    std::vector<uint32_t> r(N);
    if (c == 1) for (auto& x : r) x = pick(SPECIAL);
    if (c == 2) { for (auto& x : r) x = normal(); for (int k = 1 + g() % 3; k--;) r[g() % N] = nan(); }
    if (c == 3) { for (auto& x : r) x = nan(); for (int k = 1 + g() % 3; k--;) r[g() % N] = g() % 2 ? normal() : pick(nums); }
    if (c == 4) for (auto& x : r) x = nan();
    if (c == 5) for (auto& x : r) x = g() << 31;
    if (c == 6) for (auto& x : r) x = g() % 2 ? nan() : g() << 31;
    if (c == 7) for (auto& x : r) x = g() % 4 ? g() & 0x807fffffu : g() << 31;
    if (c == 8) { const uint32_t bg = pick(SPECIAL), one = pick(SPECIAL); for (auto& x : r) x = bg; r[i % N] = one; }
    if (c == 9) for (auto& x : r) x = normal();
    if (c == 10) for (auto& x : r) x = g();
    R.v.insert(R.v.end(), r.begin(), r.end()); R.cat.push_back(c);
  }
  return R;
}
static Rows rowsI(int N, int per) {
  std::mt19937 g(1882 + N); Rows R; R.n = N;
  auto pick = [&] { return INTS_[g() % INTS_.size()]; };
  if (N == 2) for (int rep = 0; rep < 8; rep++) for (uint32_t a : INTS_) for (uint32_t b : INTS_) { R.v.push_back(a); R.v.push_back(b); R.cat.push_back(0); }
  for (int c = 1; c <= 3; c++) for (int i = 0; i < per; i++) {
    const uint32_t bg = pick(), one = pick();
    for (int j = 0; j < N; j++) R.v.push_back(c == 1 ? pick() : c == 2 ? (j == i % N ? one : bg) : g());
    R.cat.push_back(c);
  }
  return R;
}

static std::map<std::string, std::map<std::pair<uint32_t, uint32_t>, uint32_t>> pairTab;
template <class OP>
static void run(const char* name) {
  const Op o{OP::N, OP::split, OP::isMax, OP::abs, OP::nan, OP::ty};
  const bool f = OP::ty == 'f'; const int N = OP::N;
  Rows R = f ? rowsF(N, 2048) : rowsI(N, 2048);
  while (R.cat.size() % 128) { for (int j = 0; j < N; j++) R.v.push_back(R.v[j]); R.cat.push_back(R.cat[0]); }
  const size_t rows = R.cat.size(); const int batches = rows / 128;
  uint32_t *din, *dout; std::vector<uint32_t> out(rows * (N + 2));
  CK(cudaMalloc(&din, R.v.size() * 4)); CK(cudaMalloc(&dout, out.size() * 4));
  CK(cudaMemcpy(din, R.v.data(), R.v.size() * 4, cudaMemcpyHostToDevice)); CK(cudaMemset(dout, 0xA5, out.size() * 4));
  const uint32_t winner = OP::ty == 'u' ? (o.isMax ? ~0u : 0u) : OP::ty == 's' ? (o.isMax ? 0x7fffffffu : 0x80000000u) : o.isMax ? 0x7f800000u : o.abs ? 0u : 0xff800000u;
  k<OP><<<batches < 32 ? batches : 32, 128>>>(din, dout, batches, winner);
  CK(cudaGetLastError()); CK(cudaDeviceSynchronize());
  CK(cudaMemcpy(out.data(), dout, out.size() * 4, cudaMemcpyDeviceToHost)); CK(cudaFree(din)); CK(cudaFree(dout));
  // own: the thread's own registers. lane: both halves of its lane (.16x32bx2 only), registers of threads l and l + 16 of the warp.
  size_t dataBad = 0, own = 0, lane = 0, differ = 0, ownD = 0, laneD = 0, fold = 0, order = 0, alone = 0, foldRef = 0;
  size_t tellFlush = 0, tellZero = 0;   // rows on which another rule would give other bits: subnormals flushed; a zero of the other sign
  std::map<int, std::pair<size_t, size_t>> cat; std::map<uint32_t, size_t> nanBits; int shown = 0;
  std::vector<uint32_t> want(rows);
  for (size_t i = 0; i < rows; i++) want[i] = ref(o, &R.v[i * N], N);
  for (size_t i = 0; i < rows; i++) {
    const uint32_t *v = &R.v[i * N], *q = &out[i * (N + 2)], red = q[N], fo = q[N + 1];
    for (int j = 0; j < N; j++) dataBad += q[j] != v[j];
    uint32_t both = want[i];
    if (o.split) both = step(o, want[i & ~(size_t)16], want[i | 16]);
    own += red == want[i]; lane += red == both; fold += red == fo; order += want[i] != ref(o, v, N, true); foldRef += fo == want[i];
    if (both != want[i]) { differ++; ownD += red == want[i]; laneD += red == both; }
    if (f && isnanb(red)) nanBits[red]++;
    if (f) {
      std::vector<uint32_t> z(v, v + N); bool pos = false, neg = false;
      for (auto& x : z) { pos |= x == 0; neg |= x == 0x80000000u; if (!(x & 0x7f800000u)) x &= 0x80000000u; }
      tellFlush += ref(o, z.data(), N) != want[i];
      tellZero += !(want[i] & 0x7fffffffu) && pos && neg && !o.abs;
    }
    bool u = true; for (size_t t = i & ~(size_t)127; t < (i | 127) + 1; t++) u &= t == i || want[t] != want[i];
    alone += u;
    auto& c = cat[R.cat[i]]; c.first++; c.second += red != want[i];
    if (red != want[i] && shown++ < 4) { printf("  DIFFERS row %zu (%s): red %08x ref %08x fold %08x; inputs", i, (f ? FCAT : ICAT)[R.cat[i]], red, want[i], fo); for (int j = 0; j < N && j < 8; j++) printf(" %08x", v[j]); printf("%s\n", N > 8 ? " ..." : ""); }
    if (f && !o.split && N == 2 && R.cat[i] == 0) {
      auto it = pairTab[OP::suffix()].emplace(std::make_pair(v[0], v[1]), red);
      if (it.first->second != red) printf("  UNSTABLE pair %08x %08x: %08x and %08x\n", v[0], v[1], it.first->second, red);
    }
  }
  printf("%s.x%d.%-16s rows %zu  red=ref %zu differ %zu | red=fold %zu fold=ref %zu | data words %zu differ %zu | own value unique in the CTA %zu | ref depends on the order %zu",
         o.split ? ".16x32bx2" : ".32x32b", N, OP::suffix(), rows, own, rows - own, fold, foldRef, rows * N, dataBad, alone, order);
  if (o.split) printf(" | half and lane differ %zu: red=half %zu red=lane %zu", differ, ownD, laneD);
  if (f) printf(" | flushing subnormals would differ %zu, zeros of the other sign %zu", tellFlush, tellZero);
  if (!nanBits.empty()) { printf(" | NaN results"); for (auto& n : nanBits) printf(" %08x:%zu", n.first, n.second); }
  printf("\n");
  if (rows - own) for (auto& c : cat) printf("  %-46s rows %zu differ %zu\n", (f ? FCAT : ICAT)[c.first], c.second.first, c.second.second);
  fflush(stdout);
}

int main(int argc, char** argv) {
  cudaDeviceProp p; CK(cudaGetDeviceProperties(&p, 0)); int d; cudaDriverGetVersion(&d);
  printf("device %s cc %d.%d SMs %d driver API %d\n", p.name, p.major, p.minor, p.multiProcessorCount, d);
  { std::map<int, size_t> c, e; for (int x : rowsF(32, 2048).cat) c[x]++; for (int x : rowsI(32, 2048).cat) e[x]++;
    printf("float rows per kind (.x2 adds 8 x all ordered pairs of the 29 specials):"); for (auto& x : c) printf(" %s %zu;", FCAT[x.first], x.second);
    printf("\ninteger rows per kind (.x2 adds 8 x all ordered pairs of the 11 specials):"); for (auto& x : e) printf(" %s %zu;", ICAT[x.first], x.second); printf("\n"); }
#define GO(NAME, ...) run<NAME>(#NAME);
  OPS(GO)
  if (argc > 1 && !strcmp(argv[1], "pairs")) {
    printf("\n.32x32b.x2 over all ordered pairs of special values: row = register 0, column = register 1, both in this order:\n");
    for (size_t i = 0; i < SPECIAL.size(); i++) printf("%2zu %08x%s", i, SPECIAL[i], i % 10 == 9 || i + 1 == SPECIAL.size() ? "\n" : "  ");
    printf("0 = register 0's bits, 1 = register 1's bits (after |.| under .abs), '=' = both have those bits, N = 7fffffff, ? = anything else\n");
    for (auto& t : pairTab) {
      printf("\n%s\n", t.first.c_str());
      const uint32_t m = t.first.find("abs") != std::string::npos ? 0x7fffffffu : ~0u;
      for (size_t i = 0; i < SPECIAL.size(); i++) { printf("%2zu ", i);
        for (size_t j = 0; j < SPECIAL.size(); j++) { const uint32_t a = SPECIAL[i] & m, b = SPECIAL[j] & m, r = t.second[{SPECIAL[i], SPECIAL[j]}];
          putchar(r == 0x7fffffffu ? 'N' : r == a && r == b ? '=' : r == a ? '0' : r == b ? '1' : '?'); } printf("\n"); }
    }
  }
  return 0;
}
