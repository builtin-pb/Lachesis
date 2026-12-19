// mma-sync-shapes: the mma.sync forms a Blackwell corpus uses beyond the recorded m16n8k16 f16/bf16 and m16n8k8 tf32 paths,
// on the B300 (sm_103a). Per form: (1) the fragment layout of A, B, C and D by labelled operands against PTX's figures
// (S:32493-32670, S:32671-32760, S:33039-33290, S:33588-33910); (2) every cell against a predictor and alternatives that
// must each fail somewhere; (3) fixed edge vectors. One mode per form family: ./test <mode>; ./test --list.
// Every instruction is an asm volatile with the corpus's exact spelling; operands are loaded from global memory at run
// time, one MMA per warp per trial. README.md says what each mode decides and what PASS means.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <cmath>
#include <climits>
#include <vector>
#include <string>
#include <map>
#include <random>
#include <algorithm>
#include <csignal>
#include <unistd.h>
#include <cuda_runtime.h>

// ---------------------------------------------------------------- device
// NA, NB, NC: 32-bit words per lane of A, B and C (= D). Each macro is one operand-count pattern.
#define OP_A4B2_F4(NAME, INSTR) struct NAME { static constexpr int NA = 4, NB = 2, NC = 4; \
  static __device__ __forceinline__ void run(const uint32_t* a, const uint32_t* b, const uint32_t* c, uint32_t* d) { \
    float o0, o1, o2, o3; \
    asm volatile(INSTR " {%0,%1,%2,%3}, {%4,%5,%6,%7}, {%8,%9}, {%10,%11,%12,%13};" \
      : "=f"(o0), "=f"(o1), "=f"(o2), "=f"(o3) \
      : "r"(a[0]), "r"(a[1]), "r"(a[2]), "r"(a[3]), "r"(b[0]), "r"(b[1]), \
        "f"(__uint_as_float(c[0])), "f"(__uint_as_float(c[1])), "f"(__uint_as_float(c[2])), "f"(__uint_as_float(c[3]))); \
    d[0] = __float_as_uint(o0); d[1] = __float_as_uint(o1); d[2] = __float_as_uint(o2); d[3] = __float_as_uint(o3); } };
#define OP_A4B2_R2(NAME, INSTR) struct NAME { static constexpr int NA = 4, NB = 2, NC = 2; \
  static __device__ __forceinline__ void run(const uint32_t* a, const uint32_t* b, const uint32_t* c, uint32_t* d) { \
    asm volatile(INSTR " {%0,%1}, {%2,%3,%4,%5}, {%6,%7}, {%8,%9};" \
      : "=r"(d[0]), "=r"(d[1]) \
      : "r"(a[0]), "r"(a[1]), "r"(a[2]), "r"(a[3]), "r"(b[0]), "r"(b[1]), "r"(c[0]), "r"(c[1])); } };
#define OP_A4B2_R4(NAME, INSTR) struct NAME { static constexpr int NA = 4, NB = 2, NC = 4; \
  static __device__ __forceinline__ void run(const uint32_t* a, const uint32_t* b, const uint32_t* c, uint32_t* d) { \
    asm volatile(INSTR " {%0,%1,%2,%3}, {%4,%5,%6,%7}, {%8,%9}, {%10,%11,%12,%13};" \
      : "=r"(d[0]), "=r"(d[1]), "=r"(d[2]), "=r"(d[3]) \
      : "r"(a[0]), "r"(a[1]), "r"(a[2]), "r"(a[3]), "r"(b[0]), "r"(b[1]), "r"(c[0]), "r"(c[1]), "r"(c[2]), "r"(c[3])); } };
#define OP_A2B1_F4(NAME, INSTR) struct NAME { static constexpr int NA = 2, NB = 1, NC = 4; \
  static __device__ __forceinline__ void run(const uint32_t* a, const uint32_t* b, const uint32_t* c, uint32_t* d) { \
    float o0, o1, o2, o3; \
    asm volatile(INSTR " {%0,%1,%2,%3}, {%4,%5}, {%6}, {%7,%8,%9,%10};" \
      : "=f"(o0), "=f"(o1), "=f"(o2), "=f"(o3) \
      : "r"(a[0]), "r"(a[1]), "r"(b[0]), \
        "f"(__uint_as_float(c[0])), "f"(__uint_as_float(c[1])), "f"(__uint_as_float(c[2])), "f"(__uint_as_float(c[3]))); \
    d[0] = __float_as_uint(o0); d[1] = __float_as_uint(o1); d[2] = __float_as_uint(o2); d[3] = __float_as_uint(o3); } };
#define OP_A2B1_R2(NAME, INSTR) struct NAME { static constexpr int NA = 2, NB = 1, NC = 2; \
  static __device__ __forceinline__ void run(const uint32_t* a, const uint32_t* b, const uint32_t* c, uint32_t* d) { \
    asm volatile(INSTR " {%0,%1}, {%2,%3}, {%4}, {%5,%6};" \
      : "=r"(d[0]), "=r"(d[1]) : "r"(a[0]), "r"(a[1]), "r"(b[0]), "r"(c[0]), "r"(c[1])); } };
#define OP_A1B1_R2(NAME, INSTR) struct NAME { static constexpr int NA = 1, NB = 1, NC = 2; \
  static __device__ __forceinline__ void run(const uint32_t* a, const uint32_t* b, const uint32_t* c, uint32_t* d) { \
    asm volatile(INSTR " {%0,%1}, {%2}, {%3}, {%4,%5};" \
      : "=r"(d[0]), "=r"(d[1]) : "r"(a[0]), "r"(b[0]), "r"(c[0]), "r"(c[1])); } };
// m8n8k4 f64: A one .f64, B one .f64, C and D two .f64 (word counts 2, 2, 4).
struct Op_m8n8k4_f64 { static constexpr int NA = 2, NB = 2, NC = 4;
  static __device__ __forceinline__ void run(const uint32_t* a, const uint32_t* b, const uint32_t* c, uint32_t* d) {
    double o0, o1;
    asm volatile("mma.sync.aligned.m8n8k4.row.col.f64.f64.f64.f64 {%0,%1}, {%2}, {%3}, {%4,%5};"
      : "=d"(o0), "=d"(o1)
      : "d"(__hiloint2double(a[1], a[0])), "d"(__hiloint2double(b[1], b[0])),
        "d"(__hiloint2double(c[1], c[0])), "d"(__hiloint2double(c[3], c[2])));
    d[0] = (uint32_t)__double2loint(o0); d[1] = (uint32_t)__double2hiint(o0);
    d[2] = (uint32_t)__double2loint(o1); d[3] = (uint32_t)__double2hiint(o1); } };

#define F8F(A, B) OP_A4B2_F4(Op_k32_f32_##A##_##B, "mma.sync.aligned.m16n8k32.row.col.f32." #A "." #B ".f32")
#define F8H(A, B) OP_A4B2_R2(Op_k32_f16_##A##_##B, "mma.sync.aligned.m16n8k32.row.col.f16." #A "." #B ".f16")
F8F(e4m3, e4m3) F8F(e4m3, e5m2) F8F(e5m2, e4m3) F8F(e5m2, e5m2)
F8H(e4m3, e4m3) F8H(e4m3, e5m2) F8H(e5m2, e4m3) F8H(e5m2, e5m2)
OP_A2B1_F4(Op_k8_f32_f16, "mma.sync.aligned.m16n8k8.row.col.f32.f16.f16.f32")
OP_A2B1_R2(Op_k8_f16_f16, "mma.sync.aligned.m16n8k8.row.col.f16.f16.f16.f16")
OP_A2B1_F4(Op_k8_f32_bf16, "mma.sync.aligned.m16n8k8.row.col.f32.bf16.bf16.f32")
// The corpus spells m16n8k32 and m16n8k64 with .satfinite last, m8n8k16 and m8n8k32 with it after .col (PTX's place).
#define I32S(A, B) OP_A4B2_R4(Op_k32_sat_##A##_##B, "mma.sync.aligned.m16n8k32.row.col.s32." #A "." #B ".s32.satfinite")
#define I32W(A, B) OP_A4B2_R4(Op_k32_wrap_##A##_##B, "mma.sync.aligned.m16n8k32.row.col.s32." #A "." #B ".s32")
#define I64S(A, B) OP_A4B2_R4(Op_k64_sat_##A##_##B, "mma.sync.aligned.m16n8k64.row.col.s32." #A "." #B ".s32.satfinite")
#define I64W(A, B) OP_A4B2_R4(Op_k64_wrap_##A##_##B, "mma.sync.aligned.m16n8k64.row.col.s32." #A "." #B ".s32")
I32S(s8, s8) I32S(s8, u8) I32S(u8, s8) I32S(u8, u8) I32W(s8, s8) I32W(s8, u8) I32W(u8, s8) I32W(u8, u8)
I64S(s4, s4) I64S(s4, u4) I64S(u4, s4) I64S(u4, u4) I64W(s4, s4) I64W(s4, u4) I64W(u4, s4) I64W(u4, u4)
OP_A1B1_R2(Op_m8k16_sat, "mma.sync.aligned.m8n8k16.row.col.satfinite.s32.s8.s8.s32")
OP_A1B1_R2(Op_m8k16_wrap, "mma.sync.aligned.m8n8k16.row.col.s32.s8.s8.s32")
OP_A1B1_R2(Op_m8k32_sat, "mma.sync.aligned.m8n8k32.row.col.satfinite.s32.s4.s4.s32")
OP_A1B1_R2(Op_m8k32_wrap, "mma.sync.aligned.m8n8k32.row.col.s32.s4.s4.s32")

// One trial per warp: lane l of warp w reads its A, B and C words from A[(32w + l) * NA + i] etc. and writes D likewise.
template <class Op>
__global__ void __launch_bounds__(128) probe(const uint32_t* __restrict__ A, const uint32_t* __restrict__ B,
                                             const uint32_t* __restrict__ C, uint32_t* __restrict__ D, int trials) {
  const int w = blockIdx.x * 4 + (threadIdx.x >> 5), lane = threadIdx.x & 31;
  if (w >= trials) return;                                       // whole warps only: the MMA stays warp-aligned
  const size_t t = (size_t)w * 32 + lane;
  uint32_t a[Op::NA], b[Op::NB], c[Op::NC], d[Op::NC];
#pragma unroll
  for (int i = 0; i < Op::NA; ++i) a[i] = A[t * Op::NA + i];
#pragma unroll
  for (int i = 0; i < Op::NB; ++i) b[i] = B[t * Op::NB + i];
#pragma unroll
  for (int i = 0; i < Op::NC; ++i) c[i] = C[t * Op::NC + i];
  Op::run(a, b, c, d);
#pragma unroll
  for (int i = 0; i < Op::NC; ++i) D[t * Op::NC + i] = d[i];
}

// ---------------------------------------------------------------- host: forms
enum Ty { E4M3, E5M2, F16, BF16, F32, F64, S8, U8, S4, U4, S32 };
static int tbits(Ty t) {
  switch (t) { case E4M3: case E5M2: case S8: case U8: return 8; case F16: case BF16: return 16;
               case F32: case S32: return 32; case F64: return 64; default: return 4; }
}
static bool isint(Ty t) { return t >= S8; }
static bool issigned(Ty t) { return t == S8 || t == S4 || t == S32; }

typedef void (*LaunchFn)(const uint32_t*, const uint32_t*, const uint32_t*, uint32_t*, int);
struct Launch { int NA, NB, NC; LaunchFn fn; };
template <class Op> static void launch_op(const uint32_t* a, const uint32_t* b, const uint32_t* c, uint32_t* d, int T) {
  probe<Op><<<(T + 3) / 4, 128>>>(a, b, c, d, T);
}
template <class Op> static Launch mk() { return {Op::NA, Op::NB, Op::NC, &launch_op<Op>}; }

// mode: the family run by ./test <mode>. M x 8 x K; C and D share type c; sat: .satfinite present.
struct Form { const char* mode; const char* ptx; int M, K; Ty a, b, c; bool sat; Launch L; };
#define FF(A, B, TA, TB) {"f8", "m16n8k32.row.col.f32." #A "." #B ".f32", 16, 32, TA, TB, F32, false, mk<Op_k32_f32_##A##_##B>()}, \
                         {"f8", "m16n8k32.row.col.f16." #A "." #B ".f16", 16, 32, TA, TB, F16, false, mk<Op_k32_f16_##A##_##B>()}
#define II(MODE, SH, K_, A, B, TA, TB) \
  {MODE, "m16n8" #SH ".row.col.s32." #A "." #B ".s32.satfinite", 16, K_, TA, TB, S32, true, mk<Op_##SH##_sat_##A##_##B>()}, \
  {MODE, "m16n8" #SH ".row.col.s32." #A "." #B ".s32", 16, K_, TA, TB, S32, false, mk<Op_##SH##_wrap_##A##_##B>()}
static const Form FORMS[] = {
  FF(e4m3, e4m3, E4M3, E4M3), FF(e4m3, e5m2, E4M3, E5M2), FF(e5m2, e4m3, E5M2, E4M3), FF(e5m2, e5m2, E5M2, E5M2),
  {"f16k8", "m16n8k8.row.col.f32.f16.f16.f32", 16, 8, F16, F16, F32, false, mk<Op_k8_f32_f16>()},
  {"f16k8", "m16n8k8.row.col.f16.f16.f16.f16", 16, 8, F16, F16, F16, false, mk<Op_k8_f16_f16>()},
  {"f16k8", "m16n8k8.row.col.f32.bf16.bf16.f32", 16, 8, BF16, BF16, F32, false, mk<Op_k8_f32_bf16>()},
  II("i8k32", k32, 32, s8, s8, S8, S8), II("i8k32", k32, 32, s8, u8, S8, U8), II("i8k32", k32, 32, u8, s8, U8, S8),
  II("i8k32", k32, 32, u8, u8, U8, U8),
  II("i4k64", k64, 64, s4, s4, S4, S4), II("i4k64", k64, 64, s4, u4, S4, U4), II("i4k64", k64, 64, u4, s4, U4, S4),
  II("i4k64", k64, 64, u4, u4, U4, U4),
  {"i8m8", "m8n8k16.row.col.satfinite.s32.s8.s8.s32", 8, 16, S8, S8, S32, true, mk<Op_m8k16_sat>()},
  {"i8m8", "m8n8k16.row.col.s32.s8.s8.s32", 8, 16, S8, S8, S32, false, mk<Op_m8k16_wrap>()},
  {"i4m8", "m8n8k32.row.col.satfinite.s32.s4.s4.s32", 8, 32, S4, S4, S32, true, mk<Op_m8k32_sat>()},
  {"i4m8", "m8n8k32.row.col.s32.s4.s4.s32", 8, 32, S4, S4, S32, false, mk<Op_m8k32_wrap>()},
  {"f64", "m8n8k4.row.col.f64.f64.f64.f64", 8, 4, F64, F64, F64, false, mk<Op_m8n8k4_f64>()},
};
static const char* MODES[][2] = {
  {"f8", "m16n8k32 E4M3/E5M2 x E4M3/E5M2, F32 and F16 D: layout, MMA-Sim's Blackwell t_fdpa per cell, edges"},
  {"f16k8", "m16n8k8 f16 (F32 and F16 D) and bf16 (F32 D): layout, MMA-Sim's Blackwell t_fdpa per cell, edges"},
  {"i8k32", "m16n8k32 s8/u8 x s8/u8, with and without .satfinite: layout, exact sum then clamp or wrap"},
  {"i4k64", "m16n8k64 s4/u4 x s4/u4, with and without .satfinite: layout, exact sum then clamp or wrap"},
  {"i8m8", "m8n8k16 s8 x s8, with and without .satfinite: layout, exact sum then clamp or wrap"},
  {"i4m8", "m8n8k32 s4 x s4, with and without .satfinite: layout, exact sum then clamp or wrap"},
  {"f64", "m8n8k4 f64: layout, MMA-Sim's MMA_FMA (fma chain in K order) per cell, edges"},
};

// A trial: codes of A (M x K, row-major), B (K x 8, row-major) and C (M x 8).
struct Trial { std::vector<uint64_t> A, B, C; };
static Trial blank(const Form& f) { return {std::vector<uint64_t>(f.M * f.K), std::vector<uint64_t>(f.K * 8), std::vector<uint64_t>(f.M * 8)}; }

// ---- PTX's fragment figures, one rule for every form here (groupID g = lane >> 2, threadID_in_group q = lane % 4,
// EPR elements per register, 4-bit elements 8 to a .b32, .f64 one per register):
//   A register r element i: row g + 8 (r & 1), column q EPR + i + (r >> 1) 4 EPR   (S:33073-33076, S:33102-33106,
//     S:33326-33330, S:33622-33625, S:33664-33668, S:33827-33831; m8n8: S:32522-32524, S:32611-32613, S:32702-32704)
//   B register r element i: row q EPR + i + r 4 EPR, column g   (S:33164-33166, S:33389-33392, S:33696-33697,
//     S:33739-33742, S:33868-33871; m8n8: S:32547-32549, S:32639-32641, S:32730-32732)
//   C/D element e: row g + 8 (e >> 1), column 2q + (e & 1)   (S:33256-33259, S:33456-33459, S:33582-33585, S:33782-33785,
//     m8n8: S:32575-32577, S:32666-32668, S:32757-32758); element i of a register sits at bits [i b, (i + 1) b).
static void a_pos(const Form& f, int lane, int r, int i, int& m, int& k) {
  const int b = tbits(f.a), epr = b == 64 ? 1 : 32 / b, g = lane >> 2, q = lane & 3;
  m = g + 8 * (r & 1); k = q * epr + i + (r >> 1) * 4 * epr;
}
static void b_pos(const Form& f, int lane, int r, int i, int& k, int& n) {
  const int b = tbits(f.b), epr = b == 64 ? 1 : 32 / b, g = lane >> 2, q = lane & 3;
  k = q * epr + i + r * 4 * epr; n = g;
}
static void c_pos(int lane, int e, int& m, int& n) { m = (lane >> 2) + 8 * (e >> 1); n = 2 * (lane & 3) + (e & 1); }

static void pack_ab(const Form& f, bool isA, const std::vector<uint64_t>& X, uint32_t* out, int nw) {
  const Ty t = isA ? f.a : f.b;
  const int b = tbits(t);
  const uint64_t mask = b == 64 ? ~0ull : ((1ull << b) - 1);
  for (int lane = 0; lane < 32; ++lane) {
    if (b == 64) {
      for (int r = 0; r < nw / 2; ++r) {
        int x, y; if (isA) a_pos(f, lane, r, 0, x, y); else b_pos(f, lane, r, 0, x, y);
        const uint64_t v = isA ? X[x * f.K + y] : X[x * 8 + y];
        out[lane * nw + 2 * r] = (uint32_t)v; out[lane * nw + 2 * r + 1] = (uint32_t)(v >> 32);
      }
    } else {
      const int epr = 32 / b;
      for (int r = 0; r < nw; ++r) {
        uint32_t w = 0;
        for (int i = 0; i < epr; ++i) {
          int x, y; if (isA) a_pos(f, lane, r, i, x, y); else b_pos(f, lane, r, i, x, y);
          const uint64_t v = isA ? X[x * f.K + y] : X[x * 8 + y];
          w |= (uint32_t)((v & mask) << (i * b));
        }
        out[lane * nw + r] = w;
      }
    }
  }
}
static void pack_c(const Form& f, const std::vector<uint64_t>& X, uint32_t* out, int nw) {
  const int b = tbits(f.c);
  for (int lane = 0; lane < 32; ++lane) {
    for (int i = 0; i < nw; ++i) out[lane * nw + i] = 0;
    for (int e = 0; e < f.M / 4; ++e) {
      int m, n; c_pos(lane, e, m, n);
      const uint64_t v = X[m * 8 + n];
      if (b == 64) { out[lane * nw + 2 * e] = (uint32_t)v; out[lane * nw + 2 * e + 1] = (uint32_t)(v >> 32); }
      else if (b == 16) out[lane * nw + (e >> 1)] |= (uint32_t)(v & 0xFFFF) << (16 * (e & 1));
      else out[lane * nw + e] = (uint32_t)v;
    }
  }
}
static void unpack_d(const Form& f, const uint32_t* in, int nw, std::vector<uint64_t>& X) {
  const int b = tbits(f.c);
  X.assign(f.M * 8, 0);
  for (int lane = 0; lane < 32; ++lane)
    for (int e = 0; e < f.M / 4; ++e) {
      int m, n; c_pos(lane, e, m, n);
      uint64_t v;
      if (b == 64) v = in[lane * nw + 2 * e] | ((uint64_t)in[lane * nw + 2 * e + 1] << 32);
      else if (b == 16) v = (in[lane * nw + (e >> 1)] >> (16 * (e & 1))) & 0xFFFF;
      else v = in[lane * nw + e];
      X[m * 8 + n] = v;
    }
}

static const char* g_mode = "?";
[[noreturn]] static void inconclusive(const char* why) {
  printf("VERDICT %s INCONCLUSIVE (%s)\n", g_mode, why);
  fflush(stdout);
  exit(1);
}
#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { \
  printf("CUDA_ERROR %s at line %d\n", cudaGetErrorString(e_), __LINE__); inconclusive("CUDA error"); } } while (0)

// --dry NAME: no GPU; "the hardware" is the named alternative's prediction (the prediction where the form has no such
// alternative), to show before a run which alternatives each campaign separates from it.
static const char* g_dry = nullptr;
static uint64_t predict(const Form& f, int alt, const Trial& T, int m, int n);
static int nalts(const Form& f);
static std::string altname(const Form& f, int i);
static std::vector<std::vector<uint64_t>> run_gpu(const Form& f, const std::vector<Trial>& T) {
  if (g_dry) {
    int alt = 0;
    for (int a = 0; a < nalts(f); ++a) if (altname(f, a) == g_dry) alt = a;
    std::vector<std::vector<uint64_t>> D(T.size(), std::vector<uint64_t>(f.M * 8));
    for (size_t t = 0; t < T.size(); ++t) for (int c = 0; c < f.M * 8; ++c) D[t][c] = predict(f, alt, T[t], c / 8, c % 8);
    return D;
  }
  const int na = f.L.NA, nb = f.L.NB, nc = f.L.NC, nt = (int)T.size();
  if (na * 1024 != f.M * f.K * tbits(f.a) || nb * 1024 != 8 * f.K * tbits(f.b) || nc * 1024 != f.M * 8 * tbits(f.c))
    inconclusive("fragment word counts disagree with the form");
  std::vector<uint32_t> hA((size_t)nt * 32 * na), hB((size_t)nt * 32 * nb), hC((size_t)nt * 32 * nc), hD((size_t)nt * 32 * nc);
  for (int t = 0; t < nt; ++t) {
    pack_ab(f, true, T[t].A, &hA[(size_t)t * 32 * na], na);
    pack_ab(f, false, T[t].B, &hB[(size_t)t * 32 * nb], nb);
    pack_c(f, T[t].C, &hC[(size_t)t * 32 * nc], nc);
  }
  uint32_t *dA, *dB, *dC, *dD;
  CK(cudaMalloc(&dA, hA.size() * 4)); CK(cudaMalloc(&dB, hB.size() * 4));
  CK(cudaMalloc(&dC, hC.size() * 4)); CK(cudaMalloc(&dD, hD.size() * 4));
  CK(cudaMemcpy(dA, hA.data(), hA.size() * 4, cudaMemcpyHostToDevice));
  CK(cudaMemcpy(dB, hB.data(), hB.size() * 4, cudaMemcpyHostToDevice));
  CK(cudaMemcpy(dC, hC.data(), hC.size() * 4, cudaMemcpyHostToDevice));
  CK(cudaMemset(dD, 0xA5, hD.size() * 4));                         // a sentinel: a cell never written cannot pass
  f.L.fn(dA, dB, dC, dD, nt);
  CK(cudaGetLastError());
  CK(cudaDeviceSynchronize());
  CK(cudaMemcpy(hD.data(), dD, hD.size() * 4, cudaMemcpyDeviceToHost));
  CK(cudaFree(dA)); CK(cudaFree(dB)); CK(cudaFree(dC)); CK(cudaFree(dD));
  std::vector<std::vector<uint64_t>> D(nt);
  for (int t = 0; t < nt; ++t) unpack_d(f, &hD[(size_t)t * 32 * nc], nc, D[t]);
  return D;
}

// ---------------------------------------------------------------- host: float predictor (MMA-Sim's t_fdpa)
typedef __int128 i128;
typedef unsigned __int128 u128;
struct Num { int s; uint64_t M; int Q; };                    // (-1)^s M 2^Q exactly
static double d64(uint64_t c) { double x; memcpy(&x, &c, 8); return x; }
static uint64_t b64(double x) { uint64_t c; memcpy(&c, &x, 8); return c; }
static Num dec(Ty t, uint64_t c) {
  switch (t) {
    case E4M3: { int s = c >> 7 & 1, E = c >> 3 & 15, m = c & 7; return E ? Num{s, 8u + m, E - 10} : Num{s, (uint64_t)m, -9}; }
    case E5M2: { int s = c >> 7 & 1, E = c >> 2 & 31, m = c & 3; return E ? Num{s, 4u + m, E - 17} : Num{s, (uint64_t)m, -16}; }
    case F16: { int s = c >> 15 & 1, E = c >> 10 & 31, m = c & 1023; return E ? Num{s, 1024u + m, E - 25} : Num{s, (uint64_t)m, -24}; }
    case BF16: { int s = c >> 15 & 1, E = c >> 7 & 255, m = c & 127; return E ? Num{s, 128u + m, E - 134} : Num{s, (uint64_t)m, -133}; }
    case F32: { int s = c >> 31 & 1, E = c >> 23 & 255; uint64_t m = c & 0x7FFFFF; return E ? Num{s, (1ull << 23) + m, E - 150} : Num{s, m, -149}; }
    default: { int s = c >> 63 & 1, E = c >> 52 & 2047; uint64_t m = c & ((1ull << 52) - 1); return E ? Num{s, (1ull << 52) | m, E - 1075} : Num{s, m, -1074}; }
  }
}
// MMA-Sim's dtype_subnormal_exponent (helper.py:3-13): frexp_and_normalize (fdpa.py:27-44) gives a subnormal or zero
// operand this exponent, not its leading bit's.
static int esub(Ty t) {
  switch (t) { case E4M3: return -6; case E5M2: return -14; case F16: return -14; case BF16: case F32: return -126; default: return -1022; }
}
static int lead(const Num& x) { return 63 - __builtin_clzll(x.M) + x.Q; }
static bool subnormal(Ty t, const Num& x) { return x.M && lead(x) < esub(t); }
static double fval(Ty t, uint64_t c) { Num n = dec(t, c); return (n.s ? -1.0 : 1.0) * ldexp((double)n.M, n.Q); }
static bool finite(Ty t, uint64_t c) {
  switch (t) {
    case E4M3: return (c & 0x7F) != 0x7F;
    case E5M2: return (c & 0x7C) != 0x7C;
    case F16: return (c & 0x7C00) != 0x7C00;
    case BF16: return (c & 0x7F80) != 0x7F80;
    case F32: return (c & 0x7F800000u) != 0x7F800000u;
    default: return (c & 0x7FF0000000000000ull) != 0x7FF0000000000000ull;
  }
}
// The code of an exactly representable value (false if none).
static bool enc(Ty t, double v, uint64_t& c) {
  if (t == F32) { float x = (float)v; if ((double)x != v) return false; uint32_t u; memcpy(&u, &x, 4); c = u; return true; }
  if (t == F64) { memcpy(&c, &v, 8); return true; }
  static std::map<std::pair<int, double>, uint64_t> tab;
  static bool built[4] = {false, false, false, false};
  const int ti = t == E4M3 ? 0 : t == E5M2 ? 1 : t == F16 ? 2 : 3;
  if (!built[ti]) {
    const int nc = tbits(t) == 8 ? 256 : 65536;
    for (int k = 0; k < nc; ++k) if (finite(t, k) && fval(t, k) != 0.0) tab[{ti, fval(t, k)}] = k;
    built[ti] = true;
  }
  if (v == 0.0) { c = std::signbit(v) ? (tbits(t) == 8 ? 0x80 : 0x8000) : 0; return true; }
  auto it = tab.find({ti, v});
  if (it == tab.end()) return false;
  c = it->second; return true;
}

enum Rho { RZ32, RNE16 };
static int msb128(u128 x) { uint64_t hi = (uint64_t)(x >> 64); return hi ? 127 - __builtin_clzll(hi) : 63 - __builtin_clzll((uint64_t)x); }
// MMA-Sim's ldexp_and_normalize (fdpa.py:47-72) for mag 2^q > 0: "RZ-FP32" truncates to 24 bits with subnormals from
// -126; "RNE-FP16" rounds to 11 bits nearest-even with subnormals from -14; beyond the largest finite both give
// infinity (the final .to(float32/float16)); sat: the max-finite alternative. Returns D's bits (a zero keeps s).
static uint64_t round_to(int s, u128 mag, int q, Rho rho, bool sat) {
  const int mb = rho == RZ32 ? 23 : 10, emin = rho == RZ32 ? -126 : -14, emax = rho == RZ32 ? 127 : 15, bias = rho == RZ32 ? 127 : 15;
  const uint64_t sbit = rho == RZ32 ? 0x80000000u : 0x8000u, inf = rho == RZ32 ? 0x7F800000u : 0x7C00u;
  const int e = msb128(mag) + q;
  int ee = std::max(e, emin);
  const int sh = ee - mb - q;
  u128 r;
  if (sh <= 0) r = mag << (-sh);
  else if (sh >= 128) r = 0;
  else {
    r = mag >> sh;
    if (rho == RNE16) {
      const u128 rem = mag & ((((u128)1) << sh) - 1), half = ((u128)1) << (sh - 1);
      if (rem > half || (rem == half && (r & 1))) ++r;
    }
  }
  if (r >> (mb + 1)) { r >>= 1; ++ee; }
  uint64_t bits;
  if (ee > emax) bits = sat ? (inf - 1) : inf;
  else bits = (r >> mb) ? ((uint64_t)(ee + bias) << mb) | (uint64_t)(r - (((u128)1) << mb)) : (uint64_t)r;
  return s ? bits | sbit : bits;
}

struct Term { int s; uint64_t M; int Q; int e; };            // e: the alignment exponent; M == 0: a zero term
// One t_fdpa step (fdpa.py:85-102 with truncated_fused_sum, :75-82): zero terms take e_zero, every term is truncated
// toward zero at 2^(e_max - F), the exact sum is rounded once by rho, and a zero result is +0 (the "+ 0.0").
// ieee0: the alternative that keeps IEEE's zero sign (negative when the sum is negative, or every term a negative zero).
static uint64_t fdpa_once(const std::vector<Term>& terms, int ezero, int F, Rho rho, bool sat, bool ieee0) {
  int emax = INT_MIN;
  for (const Term& t : terms) emax = std::max(emax, t.M ? t.e : ezero);
  i128 sum = 0;
  for (const Term& t : terms) {
    if (!t.M) continue;
    const int sh = t.Q + F - emax;
    const u128 u = sh >= 0 ? ((u128)t.M) << sh : (-sh >= 64 ? (u128)0 : (u128)(t.M >> -sh));
    sum += t.s ? -(i128)u : (i128)u;
  }
  const uint64_t sbit = rho == RZ32 ? 0x80000000u : 0x8000u;
  uint64_t r = sum ? round_to(sum < 0, sum < 0 ? (u128)(-sum) : (u128)sum, emax - F, rho, sat) : 0;
  if ((r & ~sbit) == 0) {
    bool neg = sum < 0;
    if (sum == 0) { neg = true; for (const Term& t : terms) if (t.M || !t.s) neg = false; }
    r = (ieee0 && neg) ? sbit : 0;
  }
  return r;
}

// The float alternatives: F (window bits), L (K per t_fdpa pass), lead (a subnormal operand's exponent from its leading
// bit), daz (subnormal A and B read as zero), via32 (F16 D: the F32-D computation, then RN to f16), sat16 (F16 overflow
// to max finite), ieee0 (IEEE zero sign).
// compiled: ptxas's code for the fp8 forms on sm_103a (both toolchains' SASS): each E4M3/E5M2 byte converted to f16
// (F2FP.F16.E4M3/E5M2.UNPACK_B, exact), two HMMA.16816 with a zero accumulator, the first on the bytes 0-1 of every
// register (k mod 4 in {0, 1}), the second on bytes 2-3 accumulating on the first, then FADD (F32 D) or HADD2 (F16 D)
// of C, IEEE nearest-even. Each HMMA is MMA-Sim's f16 one pass (T017, T058); a converted E4M3 subnormal is a normal f16.
struct FCfg { const char* name; int F, L; bool lead, daz, via32, sat16, ieee0, compiled; };
static std::vector<FCfg> float_alts(const Form& f) {
  std::vector<FCfg> v = {{"mmasim", 25, f.K, 0, 0, 0, 0, 0, 0}, {"F24", 24, f.K, 0, 0, 0, 0, 0, 0}, {"F26", 26, f.K, 0, 0, 0, 0, 0, 0},
                         {"exact-one-rounding", 110, f.K, 0, 0, 0, 0, 0, 0}, {"two-K-halves", 25, f.K / 2, 0, 0, 0, 0, 0, 0},
                         {"subnormal-leading-bit-exponent", 25, f.K, 1, 0, 0, 0, 0, 0}, {"subnormal-inputs-zero", 25, f.K, 0, 1, 0, 0, 0, 0},
                         {"ieee-zero-sign", 25, f.K, 0, 0, 0, 0, 1, 0}};
  if (tbits(f.a) == 8) v.push_back({"as-compiled-two-f16-HMMA-then-add-C", 25, f.K, 0, 0, 0, 0, 0, 1});
  if (f.c == F16) { v.push_back({"f32-sum-then-rn-f16", 25, f.K, 0, 0, 1, 0, 0, 0}); v.push_back({"f16-overflow-max-finite", 25, f.K, 0, 0, 0, 1, 0, 0}); }
  return v;
}
static uint64_t pred_compiled(const Form& f, const Trial& T, int m, int n) {
  const bool d16 = f.c == F16;
  const Rho rho = d16 ? RNE16 : RZ32;
  uint64_t h = 0;                                             // the HMMAs' zero accumulator
  for (int half = 0; half < 2; ++half) {
    // An infinite first HMMA result (F16 D overflowing) stays infinite through the second, whose products are finite:
    // MMA-Sim's t_fdpa with an infinite C (T493 for all-zero products). Decoding it as a finite 2^16 was the T1622 run's error.
    if (!finite(f.c, h)) break;
    std::vector<Term> terms;
    for (int k = 0; k < f.K; ++k) {
      if (((k & 3) >= 2) != (half == 1)) continue;
      const Num a = dec(f.a, T.A[m * f.K + k]), b = dec(f.b, T.B[k * 8 + n]);
      Term t{a.s ^ b.s, a.M * b.M, a.Q + b.Q, 0};
      if (t.M) t.e = std::max(lead(a), esub(F16)) + std::max(lead(b), esub(F16));
      terms.push_back(t);
    }
    const Num hn = dec(f.c, h);
    terms.push_back({hn.s, hn.M, hn.Q, hn.M ? std::max(lead(hn), esub(f.c)) : 0});
    h = fdpa_once(terms, d16 ? -21 : -133, 25, rho, false, false);
  }
  const uint64_t c = T.C[m * 8 + n];
  if (!d16) { const float r = (float)fval(F32, c) + (float)fval(F32, h); uint32_t u; memcpy(&u, &r, 4); return u; }
  if (!finite(F16, h)) return h;                              // inf + finite C stays inf (C finite here)
  const double r = fval(F16, c) + fval(F16, h);              // exact: both f16
  if (r == 0) return std::signbit(r) ? 0x8000 : 0;
  const Num x = dec(F64, b64(r));
  return round_to(x.s, x.M, x.Q, RNE16, false);
}
static uint64_t pred_float(const Form& f, const FCfg& cf, const Trial& T, int m, int n) {
  if (cf.compiled) return pred_compiled(f, T, m, n);
  // MMA-Sim's nv_ptx/sim.py:44-75 for "Blackwell": F 25 (:6-14), L_max = 32 bytes / element size (:15-23),
  // e_zero -133 with RZ-FP32 for F32 D, -21 with RNE-FP16 for F16 D (:24-41).
  const bool d16 = f.c == F16 && !cf.via32;
  const Rho rho = d16 ? RNE16 : RZ32;
  const int ezero = d16 ? -21 : -133;
  uint64_t c = T.C[m * 8 + n];
  Ty ct = f.c;
  for (int k0 = 0; k0 < f.K; k0 += cf.L) {
    std::vector<Term> terms;
    for (int k = k0; k < k0 + cf.L; ++k) {
      Num a = dec(f.a, T.A[m * f.K + k]), b = dec(f.b, T.B[k * 8 + n]);
      if (cf.daz) { if (subnormal(f.a, a)) a.M = 0; if (subnormal(f.b, b)) b.M = 0; }
      Term t{a.s ^ b.s, a.M * b.M, a.Q + b.Q, 0};
      if (t.M) t.e = cf.lead ? lead(a) + lead(b) : std::max(lead(a), esub(f.a)) + std::max(lead(b), esub(f.b));
      terms.push_back(t);
    }
    const Num cn = dec(ct, c);
    terms.push_back({cn.s, cn.M, cn.Q, cn.M ? std::max(lead(cn), esub(ct)) : 0});
    c = fdpa_once(terms, ezero, cf.F, rho, cf.sat16, cf.ieee0);
    ct = d16 ? F16 : F32;
  }
  if (cf.via32) {                                            // the F32 result rounded to nearest-even f16
    const Num x = dec(F32, c);
    if ((c & 0x7F800000u) == 0x7F800000u) return (c >> 16 & 0x8000) | 0x7C00;
    c = x.M ? round_to(x.s, x.M, x.Q, RNE16, false) : 0;
    if ((c & 0x7FFF) == 0) c = 0;
  }
  return c;
}

// ---------------------------------------------------------------- host: integer predictor (PTX S:34296-34303)
static int64_t ival(Ty t, uint64_t c, bool flip) {
  const bool sg = issigned(t) != flip;
  switch (t) {
    case S8: case U8: return sg ? (int64_t)(int8_t)(c & 0xFF) : (int64_t)(c & 0xFF);
    case S4: case U4: return sg ? (int64_t)((int)((c & 0xF) ^ 8) - 8) : (int64_t)(c & 0xF);
    default: return (int64_t)(int32_t)(uint32_t)c;
  }
}
static int64_t clamp32(int64_t v) { return std::min<int64_t>(INT32_MAX, std::max<int64_t>(INT32_MIN, v)); }
static uint64_t fin(int64_t v, bool sat) { return (uint32_t)(sat ? clamp32(v) : v); }
// Clamping the product sum before adding C is no alternative: |sum| <= K max|a| max|b| <= 2^19 < 2^31 for every form here.
static const char* INT_ALTS[] = {"exact-then-clamp-or-wrap", "other-overflow-rule", "clamp-each-partial-sum-K-order",
                                 "clamp-each-partial-sum-reverse-K", "A-signedness-misread", "B-signedness-misread"};
static uint64_t pred_int(const Form& f, int alt, const Trial& T, int m, int n) {
  const int64_t C = ival(S32, T.C[m * 8 + n], false);
  int64_t p[64], S = 0;
  for (int k = 0; k < f.K; ++k) {
    p[k] = ival(f.a, T.A[m * f.K + k], alt == 4) * ival(f.b, T.B[k * 8 + n], alt == 5);
    S += p[k];
  }
  switch (alt) {
    case 1: return fin(C + S, !f.sat);
    case 2: case 3: {
      int64_t acc = C;
      for (int j = 0; j < f.K; ++j) acc = clamp32(acc + p[alt == 2 ? j : f.K - 1 - j]);
      return (uint32_t)acc;
    }
    default: return fin(C + S, f.sat);
  }
}

// ---------------------------------------------------------------- host: f64 predictor (MMA-Sim's MMA_FMA, fma.py:66-71)
// An exact sum of doubles and exact products, rounded once to nearest-even: a 1024-bit two's-complement fixed point
// with its lowest bit at 2^-700 (inputs here lie within 2^-200..2^200).
struct Big {
  uint64_t w[16] = {};
  void add(int s, u128 M, int Q) {
    if (!M) return;
    const int sh = Q + 700;
    if (sh < 0) { fprintf(stderr, "Big: term below range\n"); exit(3); }
    uint64_t part[16] = {};
    const int li = sh / 64, bi = sh % 64;
    const u128 lo = M << bi;                                // M < 2^107 and bi < 64: bits up to 2^170
    const uint64_t top = bi ? (uint64_t)(M >> (128 - bi)) : 0;
    if (li < 16) part[li] = (uint64_t)lo;
    if (li + 1 < 16) part[li + 1] = (uint64_t)(lo >> 64);
    if (li + 2 < 16) part[li + 2] = top;
    if (s) {                                                 // negate part
      int carry = 1;
      for (int i = 0; i < 16; ++i) { uint64_t v = ~part[i] + carry; carry = carry && v == 0; part[i] = v; }
    }
    unsigned long long c = 0;
    for (int i = 0; i < 16; ++i) { u128 t = (u128)w[i] + part[i] + c; w[i] = (uint64_t)t; c = (uint64_t)(t >> 64); }
  }
  double rn() const {
    uint64_t v[16]; memcpy(v, w, sizeof v);
    const bool neg = v[15] >> 63;
    if (neg) { int carry = 1; for (int i = 0; i < 16; ++i) { uint64_t x = ~v[i] + carry; carry = carry && x == 0; v[i] = x; } }
    int top = -1;
    for (int i = 15; i >= 0 && top < 0; --i) if (v[i]) top = i * 64 + 63 - __builtin_clzll(v[i]);
    if (top < 0) return 0.0;
    auto bit = [&](int i) -> int { return i < 0 ? 0 : (int)(v[i / 64] >> (i % 64) & 1); };
    uint64_t r = 0;
    for (int i = top; i > top - 53; --i) r = r << 1 | bit(i);
    const int g = bit(top - 53);
    bool sticky = false;
    for (int i = top - 54; i >= 0 && !sticky; --i) sticky = bit(i);
    if (g && (sticky || (r & 1))) ++r;
    const double x = ldexp((double)r, top - 52 - 700);
    return neg ? -x : x;
  }
};
static void add_double(Big& b, double x) { Num n = dec(F64, b64(x)); b.add(n.s, n.M, n.Q); }
static void add_product(Big& b, double x, double y) {
  Num p = dec(F64, b64(x)), q = dec(F64, b64(y));
  b.add(p.s ^ q.s, (u128)p.M * q.M, p.Q + q.Q);
}
static const char* F64_ALTS[] = {"fma-chain-K-order", "fma-chain-reverse-K", "pairwise-rounded", "exact-one-rounding",
                                 "rounded-products-sequential"};
static uint64_t pred_f64(const Form& f, int alt, const Trial& T, int m, int n) {
  double a[4], b[4], c = d64(T.C[m * 8 + n]);
  for (int k = 0; k < 4; ++k) { a[k] = d64(T.A[m * f.K + k]); b[k] = d64(T.B[k * 8 + n]); }
  double d;
  switch (alt) {
    case 0: d = c; for (int k = 0; k < 4; ++k) d = std::fma(a[k], b[k], d); break;
    case 1: d = c; for (int k = 3; k >= 0; --k) d = std::fma(a[k], b[k], d); break;
    case 2: { volatile double p0 = a[0] * b[0], p1 = a[1] * b[1], p2 = a[2] * b[2], p3 = a[3] * b[3];
              volatile double s01 = p0 + p1, s23 = p2 + p3, s = s01 + s23; d = c + s; break; }
    case 3: { Big g; add_double(g, c); for (int k = 0; k < 4; ++k) add_product(g, a[k], b[k]); d = g.rn(); break; }
    default: { d = c; for (int k = 0; k < 4; ++k) { volatile double p = a[k] * b[k]; d = d + p; } break; }
  }
  return b64(d);
}

// ---------------------------------------------------------------- host: dispatch
static int nalts(const Form& f) {
  if (f.a == F64) return 5;
  if (isint(f.a)) return 6;
  return (int)float_alts(f).size();
}
static std::string altname(const Form& f, int i) {
  if (f.a == F64) return F64_ALTS[i];
  if (isint(f.a)) return INT_ALTS[i];
  return float_alts(f)[i].name;
}
static uint64_t predict(const Form& f, int alt, const Trial& T, int m, int n) {
  if (f.a == F64) return pred_f64(f, alt, T, m, n);
  if (isint(f.a)) return pred_int(f, alt, T, m, n);
  static const Form* cf = nullptr; static std::vector<FCfg> alts;
  if (cf != &f) { alts = float_alts(f); cf = &f; }
  return pred_float(f, alts[alt], T, m, n);
}

// ---------------------------------------------------------------- host: operands
static std::mt19937_64 rng(20261218);
static int ebits(Ty t) { switch (t) { case E4M3: return 4; case E5M2: case F16: return 5; case BF16: case F32: return 8; default: return 11; } }
static int mbits(Ty t) { switch (t) { case E4M3: return 3; case E5M2: return 2; case F16: return 10; case BF16: return 7; case F32: return 23; default: return 52; } }
static int maxfield(Ty t) { return (1 << ebits(t)) - (t == E4M3 ? 1 : 2); }
// A finite code of float type t, biased exponent field uniform in [lo, hi] (0: subnormal or zero), random sign and mantissa.
static uint64_t rfloat(Ty t, int lo, int hi) {
  for (;;) {
    const uint64_t E = lo + rng() % (hi - lo + 1), m = rng() & ((1ull << mbits(t)) - 1), s = rng() & 1;
    const uint64_t c = s << (ebits(t) + mbits(t)) | E << mbits(t) | m;
    if (finite(t, c)) return c;
  }
}
static uint64_t rcode(Ty t) { return tbits(t) == 64 ? rng() : rng() & ((1ull << tbits(t)) - 1); }
static uint64_t one(Ty t) { uint64_t c = 1; if (!isint(t)) enc(t, 1.0, c); return c; }
static bool iszero(Ty t, uint64_t c) { return isint(t) ? c == 0 : dec(t, c).M == 0; }
// A nonzero label whose product with one() is exact in D's type: A and B in a moderate range, C anywhere finite.
static uint64_t label(Ty t, bool isC) {
  for (;;) {
    uint64_t c;
    if (isint(t)) c = rcode(t);
    else if (t == F64) c = b64(ldexp(1.0 + (double)(rng() % (1ull << 52)) * ldexp(1.0, -52), (int)(rng() % 41) - 20) * ((rng() & 1) ? -1 : 1));
    else if (t == F32 || t == BF16) c = rfloat(t, isC ? 100 : 110, isC ? 150 : 140);
    else c = rfloat(t, 0, maxfield(t));
    if (!iszero(t, c)) return c;
  }
}

struct Campaign { std::string name; std::vector<Trial> trials; std::vector<std::string> edge; };

// ---------------------------------------------------------------- host: layout
// A trials: A one-hot at (m0, k0), B random nonzero labels, C zero, so D's row m0 must be B's row k0 and every other
// cell zero; B trials: B one-hot at (k1, n1), A labelled, so D's column n1 is A's column k1; C trials: A = B = 0, C labelled,
// so D = C. A mismatch is explained by searching the one-hot position that the hardware's D shows.
static bool run_layout(const Form& f) {
  {                                                           // the figure rules place every element of A, B and C once
    std::vector<int> ca(f.M * f.K), cb(f.K * 8), cc(f.M * 8);
    const int ba = tbits(f.a), bb = tbits(f.b);
    for (int l = 0; l < 32; ++l) {
      for (int r = 0; r < (ba == 64 ? f.L.NA / 2 : f.L.NA); ++r) for (int i = 0; i < (ba == 64 ? 1 : 32 / ba); ++i) {
        int x, y; a_pos(f, l, r, i, x, y); if (x < f.M && y < f.K) ++ca[x * f.K + y]; }
      for (int r = 0; r < (bb == 64 ? f.L.NB / 2 : f.L.NB); ++r) for (int i = 0; i < (bb == 64 ? 1 : 32 / bb); ++i) {
        int x, y; b_pos(f, l, r, i, x, y); if (x < f.K && y < 8) ++cb[x * 8 + y]; }
      for (int e = 0; e < f.M / 4; ++e) { int x, y; c_pos(l, e, x, y); if (x < f.M) ++cc[x * 8 + y]; }
    }
    for (auto* v : {&ca, &cb, &cc}) for (int c : *v) if (c != 1) inconclusive("a figure rule does not place each element once");
  }
  std::vector<Trial> T;
  std::vector<int> pos;                                       // the one-hot index (A: m K + k; B: K 8 + ... k 8 + n; C: -1)
  for (int m = 0; m < f.M; ++m) for (int k = 0; k < f.K; ++k) {
    Trial t = blank(f);
    t.A[m * f.K + k] = one(f.a);
    for (auto& x : t.B) x = label(f.b, false);
    T.push_back(t); pos.push_back(m * f.K + k);
  }
  for (int k = 0; k < f.K; ++k) for (int n = 0; n < 8; ++n) {
    Trial t = blank(f);
    t.B[k * 8 + n] = one(f.b);
    for (auto& x : t.A) x = label(f.a, false);
    T.push_back(t); pos.push_back(100000 + k * 8 + n);
  }
  for (int r = 0; r < 4; ++r) { Trial t = blank(f); for (auto& x : t.C) x = label(f.c, true); T.push_back(t); pos.push_back(-1); }
  const auto D = run_gpu(f, T);
  int bad[3] = {0, 0, 0}, shown = 0;
  for (size_t t = 0; t < T.size(); ++t) {
    std::vector<int> off;
    for (int c = 0; c < f.M * 8; ++c) if (D[t][c] != predict(f, 0, T[t], c / 8, c % 8)) off.push_back(c);
    if (off.empty()) continue;
    const int cls = pos[t] < 0 ? 2 : pos[t] >= 100000 ? 1 : 0;
    ++bad[cls];
    if (shown >= 12) continue;
    ++shown;
    if (cls == 2) {                                           // name each C/D cell by the C label it returned
      for (int c : off) {
        int found = -1;
        for (int c2 = 0; c2 < f.M * 8; ++c2) if (T[t].C[c2] == D[t][c]) found = c2;
        printf("PLACE %s C/D figure(m,n)=(%d,%d) hardware returned C(m,n)=(%d,%d) bits=0x%llx\n", f.ptx, c / 8, c % 8,
               found < 0 ? -1 : found / 8, found < 0 ? -1 : found % 8, (unsigned long long)D[t][c]);
      }
      continue;
    }
    // search the one-hot position whose predicted D equals the hardware's
    int hit = -1;
    const int npos = cls == 0 ? f.M * f.K : f.K * 8;
    for (int p = 0; p < npos && hit < 0; ++p) {
      Trial u = T[t];
      if (cls == 0) { std::fill(u.A.begin(), u.A.end(), 0); u.A[p] = one(f.a); }
      else { std::fill(u.B.begin(), u.B.end(), 0); u.B[p] = one(f.b); }
      bool same = true;
      for (int c = 0; c < f.M * 8 && same; ++c) same = D[t][c] == predict(f, 0, u, c / 8, c % 8);
      if (same) hit = p;
    }
    const int p0 = cls == 0 ? pos[t] : pos[t] - 100000;
    int lane = -1, reg = -1, el = -1;                         // where the figure puts the one-hot element
    const int b = tbits(cls == 0 ? f.a : f.b), epr = b == 64 ? 1 : 32 / b;
    const int nreg = (cls == 0 ? f.L.NA : f.L.NB) / (b == 64 ? 2 : 1);
    for (int l = 0; l < 32; ++l) for (int r = 0; r < nreg; ++r) for (int i = 0; i < epr; ++i) {
      int x, y; if (cls == 0) a_pos(f, l, r, i, x, y); else b_pos(f, l, r, i, x, y);
      if ((cls == 0 ? x * f.K + y : x * 8 + y) == p0) { lane = l; reg = r; el = i; }
    }
    const int W = cls == 0 ? f.K : 8;
    if (hit >= 0) printf("PLACE %s %s figure=(%d,%d) lane=%d reg=%d elem=%d hardware=(%d,%d)\n", f.ptx, cls == 0 ? "A(m,k)" : "B(k,n)",
                         p0 / W, p0 % W, lane, reg, el, hit / W, hit % W);
    else printf("PLACE %s %s figure=(%d,%d) lane=%d reg=%d elem=%d hardware=unexplained (%zu cells off)\n", f.ptx,
                cls == 0 ? "A(m,k)" : "B(k,n)", p0 / W, p0 % W, lane, reg, el, off.size());
  }
  printf("LAYOUT %s A_trials=%d off=%d B_trials=%d off=%d C_trials=4 off=%d %s\n", f.ptx, f.M * f.K, bad[0], f.K * 8, bad[1],
         bad[2], bad[0] + bad[1] + bad[2] ? "FAIL" : "PASS");
  return bad[0] + bad[1] + bad[2] == 0;
}

// ---------------------------------------------------------------- host: campaigns
static void edge_trial(const Form& f, Campaign& cp, const char* name, double c, const std::vector<std::pair<double, double>>& ab) {
  Trial t = blank(f);
  bool ok = enc(f.c, c, t.C[0]);
  for (size_t k = 0; k < ab.size() && ok; ++k) ok = enc(f.a, ab[k].first, t.A[k]) && enc(f.b, ab[k].second, t.B[k * 8]);
  if (!ok || (int)ab.size() > f.K) { printf("EDGE %s %s SKIP (not representable in this form)\n", f.ptx, name); return; }
  cp.trials.push_back(t); cp.edge.push_back(name);
}
static std::vector<Campaign> float_campaigns(const Form& f) {
  std::vector<Campaign> v;
  const bool d16 = f.c == F16, f8 = tbits(f.a) == 8;
  auto ab = [&](Ty t, bool full) -> uint64_t {
    if (t == BF16) return rfloat(t, full ? 0 : 90, 160);
    if (!d16 || full) return rfloat(t, 0, maxfield(t));
    return rfloat(t, 0, t == E4M3 ? 9 : t == E5M2 ? 17 : 18);  // F16 D: products small enough that sums stay finite
  };
  auto cval = [&](bool full) -> uint64_t {
    if (rng() % 8 == 0) return 0;
    return d16 ? rfloat(F16, 0, full ? 30 : 21) : rfloat(F32, 100, 160);
  };
  auto random = [&](const char* name, int n, bool full) {
    Campaign cp{name, {}, {}};
    for (int i = 0; i < n; ++i) {
      Trial t = blank(f);
      for (auto& x : t.A) x = ab(f.a, full);
      for (auto& x : t.B) x = ab(f.b, full);
      for (auto& x : t.C) x = cval(full);
      cp.trials.push_back(t);
    }
    v.push_back(cp);
  };
  random("rand", 256, false);
  if (d16 && f8) random("rand-full-range", 128, true);
  {                                                          // C = -(the products' sum rounded once): D is the residual
    Campaign cp{"cancel", {}, {}};
    const FCfg ex{"exact", 110, f.K, 0, 0, 0, 0, 0, 0};
    for (int i = 0; i < 128; ++i) {
      Trial t = blank(f);
      for (auto& x : t.A) x = ab(f.a, false);
      for (auto& x : t.B) x = ab(f.b, false);
      for (int m = 0; m < f.M; ++m) for (int n = 0; n < 8; ++n) {
        const uint64_t s = pred_float(f, ex, t, m, n), sb = d16 ? 0x8000 : 0x80000000u;
        t.C[m * 8 + n] = finite(f.c, s) ? (s ^ sb) : 0;
      }
      cp.trials.push_back(t);
    }
    v.push_back(cp);
  }
  Campaign e{"edges", {}, {}};
  const double sa = ldexp(1.0, esub(f.a) - mbits(f.a)), sb = ldexp(1.0, esub(f.b) - mbits(f.b));
  const int raw = esub(f.a) + esub(f.b) - 25, ld = (esub(f.a) - mbits(f.a)) + (esub(f.b) - mbits(f.b)) - 25;
  edge_trial(f, e, "subnormal-A", 0, {{3 * sa, 1}, {sa, 1}});
  edge_trial(f, e, "subnormal-B", 0, {{1, 3 * sb}, {1, sb}});
  edge_trial(f, e, "subnormal-x-subnormal", 0, {{sa, sb}, {3 * sa, sb}});
  edge_trial(f, e, "subnormal-raw-exponent", ldexp(1.0, (raw + ld) / 2), {{sa, sb}});   // C between the two window bottoms
  edge_trial(f, e, "subnormal-beside-one", 0, {{1, 1}, {sa, 1}});
  {
    std::vector<std::pair<double, double>> w(f.K, {3 * ldexp(1.0, -9), ldexp(1.0, -9)});   // K products 1.5 2^-17 beside C 2^8
    edge_trial(f, e, "window-K-products-at-2^-25", 256, w);
  }
  edge_trial(f, e, "f16-tie-plus-2^-26", 256, {{ldexp(1.0, -5), 4}, {ldexp(1.0, -9), ldexp(1.0, -9)}});
  edge_trial(f, e, "f16-tie-plus-2^-25", 256, {{ldexp(1.0, -5), 4}, {ldexp(1.0, -9), ldexp(1.0, -8)}});
  edge_trial(f, e, "f16-max-plus-8", 65504, {{2, 4}});
  edge_trial(f, e, "f16-max-plus-16-tie", 65504, {{4, 4}});
  edge_trial(f, e, "f16-overflow-2^16", 0, {{256, 256}});
  edge_trial(f, e, "cancelling-products-beside-small", 0, {{16, 16}, {-16, 16}, {3 * ldexp(1.0, -9), ldexp(1.0, -9)}});
  edge_trial(f, e, "zero-all-negative-zero", -0.0, std::vector<std::pair<double, double>>(f.K, {-0.0, 0.0}));
  edge_trial(f, e, "zero-exact-cancel", -0.0, {{1, 1}, {-1, 1}});
  {                                                          // a negative product inside the window that F16 D rounds to zero
    uint64_t x;
    const bool in = enc(f.a, ldexp(1.0, -15), x) && enc(f.b, ldexp(1.0, -15), x);
    edge_trial(f, e, "zero-tiny-negative", 0, {{in ? -ldexp(1.0, -15) : -sa, in ? ldexp(1.0, -15) : sb}});
  }
  {
    // A large normal A times the smallest subnormal B: the alignment exponent e_raw = lead(big) + esub(B) under MMA-Sim,
    // e_lead = lead(big) + lead(sb) under the leading-bit reading. F32 D: C = 1.5 2^(e_raw - 26) is truncated away under
    // e_raw and kept under e_lead. F16 D: products v 2^-11 (half an f16 ulp of v = big sb) and 2^(e_lead - 25): the tie
    // breaks upward only if the second is kept.
    double big = 1;
    uint64_t x;
    for (int j = 0; j < 200; ++j) if (enc(f.a, ldexp(1.0, j), x)) big = ldexp(1.0, j);
    const int lb = (int)std::lround(std::log2(big)), er = lb + esub(f.b), el = lb + esub(f.b) - mbits(f.b);
    auto split = [&](double v, std::pair<double, double>& p) {   // v = x y with x a power of two in A's type, y in B's
      for (int j = -160; j <= 160; ++j) { uint64_t c1, c2; if (enc(f.a, ldexp(1.0, j), c1) && enc(f.b, v / ldexp(1.0, j), c2)) { p = {ldexp(1.0, j), v / ldexp(1.0, j)}; return true; } }
      return false;
    };
    if (f.c == F32) edge_trial(f, e, "subnormal-raw-exponent-big-x-sub", 1.5 * ldexp(1.0, er - 26), {{big, sb}});
    else {
      std::pair<double, double> tie, t;
      if (split(big * sb * ldexp(1.0, -11), tie) && split(ldexp(1.0, el - 25), t))
        edge_trial(f, e, "subnormal-raw-exponent-f16-tie", 0, {{big, sb}, tie, t});
      else printf("EDGE %s subnormal-raw-exponent-f16-tie SKIP (not representable in this form)\n", f.ptx);
    }
  }
  edge_trial(f, e, "f16-ezero-tie", 0, {{ldexp(1.0, -12), ldexp(1.0, -13)}, {ldexp(1.0, -24), ldexp(1.0, -23)}});
  v.push_back(e);
  return v;
}
static std::vector<Campaign> int_campaigns(const Form& f) {
  std::vector<Campaign> v;
  const int64_t maxA = issigned(f.a) ? (1 << (tbits(f.a) - 1)) - 1 : (1 << tbits(f.a)) - 1, minA = issigned(f.a) ? -(1 << (tbits(f.a) - 1)) : 0;
  const int64_t maxB = issigned(f.b) ? (1 << (tbits(f.b) - 1)) - 1 : (1 << tbits(f.b)) - 1, minB = issigned(f.b) ? -(1 << (tbits(f.b) - 1)) : 0;
  const int64_t bound = (int64_t)f.K * std::max(std::abs(maxA), std::abs(minA)) * std::max(std::abs(maxB), std::abs(minB));
  auto code = [&](Ty t, int64_t x) -> uint64_t { return (uint64_t)x & ((1ull << tbits(t)) - 1); };
  Campaign r{"rand", {}, {}}, nl{"near-limit", {}, {}}, od{"partial-sum-order", {}, {}};
  for (int i = 0; i < 256; ++i) {
    Trial t = blank(f);
    for (auto& x : t.A) x = rcode(f.a);
    for (auto& x : t.B) x = rcode(f.b);
    for (auto& x : t.C) x = (uint32_t)rng();
    r.trials.push_back(t);
    for (auto& x : t.C) x = (uint32_t)((rng() & 1) ? INT32_MAX - (int64_t)(rng() % bound) : INT32_MIN + (int64_t)(rng() % bound));
    nl.trials.push_back(t);
  }
  // Four patterns: the first or second K half carries the positive products, C near INT32_MAX or INT32_MIN, so that a
  // clamp of a partial sum (in K order or reversed) differs from the exact sum's.
  for (int pat = 0; pat < 4; ++pat) for (int i = 0; i < 16; ++i) {
    Trial t = blank(f);
    const bool hifirst = pat & 1, nearmax = pat < 2;
    for (int k = 0; k < f.K; ++k) {
      const bool hi = (k < f.K / 2) == hifirst;
      for (int m = 0; m < f.M; ++m) t.A[m * f.K + k] = code(f.a, issigned(f.a) ? (hi ? maxA : minA) : (issigned(f.b) ? maxA : (hi ? maxA : 0)));
      for (int n = 0; n < 8; ++n) t.B[k * 8 + n] = code(f.b, issigned(f.a) ? maxB : (issigned(f.b) ? (hi ? maxB : minB) : maxB));
    }
    const int64_t half = (int64_t)(f.K / 2) * maxA * maxB;
    for (auto& x : t.C) x = (uint32_t)(nearmax ? INT32_MAX - (int64_t)(rng() % half) : INT32_MIN + (int64_t)(rng() % half));
    od.trials.push_back(t);
  }
  v.push_back(r); v.push_back(nl); v.push_back(od);
  return v;
}
static std::vector<Campaign> f64_campaigns(const Form& f) {
  std::vector<Campaign> v;
  auto rd = [&](int lo, int hi) { return ldexp(1.0 + (double)(rng() % (1ull << 52)) * ldexp(1.0, -52), lo + (int)(rng() % (hi - lo + 1))) * ((rng() & 1) ? -1 : 1); };
  Campaign r{"rand", {}, {}}, cn{"cancel", {}, {}}, mx{"mixed-magnitude", {}, {}};
  for (int i = 0; i < 256; ++i) {
    Trial t = blank(f);
    for (auto& x : t.A) x = b64(rd(-20, 20));
    for (auto& x : t.B) x = b64(rd(-20, 20));
    for (auto& x : t.C) x = rng() % 8 ? b64(rd(-20, 20)) : 0;
    r.trials.push_back(t);
    for (int m = 0; m < f.M; ++m) for (int n = 0; n < 8; ++n) {     // C = -(the products' sum rounded once)
      Big g; for (int k = 0; k < 4; ++k) add_product(g, d64(t.A[m * 4 + k]), d64(t.B[k * 8 + n]));
      t.C[m * 8 + n] = b64(-g.rn());
    }
    cn.trials.push_back(t);
    for (int k = 0; k < 4; ++k) { const int s = (int)(rng() % 121) - 60; for (int m = 0; m < f.M; ++m) t.A[m * 4 + k] = b64(ldexp(d64(t.A[m * 4 + k]), s)); }
    for (auto& x : t.C) x = rng() % 4 ? b64(rd(-80, 80)) : 0;
    mx.trials.push_back(t);
  }
  v.push_back(r); v.push_back(cn); v.push_back(mx);
  Campaign e{"edges", {}, {}};
  auto edge = [&](const char* name, double c, std::vector<std::pair<double, double>> ab) {
    Trial t = blank(f);
    t.C[0] = b64(c);
    for (size_t k = 0; k < ab.size(); ++k) { t.A[k] = b64(ab[k].first); t.B[k * 8] = b64(ab[k].second); }
    e.trials.push_back(t); e.edge.push_back(name);
  };
  const double u = ldexp(1.0, -53);
  edge("product-rounding", -1, {{1 + ldexp(1.0, -30), 1 - ldexp(1.0, -30)}});
  edge("pairwise", 1, {{1, 1}, {-1, 1}, {u, 1}, {u, 1}});
  edge("K-order", 0, {{1, 1}, {u, 1}, {u, 1}});
  edge("big-cancel", ldexp(1.0, -70), {{ldexp(1.0, 100), 1}, {1, ldexp(1.0, -60)}, {-ldexp(1.0, 100), 1}});
  edge("zero-sign", -0.0, {{-0.0, 0.0}, {-0.0, 0.0}, {-0.0, 0.0}, {-0.0, 0.0}});
  v.push_back(e);
  return v;
}

// ---------------------------------------------------------------- host: one form
static bool run_form(const Form& f) {
  printf("FORM %s mma.sync.aligned.%s M=%d N=8 K=%d words/lane A=%d B=%d C=%d\n", f.mode, f.ptx, f.M, f.K, f.L.NA, f.L.NB, f.L.NC);
  bool ok = run_layout(f);
  const auto camps = f.a == F64 ? f64_campaigns(f) : isint(f.a) ? int_campaigns(f) : float_campaigns(f);
  const int na = nalts(f);
  std::vector<long> total(na, 0);
  for (const Campaign& cp : camps) {
    const auto D = run_gpu(f, cp.trials);
    std::vector<long> diff(na, 0);
    long cells = 0;
    int shown = 0;
    for (size_t t = 0; t < cp.trials.size(); ++t) {
      std::string edgealts;
      for (int c = 0; c < f.M * 8; ++c) {
        const int m = c / 8, n = c % 8;
        ++cells;
        for (int a = 0; a < na; ++a) {
          const uint64_t p = predict(f, a, cp.trials[t], m, n);
          if (p == D[t][c]) continue;
          ++diff[a];
          if (a == 0 && shown < 6) {
            ++shown;
            printf("OFF %s %s trial=%zu m=%d n=%d hw=0x%llx pred=0x%llx\n", f.ptx, cp.name.c_str(), t, m, n,
                   (unsigned long long)D[t][c], (unsigned long long)p);
          }
          if (!cp.edge.empty() && c == 0 && a > 0) edgealts += " " + altname(f, a);
        }
      }
      if (!cp.edge.empty())
        printf("EDGE %s %s hw=0x%llx pred=0x%llx %s alternatives_off:%s\n", f.ptx, cp.edge[t].c_str(), (unsigned long long)D[t][0],
               (unsigned long long)predict(f, 0, cp.trials[t], 0, 0), D[t][0] == predict(f, 0, cp.trials[t], 0, 0) ? "MATCH" : "OFF",
               edgealts.empty() ? " none" : edgealts.c_str());
    }
    printf("ARITH %s %s cells=%ld off=%ld\n", f.ptx, cp.name.c_str(), cells, diff[0]);
    for (int a = 1; a < na; ++a) printf("ALT %s %s %s differ=%ld\n", f.ptx, cp.name.c_str(), altname(f, a).c_str(), diff[a]);
    for (int a = 0; a < na; ++a) total[a] += diff[a];
  }
  for (int a = 1; a < na; ++a)
    printf("SEPARATION %s %s differ=%ld %s\n", f.ptx, altname(f, a).c_str(), total[a], total[a] ? "SEPARATED" : "NOT_SEPARATED");
  ok = ok && total[0] == 0;
  printf("FORM_RESULT %s %s (prediction off in %ld cells)\n", f.ptx, ok ? "PASS" : "FAIL", total[0]);
  fflush(stdout);
  return ok;
}

static void on_alarm(int) {
  char buf[256];
  const int n = snprintf(buf, sizeof buf, "TIMEOUT\nVERDICT %s INCONCLUSIVE (watchdog)\n", g_mode);
  if (write(1, buf, n) < 0) {}
  _exit(124);
}

int main(int argc, char** argv) {
  if (argc < 2) { fprintf(stderr, "usage: %s <mode> [--dry ALT] | --list | --help\n", argv[0]); return 2; }
  if (!strcmp(argv[1], "--list")) { for (auto& m : MODES) printf("%s\n", m[0]); return 0; }
  if (!strcmp(argv[1], "--help")) { for (auto& m : MODES) printf("%-6s %s\n", m[0], m[1]); return 0; }
  g_mode = argv[1];
  if (argc >= 4 && !strcmp(argv[2], "--dry")) g_dry = argv[3];
  bool known = false;
  for (auto& m : MODES) known |= !strcmp(m[0], g_mode);
  if (!known) { fprintf(stderr, "unknown mode %s (try --list)\n", g_mode); return 2; }
  signal(SIGALRM, on_alarm);
  alarm(300);                                                 // no mode may hang: print TIMEOUT and exit
  if (g_dry) printf("DRY hardware replaced by the prediction of %s; no GPU used\n", g_dry);
  else {
    int dev = 0;
    cudaDeviceProp prop;
    CK(cudaGetDevice(&dev));
    CK(cudaGetDeviceProperties(&prop, dev));
    printf("DEVICE %s cc=%d.%d mode=%s\n", prop.name, prop.major, prop.minor, g_mode);
  }
  bool ok = true;
  for (const Form& f : FORMS) if (!strcmp(f.mode, g_mode)) ok = run_form(f) && ok;
  printf("VERDICT %s %s\n", g_mode, ok ? "PASS" : "FAIL");
  return ok ? 0 : 1;
}
