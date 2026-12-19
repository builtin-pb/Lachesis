// mma-f8-pair: paired tcgen05.mma.cta_group::2.kind::f8f6f4, E4M3 A and B, F32 D, K-major, no negation (B300, sm_103a).
// Asks (a) whether the paired arithmetic equals MMA-Sim's t_fdpa (F 25, RZ to f32, zero exponent -133) and the one-CTA
// hardware result cell by cell, and (b) where D's cells lie in each CTA for M 256 and M 128 and which A rows and B columns
// each CTA's shared memory supplies. Harness from T324 (probe<G>, bsplit, window predictor, calibration) and T1544
// (labelled operands, sentinel-filled Tensor Memory, odd issuer). One mode per process: ./test <mode>; ./test --list.
// The tf32- modes ask the same of tcgen05.mma .kind::tf32 (F32 D, TF32 A and B, K 8), one CTA with A in shared memory or
// in Tensor Memory and paired, against MMA-Sim's TCGen05MMA for kind::tf32 (F 25, L_max 8, operands' low 13 bits dropped).
// README.md says what each mode decides and what PASS means.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <cmath>
#include <climits>
#include <vector>
#include <string>
#include <algorithm>
#include <chrono>
#include <cuda_runtime.h>

constexpr int K = 32;                                   // E4M3 elements per MMA: 32 bytes per operand row
constexpr int KT = 8;                                   // TF32 elements per MMA: the same 32 bytes (256 bits) per row
constexpr int AOFF = 0, BOFF = 4096, IMG = 12288;       // per-CTA shared image: A rows 0..127, B rows 0..127, guard
constexpr int NCOL = 256;                               // Tensor Memory columns allocated, filled and read per CTA
constexpr uint32_t SENT = 0xDEADBEEFu;                  // Tensor Memory filler outside the predicted D cells
constexpr uint8_t DECOY = 0x01;                         // E4M3 2^-9 in every unsupplied shared byte
constexpr uint8_t DECOY_TF32 = 0x3F;                    // tf32 modes: 0x3F3F3F3F, as tf32 0.74658203125

// The MMA's kind: .kind::f8f6f4, .kind::tf32 with A in shared memory, .kind::tf32 with A in Tensor Memory (one CTA).
enum Kd { F8, TF32, TF32T };
struct Params { uint32_t idesc, lbo, sbo, dcol, issuer, acc, acol; };   // acol: A's Tensor Memory column (TF32T)

__device__ __forceinline__ uint32_t smem_u32(const void* p) { return (uint32_t)__cvta_generic_to_shared(p); }

// sm100 shared-memory matrix descriptor, no swizzle, version bit 46 (T007, T324).
__device__ __forceinline__ uint64_t make_desc(uint32_t addr, uint32_t lbo, uint32_t sbo) {
  return (uint64_t)((addr & 0x3FFFFu) >> 4) | ((uint64_t)((lbo >> 4) & 0x3FFFu) << 16) |
         ((uint64_t)((sbo >> 4) & 0x3FFFu) << 32) | ((uint64_t)1 << 46);
}
__device__ __forceinline__ void tst16(uint32_t a, const uint32_t* v) {
  asm volatile("tcgen05.st.sync.aligned.32x32b.x16.b32 [%0], {%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15,%16};"
               :: "r"(a), "r"(v[0]), "r"(v[1]), "r"(v[2]), "r"(v[3]), "r"(v[4]), "r"(v[5]), "r"(v[6]), "r"(v[7]),
                  "r"(v[8]), "r"(v[9]), "r"(v[10]), "r"(v[11]), "r"(v[12]), "r"(v[13]), "r"(v[14]), "r"(v[15]) : "memory");
}
__device__ __forceinline__ void tld16(uint32_t a, uint32_t* r) {
  asm volatile("tcgen05.ld.sync.aligned.32x32b.x16.b32 {%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15}, [%16];"
               : "=r"(r[0]), "=r"(r[1]), "=r"(r[2]), "=r"(r[3]), "=r"(r[4]), "=r"(r[5]), "=r"(r[6]), "=r"(r[7]),
                 "=r"(r[8]), "=r"(r[9]), "=r"(r[10]), "=r"(r[11]), "=r"(r[12]), "=r"(r[13]), "=r"(r[14]), "=r"(r[15])
               : "r"(a) : "memory");
}
__device__ __forceinline__ void cluster_sync() {
  asm volatile("barrier.cluster.arrive.release.aligned;\n\tbarrier.cluster.wait.acquire.aligned;" ::: "memory");
}

// G = 1: independent CTAs (rank = blockIdx.x), each issuing its own MMA. G = 2: one two-CTA cluster; rank p.issuer
// issues for the pair. Every tcgen05 instruction in probe<G, KD> names cta_group::G; its one MMA is of kind KD. CTA r copies its shared image
// img[r] (A at AOFF, B at BOFF, K-major, no swizzle) and fills its NCOL Tensor Memory columns from tin[r] (lane-major),
// one MMA with D at column p.dcol, commit, a time-bounded wait, then every lane and column goes to tout[r].
// info[4r..4r+3] = Tensor Memory base, wait timed out, SM id, 0.
template <int G, int KD>
__global__ void __launch_bounds__(128) probe(Params p, const uint8_t* img, const uint32_t* tin, uint32_t* tout,
                                             uint32_t* info) {
  __shared__ __align__(1024) uint8_t sbuf[IMG];
  __shared__ __align__(8) unsigned long long mbar;
  __shared__ uint32_t tmem_base;
  const int tid = threadIdx.x, warp = tid >> 5, lane = tid & 31;
  uint32_t rank;
  if constexpr (G == 2) asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(rank));
  else rank = blockIdx.x;
  for (int i = tid; i < IMG / 16; i += 128)
    reinterpret_cast<uint4*>(sbuf)[i] = reinterpret_cast<const uint4*>(img + (size_t)rank * IMG)[i];
  const uint32_t bar = smem_u32(&mbar);
  if (tid == 0) asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(bar) : "memory");
  asm volatile("fence.proxy.async.shared::cta;" ::: "memory");      // generic image writes -> the MMA's async proxy
  asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  __syncthreads();
  if constexpr (G == 2) cluster_sync();                             // the peer runs, its barrier initialized, before the pair alloc
  if (warp == 0) {
    if constexpr (G == 1) {
      asm volatile("tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [%0], %1;" :: "r"(smem_u32(&tmem_base)), "n"(NCOL) : "memory");
      asm volatile("tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;" ::: "memory");
    } else {
      asm volatile("tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [%0], %1;" :: "r"(smem_u32(&tmem_base)), "n"(NCOL) : "memory");
      asm volatile("tcgen05.relinquish_alloc_permit.cta_group::2.sync.aligned;" ::: "memory");
    }
  }
  asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
  __syncthreads();
  asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
  const uint32_t tbase = tmem_base;
  const uint32_t taddr = tbase + ((uint32_t)(warp * 32) << 16);
  const size_t lrow = (size_t)rank * 128 + warp * 32 + lane;
  for (int q = 0; q < NCOL / 16; ++q) {
    uint32_t v[16];
    for (int j = 0; j < 16; ++j) v[j] = tin[lrow * NCOL + q * 16 + j];
    tst16(taddr + q * 16, v);
  }
  asm volatile("tcgen05.wait::st.sync.aligned;" ::: "memory");
  asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
  if constexpr (G == 1) __syncthreads();
  else cluster_sync();                                              // both CTAs' operands and accumulators are in place
  asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
  if (tid == 0 && (G == 1 || rank == p.issuer)) {
    const uint64_t da = make_desc(smem_u32(sbuf + AOFF), p.lbo, p.sbo), db = make_desc(smem_u32(sbuf + BOFF), p.lbo, p.sbo);
    // The production form: an all-zero disable-output-lane mask (4 words for cta_group::1, 8 for cta_group::2).
#define MMA_ASM(GROUP, KIND, A, MASK) "{\n\t.reg .pred p;\n\tsetp.ne.b32 p, %4, 0;\n\t" \
                   "tcgen05.mma.cta_group::" GROUP ".kind::" KIND " [%0], " A ", %2, %3, " MASK ", p;\n\t}"
    if constexpr (G == 1) {
      if constexpr (KD == F8)
        asm volatile(MMA_ASM("1", "f8f6f4", "%1", "{%5,%5,%5,%5}")
                     :: "r"(tbase + p.dcol), "l"(da), "l"(db), "r"(p.idesc), "r"(p.acc), "r"(0u) : "memory");
      else if constexpr (KD == TF32)
        asm volatile(MMA_ASM("1", "tf32", "%1", "{%5,%5,%5,%5}")
                     :: "r"(tbase + p.dcol), "l"(da), "l"(db), "r"(p.idesc), "r"(p.acc), "r"(0u) : "memory");
      else                                                          // A from Tensor Memory at column p.acol, lane 0
        asm volatile(MMA_ASM("1", "tf32", "[%1]", "{%5,%5,%5,%5}")
                     :: "r"(tbase + p.dcol), "r"(tbase + p.acol), "l"(db), "r"(p.idesc), "r"(p.acc), "r"(0u) : "memory");
      asm volatile("tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [%0];" :: "r"(bar) : "memory");
    } else {
      static_assert(KD != TF32T, "A in Tensor Memory is run on one CTA only");
      if constexpr (KD == F8)
        asm volatile(MMA_ASM("2", "f8f6f4", "%1", "{%5,%5,%5,%5,%5,%5,%5,%5}")
                     :: "r"(tbase + p.dcol), "l"(da), "l"(db), "r"(p.idesc), "r"(p.acc), "r"(0u) : "memory");
      else
        asm volatile(MMA_ASM("2", "tf32", "%1", "{%5,%5,%5,%5,%5,%5,%5,%5}")
                     :: "r"(tbase + p.dcol), "l"(da), "l"(db), "r"(p.idesc), "r"(p.acc), "r"(0u) : "memory");
      asm volatile("tcgen05.commit.cta_group::2.mbarrier::arrive::one.shared::cluster.multicast::cluster.b64 [%0], %1;"
                   :: "r"(bar), "h"((unsigned short)3) : "memory");
    }
  }
  __syncwarp();
  uint32_t done = 0;
  unsigned long long t0;
  asm volatile("mov.u64 %0, %%globaltimer;" : "=l"(t0));
  while (!done) {                                                   // bounded by time: 100 ms
    asm volatile("{\n\t.reg .pred P;\n\tmbarrier.try_wait.parity.shared::cta.b64 P, [%1], %2;\n\tselp.u32 %0, 1, 0, P;\n\t}"
                 : "=r"(done) : "r"(bar), "r"(0u) : "memory");
    unsigned long long t;
    asm volatile("mov.u64 %0, %%globaltimer;" : "=l"(t));
    if (!done && t - t0 > 100000000ull) { atomicExch(&info[rank * 4 + 1], 1u); break; }
  }
  __syncwarp();
  asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
  for (int q = 0; q < NCOL / 16; ++q) {
    uint32_t r[16];
    tld16(taddr + q * 16, r);
    asm volatile("tcgen05.wait::ld.sync.aligned;" ::: "memory");
    for (int j = 0; j < 16; ++j) tout[lrow * NCOL + q * 16 + j] = r[j];
  }
  asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
  if constexpr (G == 1) __syncthreads();
  else cluster_sync();                                              // both CTAs have read before the joint dealloc
  asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
  if (warp == 0) {
    if constexpr (G == 1) asm volatile("tcgen05.dealloc.cta_group::1.sync.aligned.b32 %0, %1;" :: "r"(tbase), "n"(NCOL) : "memory");
    else asm volatile("tcgen05.dealloc.cta_group::2.sync.aligned.b32 %0, %1;" :: "r"(tbase), "n"(NCOL) : "memory");
  }
  if constexpr (G == 2) cluster_sync();
  if (tid == 0) {
    uint32_t sm;
    asm volatile("mov.u32 %0, %%smid;" : "=r"(sm));
    info[rank * 4 + 0] = tbase;
    info[rank * 4 + 2] = sm;
  }
}

// ---------------------------------------------------------------- host
struct Mode {
  const char* name;
  int M, N;          // the MMA's shape (paired: M is the pair's rows); the one-CTA reference computes the same M x N product
  bool paired;       // false: the one-CTA reference alone
  int issuer, dcol, acc;
  int (*then)(const Mode&);   // the phase run after the labelled placement passes; nullptr: placement only
  const char* what;
  Kd kd = F8;        // the kind; the labelled placement runs A in shared memory (TF32 for TF32T)
};
static int arithmetic(const Mode& md);
static int types(const Mode& md);
static int tf32_arith(const Mode& md);
static int tf32_tmem(const Mode& md);
static const Mode MODES[] = {
  {"place-m256", 256, 128, true, 0, 0, 0, nullptr, "labelled placement, paired M 256 N 128 (idesc 0x10200010), B split, rank 0 issues"},
  {"place-m256-odd", 256, 128, true, 1, 128, 0, nullptr, "labelled placement, paired M 256 N 128, B split, rank 1 issues, D at column 128"},
  {"place-m128", 128, 128, true, 0, 0, 0, nullptr, "labelled placement, paired M 128 N 128 (0x08200010, the 2x2 atom)"},
  {"place-m128n32", 128, 32, true, 0, 0, 0, nullptr, "labelled placement, paired M 128 N 32 (0x08080010)"},
  {"rand-m256", 256, 128, true, 0, 0, 1, arithmetic, "random E4M3, paired M 256 N 128, B split, accumulate"},
  {"rand-m256-noacc", 256, 128, true, 0, 0, 0, arithmetic, "random E4M3, paired M 256 N 128, B split, input D disabled"},
  {"rand-m256-odd", 256, 128, true, 1, 128, 1, arithmetic, "random E4M3, paired M 256 N 128, B split, rank 1 issues, D at column 128, accumulate"},
  {"rand-m128", 128, 128, true, 0, 0, 1, arithmetic, "random E4M3, paired M 128 N 128 (2x2 atom), accumulate"},
  {"rand-m128-noacc", 128, 128, true, 0, 0, 0, arithmetic, "random E4M3, paired M 128 N 128 (2x2 atom), input D disabled"},
  {"rand-m128n32", 128, 32, true, 0, 0, 1, arithmetic, "random E4M3, paired M 128 N 32, accumulate"},
  {"rand-m128n32-noacc", 128, 32, true, 0, 0, 0, arithmetic, "random E4M3, paired M 128 N 32, input D disabled"},
  {"ref-m128", 128, 128, false, 0, 0, 1, arithmetic, "the one-CTA M 128 N 128 reference alone (T324's form in this harness), accumulate"},
  {"types", 128, 128, false, 0, 0, 1, types, "one-CTA M 128 N 128 under each f8f6f4 element type (E4M3 the control, E5M2, E2M3, E3M2, E2M1), accumulate"},
  {"tf32-ref-m128", 128, 128, false, 0, 0, 1, tf32_arith, "kind::tf32 one CTA M 128 N 128, A in shared memory, accumulate", TF32},
  {"tf32-ref-m128-noacc", 128, 128, false, 0, 0, 0, tf32_arith, "kind::tf32 one CTA M 128 N 128, A in shared memory, input D disabled", TF32},
  {"tf32-m64n64", 64, 64, false, 0, 0, 1, tf32_arith, "kind::tf32 one CTA M 64 N 64 (CUTLASS's idesc 0x04100910), A in shared memory, accumulate", TF32},
  {"tf32-tmem-m128", 128, 128, false, 0, 0, 1, tf32_tmem, "kind::tf32 one CTA M 128 N 128, A in Tensor Memory, accumulate", TF32T},
  {"tf32-tmem-m128-noacc", 128, 128, false, 0, 0, 0, tf32_tmem, "kind::tf32 one CTA M 128 N 128, A in Tensor Memory, input D disabled", TF32T},
  {"tf32-tmem-m64n32", 64, 32, false, 0, 0, 1, tf32_tmem, "kind::tf32 one CTA M 64 N 32 (DeepGEMM's idesc 0x04080910), A in Tensor Memory, accumulate", TF32T},
  {"tf32-m256", 256, 128, true, 0, 0, 1, tf32_arith, "kind::tf32 paired M 256 N 128, B split, accumulate", TF32},
  {"tf32-m256-noacc", 256, 128, true, 0, 0, 0, tf32_arith, "kind::tf32 paired M 256 N 128, B split, input D disabled", TF32},
  {"tf32-m256-odd", 256, 128, true, 1, 128, 1, tf32_arith, "kind::tf32 paired M 256 N 128, B split, rank 1 issues, D at column 128, accumulate", TF32},
  {"tf32-m128", 128, 128, true, 0, 0, 1, tf32_arith, "kind::tf32 paired M 128 N 128 (2x2 atom), accumulate", TF32},
  {"tf32-m128-noacc", 128, 128, true, 0, 0, 0, tf32_arith, "kind::tf32 paired M 128 N 128 (2x2 atom), input D disabled", TF32},
  {"tf32-m128n64", 128, 64, true, 0, 0, 1, tf32_arith, "kind::tf32 paired M 128 N 64 (CUTLASS's idesc 0x08100910), accumulate", TF32},
};
static Kd g_kd = F8;                                   // the mode's kind (Mode::kd)
static Kd shared_kd() { return g_kd == TF32T ? TF32 : g_kd; }   // the kind with A in shared memory

static const char* g_mode = "?";
[[noreturn]] static void inconclusive(const char* why) {
  printf("VERDICT %s INCONCLUSIVE (%s)\n", g_mode, why);
  fflush(stdout);
  exit(1);
}
#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { \
  printf("CUDA_ERROR %s at line %d\n", cudaGetErrorString(e_), __LINE__); inconclusive("CUDA error"); } } while (0)

static uint32_t fbits(float x) { uint32_t b; memcpy(&b, &x, 4); return b; }
static float bitsf(uint32_t b) { float x; memcpy(&x, &b, 4); return x; }

// ---- MMA-Sim's t_fdpa (fdpa.py) for one output cell: frexp_and_normalize of each operand (E4M3 subnormal exponent -6,
// f32 -126), product significand s_a s_b at exponent e_a + e_b, every zero term at e_zero -133, each term truncated
// toward zero at 2^(e_max - F), the exact sum, then RZ to f32 with subnormals (ldexp_and_normalize "RZ-FP32"), + 0.0.
struct Term { double s; int e; };   // value s * 2^e, 1 <= |s| < 2 for normal operands
// The kind::f8f6f4 element types. code: the idesc atype (bits 7-9) and btype (bits 10-12) value, PTX Table 51 (S:40094-40122:
// E4M3 0, E5M2 1, E2M3 3, E3M2 4, E2M1 5). eb, mb: exponent and mantissa bits; bias 2^(eb-1) - 1, subnormal exponent
// 1 - bias (MMA-Sim's dtype_subnormal_exponent and fp6_fp4_subnormal_exponent, helper.py:9-10,14). top: how the top codes
// are spent: 'i' IEEE (exponent all ones: infinities and NaNs, E5M2), 'n' S.1111.111 alone a NaN (E4M3), 0 all finite.
// shift: the element's lowest bit in its 8-bit container (S:34245-34251: E2M1 bits 5:2, E3M2 and E2M3 bits 5:0; MMA-Sim's
// decode_uint8_to_fp6_fp4, helper.py:62-70); wrong: the container alternative's shift (E2M1 read from 3:0, fp6 from 7:2).
struct FType { const char* name; uint32_t code; int eb, mb; char top; int shift, wrong; };
static const FType TYPES[] = {{"e4m3", 0, 4, 3, 'n', 0, 0}, {"e5m2", 1, 5, 2, 'i', 0, 0}, {"e2m3", 3, 2, 3, 0, 0, 2},
                              {"e3m2", 4, 3, 2, 0, 0, 2}, {"e2m1", 5, 2, 1, 0, 2, 0}};
static const FType& E4M3 = TYPES[0];
static int width(const FType& t) { return 1 + t.eb + t.mb; }
// MMA-Sim's frexp_and_normalize (fdpa.py:27-44) of element code x (its width(t) bits): normal s = 1.m at E - bias,
// subnormal and zero s = 0.m at 1 - bias.
static Term decode(const FType& t, uint32_t x) {
  const int w = width(t), E = (x >> t.mb) & ((1 << t.eb) - 1), m = x & ((1 << t.mb) - 1), bias = (1 << (t.eb - 1)) - 1;
  double s = E ? 1 + ldexp(m, -t.mb) : ldexp(m, -t.mb);
  if (t.top == 'i' && E == (1 << t.eb) - 1) s = m ? NAN : INFINITY;
  if (t.top == 'n' && (x & ((1u << (w - 1)) - 1)) == (1u << (w - 1)) - 1) s = NAN;
  return {(x >> (w - 1)) & 1 ? -s : s, E ? E - bias : 1 - bias};
}
static uint32_t element(const FType& t, uint8_t byte, int shift) { return (byte >> shift) & ((1u << width(t)) - 1); }
static double val(const FType& t, uint32_t x) { const Term v = decode(t, x); return ldexp(v.s, v.e); }
static Term t32(float c) {
  const uint32_t u = fbits(c), E = (u >> 23) & 255, m = u & 0x7fffffu;
  double s = E ? 1 + ldexp((double)m, -23) : ldexp((double)m, -23);
  return {(u >> 31) ? -s : s, E ? (int)E - 127 : -126};
}
static float rz32(double v) {       // RZ to f32 with subnormals; zero is +0; past the range, MMA-Sim's float conversion gives inf
  if (std::isnan(v)) return bitsf(0x7fffffffu);   // MMA-Sim's NaN (fdpa.py:63-71)
  if (v == 0) return 0.f;
  int ex;
  frexp(fabs(v), &ex);
  const int q = std::max(ex - 24, -149);
  const double a = ldexp(trunc(ldexp(fabs(v), -q)), q);
  if (a == 0) return 0.f;
  if (a >= 0x1p128) return v < 0 ? -INFINITY : INFINITY;
  return v < 0 ? -(float)a : (float)a;
}
constexpr int E_ZERO = -133;
static float fdpa(const Term* t, int F, int n = K) {   // t[0..n-1] the products, t[n] C (+0 when the input D is disabled)
  int e[K + 1], emax = INT_MIN;
  for (int k = 0; k <= n; ++k) { e[k] = t[k].s == 0 ? E_ZERO : t[k].e; emax = std::max(emax, e[k]); }
  double sum = 0;                          // exact: at most 33 integers below 2^27
  for (int k = 0; k <= n; ++k) sum += trunc(ldexp(t[k].s, e[k] - emax + F));
  return rz32(ldexp(sum, emax - F));
}
// Alternative: a nonzero term's exponent taken from its value's leading bit, as if subnormal operands were normalized
// first, so that a subnormal product anchors the window lower than MMA-Sim's raw exponent does.
static Term normalized(Term t) {
  if (t.s != 0) { const int x = std::ilogb(t.s); t.s = ldexp(t.s, -x); t.e += x; }
  return t;
}
// Alternative: the exact sum of the products and C, rounded once toward zero (T091's P3, over C's whole range).
static void two_sum(double x, double y, double& s, double& err) { s = x + y; const double bb = s - x; err = (x - (s - bb)) + (y - bb); }
static float exact_rz(const Term* t) {
  // The products' exact sum P = hi + lo: every f8f6f4 product significand is a multiple of 2^-6 (2 x E4M3's or E2M3's
  // 3 mantissa bits), so P is an integer in units 2^(emin - 6), below 2^75 (E5M2's widest span).
  int emin = INT_MAX;
  double naive = ldexp(t[K].s, t[K].e);
  for (int k = 0; k < K; ++k) { naive += ldexp(t[k].s, t[k].e); if (t[k].s != 0) emin = std::min(emin, t[k].e); }
  if (!std::isfinite(naive)) return rz32(naive);   // an infinite or NaN operand
  __int128 I = 0;
  for (int k = 0; k < K; ++k) if (t[k].s != 0) I += (__int128)ldexp(t[k].s, 6) << (t[k].e - emin);
  const double hi = ldexp((double)I, emin - 6), lo = ldexp((double)(I - (__int128)(double)I), emin - 6);
  const double C = ldexp(t[K].s, t[K].e);
  double a2, b2, a3, b3, s, b4;
  two_sum(C, hi, a2, b2); two_sum(b2, lo, a3, b3); two_sum(a2, a3, s, b4);   // s + b4 + b3 == C + P exactly
  const double err = b4 + b3;              // its sign is that of the exact remainder, |err| below half an ulp of s
  if (s == 0) return rz32(err);
  float r = rz32(s);
  if (err != 0 && (double)r == s && ((err < 0) != (s < 0))) r = std::nextafter(r, 0.f);
  return r == 0 ? 0.f : r;
}

// ---- operands, images, placement maps
static int koff(int r, int k) { return (r / 8) * 256 + (k / 16) * 128 + (r % 8) * 16 + (k % 16); }   // LBO 128, SBO 256
enum Supply { READING, B_WHOLE, A_WHOLE };
static const char* supply_name(Supply s) { return s == B_WHOLE ? "B whole in each CTA" : "A whole in each CTA"; }
// Paired, READING: CTA c holds A rows [c M/2, c M/2 + M/2) and B columns [c N/2, c N/2 + N/2) in its rows from 0 (T1544,
// T324's bsplit). B_WHOLE: all N B columns in each CTA. A_WHOLE (M 128 only): all 128 A rows in each CTA. One-CTA
// block b: A rows [128 b, 128 b + 128), all N B columns. Every other byte of the image is DECOY.
static void build_images(bool paired, int M, int N, Supply sup, const std::vector<uint8_t>& a, const std::vector<uint8_t>& b,
                         int nblk, std::vector<uint8_t>& img) {
  img.assign((size_t)nblk * IMG, g_kd == F8 ? DECOY : DECOY_TF32);
  for (int c = 0; c < nblk; ++c) {
    uint8_t* s = &img[(size_t)c * IMG];
    int a0 = 128 * c, na = 128, b0 = 0, nb = N;
    if (paired) {
      na = sup == A_WHOLE ? M : M / 2; a0 = sup == A_WHOLE ? 0 : c * M / 2;
      nb = sup == B_WHOLE ? N : N / 2; b0 = sup == B_WHOLE ? 0 : c * N / 2;
    }
    for (int r = 0; r < na; ++r) for (int k = 0; k < K; ++k) s[AOFF + koff(r, k)] = a[(size_t)(a0 + r) * K + k];
    for (int r = 0; r < nb; ++r) for (int k = 0; k < K; ++k) s[BOFF + koff(r, k)] = b[(size_t)(b0 + r) * K + k];
  }
}
// Predicted placement (T1544 for kind::f16). M 256 paired and one-CTA block c: CTA c lane L column d + n holds D[128c + L][n].
// M 128 paired: CTA c lane m + 64h column d + n holds D[64c + m][n + h N/2], m < 64, h in {0,1}, n < N/2.
// M 64 one CTA (m64; the model's dRow, T1146): lane 32 q + r column d + n holds D[16 q + r][n], r < 16.
struct Map { bool m128pair; int N, dcol; bool m64 = false; };
static bool cell_of(const Map& m, int c, int L, int col, int& i, int& j) {
  const int rel = col - m.dcol;
  if (m.m64) { if (rel < 0 || rel >= m.N || L % 32 >= 16) return false; i = 16 * (L / 32) + L % 32; j = rel; return true; }
  if (!m.m128pair) { if (rel < 0 || rel >= m.N) return false; i = 128 * c + L; j = rel; return true; }
  const int Nh = m.N / 2;
  if (rel < 0 || rel >= Nh) return false;
  i = 64 * c + L % 64; j = rel + Nh * (L / 64); return true;
}

// ---- device runs
struct Dev { uint8_t* img; uint32_t *tin, *tout, *info; } g_dev;
static int g_sm[2] = {-1, -1};
// F32 D (bits 4-5 = 1), N >> 3 at bits 17-22, M >> 4 at 24-28; tf32 modes TF32 A and B (bits 7-9 and 10-12 = 2; Table 51,
// S:40017-40229), else E4M3 (0).
static uint32_t idesc_of(int Mi, int N) {
  return (1u << 4) | ((uint32_t)(N >> 3) << 17) | ((uint32_t)(Mi >> 4) << 24) | (g_kd == F8 ? 0u : 2u << 7 | 2u << 10);
}
// One launch of probe<G, kd>: G 2 is one two-CTA cluster, G 1 is nblk independent CTAs. Returns false if a wait timed out.
static bool launch(int G, const Params& p, int nblk, const std::vector<uint8_t>& img, const std::vector<uint32_t>& tin,
                   std::vector<uint32_t>& tout, Kd kd = shared_kd()) {
  const size_t words = (size_t)nblk * 128 * NCOL;
  CK(cudaMemcpy(g_dev.img, img.data(), img.size(), cudaMemcpyHostToDevice));
  CK(cudaMemcpy(g_dev.tin, tin.data(), words * 4, cudaMemcpyHostToDevice));
  CK(cudaMemset(g_dev.tout, 0x5A, words * 4));
  CK(cudaMemset(g_dev.info, 0, 8 * 4));
  if (G == 2) {
    cudaLaunchConfig_t cfg = {};
    cfg.gridDim = dim3(2); cfg.blockDim = dim3(128); cfg.dynamicSmemBytes = 0; cfg.stream = 0;
    cudaLaunchAttribute at[1];
    at[0].id = cudaLaunchAttributeClusterDimension;
    at[0].val.clusterDim.x = 2; at[0].val.clusterDim.y = 1; at[0].val.clusterDim.z = 1;
    cfg.attrs = at; cfg.numAttrs = 1;
    CK(cudaLaunchKernelEx(&cfg, kd == F8 ? probe<2, F8> : probe<2, TF32>, p, (const uint8_t*)g_dev.img, (const uint32_t*)g_dev.tin,
                          g_dev.tout, g_dev.info));
  } else {
    (kd == F8 ? probe<1, F8> : kd == TF32 ? probe<1, TF32> : probe<1, TF32T>)<<<nblk, 128>>>(p, g_dev.img, g_dev.tin, g_dev.tout, g_dev.info);
    CK(cudaGetLastError());
  }
  const auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(5);   // host watchdog
  for (;;) {
    const cudaError_t q = cudaStreamQuery(0);
    if (q == cudaSuccess) break;
    if (q != cudaErrorNotReady) CK(q);
    if (std::chrono::steady_clock::now() > deadline) { printf("HOST_WATCHDOG launch did not finish in 5 s\n"); inconclusive("host watchdog"); }
  }
  CK(cudaDeviceSynchronize());
  tout.resize(words);
  uint32_t info[8];
  CK(cudaMemcpy(tout.data(), g_dev.tout, words * 4, cudaMemcpyDeviceToHost));
  CK(cudaMemcpy(info, g_dev.info, sizeof info, cudaMemcpyDeviceToHost));
  if (G == 2 && g_sm[0] < 0) { g_sm[0] = (int)info[2]; g_sm[1] = (int)info[6]; printf("pair on SMs %d and %d\n", g_sm[0], g_sm[1]); }
  for (int c = 0; c < nblk; ++c) if (info[c * 4 + 1]) return false;
  return true;
}

// ---- labelled placement
// A row i and B column j give D[i][j] = i + 256 j exactly: K slots 0..7 hold bit t of i (A) times 2^t (B), slots 8..14
// hold 256 (A) times bit t of j times 2^t (B), slots 15..31 zero. A product read from an unsupplied (DECOY) byte leaves a
// non-integer; an unwritten cell keeps SENT. tf32 modes: A row i holds (i, 256), B column j (1, j), the other 6 elements 0;
// a product with a decoy word (DECOY_TF32) is a non-integer.
static void put32(std::vector<uint8_t>& v, size_t at, uint32_t x) { memcpy(&v[at], &x, 4); }   // element at byte at, little-endian
static void label_operands(int M, int N, std::vector<uint8_t>& a, std::vector<uint8_t>& b) {
  a.assign((size_t)M * K, 0); b.assign((size_t)N * K, 0);
  if (g_kd != F8) {
    for (int i = 0; i < M; ++i) { put32(a, (size_t)i * K, fbits((float)i)); put32(a, (size_t)i * K + 4, fbits(256.f)); }
    for (int j = 0; j < N; ++j) { put32(b, (size_t)j * K, fbits(1.f)); put32(b, (size_t)j * K + 4, fbits((float)j)); }
    return;
  }
  for (int i = 0; i < M; ++i) {
    for (int t = 0; t < 8; ++t) a[(size_t)i * K + t] = ((i >> t) & 1) ? 0x38 : 0;
    for (int t = 0; t < 7; ++t) a[(size_t)i * K + 8 + t] = 0x78;
  }
  for (int j = 0; j < N; ++j) {
    for (int t = 0; t < 8; ++t) b[(size_t)j * K + t] = (uint8_t)(0x38 + (t << 3));
    for (int t = 0; t < 7; ++t) b[(size_t)j * K + 8 + t] = ((j >> t) & 1) ? (uint8_t)(0x38 + (t << 3)) : 0;
  }
}
struct LabelCount { long match = 0, mism = 0, junk = 0, unwritten = 0, extra = 0, missing = 0, dup = 0; long from[2][2][2] = {}; };
// from[c][x][h]: product cells in CTA c whose A row (x 0) or B column (x 1) label lies in half h, i.e. was supplied by CTA h's
// shared memory under the split images (elsewhere those bytes are DECOY).
static LabelCount check_labels(const Map& m, int nblk, int M, int N, const std::vector<uint32_t>& tout, const char* row, bool show) {
  LabelCount r;
  std::vector<int> seen((size_t)M * N, 0);
  int shown = 0;
  for (int c = 0; c < nblk; ++c)
    for (int L = 0; L < 128; ++L)
      for (int col = 0; col < NCOL; ++col) {
        const uint32_t x = tout[((size_t)c * 128 + L) * NCOL + col];
        int st = 0, i = -1, j = -1, pi, pj;          // st: 0 a label, -1 sentinel, -2 junk
        if (x == SENT) st = -1;
        else {
          const float f = bitsf(x);
          if (!(f >= 0 && f < 32768.f && f == floorf(f))) st = -2;
          else { i = (int)f % 256; j = (int)f / 256; if (i >= M || j >= N) st = -2; }
        }
        if (st == -2) ++r.junk;
        if (st == 0) { ++seen[(size_t)i * N + j]; if (c < 2) { ++r.from[c][0][std::min(1, i / (M / 2))]; ++r.from[c][1][std::min(1, j / (N / 2))]; } }
        if (cell_of(m, c, L, col, pi, pj)) {
          if (st == 0 && i == pi && j == pj) ++r.match;
          else if (st == -1) ++r.unwritten;
          else { ++r.mism; if (show && shown++ < 6) printf("  %s: CTA %d lane %d col %d holds %08x, predicted D[%d][%d]\n", row, c, L, col, x, pi, pj); }
        } else if (st != -1) {
          ++r.extra;
          if (show && shown++ < 6) printf("  %s: CTA %d lane %d col %d holds %08x outside the predicted cells\n", row, c, L, col, x);
        }
      }
  for (int v : seen) { r.missing += v == 0; r.dup += v > 1; }
  return r;
}
static bool exact(const LabelCount& r, int M, int N) {
  return r.match == (long)M * N && r.mism == 0 && r.junk == 0 && r.unwritten == 0 && r.extra == 0 && r.missing == 0 && r.dup == 0;
}
static void print_labels(const char* row, const LabelCount& r, int M, int N) {
  printf("%s: cells %d match %ld mismatch %ld junk %ld unwritten %ld extra %ld missing %ld duplicated %ld\n", row, M * N, r.match,
         r.mism, r.junk, r.unwritten, r.extra, r.missing, r.dup);
}

// Labelled launches. Question: the paired MMA on split images places every cell by the predicted map. Precondition: the
// one-CTA reference places every cell. Calibrations, which must fire whatever the paired reading: LBO and SBO swapped,
// one-CTA and paired. Alternative readings, which PASS needs to miss: the other M's map on the question's data, and the
// unsplit supplies (B whole; A whole for M 128); FAIL names any that places every cell. One CTA at M 64: the question is
// the M 64 MMA on the reference's image (its rows 0-63), its calibration LBO and SBO swapped, its alternative the M 128
// map (row r at lane r). Returns 0 PASS, 1 FAIL, 2 INCONCLUSIVE.
static int placement(const Mode& md) {
  const int M = std::max(md.M, 128), N = md.N, nref = M / 128;   // the one-CTA reference: M 128 rows at least
  std::vector<uint8_t> a, b, img;
  label_operands(M, N, a, b);
  const Map ref_map = {false, N, 0};
  std::vector<uint32_t> tin((size_t)2 * 128 * NCOL, SENT), tout;
  bool fired = true, ok_pair = true, alt_exact = false;
  build_images(false, M, N, READING, a, b, nref, img);
  const Params good1 = {idesc_of(128, N), 128, 256, 0, 0, 0}, swapped1 = {idesc_of(128, N), 256, 128, 0, 0, 0};
  if (!launch(1, good1, nref, img, tin, tout)) inconclusive("one-CTA wait timed out");
  LabelCount r = check_labels(ref_map, nref, M, N, tout, "label one-CTA reference", true);
  print_labels("label one-CTA reference (must match)", r, M, N);
  const bool ok_ref = exact(r, M, N);
  if (!launch(1, swapped1, nref, img, tin, tout)) inconclusive("one-CTA wait timed out");
  r = check_labels(ref_map, nref, M, N, tout, "cal", false);
  print_labels("calibration one-CTA, LBO and SBO swapped (must fire)", r, M, N);
  fired = fired && !exact(r, M, N);
  if (!md.paired && md.M == 64) {
    const Map m64 = {false, N, 0, true};
    const Params q = {idesc_of(64, N), 128, 256, 0, 0, 0}, qs = {idesc_of(64, N), 256, 128, 0, 0, 0};
    printf("one-CTA M 64 idesc %08x\n", q.idesc);
    if (!launch(1, q, 1, img, tin, tout)) inconclusive("one-CTA wait timed out");
    r = check_labels(m64, 1, 64, N, tout, "label one-CTA M 64", true);
    print_labels("label one-CTA M 64 (question)", r, 64, N);
    ok_pair = exact(r, 64, N);
    r = check_labels(ref_map, 1, 64, N, tout, "alt", false);
    print_labels("alternative M 128 map (row r at lane r) on the question's data (PASS needs a miss)", r, 64, N);
    alt_exact = exact(r, 64, N);
    if (!launch(1, qs, 1, img, tin, tout)) inconclusive("one-CTA wait timed out");
    r = check_labels(m64, 1, 64, N, tout, "cal", false);
    print_labels("calibration one-CTA M 64, LBO and SBO swapped (must fire)", r, 64, N);
    fired = fired && !exact(r, 64, N);
  }
  if (md.paired) {
    const uint32_t idesc = idesc_of(M, N);
    const Params good2 = {idesc, 128, 256, (uint32_t)md.dcol, (uint32_t)md.issuer, 0};
    const Params swapped2 = {idesc, 256, 128, (uint32_t)md.dcol, (uint32_t)md.issuer, 0};
    const Map pmap = {M == 128, N, md.dcol}, other = {M != 128, N, md.dcol};
    printf("paired idesc %08x, issuer rank %d, D at column %d\n", idesc, md.issuer, md.dcol);
    build_images(true, M, N, READING, a, b, 2, img);
    if (!launch(2, good2, 2, img, tin, tout)) inconclusive("paired wait timed out");
    r = check_labels(pmap, 2, M, N, tout, "label paired", true);
    print_labels("label paired, split supply (question)", r, M, N);
    for (int c = 0; c < 2; ++c)
      printf("  CTA %d Tensor Memory: A rows from CTA0's half %ld, CTA1's half %ld cells; B columns from CTA0's half %ld, CTA1's half %ld cells\n",
             c, r.from[c][0][0], r.from[c][0][1], r.from[c][1][0], r.from[c][1][1]);
    ok_pair = exact(r, M, N);
    r = check_labels(other, 2, M, N, tout, "alt", false);
    print_labels(M == 128 ? "alternative M 256 map on the question's data (PASS needs a miss)" : "alternative M 128 map on the question's data (PASS needs a miss)", r, M, N);
    alt_exact = alt_exact || exact(r, M, N);
    if (!launch(2, swapped2, 2, img, tin, tout)) inconclusive("paired wait timed out");
    r = check_labels(pmap, 2, M, N, tout, "cal", false);
    print_labels("calibration paired, LBO and SBO swapped (must fire)", r, M, N);
    fired = fired && !exact(r, M, N);
    for (Supply s : {B_WHOLE, A_WHOLE}) {
      if (s == A_WHOLE && M != 128) continue;
      build_images(true, M, N, s, a, b, 2, img);
      if (!launch(2, good2, 2, img, tin, tout)) inconclusive("paired wait timed out");
      r = check_labels(pmap, 2, M, N, tout, "alt", false);
      char row[112];
      snprintf(row, sizeof row, "alternative paired, %s (PASS needs a miss)", supply_name(s));
      print_labels(row, r, M, N);
      if (exact(r, M, N)) printf("  the %s reading places every cell\n", supply_name(s));
      alt_exact = alt_exact || exact(r, M, N);
    }
  }
  if (!ok_ref) { printf("placement: the one-CTA reference did not place every label\n"); return 2; }
  if (!fired) { printf("placement: a calibration did not fire\n"); return 2; }
  if (!ok_pair) return 1;
  if (alt_exact) { printf("placement: an alternative also places every cell\n"); return 2; }
  return 0;
}

// ---- random arithmetic
static uint64_t g_rng = 0x1577f8f6f4ull;
static uint64_t next() { g_rng = g_rng * 6364136223846793005ULL + 1442695040888963407ULL; return g_rng; }
static uint8_t random_code() {                 // every E4M3 code but NaN (S.1111.111); 1 in 16 a signed zero
  const uint64_t r = next();
  if (((r >> 40) & 15) == 0) return (uint8_t)(((r >> 44) & 1) << 7);
  uint8_t c = (uint8_t)(r >> 56);
  if ((c & 127) == 127) c ^= 1;
  return c;
}
static float wide_f32() {                      // random sign, exponent field 0..254 (subnormals included), random mantissa
  const uint64_t r = next();
  return bitsf((uint32_t)(((r >> 63) & 1) << 31) | ((uint32_t)(((r >> 32) & 0x7fffffffu) % 255) << 23) | (uint32_t)((r >> 8) & 0x7fffffu));
}
// C for random kinds 4-6 (KIND_NAME) over element codes a and b of type t: kind 4 (i%7-3) 2^28, kind 6 over all of f32,
// kind 5 T091's mix (1/5 zero, 1/4 cancelling: the negated RZ of the product sum, else exponents in [-12, 8]).
static void random_cs(const FType& t, int kind, int M, int N, const std::vector<uint8_t>& a, const std::vector<uint8_t>& b,
                      std::vector<float>& C) {
  for (int i = 0; i < M; ++i)
    for (int j = 0; j < N; ++j) {
      float& c = C[(size_t)i * N + j];
      if (kind == 4) c = ldexpf((float)(i % 7 - 3), 28);
      else if (kind == 6) c = wide_f32();
      else {
        const uint64_t r = next();
        if (r % 5 == 0) c = 0.f;
        else if ((r >> 40) % 4 == 0) {
          double s = 0;
          for (int k = 0; k < K; ++k) s += val(t, a[(size_t)i * K + k]) * val(t, b[(size_t)j * K + k]);
          c = -rz32(s);
        } else c = bitsf((uint32_t)(((r >> 16) & 1) << 31) | ((uint32_t)(127 - 12 + (int)((r >> 20) % 21)) << 23) | (uint32_t)((r >> 32) & 0x7fffffu));
      }
    }
}
static const int KINDS = 8;
static const char* KIND_NAME[KINDS] = {
  "256*256 - 256*256 + 2^-18, C 1 (separates exact)", "... + 2^-9, C 0 (separates 24-bit window)",
  "... + 0, C 2^-149 (separates exact)", "... + 2^-10 (subnormal times 0.5), C 0 (separates 26-bit window)",
  "random, C (i%7-3) 2^28", "random, C 1/5 zero, 1/4 cancelling, else 2^[-12,8]", "random, C over all of f32",
  "signed-zero operands, C over all of f32 or signed zero"};
static void gen(int kind, int M, int N, std::vector<uint8_t>& a, std::vector<uint8_t>& b, std::vector<float>& C) {
  a.assign((size_t)M * K, 0); b.assign((size_t)N * K, 0); C.assign((size_t)M * N, 0.f);
  if (kind <= 3) {                             // T324's structured kinds 0-2 and a 26-bit one
    for (int i = 0; i < M; ++i) { a[(size_t)i * K] = 0x78; a[(size_t)i * K + 1] = 0xf8; a[(size_t)i * K + 2] = kind == 2 ? 0 : 1; }
    for (int j = 0; j < N; ++j) { b[(size_t)j * K] = 0x78; b[(size_t)j * K + 1] = 0x78; b[(size_t)j * K + 2] = kind == 1 ? 0x38 : kind == 3 ? 0x30 : 1; }
    for (auto& c : C) c = kind == 0 ? 1.f : kind == 2 ? bitsf(1u) : 0.f;
    return;
  }
  if (kind == 7) {
    for (auto& x : a) x = (uint8_t)((next() >> 63) << 7);
    for (auto& x : b) x = (uint8_t)((next() >> 63) << 7);
    for (auto& c : C) c = (next() >> 62) & 1 ? wide_f32() : bitsf((uint32_t)((next() >> 63) << 31));
    return;
  }
  for (auto& x : a) x = random_code();
  for (auto& x : b) x = random_code();
  random_cs(E4M3, kind, M, N, a, b, C);
}
struct Counts { long cells = 0, port = 0, ref = 0, pair_ref = 0, w24 = 0, w26 = 0, ex = 0, szero = 0, portC = 0, extra = 0; };
static void add(Counts& t, const Counts& c) {
  t.cells += c.cells; t.port += c.port; t.ref += c.ref; t.pair_ref += c.pair_ref; t.w24 += c.w24; t.w26 += c.w26;
  t.ex += c.ex; t.szero += c.szero; t.portC += c.portC; t.extra += c.extra;
}
static void print_counts(const char* row, const Counts& c, const Mode& md) {
  printf("%s: cells %ld | hw vs MMA-Sim port %ld (signed-zero only %ld)", row, c.cells, c.port, c.szero);
  if (md.paired) printf(" | paired vs one-CTA hw %ld | one-CTA hw vs port %ld", c.pair_ref, c.ref);
  printf(" | alternatives (must fire): 24-bit window %ld, 26-bit window %ld, exact sum RZ %ld", c.w24, c.w26, c.ex);
  if (!md.acc) printf(", port with C though input D is disabled %ld", c.portC);
  printf(" | writes outside the predicted cells %ld\n", c.extra);
}
// Gather D[i][j] from a launch's Tensor Memory by the map; count changed cells outside it.
static void gather(const Map& m, int nblk, int M, int N, const std::vector<uint32_t>& tin, const std::vector<uint32_t>& tout,
                   std::vector<uint32_t>& D, long& extra) {
  D.assign((size_t)M * N, SENT);
  for (int c = 0; c < nblk; ++c)
    for (int L = 0; L < 128; ++L)
      for (int col = 0; col < NCOL; ++col) {
        const size_t w = ((size_t)c * 128 + L) * NCOL + col;
        int i, j;
        if (cell_of(m, c, L, col, i, j)) D[(size_t)i * N + j] = tout[w];
        else extra += tout[w] != tin[w];
      }
}
static void fill_tin(const Map& m, int nblk, int N, const std::vector<float>& C, std::vector<uint32_t>& tin) {
  tin.assign((size_t)2 * 128 * NCOL, SENT);
  for (int c = 0; c < nblk; ++c)
    for (int L = 0; L < 128; ++L)
      for (int col = 0; col < NCOL; ++col) {
        int i, j;
        if (cell_of(m, c, L, col, i, j)) tin[((size_t)c * 128 + L) * NCOL + col] = fbits(C[(size_t)i * N + j]);
      }
}
// Returns 0 PASS, 1 FAIL, 2 INCONCLUSIVE.
static int arithmetic(const Mode& md) {
  const int M = md.M, N = md.N, nref = M / 128, TRIALS = 64;
  const Params pref = {idesc_of(128, N), 128, 256, 0, 0, (uint32_t)md.acc};
  const Params ppair = {idesc_of(M, N), 128, 256, (uint32_t)md.dcol, (uint32_t)md.issuer, (uint32_t)md.acc};
  const Map ref_map = {false, N, 0}, pmap = {M == 128, N, md.dcol};
  std::vector<uint8_t> a, b, img;
  std::vector<float> C;
  std::vector<uint32_t> tin, tout, Dp, Dr;
  Counts per[KINDS], tot;
  int shown = 0, trials = 0;
  const auto start = std::chrono::steady_clock::now();
  for (int trial = 0; trial < TRIALS; ++trial) {
    if (std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count() > 60) break;
    const int kind = trial % KINDS;
    gen(kind, M, N, a, b, C);
    Counts c;
    build_images(false, M, N, READING, a, b, nref, img);
    fill_tin(ref_map, nref, N, C, tin);
    if (!launch(1, pref, nref, img, tin, tout)) inconclusive("one-CTA wait timed out");
    gather(ref_map, nref, M, N, tin, tout, Dr, c.extra);
    if (md.paired) {
      build_images(true, M, N, READING, a, b, 2, img);
      fill_tin(pmap, 2, N, C, tin);
      if (!launch(2, ppair, 2, img, tin, tout)) inconclusive("paired wait timed out");
      gather(pmap, 2, M, N, tin, tout, Dp, c.extra);
    } else Dp = Dr;
    std::vector<Term> ta((size_t)M * K), tb((size_t)N * K);
    for (size_t x = 0; x < ta.size(); ++x) ta[x] = decode(E4M3, a[x]);
    for (size_t x = 0; x < tb.size(); ++x) tb[x] = decode(E4M3, b[x]);
    Term t[K + 1];
    for (int i = 0; i < M; ++i)
      for (int j = 0; j < N; ++j) {
        const size_t cell = (size_t)i * N + j;
        for (int k = 0; k < K; ++k) {
          const Term &x = ta[(size_t)i * K + k], &y = tb[(size_t)j * K + k];
          t[k] = {x.s * y.s, x.e + y.e};
        }
        const Term tc = t32(C[cell]);
        t[K] = md.acc ? tc : Term{0.0, -126};
        const uint32_t port = fbits(fdpa(t, 25)), got = Dp[cell], ref = Dr[cell];
        ++c.cells;
        c.port += got != port;
        c.szero += got != port && (got & 0x7fffffffu) == 0 && (port & 0x7fffffffu) == 0;
        c.ref += ref != port;
        c.pair_ref += got != ref;
        c.w24 += got != fbits(fdpa(t, 24));
        c.w26 += got != fbits(fdpa(t, 26));
        c.ex += got != fbits(exact_rz(t));
        if (!md.acc) { t[K] = tc; c.portC += got != fbits(fdpa(t, 25)); }
        if ((got != port || got != ref) && shown++ < 8)
          printf("  diff trial %d kind %d D[%d][%d]: C %a paired %08x one-CTA %08x port %08x\n", trial, kind, i, j,
                 (double)C[cell], got, ref, port);
      }
    add(per[kind], c);
    ++trials;
  }
  printf("random trials %d of %d (%d kinds)\n", trials, TRIALS, KINDS);
  for (int k = 0; k < KINDS; ++k) {
    char row[160];
    snprintf(row, sizeof row, "kind %d %s", k, KIND_NAME[k]);
    print_counts(row, per[k], md);
    add(tot, per[k]);
  }
  print_counts("total", tot, md);
  if (tot.cells == 0) return 2;
  if (tot.port != 0 || tot.pair_ref != 0 || tot.extra != 0) return 1;
  const bool fired = tot.w24 > 0 && tot.w26 > 0 && tot.ex > 0 && (md.acc || tot.portC > 0);
  if (!fired) { printf("arithmetic: an alternative did not separate\n"); return 2; }
  return 0;
}

// ---- element types (mode types)
// Two shared-memory forms of an operand row's 32 elements, both 32 bytes. BYTE: each element in its own byte at t.shift
// (the 8-bit container, S:34245-34251), the other bits padding. PACKED: tcgen05's shared-memory form for 4- and 6-bit
// elements (S:42788-42815, Dense-K 32 "padding needed after 16 elements"; MMA-Sim's own harness, tcgen05_pack_operand in
// mmasim_kernels/nv_ptx/kernels/tcgen05mma.h:164-203): each 16 elements' codes contiguous, low bits first, in the first
// 2 w bytes of their 16-byte granule, the rest padding. For E4M3 and E5M2 the two are the same. pad[k]: padding bits
// (BYTE: of element k's byte; PACKED: of granule byte k), zero but in the padding runs.
enum Layout { BYTE, PACKED };
static const char* LAYOUT_NAME[2] = {"byte", "packed"};
static uint8_t byte_padding(const FType& t) { return (uint8_t)~(((1u << width(t)) - 1) << t.shift); }
static void row_bytes(const FType& t, Layout L, const uint8_t* x, const uint8_t* pad, uint8_t* out) {
  const int w = width(t);
  if (L == BYTE) {
    for (int k = 0; k < K; ++k) out[k] = (uint8_t)((x[k] << t.shift) | (pad[k] & byte_padding(t)));
    return;
  }
  for (int g = 0; g < K; g += 16) {
    for (int j = 0; j < 16; ++j) out[g + j] = j < 2 * w ? 0 : pad[g + j];
    for (int i = 0; i < 16; ++i)
      for (int bit = 0; bit < w; ++bit)
        if ((x[g + i] >> bit) & 1) out[g + (i * w + bit) / 8] |= (uint8_t)(1u << ((i * w + bit) % 8));
  }
}
static void operand_bytes(const FType& t, Layout L, const std::vector<uint8_t>& x, const std::vector<uint8_t>& pad,
                          std::vector<uint8_t>& out) {
  out.resize(x.size());
  for (size_t r = 0; r < x.size(); r += K) row_bytes(t, L, &x[r], &pad[r], &out[r]);
}
static uint8_t random_element(const FType& t) {   // uniform over t's finite codes: zeros and subnormals included
  for (;;) { const uint32_t x = (uint32_t)(next() >> 40) & ((1u << width(t)) - 1); if (std::isfinite(decode(t, x).s)) return (uint8_t)x; }
}
static uint8_t random_pad(uint8_t mask) { for (;;) { const uint8_t r = (uint8_t)(next() >> 56) & mask; if (r) return r; } }

// The predictor's self-check against MMA-Sim's tables and hand-computed values; prints each failure.
static bool selfcheck() {
  int bad = 0, n = 0;
  auto expect = [&](bool ok, const char* what) { ++n; if (!ok) { ++bad; printf("SELFCHECK fails: %s\n", what); } };
  auto same = [](double x, double y) { return std::isnan(x) ? std::isnan(y) : x == y && std::signbit(x) == std::signbit(y); };
  const FType &e5m2 = TYPES[1], &e2m3 = TYPES[2], &e3m2 = TYPES[3], &e2m1 = TYPES[4];
  static const double fp4[16] = {0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0, -0.0, -0.5, -1.0, -1.5, -2.0, -3.0, -4.0, -6.0};
  for (int x = 0; x < 16; ++x)                    // MMA-Sim's fp4_value_table (helper.py:18-38), read from each container
    expect(same(val(e2m1, element(e2m1, (uint8_t)(x << 2), e2m1.shift)), fp4[x]), "E2M1 container x << 2 = fp4_value_table[x]");
  struct Case { const FType* t; uint8_t byte; double v; const char* what; };
  const Case cases[] = {
    {&e2m1, 0x18, 4.0, "E2M1 container 0x18 (code 6) = 4"}, {&e2m1, 0xC7, 0.5, "E2M1 container 0xC7 (code 1, all padding bits set) = 0.5"},
    {&e3m2, 0x0C, 1.0, "E3M2 0x0C = 1"}, {&e3m2, 0x1C, 16.0, "E3M2 0x1C = 16"}, {&e3m2, 0x1F, 28.0, "E3M2 0x1F = 28 (max)"},
    {&e3m2, 0x01, 0.0625, "E3M2 0x01 = 2^-4 (subnormal)"}, {&e3m2, 0xFF, -28.0, "E3M2 container 0xFF = -28 (upper 2 bits padding)"},
    {&e2m3, 0x08, 1.0, "E2M3 0x08 = 1"}, {&e2m3, 0x1F, 7.5, "E2M3 0x1F = 7.5 (max)"}, {&e2m3, 0x01, 0.125, "E2M3 0x01 = 2^-3 (subnormal)"},
    {&e2m3, 0x21, -0.125, "E2M3 0x21 = -2^-3"},
    {&e5m2, 0x3C, 1.0, "E5M2 0x3C = 1"}, {&e5m2, 0x01, 0x1p-16, "E5M2 0x01 = 2^-16"}, {&e5m2, 0x7B, 57344.0, "E5M2 0x7B = 57344 (max)"},
    {&e5m2, 0x7C, INFINITY, "E5M2 0x7C = inf"}, {&e5m2, 0xFC, -INFINITY, "E5M2 0xFC = -inf"}, {&e5m2, 0x7D, NAN, "E5M2 0x7D = NaN"},
    {&E4M3, 0x38, 1.0, "E4M3 0x38 = 1"}, {&E4M3, 0x01, 0x1p-9, "E4M3 0x01 = 2^-9"}, {&E4M3, 0x7E, 448.0, "E4M3 0x7E = 448 (max)"},
    {&E4M3, 0x7F, NAN, "E4M3 0x7F = NaN"}};
  for (const Case& c : cases) {
    const double v = val(*c.t, element(*c.t, c.byte, c.t->shift));
    expect(same(v, c.v), c.what);
  }
  const int esub[5] = {-6, -14, 0, -2, 0};       // MMA-Sim's subnormal exponents (helper.py:9-10,14), type order of TYPES
  for (int i = 0; i < 5; ++i) expect(decode(TYPES[i], 1).e == esub[i] && decode(TYPES[i], 0).e == esub[i], "subnormal exponent");
  expect(same(val(e2m1, element(e2m1, 0x18, e2m1.wrong)), -0.0), "E2M1 container 0x18 read from bits 3:0 = code 8 = -0");
  expect(same(val(e3m2, element(e3m2, 0x1C, e3m2.wrong)), val(e3m2, 0x07)), "E3M2 0x1C read from bits 7:2 = code 7");
  // PACKED as tcgen05_pack_operand: fp4 element 2i in byte i's low nibble; fp6 a little-endian 96-bit stream.
  uint8_t x[K] = {}, z[K] = {}, out[K];
  for (int k = 0; k < 16; ++k) x[k] = (uint8_t)k;
  row_bytes(e2m1, PACKED, x, z, out);
  const uint8_t p4[8] = {0x10, 0x32, 0x54, 0x76, 0x98, 0xBA, 0xDC, 0xFE};
  expect(!memcmp(out, p4, 8) && out[8] == 0 && out[15] == 0, "E2M1 packed: codes 0..15 -> 10 32 54 76 98 BA DC FE, 8 bytes padding");
  memset(x, 0, K); x[1] = 0x3F; x[15] = 0x3F;
  row_bytes(e3m2, PACKED, x, z, out);
  const uint8_t p6[12] = {0xC0, 0x0F, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xFC};
  expect(!memcmp(out, p6, 12), "E3M2 packed: codes 1 and 15 all ones -> C0 0F 0 ... 0 FC");
  // fdpa on fp4 subnormals: 32 products 0.5 x 0.5 (E2M1 code 1, s 0.5 at e 0) and C 2^24. F 25 truncates each 0.25 to 0;
  // F 26 and the exact sum keep the 8: D 2^24 (4b800000) and 2^24 + 8 (4b800004).
  Term t[K + 1];
  for (int k = 0; k < K; ++k) { const Term h = decode(e2m1, 1); t[k] = {h.s * h.s, h.e + h.e}; }
  t[K] = t32(0x1p24f);
  expect(fbits(fdpa(t, 25)) == 0x4b800000u && fbits(fdpa(t, 26)) == 0x4b800004u && fbits(exact_rz(t)) == 0x4b800004u,
         "E2M1 subnormal products against C 2^24: F25 4b800000, F26 and exact 4b800004");
  printf("SELFCHECK predictor: %d of %d checks pass\n", n - bad, n);
  return bad == 0;
}

// For each type: TRIALS random trials, one-CTA M x N with A and B of that type (idesc atype and btype its code), C over
// all of f32 (even trials) or T091's mix (odd), accumulate on; for fp4 and fp6 in both layouts. Each D cell is compared with
// the port (sim) and the alternatives; trial 0 is rerun with random nonzero padding. Returns 0 PASS (each type matches
// sim in some layout), 1 FAIL, 2 INCONCLUSIVE.
static int types(const Mode& md) {
  if (!selfcheck()) { printf("types: the predictor self-check failed\n"); return 2; }
  const int M = md.M, N = md.N, TRIALS = 2;
  const Map map = {false, N, 0};
  int v = 0;
  for (const FType& t : TYPES) {
    const bool sub = width(t) < 8;
    const int nl = sub ? 2 : 1;
    struct Tally { long cells = 0, sim = 0, f24 = 0, f26 = 0, ex = 0, cont = 0, outside = 0, padcells = 0, padded = 0; int shown = 0; } ty[2];
    const Params p = {idesc_of(M, N) | t.code << 7 | t.code << 10, 128, 256, 0, 0, 1};
    std::vector<uint8_t> a((size_t)M * K), b((size_t)N * K), za(a.size(), 0), zb(b.size(), 0), pa(a.size()), pb(b.size()), ab, bb, img;
    std::vector<float> C((size_t)M * N);
    std::vector<uint32_t> tin, tout, D[2], Dp;
    auto run = [&](Layout L, const std::vector<uint8_t>& padA, const std::vector<uint8_t>& padB, std::vector<uint32_t>& out, long& outside) {
      operand_bytes(t, L, a, padA, ab);
      operand_bytes(t, L, b, padB, bb);
      build_images(false, M, N, READING, ab, bb, M / 128, img);
      fill_tin(map, M / 128, N, C, tin);
      if (!launch(1, p, M / 128, img, tin, tout)) inconclusive("one-CTA wait timed out");
      gather(map, M / 128, M, N, tin, tout, out, outside);
    };
    for (int trial = 0; trial < TRIALS; ++trial) {
      for (auto& x : a) x = random_element(t);
      for (auto& x : b) x = random_element(t);
      random_cs(t, trial % 2 ? 5 : 6, M, N, a, b, C);
      for (int l = 0; l < nl; ++l) run((Layout)l, za, zb, D[l], ty[l].outside);
      std::vector<Term> ta(a.size()), tb(b.size()), wa(a.size()), wb(b.size());
      for (size_t x = 0; x < a.size(); ++x) { ta[x] = decode(t, a[x]); wa[x] = decode(t, element(t, (uint8_t)(a[x] << t.shift), t.wrong)); }
      for (size_t x = 0; x < b.size(); ++x) { tb[x] = decode(t, b[x]); wb[x] = decode(t, element(t, (uint8_t)(b[x] << t.shift), t.wrong)); }
      Term tt[K + 1], tw[K + 1];
      for (int i = 0; i < M; ++i)
        for (int j = 0; j < N; ++j) {
          const size_t cell = (size_t)i * N + j;
          for (int k = 0; k < K; ++k) {
            const Term &x = ta[(size_t)i * K + k], &y = tb[(size_t)j * K + k], &xw = wa[(size_t)i * K + k], &yw = wb[(size_t)j * K + k];
            tt[k] = {x.s * y.s, x.e + y.e};
            tw[k] = {xw.s * yw.s, xw.e + yw.e};
          }
          tt[K] = tw[K] = t32(C[cell]);
          const uint32_t sim = fbits(fdpa(tt, 25)), f24 = fbits(fdpa(tt, 24)), f26 = fbits(fdpa(tt, 26)), ex = fbits(exact_rz(tt));
          const uint32_t cont = sub ? fbits(fdpa(tw, 25)) : 0;
          for (int l = 0; l < nl; ++l) {
            Tally& c = ty[l];
            const uint32_t got = D[l][cell];
            ++c.cells; c.sim += got != sim; c.f24 += got != f24; c.f26 += got != f26; c.ex += got != ex;
            if (l == BYTE && sub) c.cont += got != cont;
            if (got != sim && c.shown++ < 3) {
              printf("EDGE types type=%s layout=%s trial=%d D[%d][%d] hw=%08x sim=%08x F24=%08x F26=%08x exact=%08x C=%a A=", t.name,
                     LAYOUT_NAME[l], trial, i, j, got, sim, f24, f26, ex, (double)C[cell]);
              for (int k = 0; k < K; ++k) printf("%02x", a[(size_t)i * K + k]);
              printf(" B=");
              for (int k = 0; k < K; ++k) printf("%02x", b[(size_t)j * K + k]);
              printf(" (element codes)\n");
            }
          }
        }
      if (trial == 0 && sub)
        for (int l = 0; l < nl; ++l) {
          const uint8_t mask = l == BYTE ? byte_padding(t) : 0xFF;
          for (auto& x : pa) x = random_pad(mask);
          for (auto& x : pb) x = random_pad(mask);
          long outside = 0;
          run((Layout)l, pa, pb, Dp, outside);
          ty[l].padcells += (long)Dp.size();
          for (size_t x = 0; x < Dp.size(); ++x) ty[l].padded += Dp[x] != D[l][x];
        }
    }
    bool any = false;
    for (int l = 0; l < nl; ++l) {
      const Tally& c = ty[l];
      printf("TYPES type=%s code=%u layout=%s trials=%d cells=%ld mm_sim=%ld mm_F24=%ld mm_F26=%ld mm_exact=%ld", t.name, t.code,
             LAYOUT_NAME[l], TRIALS, c.cells, c.sim, c.f24, c.f26, c.ex);
      if (l == BYTE && sub) printf(" mm_container=%ld", c.cont);
      printf(" outside=%ld\n", c.outside);
      any = any || (c.cells > 0 && c.sim == 0);
    }
    for (int l = 0; l < nl && sub; ++l) printf("PADDING type=%s layout=%s cells=%ld differing=%ld\n", t.name, LAYOUT_NAME[l], ty[l].padcells, ty[l].padded);
    // The subnormal exponent: A[0][0] = B[0][0] = code 1, the type's smallest subnormal, every other element zero, and
    // C[0][0] between the window's bottoms under the product's raw exponent (MMA-Sim: the operands' subnormal exponents
    // added) and under its value's leading bit (normalized). D[0][0] is the product alone if the raw exponent anchors the
    // window, the product plus C if the normalized one does. fp4 and fp6 in the packed layout the hardware reads.
    {
      static const float csub[5] = {0x1p-40f, 0x1p-55f, 0x1p-28f, 0x1p-31f, -0x1p-27f};   // the type order of TYPES
      std::fill(a.begin(), a.end(), (uint8_t)0); std::fill(b.begin(), b.end(), (uint8_t)0); std::fill(C.begin(), C.end(), 0.f);
      a[0] = 1; b[0] = 1; C[0] = csub[&t - TYPES];
      const Layout L = sub ? PACKED : BYTE;
      std::vector<uint32_t> Ds;
      long outside = 0;
      run(L, za, zb, Ds, outside);
      Term tt[K + 1], tn[K + 1];
      for (int k = 0; k < K; ++k) { const Term x = decode(t, a[k]), y = decode(t, b[k]); tt[k] = {x.s * y.s, x.e + y.e}; tn[k] = normalized(tt[k]); }
      tt[K] = tn[K] = t32(C[0]);
      const uint32_t sim = fbits(fdpa(tt, 25)), nrm = fbits(fdpa(tn, 25));
      const bool pass = Ds[0] == sim && sim != nrm && outside == 0;
      printf("SUBNORMAL type=%s layout=%s A[0][0]=B[0][0]=code 1 C=%a D=%08x sim=%08x normalized=%08x %s\n", t.name,
             LAYOUT_NAME[L], (double)C[0], Ds[0], sim, nrm, pass ? "PASS" : "FAIL");
      if (!pass) v = 1;
    }
    for (int l = 0; l < nl; ++l) printf("VERDICT types type=%s layout=%s %s\n", t.name, LAYOUT_NAME[l], ty[l].sim == 0 ? "PASS" : "FAIL");
    if (!any) v = 1;
  }
  return v;
}

// ---- kind::tf32 (the tf32- modes)
// MMA-Sim's TCGen05MMA for kind::tf32 (nv_ptx/sim.py:157-168): t_fdpa with F 25, RZ-FP32, e_zero -133 and L_max 32 / 4 = 8,
// so one window over all K = 8 products and C; each operand's low 13 bits dropped first (truncate_fp32_to_tf32,
// helper.py:41-45, applied in fdpa.py:126-128); frexp_and_normalize of a float32 (subnormal exponent -126, fdpa.py:27-44).
static Term tf32_term(uint32_t x) { return t32(bitsf(x & 0xFFFFE000u)); }
// Alternative: round to nearest even at tf32's 10 fraction bits instead of truncating (a carry may reach the exponent).
static uint32_t rn_tf32(uint32_t x) {
  const uint32_t low = x & 0x1FFFu, up = low > 0x1000u || (low == 0x1000u && ((x >> 13) & 1));
  return (x & 0xFFFFE000u) + (up ? 0x2000u : 0u);
}
// Alternative: the exact sum of the products and C, rounded once toward zero to f32 with subnormals. Each term is s 2^e with
// at most 46 fraction bits in s (|s| < 4); the sum is kept as a 640-bit two's complement integer in units 2^-300.
static float exact_big(const Term* t, int n) {
  constexpr int LIMBS = 10, BASE = -300;
  uint64_t w[LIMBS] = {};
  for (int k = 0; k <= n; ++k) {
    if (t[k].s == 0) continue;
    const uint64_t m = (uint64_t)ldexp(fabs(t[k].s), 47);
    const int sh = t[k].e - 47 - BASE, q = sh / 64, r = sh % 64;
    uint64_t add[LIMBS] = {};
    add[q] = m << r;
    if (r && q + 1 < LIMBS) add[q + 1] = m >> (64 - r);
    if (t[k].s < 0) { unsigned __int128 c = 1; for (auto& x : add) { c += ~x; x = (uint64_t)c; c >>= 64; } }
    unsigned __int128 c = 0;
    for (int l = 0; l < LIMBS; ++l) { c += (unsigned __int128)w[l] + add[l]; w[l] = (uint64_t)c; c >>= 64; }
  }
  const bool neg = w[LIMBS - 1] >> 63;
  if (neg) { unsigned __int128 c = 1; for (auto& x : w) { c += ~x; x = (uint64_t)c; c >>= 64; } }
  int p = -1;
  for (int b = 64 * LIMBS - 1; b >= 0 && p < 0; --b) if ((w[b / 64] >> (b % 64)) & 1) p = b;
  if (p < 0) return 0.f;
  const int cut = std::max(p - 23, -149 - BASE);   // RZ: bits below the 24th, or below 2^-149, dropped
  uint64_t v = 0;
  for (int b = p; b >= cut; --b) v = v << 1 | ((w[b / 64] >> (b % 64)) & 1);
  double a = ldexp((double)v, cut + BASE);
  if (a >= 0x1p128) a = INFINITY;
  return neg ? -(float)a : (float)a;
}
static uint32_t f32_rand(int elo, int ehi) {   // random sign and 23-bit fraction, exponent field in [elo, ehi]; 1 in 16 a signed zero
  const uint64_t r = next();
  if (((r >> 3) & 15) == 0) return (uint32_t)(r >> 63) << 31;
  return (uint32_t)(r >> 63) << 31 | (uint32_t)(elo + (int)((r >> 32) % (uint32_t)(ehi - elo + 1))) << 23 | (uint32_t)(r >> 8) & 0x7FFFFFu;
}
static const int TKINDS = 11, TALTS = 6;
static const char* TKIND_NAME[TKINDS] = {
  "256*256 - 256*256 + 2^-18, C 1 (separates exact)", "... + 2^-9, C 0 (separates F24)", "... + 2^-10, C 0 (separates F26)",
  "... + 2^-11 in slot 4, C 0 (separates two chunks of 4)", "A 0x3F801001 + row bits, B 1 + column bits, C 0 (separates notrunc and RN)",
  "random, operand exponents [-8, 8], C 1/5 zero, 1/4 cancelling, else 2^[-12,8]", "random, every finite f32 operand and C",
  "subnormal A, B 2^[100,127] (1/8 subnormal), C zero, subnormal or 2^[-60,0]", "large C 2^[20,60], operand exponents [-8, 8]",
  "cancelling C (the negated RZ of the exact product sum), operand exponents [-8, 8]", "signed-zero operands, C over all of f32 or signed zero"};
static const char* TALT_NAME[TALTS] = {"F24", "F26", "exact", "notrunc", "rn", "chunk4"};
// One cell's terms from A's row and B's column (f32 words) under an operand conversion, C last.
template <class Conv> static void tterms(const uint32_t* a, const uint32_t* b, float c, Conv conv, Term* t) {
  for (int k = 0; k < KT; ++k) { const Term x = conv(a[k]), y = conv(b[k]); t[k] = {x.s * y.s, x.e + y.e}; }
  t[KT] = t32(c);
}
static float exact_products(const uint32_t* a, const uint32_t* b) {   // RZ of the exact sum of the tf32 products, C 0
  Term t[KT + 1];
  tterms(a, b, 0.f, tf32_term, t);
  return exact_big(t, KT);
}
static void tgen(int kind, int M, int N, std::vector<uint32_t>& a, std::vector<uint32_t>& b, std::vector<float>& C) {
  a.assign((size_t)M * KT, 0); b.assign((size_t)N * KT, 0); C.assign((size_t)M * N, 0.f);
  if (kind <= 3) {                             // 256 * 256 - 256 * 256 (emax 16) and one small product
    const int slot = kind == 3 ? 4 : 2;
    const float sa = kind == 0 || kind == 1 ? 0x1p-9f : kind == 2 ? 0x1p-10f : 0x1p-11f, sb = kind == 0 ? 0x1p-9f : 1.f;
    for (int i = 0; i < M; ++i) { a[(size_t)i * KT] = fbits(256.f); a[(size_t)i * KT + 1] = fbits(-256.f); a[(size_t)i * KT + slot] = fbits(sa); }
    for (int j = 0; j < N; ++j) { b[(size_t)j * KT] = fbits(256.f); b[(size_t)j * KT + 1] = fbits(256.f); b[(size_t)j * KT + slot] = fbits(sb); }
    for (auto& c : C) c = kind == 0 ? 1.f : 0.f;
    return;
  }
  if (kind == 4) {                             // low bits 0x1001: truncation drops them, RN rounds up, notrunc keeps them
    for (int i = 0; i < M; ++i) a[(size_t)i * KT] = 0x3F801001u | (uint32_t)(i & 15) << 14;
    for (int j = 0; j < N; ++j) b[(size_t)j * KT] = 0x3F800000u | (uint32_t)(j & 7) << 20;
    return;
  }
  if (kind == 10) {
    for (auto& x : a) x = (uint32_t)(next() >> 63) << 31;
    for (auto& x : b) x = (uint32_t)(next() >> 63) << 31;
    for (auto& c : C) c = (next() >> 62) & 1 ? wide_f32() : bitsf((uint32_t)((next() >> 63) << 31));
    return;
  }
  if (kind == 6) { for (auto& x : a) x = f32_rand(0, 254); for (auto& x : b) x = f32_rand(0, 254); }
  else if (kind == 7) {
    for (auto& x : a) x = f32_rand(0, 0);
    for (auto& x : b) x = (next() & 7) == 0 ? f32_rand(0, 0) : f32_rand(227, 254);
  } else { for (auto& x : a) x = f32_rand(119, 135); for (auto& x : b) x = f32_rand(119, 135); }
  for (int i = 0; i < M; ++i)
    for (int j = 0; j < N; ++j) {
      float& c = C[(size_t)i * N + j];
      const uint64_t r = next();
      if (kind == 6) c = wide_f32();
      else if (kind == 7) c = r % 3 == 0 ? 0.f : r % 3 == 1 ? bitsf(f32_rand(0, 0)) : bitsf(f32_rand(67, 127));
      else if (kind == 8) c = bitsf(f32_rand(147, 187) | 0x00400000u);
      else if (kind == 9 || (r % 5 != 0 && (r >> 40) % 4 == 0)) c = -exact_products(&a[(size_t)i * KT], &b[(size_t)j * KT]);
      else if (r % 5 != 0) c = bitsf((uint32_t)(((r >> 16) & 1) << 31) | ((uint32_t)(127 - 12 + (int)((r >> 20) % 21)) << 23) | (uint32_t)((r >> 32) & 0x7fffffu));
    }
}
// Operand bytes: element k of row r at bytes 32 r + 4 k (K-major, the shared image's 32 bytes a row); rows from M to rows zero.
static std::vector<uint8_t> tbytes(const std::vector<uint32_t>& x, int rows) {
  std::vector<uint8_t> v((size_t)rows * K, 0);
  for (size_t e = 0; e < x.size(); ++e) put32(v, e / KT * K + e % KT * 4, x[e]);
  return v;
}
constexpr int ACOL = 192;                      // A's Tensor Memory column in the TF32T modes (lane 0); labels fill columns 128-255
// The model's reading of A in Tensor Memory (Env.mmaReads, Env.span; kind::f16 at M 128, D135): row r at D's lane for row r
// (lane r; at M 64 Layout F's 32 (r/16) + r % 16, the model's dRow, one lane alignment for A and D, S:42949-42952), its 256
// bits in 8 consecutive 32-bit columns, so tf32 element k at column ACOL + k.
static int alane(int M, int r) { return M == 64 ? 32 * (r / 16) + r % 16 : r; }
static void fill_a(int M, const std::vector<uint32_t>& a, uint32_t acol, std::vector<uint32_t>& tin) {
  for (int r = 0; r < M; ++r) for (int k = 0; k < KT; ++k) tin[(size_t)alane(M, r) * NCOL + acol + k] = a[(size_t)r * KT + k];
}

// The random phase of a tf32 mode. Each trial runs the one-CTA M 128 reference with A in shared memory (two blocks for M 256;
// rows 64-127 zero for M 64) and, but in the tf32-ref modes, the question on the same A, B and C: the paired MMA, the one-CTA
// M 64 MMA, or (TF32T) the MMA with A in Tensor Memory at ACOL (the raw f32 words, low bits included; A's shared rows decoys).
// Returns 0 PASS, 1 FAIL, 2 INCONCLUSIVE.
static int tf32_arith(const Mode& md) {
  const int M = md.M, N = md.N, Mr = std::max(M, 128), nref = Mr / 128, TRIALS = 66;
  const bool question = md.paired || M == 64 || md.kd == TF32T;
  const Params pref = {idesc_of(128, N), 128, 256, 0, 0, (uint32_t)md.acc};
  const Params pq = {idesc_of(M, N), 128, 256, (uint32_t)md.dcol, (uint32_t)md.issuer, (uint32_t)md.acc, ACOL};
  const Map ref_map = {false, N, 0}, qmap = {md.paired && M == 128, N, md.dcol, !md.paired && M == 64};
  std::vector<uint32_t> a, b, tin, tout, Dq, Dr;
  std::vector<uint8_t> img;
  std::vector<float> C, Cr;
  struct Tally { long cells = 0, sim = 0, szero = 0, ref = 0, refsim = 0, alt[TALTS] = {}, portC = 0, extra = 0; } per[TKINDS], tot;
  int shown = 0, trials = 0;
  const auto start = std::chrono::steady_clock::now();
  for (int trial = 0; trial < TRIALS; ++trial) {
    if (std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count() > 60) break;
    const int kind = trial % TKINDS;
    tgen(kind, M, N, a, b, C);
    Tally& c = per[kind];
    const std::vector<uint8_t> ab = tbytes(a, Mr), bb = tbytes(b, N);
    Cr.assign((size_t)Mr * N, 0.f);
    std::copy(C.begin(), C.end(), Cr.begin());
    build_images(false, Mr, N, READING, ab, bb, nref, img);
    fill_tin(ref_map, nref, N, Cr, tin);
    if (!launch(1, pref, nref, img, tin, tout, TF32)) inconclusive("one-CTA wait timed out");
    gather(ref_map, nref, Mr, N, tin, tout, Dr, c.extra);
    if (md.paired) {
      build_images(true, M, N, READING, ab, bb, 2, img);
      fill_tin(qmap, 2, N, C, tin);
      if (!launch(2, pq, 2, img, tin, tout, TF32)) inconclusive("paired wait timed out");
      gather(qmap, 2, M, N, tin, tout, Dq, c.extra);
    } else if (question) {
      if (md.kd == TF32T) build_images(false, Mr, N, READING, std::vector<uint8_t>((size_t)Mr * K, DECOY_TF32), bb, 1, img);
      fill_tin(qmap, 1, N, C, tin);
      if (md.kd == TF32T) fill_a(M, a, ACOL, tin);
      if (!launch(1, pq, 1, img, tin, tout, md.kd)) inconclusive("one-CTA wait timed out");
      gather(qmap, 1, M, N, tin, tout, Dq, c.extra);
    }
    Term t[KT + 1], u[KT + 1], v[5];
    for (int i = 0; i < M; ++i)
      for (int j = 0; j < N; ++j) {
        const size_t cell = (size_t)i * N + j;
        const uint32_t *ar = &a[(size_t)i * KT], *bc = &b[(size_t)j * KT];
        const float cc = md.acc ? C[cell] : 0.f;
        tterms(ar, bc, cc, tf32_term, t);
        const uint32_t sim = fbits(fdpa(t, 25, KT)), ref = Dr[cell], got = question ? Dq[cell] : ref;
        uint32_t alt[TALTS];
        alt[0] = fbits(fdpa(t, 24, KT));
        alt[1] = fbits(fdpa(t, 26, KT));
        alt[2] = fbits(exact_big(t, KT));
        tterms(ar, bc, cc, [](uint32_t x) { return t32(bitsf(x)); }, u);
        alt[3] = fbits(fdpa(u, 25, KT));
        tterms(ar, bc, cc, [](uint32_t x) { return t32(bitsf(rn_tf32(x))); }, u);
        alt[4] = fbits(fdpa(u, 25, KT));
        for (int k = 0; k < 4; ++k) v[k] = t[k];
        v[4] = t[KT];
        const float c1 = fdpa(v, 25, 4);       // an infinite first chunk stays infinite, as in MMA-Sim's loop (fdpa.py:133-145)
        v[4] = t32(c1);
        for (int k = 0; k < 4; ++k) v[k] = t[4 + k];
        alt[5] = std::isfinite(c1) ? fbits(fdpa(v, 25, 4)) : fbits(c1);
        ++c.cells;
        c.sim += got != sim;
        c.szero += got != sim && (got & 0x7fffffffu) == 0 && (sim & 0x7fffffffu) == 0;
        c.ref += got != ref;
        c.refsim += ref != sim;
        for (int x = 0; x < TALTS; ++x) c.alt[x] += got != alt[x];
        if (!md.acc) { t[KT] = t32(C[cell]); c.portC += got != fbits(fdpa(t, 25, KT)); }
        if ((got != sim || got != ref) && shown++ < 8) {
          printf("EDGE tf32 trial=%d kind=%d D[%d][%d] hw=%08x ref=%08x sim=%08x C=%08x A=", trial, kind, i, j, got, ref, sim, fbits(C[cell]));
          for (int k = 0; k < KT; ++k) printf("%08x%s", ar[k], k + 1 < KT ? "," : " B=");
          for (int k = 0; k < KT; ++k) printf("%08x%s", bc[k], k + 1 < KT ? "," : "\n");
        }
      }
    ++trials;
  }
  printf("random trials %d of %d (%d kinds)\n", trials, TRIALS, TKINDS);
  auto line = [&](const char* row, const Tally& c) {
    printf("TF32 %s cells=%ld mm_sim=%ld szero=%ld", row, c.cells, c.sim, c.szero);
    if (question) printf(" mm_ref=%ld ref_sim=%ld", c.ref, c.refsim);
    for (int x = 0; x < TALTS; ++x) printf(" mm_%s=%ld", TALT_NAME[x], c.alt[x]);
    if (!md.acc) printf(" mm_portC=%ld", c.portC);
    printf(" outside=%ld\n", c.extra);
  };
  for (int k = 0; k < TKINDS; ++k) {
    char row[200];
    snprintf(row, sizeof row, "kind=%d (%s)", k, TKIND_NAME[k]);
    line(row, per[k]);
    tot.cells += per[k].cells; tot.sim += per[k].sim; tot.szero += per[k].szero; tot.ref += per[k].ref; tot.refsim += per[k].refsim;
    for (int x = 0; x < TALTS; ++x) tot.alt[x] += per[k].alt[x];
    tot.portC += per[k].portC; tot.extra += per[k].extra;
  }
  line("total", tot);
  if (tot.cells == 0) return 2;
  if (tot.sim != 0 || tot.ref != 0 || tot.extra != 0) return 1;
  bool fired = md.acc || tot.portC > 0;
  for (int x = 0; x < TALTS; ++x) fired = fired && tot.alt[x] > 0;
  if (!fired) { printf("arithmetic: an alternative did not separate\n"); return 2; }
  return 0;
}

// A in Tensor Memory, by labels. Tensor Memory columns 128-255 of every lane L hold (128 + L) 2^(col - ACOL), exact in tf32;
// B's column j is 1 at element j % 8 and 0 elsewhere, accumulate off, so D[i][j] is the label of the cell the MMA read as A's
// row i, element j % 8, decoded to its lane and column (D at column 0 by the map the labelled phase confirmed). Question:
// every cell reads lane alane(M, i), column ACOL + j % 8. Calibration (must fire): A's address at ACOL + 32. Then the random
// phase. Returns 0 PASS, 1 FAIL, 2 INCONCLUSIVE.
static int tf32_tmem(const Mode& md) {
  const int M = md.M, N = md.N;
  const Map dmap = {false, N, 0, M == 64};
  std::vector<uint8_t> b((size_t)N * K, 0), img;
  for (int j = 0; j < N; ++j) put32(b, (size_t)j * K + 4 * (j % KT), fbits(1.f));
  build_images(false, 128, N, READING, std::vector<uint8_t>((size_t)128 * K, DECOY_TF32), b, 1, img);
  std::vector<uint32_t> tin((size_t)2 * 128 * NCOL, SENT), tout, D;
  for (int L = 0; L < 128; ++L) for (int col = 128; col < NCOL; ++col) tin[(size_t)L * NCOL + col] = fbits(ldexpf((float)(128 + L), col - ACOL));
  auto decode_label = [](uint32_t x, int& L, int& col) {
    const float f = bitsf(x);
    if (!(f > 0) || !std::isnormal(f)) return false;
    int e;
    const float sig = ldexpf(frexpf(f, &e), 8);
    L = (int)sig - 128; col = e - 8 + ACOL;
    return sig == floorf(sig) && L >= 0 && L < 128 && col >= 128 && col < NCOL;
  };
  bool all = false, fired = false;
  for (int row = 0; row < 2; ++row) {
    const uint32_t acol = row == 0 ? ACOL : ACOL + 32;
    if (!launch(1, {idesc_of(M, N), 128, 256, 0, 0, 0, acol}, 1, img, tin, tout, TF32T)) inconclusive("one-CTA wait timed out");
    long extra = 0, match = 0, mism = 0, junk = 0, unwritten = 0;
    gather(dmap, 1, M, N, tin, tout, D, extra);
    std::vector<std::pair<std::pair<int, int>, long>> off;   // (lane - alane, column - ACOL - k) of the cells read, counted
    for (int i = 0; i < M; ++i)
      for (int j = 0; j < N; ++j) {
        const uint32_t x = D[(size_t)i * N + j];
        int L, col;
        if (x == SENT) { ++unwritten; continue; }
        if (!decode_label(x, L, col)) { ++junk; continue; }
        const std::pair<int, int> d = {L - alane(M, i), col - ACOL - j % KT};
        if (d.first == 0 && d.second == 0) ++match; else ++mism;
        auto it = std::find_if(off.begin(), off.end(), [&](const auto& o) { return o.first == d; });
        if (it == off.end()) off.push_back({d, 1}); else ++it->second;
        if (row == 0 && j < KT && (i % 16 == 0 || i % 16 == 15)) printf("AMAP i=%d k=%d lane=%d col=%d\n", i, j, L, col);
      }
    printf("tmem A labels, A at column %u (%s): cells %d match %ld mismatch %ld junk %ld unwritten %ld outside %ld\n", acol,
           row == 0 ? "question" : "calibration, must fire", M * N, match, mism, junk, unwritten, extra);
    std::sort(off.begin(), off.end(), [](const auto& x, const auto& y) { return x.second > y.second; });
    for (size_t o = 0; o < off.size() && o < 6; ++o)
      printf("  AOFFSET lane%+d col%+d cells=%ld\n", off[o].first.first, off[o].first.second, off[o].second);
    if (row == 0) all = match == (long)M * N && extra == 0;
    else fired = match < (long)M * N;
  }
  printf("tmem A placement %s\n", !fired ? "INCONCLUSIVE (the calibration did not fire)" : all ? "PASS" : "FAIL");
  if (!fired) return 2;
  if (!all) return 1;
  return tf32_arith(md);
}

int main(int argc, char** argv) {
  setvbuf(stdout, nullptr, _IOLBF, 0);
  const int nmodes = (int)(sizeof MODES / sizeof MODES[0]);
  if (argc < 2 || !strcmp(argv[1], "--list")) {
    for (int i = 0; i < nmodes; ++i) printf(argc < 2 ? "%s\t%s\n" : "%s\n", MODES[i].name, MODES[i].what);
    return argc < 2 ? 2 : 0;
  }
  const Mode* md = nullptr;
  for (int i = 0; i < nmodes; ++i) if (!strcmp(argv[1], MODES[i].name)) md = &MODES[i];
  if (!md) { printf("unknown mode %s (--list)\n", argv[1]); return 2; }
  g_mode = md->name;
  g_kd = md->kd;
  printf("mode %s: %s\n", md->name, md->what);
  cudaDeviceProp prop;
  CK(cudaGetDeviceProperties(&prop, 0));
  int rt = 0, drv = 0;
  CK(cudaRuntimeGetVersion(&rt)); CK(cudaDriverGetVersion(&drv));
  printf("device %s cc %d.%d, runtime %d, driver %d\n", prop.name, prop.major, prop.minor, rt, drv);
  if (prop.major != 10 || prop.minor != 3) inconclusive("not an sm_103 device");
  CK(cudaMalloc(&g_dev.img, (size_t)2 * IMG));
  CK(cudaMalloc(&g_dev.tin, (size_t)2 * 128 * NCOL * 4));
  CK(cudaMalloc(&g_dev.tout, (size_t)2 * 128 * NCOL * 4));
  CK(cudaMalloc(&g_dev.info, 8 * 4));
  const int place = placement(*md);
  printf("placement %s\n", place == 0 ? "PASS" : place == 1 ? "FAIL" : "INCONCLUSIVE");
  int v = place;
  if (md->then) {
    if (place != 0) printf("arithmetic not run: the labelled placement it reads D by did not pass\n");
    else v = md->then(*md);
  }
  printf("VERDICT %s %s\n", md->name, v == 0 ? "PASS" : v == 1 ? "FAIL" : "INCONCLUSIVE");
  return 0;
}
