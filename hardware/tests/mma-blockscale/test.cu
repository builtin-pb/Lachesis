// mma-blockscale: where a block-scaled tcgen05.mma reads its scale factors in Tensor Memory, and what it computes.
// B300 (sm_103a). Four block-scaled forms, the production kernels':
//   KIND 0: .kind::mxf8f6f4.block_scale (scale_vec::1X), E4M3 x E4M3, UE8M0 scales, K = 32 (DeepGEMM, paired M 256 N 128);
//           also with E2M1 for A, B or both, 16 elements packed in 8 bytes and 8 bytes of padding (S:42788-42815): A
//           E2M1 and B E4M3 is DeepGEMM's Mega MoE (paired M 256, N up to 192, SF IDs 0,0 to 3,3)
//   KIND 1: .kind::mxf4nvf4.block_scale.block16 (scale_vec::4X), E2M1 x E2M1, UE4M3 scales, K = 64 (FlashInfer NVFP4,
//           paired M 256 N 256, spelled with .collector::a::discard, PTX's default, S:44262); also with UE8M0 scales
//   KIND 2: .kind::mxf4.block_scale.block32 (scale_vec::2X), E2M1 x E2M1, UE8M0 scales, K = 64 (DeepGEMM's FP4 kernels:
//           one CTA M 128 N 128, paired M 256 N 128, SF IDs 0 and 2 for the two K halves of a 128-wide K step)
//   KIND 3: .kind::mxf4nvf4.block_scale.block32 (scale_vec::2X), E2M1 x E2M1, UE8M0 scales, K = 64
//           (UE4M3 at block32 needs sm_107f, S:43405-43406, so it is not built here)
// Part 1 (placement): with every scale byte neutral (1.0), each Tensor Memory byte of the scale region (all 128 lanes,
// columns 256..287, all four bytes, in each CTA) is set to 2.0 in turn and the D cells that change are recorded; a byte
// changing nothing is inert. Part 2 (arithmetic): random operands and scales, written to the bytes part 1 found (every
// other byte of the region random), D compared cell by cell with ports of MMA-Sim's block-scaled functions (microsoft/
// MMA-Sim 44b3ac0, arithmetic/fdpa.py: st_fdpa for mxf8f6f4, gst_fdpa for mxf4nvf4) and with alternatives that must fail.
#include <cuda_runtime.h>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <cmath>
#include <climits>
#include <vector>
#include <string>
#include <map>
#include <set>
#include <algorithm>
#include <chrono>
#include <csignal>
#include <unistd.h>

#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { printf("CUDA_ERROR %s at %s:%d\n", cudaGetErrorString(e_), __FILE__, __LINE__); exit(2); } } while (0)

constexpr int ROWS = 128;        // A rows per CTA (M / G), D lanes
constexpr int KB = 32;           // bytes per A row and per B column (32 E4M3, or 64 E2M1 packed two per byte)
constexpr int NMAX = 256;        // D columns at most
constexpr int SF0 = 256;         // first Tensor Memory column of the scale region
constexpr int SFN = 32;          // columns in the scale region (256..287)
constexpr uint32_t SENT = 0xDEADBEEFu;

struct Params {
  uint32_t idesc;   // instruction descriptor (Table 52 or 53)
  int nb;           // B columns held by each CTA (N, or N/2 when paired)
  int n;            // D columns (N)
  int sfa, sfb;     // scale-A / scale-B Tensor Memory columns (in the region)
  int acc;          // enable-input-d
};

__device__ __forceinline__ uint32_t smem_u32(const void* p) { return (uint32_t)__cvta_generic_to_shared(p); }

// sm100 shared-memory matrix descriptor, no swizzle, version bits 46-48 = 0b001 (S:39875-39968).
__device__ __forceinline__ uint64_t make_desc(uint32_t addr, uint32_t lbo, uint32_t sbo) {
  return (uint64_t)((addr & 0x3FFFFu) >> 4) | ((uint64_t)((lbo >> 4) & 0x3FFFu) << 16) |
         ((uint64_t)((sbo >> 4) & 0x3FFFu) << 32) | ((uint64_t)1 << 46);
}

#define R32(v) "r"(v[0]), "r"(v[1]), "r"(v[2]), "r"(v[3]), "r"(v[4]), "r"(v[5]), "r"(v[6]), "r"(v[7]), \
  "r"(v[8]), "r"(v[9]), "r"(v[10]), "r"(v[11]), "r"(v[12]), "r"(v[13]), "r"(v[14]), "r"(v[15]), \
  "r"(v[16]), "r"(v[17]), "r"(v[18]), "r"(v[19]), "r"(v[20]), "r"(v[21]), "r"(v[22]), "r"(v[23]), \
  "r"(v[24]), "r"(v[25]), "r"(v[26]), "r"(v[27]), "r"(v[28]), "r"(v[29]), "r"(v[30]), "r"(v[31])
#define W32(v) "=r"(v[0]), "=r"(v[1]), "=r"(v[2]), "=r"(v[3]), "=r"(v[4]), "=r"(v[5]), "=r"(v[6]), "=r"(v[7]), \
  "=r"(v[8]), "=r"(v[9]), "=r"(v[10]), "=r"(v[11]), "=r"(v[12]), "=r"(v[13]), "=r"(v[14]), "=r"(v[15]), \
  "=r"(v[16]), "=r"(v[17]), "=r"(v[18]), "=r"(v[19]), "=r"(v[20]), "=r"(v[21]), "=r"(v[22]), "=r"(v[23]), \
  "=r"(v[24]), "=r"(v[25]), "=r"(v[26]), "=r"(v[27]), "=r"(v[28]), "=r"(v[29]), "=r"(v[30]), "=r"(v[31])
#define REGS32 "{%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15,%16,%17,%18,%19,%20,%21,%22,%23,%24,%25,%26,%27,%28,%29,%30,%31,%32}"
#define OREGS32 "{%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15,%16,%17,%18,%19,%20,%21,%22,%23,%24,%25,%26,%27,%28,%29,%30,%31}"

__device__ __forceinline__ void tst32(uint32_t a, const uint32_t* v) {
  asm volatile("tcgen05.st.sync.aligned.32x32b.x32.b32 [%0], " REGS32 ";" :: "r"(a), R32(v) : "memory");
}
__device__ __forceinline__ void tld32(uint32_t a, uint32_t* v) {
  asm volatile("tcgen05.ld.sync.aligned.32x32b.x32.b32 " OREGS32 ", [%32];" : W32(v) : "r"(a) : "memory");
}

// The MMA, issued by one thread. G: cta_group; KIND 0 mxf8f6f4, 1 mxf4nvf4.block16, 2 mxf4.block32, 3 mxf4nvf4.block32;
// COLL 1 adds .collector::a::discard.
template <int G, int KIND, int COLL>
__device__ __forceinline__ void mma(uint32_t d, uint64_t da, uint64_t db, uint32_t idesc, uint32_t sfa, uint32_t sfb, int acc) {
#define MMA_ASM(SPELL) asm volatile("{\n\t.reg .pred p;\n\tsetp.ne.b32 p, %4, 0;\n\t" SPELL " [%0], %1, %2, %3, [%5], [%6], p;\n\t}" \
    :: "r"(d), "l"(da), "l"(db), "r"(idesc), "r"(acc), "r"(sfa), "r"(sfb) : "memory")
  if constexpr (G == 1 && KIND == 0) MMA_ASM("tcgen05.mma.cta_group::1.kind::mxf8f6f4.block_scale");
  else if constexpr (G == 2 && KIND == 0) MMA_ASM("tcgen05.mma.cta_group::2.kind::mxf8f6f4.block_scale");
  else if constexpr (G == 1 && KIND == 1 && COLL == 0) MMA_ASM("tcgen05.mma.cta_group::1.kind::mxf4nvf4.block_scale.block16");
  else if constexpr (G == 2 && KIND == 1 && COLL == 0) MMA_ASM("tcgen05.mma.cta_group::2.kind::mxf4nvf4.block_scale.block16");
  else if constexpr (G == 1 && KIND == 1 && COLL == 1) MMA_ASM("tcgen05.mma.cta_group::1.kind::mxf4nvf4.block_scale.block16.collector::a::discard");
  else if constexpr (G == 2 && KIND == 1 && COLL == 1) MMA_ASM("tcgen05.mma.cta_group::2.kind::mxf4nvf4.block_scale.block16.collector::a::discard");
  else if constexpr (G == 1 && KIND == 2 && COLL == 0) MMA_ASM("tcgen05.mma.cta_group::1.kind::mxf4.block_scale.block32");
  else if constexpr (G == 2 && KIND == 2 && COLL == 0) MMA_ASM("tcgen05.mma.cta_group::2.kind::mxf4.block_scale.block32");
  else if constexpr (G == 1 && KIND == 3 && COLL == 0) MMA_ASM("tcgen05.mma.cta_group::1.kind::mxf4nvf4.block_scale.block32");
  else static_assert(G == 0, "no such MMA form");
#undef MMA_ASM
}

__device__ unsigned g_timeout;

// One launch: G CTAs (a cluster when G = 2), 128 threads each. CTA r holds A rows [r*128, r*128+128) and B columns
// [r*nb, r*nb+nb) (K-major, no swizzle: 16-byte granule (row, K half h) at (row/8)*256 + h*128 + (row%8)*16, the layout
// T324's calibration selected). Every lane of D's N columns is preset from Dpre (C, or a sentinel), and every lane of
// the scale region from SFW, by tcgen05.st (SFCP 0) or, SFCP 1, by eight tcgen05.cp.32x128b.warpx4 from shared memory
// carrying lanes 0..31 of SFW (DeepGEMM's descriptor: LBO 0, SBO 128). Rank 0's thread 0 issues the MMA and commits to
// every CTA's barrier; every thread waits (time-bounded), then reads D's N columns back.
template <int G, int KIND, int COLL, int SFCP>
__global__ void __launch_bounds__(128) probe(const uint8_t* __restrict__ A, const uint8_t* __restrict__ B,
                                             const uint32_t* __restrict__ Dpre, const uint32_t* __restrict__ SFW,
                                             uint32_t* __restrict__ Dout, uint32_t* info, Params p) {
  __shared__ __align__(1024) uint8_t sA[ROWS * KB];
  __shared__ __align__(1024) uint8_t sB[NMAX * KB];
  __shared__ __align__(1024) uint8_t sSF[(SFN / 4) * 32 * 16];
  __shared__ __align__(8) unsigned long long mbar;
  __shared__ uint32_t tmem_base;
  const int tid = threadIdx.x, warp = tid >> 5, lane = tid & 31;
  uint32_t rank = 0;
  if constexpr (G == 2) asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(rank));
  for (int i = tid; i < ROWS * 2; i += 128) {
    const int r = i >> 1, h = i & 1;
    *(uint4*)(sA + (r / 8) * 256 + h * 128 + (r % 8) * 16) = *(const uint4*)(A + ((size_t)rank * ROWS + r) * KB + h * 16);
  }
  for (int i = tid; i < NMAX * 2; i += 128) {
    const int r = i >> 1, h = i & 1;
    uint4 v = make_uint4(0u, 0u, 0u, 0u);
    if (r < p.nb) v = *(const uint4*)(B + ((size_t)rank * p.nb + r) * KB + h * 16);
    *(uint4*)(sB + (r / 8) * 256 + h * 128 + (r % 8) * 16) = v;
  }
  if constexpr (SFCP) {
    // copy c (columns SF0+4c .. SF0+4c+3): row r (lane r) at byte 16r of its 512-byte block, column SF0+4c+j at 4j.
    for (int i = tid; i < (SFN / 4) * 32 * 4; i += 128) {
      const int c = i / 128, r = (i / 4) % 32, j = i % 4;
      *(uint32_t*)(sSF + c * 512 + r * 16 + j * 4) = SFW[((size_t)rank * ROWS + r) * SFN + 4 * c + j];
    }
  }
  if (tid == 0) asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(smem_u32(&mbar)) : "memory");
  asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
  asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  __syncthreads();
  if (warp == 0) {
    if constexpr (G == 1) {
      asm volatile("tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [%0], 512;" :: "r"(smem_u32(&tmem_base)) : "memory");
      asm volatile("tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;" ::: "memory");
    } else {
      asm volatile("tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [%0], 512;" :: "r"(smem_u32(&tmem_base)) : "memory");
      asm volatile("tcgen05.relinquish_alloc_permit.cta_group::2.sync.aligned;" ::: "memory");
    }
  }
  asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
  __syncthreads();
  asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
  const uint32_t tbase = tmem_base;
  const uint32_t lanebase = tbase + ((uint32_t)(warp * 32) << 16);
  const size_t row = (size_t)rank * ROWS + warp * 32 + lane;
  for (int q = 0; q < p.n / 32; ++q) {
    uint32_t v[32];
    for (int j = 0; j < 32; ++j) v[j] = Dpre[row * NMAX + q * 32 + j];
    tst32(lanebase + q * 32, v);
  }
  {
    // SFCP 0: the scale region from SFW. SFCP 1: poisoned (0xFF bytes, a NaN scale in UE8M0 and in UE4M3, whose sign
    // bit is ignored), so a byte the copies leave unwritten and the MMA reads shows as a NaN.
    uint32_t v[32];
    for (int j = 0; j < 32; ++j) v[j] = SFCP ? 0xFFFFFFFFu : SFW[row * SFN + j];
    tst32(lanebase + SF0, v);
  }
  asm volatile("tcgen05.wait::st.sync.aligned;" ::: "memory");
  asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
  if constexpr (G == 1) __syncthreads();
  else asm volatile("barrier.cluster.arrive.release.aligned;\n\tbarrier.cluster.wait.acquire.aligned;" ::: "memory");
  asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
  if (tid == 0 && rank == 0) {
    if constexpr (SFCP) {
      for (int c = 0; c < SFN / 4; ++c) {
        const uint64_t ds = make_desc(smem_u32(sSF + c * 512), 0u, 128u);
        if constexpr (G == 1) asm volatile("tcgen05.cp.cta_group::1.32x128b.warpx4 [%0], %1;" :: "r"(tbase + SF0 + 4 * c), "l"(ds) : "memory");
        else asm volatile("tcgen05.cp.cta_group::2.32x128b.warpx4 [%0], %1;" :: "r"(tbase + SF0 + 4 * c), "l"(ds) : "memory");
      }
    }
    const uint64_t da = make_desc(smem_u32(sA), 128u, 256u), db = make_desc(smem_u32(sB), 128u, 256u);
    mma<G, KIND, COLL>(tbase, da, db, p.idesc, tbase + p.sfa, tbase + p.sfb, p.acc);
    if constexpr (G == 1)
      asm volatile("tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [%0];" :: "r"(smem_u32(&mbar)) : "memory");
    else
      asm volatile("tcgen05.commit.cta_group::2.mbarrier::arrive::one.shared::cluster.multicast::cluster.b64 [%0], %1;"
                   :: "r"(smem_u32(&mbar)), "h"((unsigned short)3) : "memory");
  }
  __syncwarp();
  uint32_t done = 0;
  unsigned long long t0; asm volatile("mov.u64 %0, %%globaltimer;" : "=l"(t0));
  while (!done) {
    asm volatile("{\n\t.reg .pred P;\n\tmbarrier.try_wait.parity.shared::cta.b64 P, [%1], %2;\n\tselp.u32 %0, 1, 0, P;\n\t}"
                 : "=r"(done) : "r"(smem_u32(&mbar)), "r"(0u) : "memory");
    unsigned long long t1; asm volatile("mov.u64 %0, %%globaltimer;" : "=l"(t1));
    if (!done && t1 - t0 > 200000000ull) { atomicExch(&g_timeout, 1u); break; }
  }
  __syncwarp();
  asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
  for (int q = 0; q < p.n / 32; ++q) {
    uint32_t v[32];
    tld32(lanebase + q * 32, v);
    asm volatile("tcgen05.wait::ld.sync.aligned;" ::: "memory");
    for (int j = 0; j < 32; ++j) Dout[row * NMAX + q * 32 + j] = v[j];
  }
  asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
  if constexpr (G == 1) __syncthreads();
  else asm volatile("barrier.cluster.arrive.release.aligned;\n\tbarrier.cluster.wait.acquire.aligned;" ::: "memory");
  asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
  if (warp == 0) {
    if constexpr (G == 1) asm volatile("tcgen05.dealloc.cta_group::1.sync.aligned.b32 %0, 512;" :: "r"(tbase) : "memory");
    else asm volatile("tcgen05.dealloc.cta_group::2.sync.aligned.b32 %0, 512;" :: "r"(tbase) : "memory");
  }
  if (tid == 0) info[rank] = tbase;
}

// ======================================================================================================== host side

typedef __int128 i128;

// A term of a fused sum: value = (neg ? -1 : 1) * sig * 2^(e - frac); e is its anchor (MMA-Sim's raw exponent).
struct Term { bool neg; uint64_t sig; int e; int frac; };

// MMA-Sim's truncated_fused_sum and the final RZ-FP32 (ldexp_and_normalize "RZ-FP32", then + 0.0): the anchor is the
// largest e (zero terms take e_zero first), every term truncated toward zero to a multiple of 2^(emax - F), summed
// exactly, rounded toward zero into f32 (subnormals at 2^-149; a magnitude of 2^128 or more is an infinity; zero is +0).
static uint32_t rz32(i128 S, int X) {
  if (S == 0) return 0u;
  const bool neg = S < 0;
  unsigned __int128 m = neg ? (unsigned __int128)(-S) : (unsigned __int128)S;
  int b = 127; while (!((m >> b) & 1)) --b;   // msb
  const int E = b + X;                          // value in [2^E, 2^(E+1))
  uint32_t out;
  if (E >= 128) out = 0x7F800000u;
  else if (E >= -126) {
    unsigned __int128 t = b > 23 ? (m >> (b - 23)) : (m << (23 - b));
    out = ((uint32_t)(E + 127) << 23) | ((uint32_t)t & 0x7FFFFFu);
  } else {
    const int sh = X + 149;                      // m * 2^X / 2^-149
    unsigned __int128 t = sh >= 0 ? (m << sh) : (-sh >= 128 ? 0 : (m >> (-sh)));
    out = (uint32_t)t;
    if (out == 0) return 0u;
  }
  return (neg ? 0x80000000u : 0u) | out;
}
static i128 trunc_shift(uint64_t sig, int sh) {  // trunc(sig * 2^sh), sig >= 0
  if (sh >= 0) return (i128)sig << sh;
  if (-sh >= 64) return 0;
  return (i128)(sig >> (-sh));
}
static uint32_t fused(const std::vector<Term>& ts, int F, int ezero) {
  int emax = INT_MIN;
  for (auto& t : ts) emax = std::max(emax, t.sig == 0 ? ezero : t.e);
  i128 S = 0;
  for (auto& t : ts) if (t.sig) { i128 v = trunc_shift(t.sig, t.e - t.frac + F - emax); S += t.neg ? -v : v; }
  return rz32(S, emax - F);
}

// Formats. E4M3: value = sig * 2^(e - 3); E2M1: value = sig * 2^(e - 1) (MMA-Sim's subnormal exponents: -6 and 0);
// UE8M0: 2^(x - 127); UE4M3: the E4M3 code with its sign bit cleared (truncate_e4m3_to_ue4m3); F32: sig * 2^(e - 23).
struct Dec { bool neg; uint32_t sig; int e; };
static Dec e4m3(uint8_t b) { int E = (b >> 3) & 15, m = b & 7; return E ? Dec{bool(b >> 7), uint32_t(8 + m), E - 7} : Dec{bool(b >> 7), uint32_t(m), -6}; }
static Dec e2m1(uint8_t n) { int E = (n >> 1) & 3, m = n & 1; return E ? Dec{bool(n >> 3), uint32_t(2 + m), E - 1} : Dec{bool(n >> 3), uint32_t(m), 0}; }
static Dec ue4m3(uint8_t x) { return e4m3(x & 0x7F); }
static Dec ue8m0(uint8_t x) { return Dec{false, 8u, (int)x - 127}; }   // 2^(x - 127) with three fraction bits, as ue4m3
enum { ST_UE4M3, ST_UE8M0 };                                            // scale types (Table 53, bits 23-24)
static Dec scale_of(uint8_t x, int st) { return st == ST_UE8M0 ? ue8m0(x) : ue4m3(x); }
static Dec f32d(uint32_t u) { int E = (u >> 23) & 255; uint32_t m = u & 0x7FFFFF; return E ? Dec{bool(u >> 31), (1u << 23) | m, E - 127} : Dec{bool(u >> 31), m, -126}; }
static float bf(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint32_t fb(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

// One element's inputs: K operand codes of A's row and B's column (one per element, E2M1 as a nibble), the scales of
// each K block (1 for mxf8f6f4 at K 32, 4 for block16 and 2 for block32 at K 64), and C's bits.
struct Elem { const uint8_t* a; const uint8_t* b; uint8_t sa[4]; uint8_t sb[4]; uint32_t c; };

static Term cterm(uint32_t c) { Dec d = f32d(c); return Term{d.neg, d.sig, d.e, 23}; }

enum { TY_E4M3 = 0, TY_E2M1 = 5 };                                     // mxf8f6f4's element types (Table 52, bits 7-12)

// mxf8f6f4 (K 32, one scale pair): MMA-Sim's st_fdpa (F 25, e_zero -133) and alternatives.
enum { F8_SIM, F8_F24, F8_F26, F8_TWOSTAGE, F8_EXACT, F8_NALT };
static const char* f8_names[F8_NALT] = {"sim", "F24", "F26", "twostage", "exact"};
static Dec f8dec(int ty, uint8_t b) {   // three fraction bits either way
  if (ty == TY_E4M3) return e4m3(b);
  Dec d = e2m1(b); d.sig <<= 2; return d;
}
static uint32_t f8_pred(const Elem& x, int v, int af = TY_E4M3, int bf = TY_E4M3) {
  const int es = (int)x.sa[0] - 127 + (int)x.sb[0] - 127;
  std::vector<Term> ts;
  for (int k = 0; k < 32; ++k) {
    Dec a = f8dec(af, x.a[k]), b = f8dec(bf, x.b[k]);
    ts.push_back(Term{a.neg != b.neg, (uint64_t)a.sig * b.sig, a.e + b.e + es, 6});
  }
  if (v == F8_TWOSTAGE) {   // the products' own window, scaled, then a second window with C
    int emax = INT_MIN; for (auto& t : ts) emax = std::max(emax, t.sig == 0 ? -133 : t.e);
    i128 S = 0; for (auto& t : ts) if (t.sig) { i128 w = trunc_shift(t.sig, t.e - 6 + 25 - emax); S += t.neg ? -w : w; }
    std::vector<Term> t2;
    if (S != 0) {
      unsigned __int128 m = S < 0 ? (unsigned __int128)(-S) : (unsigned __int128)S; int b = 127; while (!((m >> b) & 1)) --b;
      int drop = std::max(0, b - 60); uint64_t sig = (uint64_t)(m >> drop);
      t2.push_back(Term{S < 0, sig, b + emax - 25, b - drop});
    } else t2.push_back(Term{false, 0, 0, 0});
    t2.push_back(cterm(x.c));
    return fused(t2, 25, -133);
  }
  ts.push_back(cterm(x.c));
  const int F = v == F8_F24 ? 24 : v == F8_F26 ? 26 : v == F8_EXACT ? 90 : 25;
  return fused(ts, F, -133);
}

// E2M1 at K 64, a scale pair per bs elements (16: block16; 32: block32, two groups of 16 sharing one scale), scales of
// type st: MMA-Sim's gst_fdpa (G 16, F 35, e_zero -139; nv_ptx/sim.py:180-195 for every K 64 block-scaled tcgen05.mma)
// and alternatives. G32 (groups of 32, one per block32 scale) exists only at bs 32; signed-scale and zeroscale-anchor
// only for UE4M3 (a UE8M0 byte has no sign and no zero).
enum { F4_SIM, F4_F34, F4_F36, F4_G8, F4_ZEROSUM, F4_PERPROD, F4_EXACT, F4_SIGNED, F4_ZPROD, F4_ZSCALE, F4_G32, F4_NALT };
static const char* f4_names[F4_NALT] = {"sim", "F34", "F36", "G8", "zerosum-ezero", "perproduct-F25", "exact", "signed-scale",
                                        "zeroproducts-anchor", "zeroscale-anchor", "G32"};
static uint32_t f4_pred(const Elem& x, int v, int bs, int st) {
  std::vector<Term> ts;
  if (v == F4_PERPROD) {
    for (int k = 0; k < 64; ++k) {
      Dec a = e2m1(x.a[k]), b = e2m1(x.b[k]), s = scale_of(x.sa[k / bs], st), t = scale_of(x.sb[k / bs], st);
      ts.push_back(Term{a.neg != b.neg, (uint64_t)a.sig * b.sig * s.sig * t.sig, a.e + b.e + s.e + t.e, 8});
    }
    ts.push_back(cterm(x.c));
    return fused(ts, 25, -133);
  }
  const int G = v == F4_G8 ? 8 : v == F4_G32 ? 32 : 16;
  int emax = INT_MIN;
  struct GT { i128 P; uint64_t SS; int e; bool zero; };
  std::vector<GT> gs;
  for (int g = 0; g < 64 / G; ++g) {
    i128 P = 0; bool allz = true;
    for (int k = g * G; k < g * G + G; ++k) {
      Dec a = e2m1(x.a[k]), b = e2m1(x.b[k]);
      int64_t pr = (int64_t)a.sig * b.sig << (a.e + b.e);   // product * 4
      if (pr) allz = false;
      P += (a.neg != b.neg) ? -pr : pr;
    }
    Dec s = scale_of(x.sa[g * G / bs], st), t = scale_of(x.sb[g * G / bs], st);
    if (v == F4_SIGNED && ((x.sa[g * G / bs] ^ x.sb[g * G / bs]) & 0x80)) P = -P;   // the scale bytes' top bits as signs
    uint64_t SS = (uint64_t)s.sig * t.sig; int e = s.e + t.e;
    // sim: a group of zero products or under a zero scale takes e_zero (gst_fdpa's apply_e_zero); the last two
    // alternatives anchor such a group at its scales' exponent instead
    bool zero = (allz && v != F4_ZPROD) || (SS == 0 && v != F4_ZSCALE) || (v == F4_ZEROSUM && P == 0);
    gs.push_back(GT{P, SS, e, zero});
    emax = std::max(emax, zero ? -139 : e);
  }
  Term c = cterm(x.c); emax = std::max(emax, c.sig == 0 ? -139 : c.e);
  const int F = v == F4_F34 ? 34 : v == F4_F36 ? 36 : v == F4_EXACT ? 90 : 35;
  i128 S = 0;
  for (auto& g : gs) {   // value P * SS * 2^(e - 2 - 6): P holds products times 4, SS six fraction bits
    if (g.P == 0 || g.SS == 0) continue;
    uint64_t mag = (uint64_t)(g.P < 0 ? -g.P : g.P) * g.SS;
    i128 w = trunc_shift(mag, g.e - 8 + F - emax);
    S += g.P < 0 ? -w : w;
  }
  if (c.sig) { i128 w = trunc_shift(c.sig, c.e - 23 + F - emax); S += c.neg ? -w : w; }
  return rz32(S, emax - F);
}

// ======================================================================================================== configurations

// kind: the MMA template's KIND; st: the scale type; one: a paired configuration's one-CTA counterpart (same N and
// SF IDs), against which each half is compared.
struct Cfg {
  const char* name;
  int kind, G, M, N, sfa, sfb, ida, idb, coll, st;
  const char* one;
  int af, bf;   // mxf8f6f4's A and B types by Table 52's codes, 0 (E4M3) where not given
};

static const Cfg CFGS[] = {
  {"f8-1cta",      0, 1, 128, 128, 256, 268, 0, 0, 0, ST_UE8M0, nullptr},
  {"f8-1cta-id12", 0, 1, 128, 128, 256, 268, 1, 2, 0, ST_UE8M0, nullptr},
  {"f8-1cta-id30", 0, 1, 128, 128, 256, 268, 3, 0, 0, ST_UE8M0, nullptr},
  {"f8-pair",      0, 2, 256, 128, 256, 260, 0, 0, 0, ST_UE8M0, "f8-1cta"},   // DeepGEMM: idesc 0x10A00000, SFA 256, SFB 260
  {"f4-1cta",      1, 1, 128, 256, 256, 264, 0, 0, 1, ST_UE4M3, nullptr},
  {"f4-1cta-plain",1, 1, 128, 256, 256, 264, 0, 0, 0, ST_UE4M3, nullptr},
  {"f4-pair",      1, 2, 256, 256, 256, 264, 0, 0, 1, ST_UE4M3, "f4-1cta"},   // FlashInfer: idesc 0x10400480, .collector::a::discard
  {"f8-1cta-swap", 0, 1, 128, 128, 276, 256, 2, 1, 0, ST_UE8M0, nullptr},     // SFA above SFB, other columns: the cells move with the address
  {"f4-1cta-swap", 1, 1, 128, 256, 284, 256, 0, 0, 1, ST_UE4M3, nullptr},
  // kind::mxf4.block32 as DeepGEMM issues it: one CTA (sm100_mqa_logits) idesc 0x08A00480 then 0x48A004A0 (SF IDs 0,0
  // then 2,2) with SFA 8 columns above SFB; paired (sm100_fp8_fp4_gemm_1d1d) 0x10A00480 then 0x50A004A0, SFA 264, SFB 256
  {"mxf4-1cta",      2, 1, 128, 128, 264, 256, 0, 0, 0, ST_UE8M0, nullptr},
  {"mxf4-1cta-id22", 2, 1, 128, 128, 264, 256, 2, 2, 0, ST_UE8M0, nullptr},
  {"mxf4-1cta-id02", 2, 1, 128, 128, 264, 256, 0, 2, 0, ST_UE8M0, nullptr},
  {"mxf4-pair",      2, 2, 256, 128, 264, 256, 0, 0, 0, ST_UE8M0, "mxf4-1cta"},
  {"mxf4-pair-id22", 2, 2, 256, 128, 264, 256, 2, 2, 0, ST_UE8M0, "mxf4-1cta-id22"},
  // kind::mxf4nvf4 with UE8M0 scales: block32 (scale_vec::2X) and block16 (scale_vec::4X), Table 69
  {"nvf4-b32-1cta",      3, 1, 128, 128, 264, 256, 0, 0, 0, ST_UE8M0, nullptr},
  {"nvf4-b32-1cta-id20", 3, 1, 128, 128, 264, 256, 2, 0, 0, ST_UE8M0, nullptr},
  {"nvf4-b16-ue8-1cta",  1, 1, 128, 128, 256, 264, 0, 0, 0, ST_UE8M0, nullptr},
  // kind::mxf8f6f4 with E2M1 operands. DeepGEMM's Mega MoE: A E2M1, B E4M3, paired, idesc 0x10B00280 at N 192, SFA 8
  // columns above SFB, SF IDs k, k for the four K steps of 32
  {"fp4a-1cta",      0, 1, 128, 192, 264, 256, 0, 0, 0, ST_UE8M0, nullptr, TY_E2M1, TY_E4M3},
  {"fp4a-1cta-id11", 0, 1, 128, 192, 264, 256, 1, 1, 0, ST_UE8M0, nullptr, TY_E2M1, TY_E4M3},
  {"fp4a-1cta-id22", 0, 1, 128, 192, 264, 256, 2, 2, 0, ST_UE8M0, nullptr, TY_E2M1, TY_E4M3},
  {"fp4a-1cta-id33", 0, 1, 128, 192, 264, 256, 3, 3, 0, ST_UE8M0, nullptr, TY_E2M1, TY_E4M3},
  {"fp4a-pair",      0, 2, 256, 192, 264, 256, 0, 0, 0, ST_UE8M0, "fp4a-1cta", TY_E2M1, TY_E4M3},
  {"fp4a-pair-id11", 0, 2, 256, 192, 264, 256, 1, 1, 0, ST_UE8M0, "fp4a-1cta-id11", TY_E2M1, TY_E4M3},
  {"fp4a-pair-id22", 0, 2, 256, 192, 264, 256, 2, 2, 0, ST_UE8M0, "fp4a-1cta-id22", TY_E2M1, TY_E4M3},
  {"fp4a-pair-id33", 0, 2, 256, 192, 264, 256, 3, 3, 0, ST_UE8M0, "fp4a-1cta-id33", TY_E2M1, TY_E4M3},
  {"fp4b-1cta",      0, 1, 128, 192, 264, 256, 0, 0, 0, ST_UE8M0, nullptr, TY_E4M3, TY_E2M1},
  {"fp4b-pair",      0, 2, 256, 192, 264, 256, 0, 0, 0, ST_UE8M0, "fp4b-1cta", TY_E4M3, TY_E2M1},
  {"fp4ab-1cta",     0, 1, 128, 192, 264, 256, 0, 0, 0, ST_UE8M0, nullptr, TY_E2M1, TY_E2M1},
  {"fp4ab-pair",     0, 2, 256, 192, 264, 256, 0, 0, 0, ST_UE8M0, "fp4ab-1cta", TY_E2M1, TY_E2M1},
};

static uint32_t idesc_of(const Cfg& c) {
  uint32_t d = ((uint32_t)c.idb << 4) | ((uint32_t)(c.N >> 3) << 17) | ((uint32_t)(c.M >> 7) << 27) | ((uint32_t)c.ida << 29);
  if (c.kind == 0) d |= (1u << 23) | ((uint32_t)c.af << 7) | ((uint32_t)c.bf << 10);   // Table 52: the types, UE8M0 scales (bit 23)
  else d |= (1u << 7) | (1u << 10) | ((uint32_t)c.st << 23);   // Table 53: E2M1 A and B (1); bits 23-24 UE4M3 0, UE8M0 1
  return d;
}

// Device buffers, sized for the largest configuration.
static uint8_t *dA, *dB; static uint32_t *dDpre, *dSFW, *dDout, *dInfo;
static std::vector<uint8_t> hA(2 * ROWS * KB), hB(2 * NMAX * KB);
static std::vector<uint32_t> hDpre(2 * ROWS * NMAX), hSFW(2 * ROWS * SFN), hDout(2 * ROWS * NMAX);

template <int G, int KIND, int COLL, int SFCP>
static void launch1(const Params& p) {
  cudaLaunchConfig_t lc = {};
  lc.gridDim = dim3(G); lc.blockDim = dim3(128); lc.dynamicSmemBytes = 0; lc.stream = 0;
  cudaLaunchAttribute at[1];
  at[0].id = cudaLaunchAttributeClusterDimension; at[0].val.clusterDim.x = G; at[0].val.clusterDim.y = 1; at[0].val.clusterDim.z = 1;
  lc.attrs = at; lc.numAttrs = G == 2 ? 1 : 0;
  CK(cudaLaunchKernelEx(&lc, probe<G, KIND, COLL, SFCP>, (const uint8_t*)dA, (const uint8_t*)dB, (const uint32_t*)dDpre,
                        (const uint32_t*)dSFW, dDout, dInfo, p));
}
static bool run(const Cfg& c, int acc, int sfcp, bool upload = true) {
  Params p; p.idesc = idesc_of(c); p.nb = c.G == 2 ? c.N / 2 : c.N; p.n = c.N; p.sfa = c.sfa; p.sfb = c.sfb; p.acc = acc;
  if (upload) {
    CK(cudaMemcpy(dA, hA.data(), hA.size(), cudaMemcpyHostToDevice));
    CK(cudaMemcpy(dB, hB.data(), hB.size(), cudaMemcpyHostToDevice));
    CK(cudaMemcpy(dDpre, hDpre.data(), hDpre.size() * 4, cudaMemcpyHostToDevice));
    CK(cudaMemcpy(dSFW, hSFW.data(), hSFW.size() * 4, cudaMemcpyHostToDevice));
  }
  unsigned zero = 0; CK(cudaMemcpyToSymbol(g_timeout, &zero, 4));
  CK(cudaMemset(dDout, 0xA5, hDout.size() * 4));
#define L(G, K, C, S) launch1<G, K, C, S>(p)
  const int key = c.G * 1000 + c.kind * 100 + c.coll * 10 + sfcp;
  switch (key) {
    case 1000: L(1, 0, 0, 0); break; case 1001: L(1, 0, 0, 1); break;
    case 2000: L(2, 0, 0, 0); break; case 2001: L(2, 0, 0, 1); break;
    case 1100: L(1, 1, 0, 0); break; case 1101: L(1, 1, 0, 1); break;
    case 1110: L(1, 1, 1, 0); break; case 1111: L(1, 1, 1, 1); break;
    case 2100: L(2, 1, 0, 0); break; case 2101: L(2, 1, 0, 1); break;
    case 2110: L(2, 1, 1, 0); break; case 2111: L(2, 1, 1, 1); break;
    case 1200: L(1, 2, 0, 0); break; case 1201: L(1, 2, 0, 1); break;
    case 2200: L(2, 2, 0, 0); break; case 2201: L(2, 2, 0, 1); break;
    case 1300: L(1, 3, 0, 0); break; case 1301: L(1, 3, 0, 1); break;
    default: printf("BAD_KEY %d\n", key); exit(2);
  }
#undef L
  CK(cudaGetLastError());
  CK(cudaDeviceSynchronize());
  unsigned to = 0; CK(cudaMemcpyFromSymbol(&to, g_timeout, 4));
  if (to) { printf("TIMEOUT cfg=%s\n", c.name); return false; }
  CK(cudaMemcpy(hDout.data(), dDout, (size_t)c.G * ROWS * NMAX * 4, cudaMemcpyDeviceToHost));
  return true;
}

// Logical placement. Row i of A lives in CTA i/128 (local row i%128); column j of B in CTA j/nb (local j%nb). D's
// element (i, j) is CTA i/128's lane i%128, column j (T1544's M 256 placement; one CTA, M 128: lane i).
static size_t arow(int i) { return (size_t)i * KB; }                 // A is stored CTA-major, so row i at i*KB
static size_t bcol(const Cfg& c, int j) { int nb = c.G == 2 ? c.N / 2 : c.N; return ((size_t)(j / nb) * nb + j % nb) * KB; }
static size_t dcell(int i, int j) { return ((size_t)(i / 128) * ROWS + i % 128) * NMAX + j; }
static size_t sfbyte(int cta, int lane, int col, int byte) { return (((size_t)cta * ROWS + lane) * SFN + (col - SF0)) * 4 + byte; }

static uint8_t get_elem(const uint8_t* row, int kind, int k) {   // operand code of element k
  return kind == 0 ? row[k] : ((k & 1) ? (row[k / 2] >> 4) : (row[k / 2] & 15));
}
static void set_elem(uint8_t* row, int kind, int k, uint8_t v) {
  if (kind == 0) row[k] = v;
  else if (k & 1) row[k / 2] = (row[k / 2] & 0x0F) | (uint8_t)(v << 4);
  else row[k / 2] = (row[k / 2] & 0xF0) | (v & 15);
}
// An mxf8f6f4 operand: E4M3 a byte an element; E2M1 packed 16 to a 16-byte granule, low half first, its last 8 bytes
// padding (S:42788-42815, as T1576 found under kind::f8f6f4).
static void set_f8(uint8_t* row, int ty, int k, uint8_t v) {
  if (ty == TY_E4M3) row[k] = v; else set_elem(row + 16 * (k / 16), 1, k % 16, v);
}
static void set_op(uint8_t* row, const Cfg& c, int ty, int k, uint8_t v) {
  if (c.kind == 0) set_f8(row, ty, k, v); else set_elem(row, c.kind, k, v);
}
static int K_of(const Cfg& c) { return c.kind == 0 ? 32 : 64; }
static int NQ_of(const Cfg& c) { return c.kind == 0 ? 1 : c.kind == 1 ? 4 : 2; }   // scales per row: 1X, 4X, 2X
static int BS_of(const Cfg& c) { return K_of(c) / NQ_of(c); }                     // elements per scale
static uint8_t neutral(const Cfg& c) { return c.st == ST_UE8M0 ? 0x7F : 0x38; }   // 1.0 in UE8M0, UE4M3
static uint8_t doubled(const Cfg& c) { return c.st == ST_UE8M0 ? 0x80 : 0x40; }   // 2.0
// Block q's scale sits in byte SF_ID + q of its word (1X: the byte SF_ID; 2X: the half-word SF_ID, S:43434-43441 and
// S:43556-43563; 4X: SF_ID 0, every byte).
static int sfa_byte(const Cfg& c, int q) { return c.ida + q; }
static int sfb_byte(const Cfg& c, int q) { return c.idb + q; }
// The candidates a configuration's campaigns compare (indices into f8_names or f4_names), the reading first.
static std::vector<int> cands(const Cfg& c) {
  if (c.kind == 0) return {F8_SIM, F8_F24, F8_F26, F8_TWOSTAGE, F8_EXACT};
  if (c.st == ST_UE4M3) return {F4_SIM, F4_F34, F4_F36, F4_G8, F4_ZEROSUM, F4_PERPROD, F4_EXACT, F4_SIGNED, F4_ZPROD, F4_ZSCALE};
  std::vector<int> v = {F4_SIM, F4_F34, F4_F36, F4_G8};
  if (BS_of(c) == 32) v.push_back(F4_G32);
  for (int w : {F4_ZEROSUM, F4_PERPROD, F4_EXACT, F4_ZPROD}) v.push_back(w);
  return v;
}
static const char* const* names_of(const Cfg& c) { return c.kind == 0 ? f8_names : f4_names; }
static uint32_t pred(const Cfg& c, const Elem& e, int v) { return c.kind == 0 ? f8_pred(e, v, c.af, c.bf) : f4_pred(e, v, BS_of(c), c.st); }

static uint8_t* SFB8() { return (uint8_t*)hSFW.data(); }
static void fill_sf(uint8_t v) { memset(hSFW.data(), v, hSFW.size() * 4); }

// ======================================================================================================== part 1
// The one-hot sweep. Baseline operands: mxf8f6f4, every A and B element 1.0 (D = 32); E2M1, A's and B's elements
// 16h..16h+15 are 0.5, 1, 2, 4 (D = 16 * (0.25 + 1 + 4 + 16) = 340), so doubling one scale of block q adds the block's
// share (block16: 4, 16, 64, 256; block32: 20, 320) and names q. A perturbed byte changing a set of D cells feeds the
// scale of their row (A) or column (B).

struct Hit { int i, j, q; };
struct Src { int cta, lane, col, byte; };
struct Found {                    // per perturbed byte
  Src s; std::vector<Hit> hits; int odd = 0;
};

static uint8_t one_f8(int ty) { return ty == TY_E4M3 ? 0x38 : 0x2; }   // 1.0
static void baseline_ops(const Cfg& c) {
  memset(hA.data(), 0, hA.size()); memset(hB.data(), 0, hB.size());
  const int K = K_of(c);
  static const uint8_t f4v[4] = {0x1, 0x2, 0x4, 0x6};  // E2M1 0.5, 1, 2, 4
  for (int i = 0; i < c.M; ++i) for (int k = 0; k < K; ++k) set_op(&hA[arow(i)], c, c.af, k, c.kind == 0 ? one_f8(c.af) : f4v[k / 16]);
  for (int j = 0; j < c.N; ++j) for (int k = 0; k < K; ++k) set_op(&hB[bcol(c, j)], c, c.bf, k, c.kind == 0 ? one_f8(c.bf) : f4v[k / 16]);
  for (auto& w : hDpre) w = SENT;
  fill_sf(neutral(c));
}

// The reading under test (PTX's Figures 237/239/241 and 257/258/259 as CUTLASS lays scale factors out): row r of a
// CTA's A takes its scale for block q (byte SFA_ID + q: sfa_byte) from lane r, column sfa + r/32; column j of B from
// lane 32p + j%32, column sfb + j/32, byte SFB_ID + q, read by sub-partition p for its 32 rows, in every CTA computing j.
static void predicted(const Cfg& c, std::map<size_t, std::vector<Hit>>& pred) {
  const int NQ = NQ_of(c);
  for (int i = 0; i < c.M; ++i) for (int q = 0; q < NQ; ++q) {
    const int cta = i / 128, r = i % 128;
    auto& v = pred[sfbyte(cta, r, c.sfa + r / 32, sfa_byte(c, q))];
    for (int j = 0; j < c.N; ++j) v.push_back(Hit{i, j, q});
  }
  for (int j = 0; j < c.N; ++j) for (int q = 0; q < NQ; ++q) for (int cta = 0; cta < c.G; ++cta) for (int p = 0; p < 4; ++p) {
    auto& v = pred[sfbyte(cta, 32 * p + j % 32, c.sfb + j / 32, sfb_byte(c, q))];
    for (int r = 32 * p; r < 32 * p + 32; ++r) v.push_back(Hit{cta * 128 + r, j, q});
  }
}

static std::string describe(const std::vector<Hit>& h) {
  std::set<int> is, js, qs; for (auto& x : h) { is.insert(x.i); js.insert(x.j); qs.insert(x.q); }
  char buf[256];
  snprintf(buf, sizeof buf, "cells %zu rows %d..%d(%zu) cols %d..%d(%zu) q %d..%d(%zu)", h.size(), *is.begin(), *is.rbegin(),
           is.size(), *js.begin(), *js.rbegin(), js.size(), *qs.begin(), *qs.rbegin(), qs.size());
  return buf;
}

static bool sweep(const Cfg& c, std::vector<Found>& found, FILE* raw) {
  baseline_ops(c);
  if (!run(c, 0, 0)) return false;
  std::vector<uint32_t> base(hDout);
  const float expect = c.kind == 0 ? 32.f : 340.f;
  float share[4] = {0, 0, 0, 0};   // what doubling block q's scale adds to D
  for (int k = 0; k < K_of(c); ++k) { const float v = c.kind == 0 ? 1.f : 0.5f * (float)(1 << (k / 16)); share[k / BS_of(c)] += v * v; }
  size_t badbase = 0;
  for (int i = 0; i < c.M; ++i) for (int j = 0; j < c.N; ++j) badbase += base[dcell(i, j)] != fb(expect);
  printf("SWEEP_BASE cfg=%s idesc=0x%08x cells=%d off_expected=%zu (D %g)\n", c.name, idesc_of(c), c.M * c.N, badbase, expect);
  if (badbase) return false;
  const uint8_t up = doubled(c);
  size_t total = 0, inert = 0, odd = 0;
  auto t0 = std::chrono::steady_clock::now();
  for (int cta = 0; cta < c.G; ++cta) for (int lane = 0; lane < 128; ++lane) for (int col = SF0; col < SF0 + SFN; ++col) {
    for (int byte = 0; byte < 4; ++byte) {
      const size_t bi = sfbyte(cta, lane, col, byte), wi = bi / 4;
      SFB8()[bi] = up;
      CK(cudaMemcpy(dSFW + wi, &hSFW[wi], 4, cudaMemcpyHostToDevice));
      if (!run(c, 0, 0, false)) return false;
      SFB8()[bi] = neutral(c);
      CK(cudaMemcpy(dSFW + wi, &hSFW[wi], 4, cudaMemcpyHostToDevice));
      ++total;
      Found f; f.s = Src{cta, lane, col, byte};
      for (int i = 0; i < c.M; ++i) for (int j = 0; j < c.N; ++j) {
        const size_t di = dcell(i, j);
        if (hDout[di] == base[di]) continue;
        const float dlt = bf(hDout[di]) - expect;
        int q = -1;
        for (int b = 0; b < NQ_of(c); ++b) if (dlt == share[b]) q = b;
        if (q < 0) { ++f.odd; q = 99; }
        f.hits.push_back(Hit{i, j, q});
      }
      if (f.hits.empty()) { ++inert; continue; }
      odd += f.odd > 0;
      fprintf(raw, "%s cta %d lane %d col %d byte %d -> %s%s\n", c.name, cta, lane, col, byte, describe(f.hits).c_str(), f.odd ? " ODD" : "");
      found.push_back(std::move(f));
    }
  }
  const double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
  printf("SWEEP cfg=%s perturbed=%zu inert=%zu feeding=%zu odd=%zu (%.1f s)\n", c.name, total, inert, found.size(), odd, secs);
  // Compare with the reading: every byte's observed cells against its predicted cells.
  std::map<size_t, std::vector<Hit>> pred; predicted(c, pred);
  auto key = [](const Hit& h) { return ((uint64_t)h.i << 32) | ((uint64_t)h.j << 8) | (uint64_t)h.q; };
  size_t agree = 0, disagree = 0, missing = 0; int shown = 0;
  std::set<size_t> seen;
  for (auto& f : found) {
    const size_t bi = sfbyte(f.s.cta, f.s.lane, f.s.col, f.s.byte); seen.insert(bi);
    std::vector<uint64_t> o, e;
    for (auto& h : f.hits) o.push_back(key(h));
    auto it = pred.find(bi); if (it != pred.end()) for (auto& h : it->second) e.push_back(key(h));
    std::sort(o.begin(), o.end()); std::sort(e.begin(), e.end());
    if (o == e) ++agree;
    else { ++disagree; if (shown++ < 12) printf("  DIFF cta %d lane %d col %d byte %d: observed %s; predicted %s\n", f.s.cta, f.s.lane, f.s.col, f.s.byte,
                                                describe(f.hits).c_str(), it == pred.end() ? "inert" : describe(it->second).c_str()); }
  }
  for (auto& kv : pred) if (!seen.count(kv.first)) { ++missing; if (shown++ < 24) printf("  MISSING byte %zu (cta %zu lane %zu col %zu byte %zu): predicted %s, observed inert\n", kv.first,
      kv.first / 4 / SFN / ROWS, kv.first / 4 / SFN % ROWS, SF0 + kv.first / 4 % SFN, kv.first % 4, describe(kv.second).c_str()); }
  printf("PLACEMENT cfg=%s predicted_bytes=%zu agree=%zu disagree=%zu predicted_but_inert=%zu odd=%zu -> %s\n", c.name, pred.size(), agree,
         disagree, missing, odd, (disagree == 0 && missing == 0 && odd == 0) ? "MATCH" : "DIFFER");
  return true;
}

// ======================================================================================================== part 2

// Scale sources by logical scale: A (row i, block q) and B (column j, block q) -> the bytes feeding it.
struct Map { bool ok = false; std::map<std::pair<int,int>, std::vector<size_t>> a, b; };
static std::map<std::string, Map> MAPS;

static Map map_from(const Cfg& c, const std::vector<Found>& found) {
  Map m; m.ok = true;
  std::map<std::pair<int,int>, std::set<int>> acov, bcov;
  for (auto& f : found) {
    std::set<int> is, js, qs; for (auto& h : f.hits) { is.insert(h.i); js.insert(h.j); qs.insert(h.q); }
    const size_t bi = sfbyte(f.s.cta, f.s.lane, f.s.col, f.s.byte);
    if (f.odd || qs.size() != 1) { m.ok = false; continue; }
    if (is.size() == 1 && js.size() > 1) { auto k = std::make_pair(*is.begin(), *qs.begin()); m.a[k].push_back(bi); for (int j : js) acov[k].insert(j); }
    else if (js.size() == 1 && is.size() > 1) { auto k = std::make_pair(*js.begin(), *qs.begin()); m.b[k].push_back(bi); for (int i : is) bcov[k].insert(i); }
    else m.ok = false;
  }
  const int NQ = NQ_of(c);
  for (int i = 0; i < c.M; ++i) for (int q = 0; q < NQ; ++q) if ((int)acov[{i, q}].size() != c.N) m.ok = false;
  for (int j = 0; j < c.N; ++j) for (int q = 0; q < NQ; ++q) if ((int)bcov[{j, q}].size() != c.M) m.ok = false;
  return m;
}
static Map map_pred(const Cfg& c) {
  std::map<size_t, std::vector<Hit>> pred; predicted(c, pred);
  std::vector<Found> fs;
  for (auto& kv : pred) { Found f; f.s = Src{int(kv.first / 4 / SFN / ROWS), int(kv.first / 4 / SFN % ROWS), int(SF0 + kv.first / 4 % SFN), int(kv.first % 4)}; f.hits = kv.second; fs.push_back(f); }
  return map_from(c, fs);
}

// The logical problem: A (Mmax x K codes), B (N x K), scales per row / column and block, C (M x N bits).
struct Prob { int M, N, K, NQ; std::vector<uint8_t> A, B, SA, SB; std::vector<uint32_t> C; int acc; };

static uint64_t rng = 0x5ca1ed;
static uint64_t nx() { rng = rng * 6364136223846793005ULL + 1442695040888963407ULL; return rng >> 11; }
static int ri(int lo, int hi) { return lo + (int)(nx() % (uint64_t)(hi - lo + 1)); }   // inclusive
static uint8_t rand_e4m3() { uint8_t b; do b = (uint8_t)nx(); while ((b & 0x7F) == 0x7F); return b; }
static uint32_t rand_f32(int elo, int ehi) {   // +-(1 + u) 2^e, e in [elo, ehi], or a subnormal when e < -126
  if (elo > ehi) std::swap(elo, ehi);
  int e = ri(elo, ehi); uint32_t s = (uint32_t)(nx() & 1) << 31;
  if (e < -126) return s | (uint32_t)(nx() & 0x7FFFFF) | 1u;
  if (e > 127) e = 127;
  return s | ((uint32_t)(e + 127) << 23) | (uint32_t)(nx() & 0x7FFFFF);
}

static const char* f8_camps[] = {"rand", "rand-acc", "wide", "window", "cancel", "overflow", "underflow", "subnormal", "scale-vs-C"};
static const char* f4_camps[] = {"rand", "rand-acc", "window", "zerosum", "subnormal-scales", "spread", "C-dominant", "zero-scale", "scale-msb"};
static const char* e8_camps[] = {"rand", "rand-acc", "window", "zerosum", "wide", "spread", "C-dominant", "in-block-window", "zero-products"};
static int ncamps(int) { return 9; }
static const char* camp_name(const Cfg& c, int camp) { return (c.kind == 0 ? f8_camps : c.st == ST_UE4M3 ? f4_camps : e8_camps)[camp]; }

static void gen(const Cfg& c, int camp, Prob& P) {
  P.M = c.M; P.N = c.N; P.K = K_of(c); P.NQ = NQ_of(c);
  P.A.assign(P.M * P.K, 0); P.B.assign(P.N * P.K, 0); P.SA.assign(P.M * P.NQ, 0); P.SB.assign(P.N * P.NQ, 0); P.C.assign(P.M * P.N, 0);
  P.acc = 1;
  if (c.kind == 0) {
    auto sc = [&](int lo, int hi) { for (auto& s : P.SA) s = (uint8_t)ri(lo, hi); for (auto& s : P.SB) s = (uint8_t)ri(lo, hi); };
    auto code = [](int ty) { return ty == TY_E4M3 ? rand_e4m3() : (uint8_t)(nx() & 15); };
    const uint8_t sa = c.af == TY_E4M3 ? 0x80 : 8, sb = c.bf == TY_E4M3 ? 0x80 : 8;   // sign bits
    for (auto& x : P.A) x = code(c.af);
    for (auto& x : P.B) x = code(c.bf);
    switch (camp) {
      case 0: sc(117, 137); P.acc = 0; break;
      case 1: sc(117, 137); for (auto& x : P.C) x = rand_f32(-20, 20); break;
      case 2: sc(1, 254); for (auto& x : P.C) x = rand_f32(-140, 127); break;
      case 3: sc(124, 130); for (auto& x : P.C) x = rand_f32(12, 24); break;
      case 4: sc(120, 134);
        for (int i = 0; i < P.M; ++i) for (int k = 1; k < 32; k += 2) if (k < 28) P.A[i * 32 + k] = P.A[i * 32 + k - 1];
        for (int j = 0; j < P.N; ++j) for (int k = 1; k < 32; k += 2) if (k < 28) P.B[j * 32 + k] = P.B[j * 32 + k - 1] ^ sb;
        for (int i = 0; i < P.M; ++i) for (int k = 28; k < 32; ++k) P.A[i * 32 + k] = (uint8_t)((nx() & sa) | ri(0, c.af == TY_E4M3 ? 0x20 : 1));
        for (auto& x : P.C) x = (nx() & 1) ? 0u : rand_f32(-30, 0);
        break;
      case 5: sc(200, 254); for (auto& x : P.C) x = rand_f32(100, 127); break;
      case 6: sc(0, 40); for (auto& x : P.C) x = (nx() % 3 == 0) ? 0u : rand_f32(-150, -120); break;
      case 7: sc(107, 147);
        for (auto& x : P.A) if (nx() & 1) x = (uint8_t)((nx() & sa) | (nx() & (c.af == TY_E4M3 ? 7 : 1)));
        for (auto& x : P.B) if (nx() & 1) x = (uint8_t)((nx() & sb) | (nx() & (c.bf == TY_E4M3 ? 7 : 1)));
        for (auto& x : P.C) x = (nx() & 1) ? 0u : rand_f32(-14, -6);
        break;
      case 8: {
        sc(110, 144);
        for (int i = 0; i < P.M; ++i) for (int j = 0; j < P.N; ++j) {
          const int es = (int)P.SA[i] - 127 + (int)P.SB[j] - 127;
          P.C[i * P.N + j] = rand_f32(es + ri(-5, 40), es + ri(-5, 40));
        }
        break; }
    }
  } else if (c.st == ST_UE8M0) {
    // E2M1 under UE8M0 scales (2^(x - 127), x <= 254), NQ blocks of BS elements, for block32 and block16.
    const int NQ = P.NQ, BS = 64 / NQ;
    auto sc = [&](int lo, int hi) { for (auto& s : P.SA) s = (uint8_t)ri(lo, hi); for (auto& s : P.SB) s = (uint8_t)ri(lo, hi); };
    for (auto& x : P.A) x = (uint8_t)(nx() & 15);
    for (auto& x : P.B) x = (uint8_t)(nx() & 15);
    switch (camp) {
      case 0: sc(117, 137); P.acc = 0; break;
      case 1: sc(117, 137); for (auto& x : P.C) x = rand_f32(-10, 20); break;
      case 2: sc(124, 130); for (auto& x : P.C) x = rand_f32(18, 30); break;
      case 3: {   // groups cancelling to zero (pairs v, v against v, -v) under the row's largest scale: it still anchors
        sc(100, 110);
        for (int i = 0; i < P.M; ++i) { int g = ri(0, NQ - 1); P.SA[i * NQ + g] = (uint8_t)ri(140, 150);
          for (int k = BS * g; k < BS * g + BS; k += 2) { uint8_t v = (uint8_t)(1 + nx() % 7); P.A[i * 64 + k] = v; P.A[i * 64 + k + 1] = v; } }
        for (int j = 0; j < P.N; ++j) for (int k = 0; k < 64; k += 2) {
          if (nx() % 4 == 0) continue;
          uint8_t v = (uint8_t)(1 + nx() % 7); P.B[j * 64 + k] = v; P.B[j * 64 + k + 1] = v ^ 8; }
        for (int j = 0; j < P.N; ++j) if (nx() & 1) P.SB[j * NQ + ri(0, NQ - 1)] = (uint8_t)ri(140, 150);
        for (auto& x : P.C) x = (nx() & 1) ? 0u : rand_f32(-20, -5);
        if (nx() & 1) P.acc = 0;
        break; }
      case 4: sc(0, 254); for (auto& x : P.C) x = (nx() % 3 == 0) ? 0u : rand_f32(-149, 127); break;   // overflow, underflow
      case 5: for (auto& s : P.SA) s = (nx() & 1) ? (uint8_t)ri(90, 110) : (uint8_t)ri(140, 160);
              for (auto& s : P.SB) s = (nx() & 1) ? (uint8_t)ri(90, 110) : (uint8_t)ri(140, 160);
              for (auto& x : P.C) x = rand_f32(-5, 15); break;
      case 6: sc(117, 137); for (auto& x : P.C) x = rand_f32(40, 60); break;
      case 7: {   // block 0's scales 31..51 above the rest: the other blocks' groups lose bits to the window (F, G8, G32)
        sc(118, 130);
        for (int i = 0; i < P.M; ++i) P.SA[i * NQ] = (uint8_t)ri(158, 168);
        for (int j = 0; j < P.N; ++j) P.SB[j * NQ] = (uint8_t)ri(125, 132);
        for (auto& x : P.C) x = (nx() & 1) ? 0u : rand_f32(-10, 10);
        break; }
      case 8: {   // a block, or its first half, of zero products under the row's largest scale, beside a small C
        sc(110, 127);
        for (int i = 0; i < P.M; ++i) { int g = ri(0, NQ - 1); P.SA[i * NQ + g] = (uint8_t)ri(150, 165);
          const int n = (nx() & 1) ? BS : 16;
          for (int k = BS * g; k < BS * g + n; ++k) P.A[i * 64 + k] = (uint8_t)((nx() & 1) << 3); }   // +-0
        for (auto& x : P.C) x = (nx() % 4 == 0) ? 0u : rand_f32(-45, -10);
        break; }
    }
  } else {
    auto sc = [&](int lo, int hi) { for (auto& s : P.SA) s = (uint8_t)ri(lo, hi); for (auto& s : P.SB) s = (uint8_t)ri(lo, hi); };
    for (auto& x : P.A) x = (uint8_t)(nx() & 15);
    for (auto& x : P.B) x = (uint8_t)(nx() & 15);
    switch (camp) {
      case 0: sc(1, 126); P.acc = 0; break;
      case 1: sc(1, 126); for (auto& x : P.C) x = rand_f32(-10, 20); break;
      case 2: sc(1, 126); for (auto& x : P.C) x = rand_f32(18, 30); break;
      case 3: {
        sc(1, 0x20);
        for (int i = 0; i < P.M; ++i) { int g = ri(0, 3); P.SA[i * 4 + g] = (uint8_t)ri(0x70, 0x7E);
          for (int k = 16 * g; k < 16 * g + 16; k += 2) { uint8_t v = (uint8_t)(1 + nx() % 7); P.A[i * 64 + k] = v; P.A[i * 64 + k + 1] = v; } }
        for (int j = 0; j < P.N; ++j) for (int g = 0; g < 4; ++g) for (int k = 16 * g; k < 16 * g + 16; k += 2) {
          if (nx() % 4 == 0) continue;
          uint8_t v = (uint8_t)(1 + nx() % 7); P.B[j * 64 + k] = v; P.B[j * 64 + k + 1] = v ^ 8; }
        for (int j = 0; j < P.N; ++j) if (nx() & 1) P.SB[j * 4 + ri(0, 3)] = (uint8_t)ri(0x70, 0x7E);
        for (auto& x : P.C) x = (nx() & 1) ? 0u : rand_f32(-20, -5);
        if (nx() & 1) P.acc = 0;
        break; }
      case 4: for (auto& s : P.SA) s = (nx() & 1) ? (uint8_t)ri(0, 7) : (uint8_t)ri(8, 126);
              for (auto& s : P.SB) s = (nx() & 1) ? (uint8_t)ri(0, 7) : (uint8_t)ri(8, 126);
              for (auto& x : P.C) x = (nx() & 1) ? 0u : rand_f32(-30, -10); break;
      case 5: for (auto& s : P.SA) s = (nx() & 1) ? (uint8_t)ri(1, 8) : (uint8_t)ri(0x70, 0x7E);
              for (auto& s : P.SB) s = (nx() & 1) ? (uint8_t)ri(1, 8) : (uint8_t)ri(0x70, 0x7E);
              for (auto& x : P.C) x = rand_f32(-5, 15); break;
      case 6: sc(1, 126); for (auto& x : P.C) x = rand_f32(40, 60); break;
      case 7: for (auto& s : P.SA) s = (nx() % 3 == 0) ? 0 : (uint8_t)ri(0x40, 0x7E);
              for (auto& s : P.SB) s = (nx() % 3 == 0) ? 0 : (uint8_t)ri(0x40, 0x7E);
              for (auto& x : P.C) x = rand_f32(-12, 4); break;
      case 8: for (auto& s : P.SA) s = (uint8_t)((nx() & 0x80) | ri(0x30, 0x40));   // UE4M3 bytes with the top bit,
              for (auto& s : P.SB) s = (uint8_t)((nx() & 0x80) | ri(0x30, 0x40));   // which PTX pads with zero
              for (auto& x : P.C) x = (nx() & 1) ? 0u : rand_f32(-2, 4); break;
    }
  }
  if (!P.acc) for (auto& x : P.C) x = 0u;
}

// Materialize the rows r0.. of P for configuration c, scales placed by map m (sfcp: as lanes 0..31 of a replicated
// table, the reading's layout, for tcgen05.cp.32x128b.warpx4). Unassigned bytes get random valid codes.
static void materialize(const Cfg& c, const Prob& P, int r0, const Map& m, bool sfcp) {
  memset(hA.data(), 0, hA.size()); memset(hB.data(), 0, hB.size());
  // An E2M1 mxf8f6f4 operand's padding holds random bits, which must change nothing.
  if (c.kind == 0 && c.af == TY_E2M1) for (auto& b : hA) b = (uint8_t)nx();
  if (c.kind == 0 && c.bf == TY_E2M1) for (auto& b : hB) b = (uint8_t)nx();
  for (int i = 0; i < c.M; ++i) for (int k = 0; k < P.K; ++k) set_op(&hA[arow(i)], c, c.af, k, P.A[(r0 + i) * P.K + k]);
  for (int j = 0; j < c.N; ++j) for (int k = 0; k < P.K; ++k) set_op(&hB[bcol(c, j)], c, c.bf, k, P.B[j * P.K + k]);
  for (auto& w : hDpre) w = SENT;
  if (P.acc) for (int i = 0; i < c.M; ++i) for (int j = 0; j < c.N; ++j) hDpre[dcell(i, j)] = P.C[(r0 + i) * P.N + j];
  uint8_t* s = SFB8();
  for (size_t b = 0; b < hSFW.size() * 4; ++b) s[b] = c.st == ST_UE8M0 ? (uint8_t)ri(0, 254) : (uint8_t)ri(0, 126);
  if (!sfcp) {
    for (auto& kv : m.a) for (size_t bi : kv.second) s[bi] = P.SA[(r0 + kv.first.first) * P.NQ + kv.first.second];
    for (auto& kv : m.b) for (size_t bi : kv.second) s[bi] = P.SB[kv.first.first * P.NQ + kv.first.second];
  } else {
    for (int cta = 0; cta < c.G; ++cta) for (int x = 0; x < 32; ++x) for (int cc = 0; cc < 8; ++cc) for (int q = 0; q < P.NQ; ++q) {
      const int r = 32 * cc + x, byteA = sfa_byte(c, q), byteB = sfb_byte(c, q);
      if (r < 128 && cta * 128 + r < c.M) s[sfbyte(cta, x, c.sfa + cc, byteA)] = P.SA[(r0 + cta * 128 + r) * P.NQ + q];
      if (r < c.N) s[sfbyte(cta, x, c.sfb + cc, byteB)] = P.SB[r * P.NQ + q];
    }
  }
}

static Elem elem(const Prob& P, int i, int j) {
  Elem e; e.a = &P.A[i * P.K]; e.b = &P.B[j * P.K];
  for (int q = 0; q < 4; ++q) { e.sa[q] = q < P.NQ ? P.SA[i * P.NQ + q] : 0; e.sb[q] = q < P.NQ ? P.SB[j * P.NQ + q] : 0; }
  e.c = P.C[i * P.N + j]; return e;
}

struct Tally { size_t cells = 0, mm[16] = {0}, sep[16] = {0}, nan = 0, sent = 0; };   // mm, sep: by position in cands

// Compare rows r0.. of the hardware's D with every candidate.
static void compare(const Cfg& c, const Prob& P, int r0, Tally& t, const char* tag, int trial, const char* camp) {
  const std::vector<int> cv = cands(c); const int NV = (int)cv.size();
  const char* const* names = names_of(c);
  std::vector<uint8_t> a1(P.K), b1(P.K);
  Tally u; int shown = 0;
  for (int i = 0; i < c.M; ++i) for (int j = 0; j < c.N; ++j) {
    const uint32_t got = hDout[dcell(i, j)];
    Elem e = elem(P, r0 + i, j);
    for (int k = 0; k < P.K; ++k) { a1[k] = get_elem(&P.A[(r0 + i) * P.K], 0, k); b1[k] = get_elem(&P.B[j * P.K], 0, k); }
    e.a = a1.data(); e.b = b1.data();
    uint32_t pv[16];
    for (int v = 0; v < NV; ++v) pv[v] = pred(c, e, cv[v]);
    ++u.cells; u.nan += (got & 0x7F800000u) == 0x7F800000u && (got & 0x7FFFFF); u.sent += got == SENT;
    for (int v = 0; v < NV; ++v) { u.mm[v] += got != pv[v]; u.sep[v] += pv[v] != pv[0]; }
    if (got != pv[0] && shown++ < 3)
      printf("  MISMATCH %s trial %d row %d col %d got %08x sim %08x (%s %08x, %s %08x) C %08x sa %02x sb %02x\n", tag, trial, r0 + i, j, got, pv[0],
             names[cv[1]], pv[1], names[cv[NV - 1]], pv[NV - 1], e.c, e.sa[0], e.sb[0]);
  }
  printf("ARITH %s trial=%d camp=%s acc=%d cells=%zu nan=%zu sentinel=%zu", tag, trial, camp, P.acc, u.cells, u.nan, u.sent);
  for (int v = 0; v < NV; ++v) printf(" mm_%s=%zu", names[cv[v]], u.mm[v]);
  printf(" |");
  for (int v = 1; v < NV; ++v) printf(" sep_%s=%zu", names[cv[v]], u.sep[v]);
  printf("\n");
  t.cells += u.cells; t.nan += u.nan; t.sent += u.sent;
  for (int v = 0; v < NV; ++v) { t.mm[v] += u.mm[v]; t.sep[v] += u.sep[v]; }
}

// Fixed vectors, vector v in row v of A and column v of B (every other element zero), read at D[v][v]: the cells
// Tests/Numerics decides. Each separates the reading (sim) from one alternative; an EDGE line prints every candidate.
struct Edge { const char* name; std::vector<std::pair<int, uint8_t>> a, b; uint8_t sa[4], sb[4]; uint32_t c; };
// E2M1 under UE8M0, written with a scale per group of 16 (sa, sb); at block32 a block's scale is its first group's, and
// every vector gives a block's two groups the same scale. One group's scale exponent 16 (2^8 * 2^8), another's -18.
static std::vector<Edge> edges_e8(int bs) {
  std::vector<std::pair<int, uint8_t>> g0;
  for (int k = 0; k < 16; ++k) g0.push_back({k, 0x2});      // E2M1 1.0, first group
  std::vector<Edge> es = {
    {"scales-add", g0, g0, {130, 130, 127, 127}, {117, 117, 127, 127}, 0},           // 16 * 2^3 * 2^-10 = 0.125
    {"scales-extreme", g0, g0, {0x00, 0x00, 127, 127}, {0xFE, 0xFE, 127, 127}, 0},   // 16 * 2^-127 * 2^127 = 16
    // groups 0 and 1: +2^16 and -2^16; group 2: 0.75 * 2^-18 = 3 * 2^-20: F35 keeps 2^-19, F34 none, F36 and exact all
    {"window-F35", {{0, 0x2}, {16, 0x2}, {32, 0x3}}, {{0, 0x2}, {16, 0xA}, {32, 0x1}}, {135, 135, 118, 118}, {135, 135, 118, 118}, 0},
    // groups 2 and 3 each 3 * 2^-20 beside the cancelled +-2^16: groups of 16 truncate each to 2^-19 (sum 2^-18);
    // groups of 32 sum the block first, 3 * 2^-19
    {"halves-G32", {{0, 0x2}, {16, 0x2}, {32, 0x3}, {48, 0x3}}, {{0, 0x2}, {16, 0xA}, {32, 0x1}, {48, 0x1}}, {135, 135, 118, 118}, {135, 135, 118, 118}, 0},
    // group 0: 36 - 36 under exponent 16, group 1 zero, group 2: 3 * 2^-20: the cancelled group anchors the window at
    // 16 - 35, so 3 * 2^-20 truncates to 2^-19 (zerosum-ezero keeps it)
    {"cancel-anchors", {{0, 0x7}, {1, 0x7}, {32, 0x3}}, {{0, 0x7}, {1, 0xF}, {32, 0x1}}, {135, 135, 118, 118}, {135, 135, 118, 118}, 0},
    {"nan-scale", g0, g0, {0xFF, 0xFF, 127, 127}, {127, 127, 127, 127}, 0},           // UE8M0 NaN
    // C = 1.5 * 2^-40 beside groups of zero products under exponent 46: C survives if they take e_zero (sim), and
    // truncates to 0 if they anchor at their scales
    {"zeroproducts", {}, {}, {150, 150, 150, 150}, {150, 150, 150, 150}, 0x2BC00000},
  };
  if (bs == 32) for (auto& e : es) for (int q = 0; q < 2; ++q) { e.sa[q] = e.sa[2 * q]; e.sb[q] = e.sb[2 * q]; }
  return es;
}
static std::vector<Edge> edges_of(const Cfg& c) {
  const int kind = c.kind;
  if (kind != 0 && c.st == ST_UE8M0) return edges_e8(BS_of(c));
  std::vector<std::pair<int, uint8_t>> ones, onesb, g0;
  for (int k = 0; k < 32; ++k) { ones.push_back({k, one_f8(c.af)}); onesb.push_back({k, one_f8(c.bf)}); }   // 1.0
  for (int k = 0; k < 16; ++k) g0.push_back({k, 0x2});      // E2M1 1.0, first group
  if (kind == 0) return {
    {"scales-add", ones, onesb, {130}, {117}, 0},                  // 32 * 2^3 * 2^-10 = 0.25
    {"window-F24", ones, onesb, {125}, {124}, 0x49800000},         // 2^20 + 32 * 2^-5: F24 drops the products
    {"window-F26", ones, onesb, {125}, {123}, 0x49800000},         // 2^20 + 32 * 2^-6: F25 drops them, F26 keeps them
    {"subnormal", {{0, 0x01}}, {{0, 0x01}}, {187}, {187}, 0},     // 2^-9 * 2^-9 * 2^60 * 2^60 = 2^102
    {"nan-scale", ones, onesb, {0xFF}, {127}, 0},                  // UE8M0 NaN
  };
  return {
    // group 0: 36 - 36 under scales 448 * 448 (exponent 16); group 1: 0.75 under 2^-9 * 2^-9: the cancelled group
    // anchors the window at 16 - 35, so 3 * 2^-20 truncates to 2^-19 (zerosum-ezero keeps 1.5 * 2^-19)
    {"cancel-anchors", {{0, 0x7}, {1, 0x7}, {16, 0x3}}, {{0, 0x7}, {1, 0xF}, {16, 0x1}}, {0x7E, 0x01, 0x38, 0x38}, {0x7E, 0x01, 0x38, 0x38}, 0},
    {"msb-ignored", g0, g0, {0xB8, 0x38, 0x38, 0x38}, {0x38, 0x38, 0x38, 0x38}, 0},   // 16, or -16 if the top bit is a sign
    // groups 0 and 2: +2^16 and -2^16; group 1: 3 * 2^-20: F35 keeps 2^-19, F34 none, F36 all
    {"window-F35", {{0, 0x2}, {16, 0x3}, {32, 0x2}}, {{0, 0x2}, {16, 0x1}, {32, 0xA}}, {0x78, 0x01, 0x78, 0x38}, {0x78, 0x01, 0x78, 0x38}, 0},
    {"nan-scale", g0, g0, {0x7F, 0x38, 0x38, 0x38}, {0x38, 0x38, 0x38, 0x38}, 0},   // UE4M3 NaN
    // C = 1.5 * 2^-40 beside a group of zero products under scales 448 * 448 (exponent 16), and beside 6 * 6 under a
    // zero scale_A: C survives if such a group takes e_zero (sim), and truncates to 0 if it anchors at its scales
    {"zeroproducts", {}, {}, {0x7E, 0x38, 0x38, 0x38}, {0x7E, 0x38, 0x38, 0x38}, 0x2BC00000},
    {"zeroscale", {{0, 0x7}}, {{0, 0x7}}, {0x00, 0x38, 0x38, 0x38}, {0x7E, 0x38, 0x38, 0x38}, 0x2BC00000},
  };
}

static int edges(const Cfg& c) {
  const std::vector<Edge> es = edges_of(c);
  Prob P; P.M = c.M; P.N = c.N; P.K = K_of(c); P.NQ = NQ_of(c); P.acc = 1;
  P.A.assign(P.M * P.K, 0); P.B.assign(P.N * P.K, 0); P.C.assign(P.M * P.N, 0);
  P.SA.assign(P.M * P.NQ, neutral(c)); P.SB.assign(P.N * P.NQ, neutral(c));
  for (size_t v = 0; v < es.size(); ++v) {
    for (auto& e : es[v].a) P.A[v * P.K + e.first] = e.second;
    for (auto& e : es[v].b) P.B[v * P.K + e.first] = e.second;
    for (int q = 0; q < P.NQ; ++q) { P.SA[v * P.NQ + q] = es[v].sa[q]; P.SB[v * P.NQ + q] = es[v].sb[q]; }
    P.C[v * P.N + v] = es[v].c;
  }
  materialize(c, P, 0, MAPS[c.name], false);
  if (!run(c, P.acc, 0)) return 2;
  const std::vector<int> cv = cands(c);
  const char* const* names = names_of(c);
  int bad = 0;
  for (size_t v = 0; v < es.size(); ++v) {
    Elem e = elem(P, (int)v, (int)v);
    const uint32_t got = hDout[dcell((int)v, (int)v)];
    printf("EDGE cfg=%s v=%zu name=%s idesc=0x%08x a=", c.name, v, es[v].name, idesc_of(c));
    for (auto& x : es[v].a) printf("%d:%02x,", x.first, x.second);
    printf(" b=");
    for (auto& x : es[v].b) printf("%d:%02x,", x.first, x.second);
    printf(" sa=%02x%02x%02x%02x sb=%02x%02x%02x%02x c=%08x D=%08x", e.sa[0], e.sa[1], e.sa[2], e.sa[3], e.sb[0], e.sb[1], e.sb[2], e.sb[3], e.c, got);
    for (int w : cv) printf(" %s=%08x", names[w], pred(c, e, w));
    printf("\n");
    bad += strcmp(es[v].name, "nan-scale") && got != pred(c, e, cv[0]);
  }
  printf("VERDICT edges cfg=%s %s (%d of %zu non-NaN vectors off sim)\n", c.name, bad ? "FAIL" : "PASS", bad, es.size() - 1);
  return bad ? 1 : 0;
}

static const Cfg* cfg_named(const char* n) { for (auto& c : CFGS) if (!strcmp(c.name, n)) return &c; return nullptr; }

static int arith(const Cfg& c, int reps) {
  const Map& m = MAPS[c.name];
  if (!m.ok) { printf("ARITH_SKIP cfg=%s: no complete placement\n", c.name); return 1; }
  const std::vector<int> cv = cands(c); const int NV = (int)cv.size();
  const char* const* names = names_of(c);
  Tally t, tcp, tpair;
  int trial = 0;
  const Cfg* one = c.one ? cfg_named(c.one) : nullptr;
  for (int rep = 0; rep < reps; ++rep) for (int camp = 0; camp < ncamps(c.kind); ++camp, ++trial) {
    Prob P; gen(c, camp, P);
    const char* cn = camp_name(c, camp);
    materialize(c, P, 0, m, false);
    if (!run(c, P.acc, 0)) return 2;
    std::vector<uint32_t> hw(hDout);
    compare(c, P, 0, t, c.name, trial, cn);
    if (camp == 1 || camp == 2) {   // the production route: scales by tcgen05.cp.32x128b.warpx4 from a replicated table
      materialize(c, P, 0, m, true);
      if (!run(c, P.acc, 1)) return 2;
      std::string tag = std::string(c.name) + "/cp"; compare(c, P, 0, tcp, tag.c_str(), trial, cn);
    }
    if (one && MAPS[one->name].ok) {  // each half of the pair against the one-CTA MMA on the same rows
      size_t diff = 0;
      for (int h = 0; h < 2; ++h) {
        materialize(*one, P, 128 * h, MAPS[one->name], false);
        if (!run(*one, P.acc, 0)) return 2;
        for (int i = 0; i < 128; ++i) for (int j = 0; j < c.N; ++j) diff += hDout[dcell(i, j)] != hw[dcell(128 * h + i, j)];
      }
      tpair.cells += (size_t)c.M * c.N; tpair.mm[0] += diff;
      printf("PAIR_VS_1CTA %s trial=%d camp=%s cells=%d differ=%zu\n", c.name, trial, cn, c.M * c.N, diff);
    }
  }
  printf("ARITH_TOTAL cfg=%s cells=%zu nan=%zu sentinel=%zu", c.name, t.cells, t.nan, t.sent);
  for (int v = 0; v < NV; ++v) printf(" mm_%s=%zu", names[cv[v]], t.mm[v]);
  printf(" |"); for (int v = 1; v < NV; ++v) printf(" sep_%s=%zu", names[cv[v]], t.sep[v]); printf("\n");
  bool alts = true; for (int v = 1; v < NV; ++v) alts = alts && t.mm[v] > 0;
  printf("CP_ROUTE_TOTAL cfg=%s cells=%zu nan=%zu mm_sim=%zu\n", c.name, tcp.cells, tcp.nan, tcp.mm[0]);
  if (one) printf("PAIR_VS_1CTA_TOTAL cfg=%s cells=%zu differ=%zu\n", c.name, tpair.cells, tpair.mm[0]);
  const bool pass = t.mm[0] == 0 && t.sent == 0 && alts && tcp.mm[0] == 0 && tcp.cells > 0 && (!one || (tpair.cells > 0 && tpair.mm[0] == 0));
  printf("VERDICT arith cfg=%s %s (sim mismatches %zu; every alternative fails: %s; cp route mismatches %zu; pair vs one CTA %zu)\n", c.name,
         pass ? "PASS" : "FAIL", t.mm[0], alts ? "yes" : "no", tcp.mm[0], tpair.mm[0]);
  return pass ? 0 : 1;
}

// The process watchdog: every kernel's wait is bounded (200 ms), and the whole run by 1750 s, inside run.sh's 1800.
static void on_alarm(int) { const char m[] = "TIMEOUT watchdog\n"; (void)!write(1, m, sizeof m - 1); _exit(3); }

int main(int argc, char** argv) {
  // usage: test [sweep|arith|all|edges] [cfg ...]   (default: all configurations, sweep then arithmetic; edges: the fixed vectors)
  setvbuf(stdout, nullptr, _IOLBF, 0);
  signal(SIGALRM, on_alarm); alarm(1750);
  const std::string what = argc > 1 ? argv[1] : "all";
  std::vector<const Cfg*> cs;
  for (int a = 2; a < argc; ++a) { const Cfg* c = cfg_named(argv[a]); if (!c) { printf("unknown cfg %s\n", argv[a]); return 2; } cs.push_back(c); }
  if (cs.empty()) for (auto& c : CFGS) cs.push_back(&c);
  cudaDeviceProp prop; CK(cudaGetDeviceProperties(&prop, 0));
  printf("DEVICE %s cc %d.%d\n", prop.name, prop.major, prop.minor);
  if (prop.major != 10) { printf("SKIP needs tcgen05\n"); return 0; }
  CK(cudaMalloc(&dA, hA.size())); CK(cudaMalloc(&dB, hB.size())); CK(cudaMalloc(&dDpre, hDpre.size() * 4));
  CK(cudaMalloc(&dSFW, hSFW.size() * 4)); CK(cudaMalloc(&dDout, hDout.size() * 4)); CK(cudaMalloc(&dInfo, 16));
  // Self-check of the predictors on hand values: mxf8f6f4 with every element 1 and scales 1 gives 32; with C = 2^30
  // and scale 2^-20 each product 2^-40 falls below the 25-bit window (sim keeps C), the exact sum keeps 32 * 2^-40.
  {
    uint8_t one8[32]; memset(one8, 0x38, 32);
    Elem e; e.a = one8; e.b = one8; e.sa[0] = 127; e.sb[0] = 127; e.c = 0;
    bool ok = f8_pred(e, F8_SIM) == fb(32.f);
    e.sa[0] = 107; e.sb[0] = 127; e.c = fb(ldexpf(1.f, 30));
    ok = ok && f8_pred(e, F8_SIM) == fb(ldexpf(1.f, 30)) && f8_pred(e, F8_EXACT) == fb(ldexpf(1.f, 30));  // 2^-15 * 32 below RZ ulp
    uint8_t v4[64]; for (int k = 0; k < 64; ++k) v4[k] = 0x2;  // 1.0
    Elem f; f.a = v4; f.b = v4; for (int q = 0; q < 4; ++q) { f.sa[q] = 0x38; f.sb[q] = 0x38; } f.c = 0;
    ok = ok && f4_pred(f, F4_SIM, 16, ST_UE4M3) == fb(64.f) && f4_pred(f, F4_PERPROD, 16, ST_UE4M3) == fb(64.f);
    f.sa[0] = 0xB8;   // the top bit: ignored by sim (64), a sign under signed-scale (-16 + 48)
    ok = ok && f4_pred(f, F4_SIM, 16, ST_UE4M3) == fb(64.f) && f4_pred(f, F4_SIGNED, 16, ST_UE4M3) == fb(32.f);
    // UE8M0 at block32: scale_A of block 0 is 2^2 (0x81), the rest 1.0: 32 * 4 + 32 = 160, every candidate
    for (int q = 0; q < 4; ++q) { f.sa[q] = 0x7F; f.sb[q] = 0x7F; } f.sa[0] = 0x81;
    ok = ok && f4_pred(f, F4_SIM, 32, ST_UE8M0) == fb(160.f) && f4_pred(f, F4_G32, 32, ST_UE8M0) == fb(160.f) &&
         f4_pred(f, F4_PERPROD, 32, ST_UE8M0) == fb(160.f) && f4_pred(f, F4_SIM, 16, ST_UE8M0) == fb(112.f);   // block16: 16 * 4 + 48
    // E2M1 A by E4M3 B: 32 * (-1.5 * 3) = -144; and the smallest subnormals, 0.5 * 2^-9 at raw exponent 0 - 6 under scales
    // 2^20: beside C = 1.5 * 2^-10 (bits below 14 - 25) the product 2^10 keeps C whole down to 2^-11
    uint8_t a4[32], b8[32]; memset(a4, 0xB, 32); memset(b8, 0x44, 32);
    Elem g; g.a = a4; g.b = b8; g.sa[0] = g.sb[0] = 127; g.c = 0;
    ok = ok && f8_pred(g, F8_SIM, TY_E2M1, TY_E4M3) == fb(-144.f);
    memset(a4, 0, 32); memset(b8, 0, 32); a4[0] = 1; b8[0] = 1; g.sa[0] = 147; g.c = fb(ldexpf(1.5f, -10));
    ok = ok && f8_pred(g, F8_SIM, TY_E2M1, TY_E4M3) == fb(ldexpf(1.f, 10) + ldexpf(1.5f, -10));
    printf("PREDICTOR_SELFCHECK %s\n", ok ? "OK" : "FAIL");
    if (!ok) return 2;
  }
  int rc = 0;
  FILE* raw = fopen("raw_map.txt", "w");
  if (!raw) { printf("cannot open raw_map.txt\n"); return 2; }
  for (auto* c : cs) {
    MAPS[c->name] = map_pred(*c);   // the reading, used when no sweep runs
    if (what == "sweep" || what == "all") {
      std::vector<Found> found;
      if (!sweep(*c, found, raw)) { rc = 2; continue; }
      fflush(raw);
      Map m = map_from(*c, found);
      printf("MAP cfg=%s complete=%s\n", c->name, m.ok ? "yes" : "no");
      MAPS[c->name] = m;
    }
  }
  if (what == "arith" || what == "all")
    for (auto* c : cs) rc |= arith(*c, c->ida || c->idb ? 1 : 2);
  if (what == "edges")
    for (auto* c : cs) rc |= edges(*c);
  fclose(raw);
  return rc;
}
