// mma-sparse: where tcgen05.mma.sp reads its sparsity metadata in Tensor Memory, how it reads the packed sparse A from
// shared memory, and what it computes. B300 (sm_103a), one CTA, M 128, N 64, F32 D:
//   KIND 0: tcgen05.mma.sp.cta_group::1.kind::f16 (f16 or bf16 operands), 2:4, dense K 32 per instruction, A packed
//           128 x 16 (32 bytes a row)
//   KIND 1: tcgen05.mma.sp.cta_group::1.kind::tf32, 1:2, dense K 16 per instruction, A packed 128 x 8 (32 bytes a row)
//   KIND 2: tcgen05.mma.sp.cta_group::1.kind::mxf8f6f4.block_scale (E4M3, UE8M0 scales, PTX's default scale vector), 2:4,
//           dense K 64 per instruction, A packed 128 x 32 (32 bytes a row)
// Every kind reads 32 bytes of packed A and 64 bytes of B per row/column, and 8 (KIND 2: 16) metadata nibbles (one per
// chunk of 4 or 2 dense elements) per row, so one kernel serves all. The metadata region is Tensor Memory columns
// 256..263 (all 128 lanes), the operand [sp-meta-tmem] its first column; KIND 2's scale region is columns 272..287.
// place-<kind>: B is the identity (B[k][n] = 1 if k == n), so D's first K columns are the decompressed A row. Every
//   metadata nibble of the region is 0b0100, then each nibble (lane, column, nibble) in turn is set to 0b1110 and the
//   (row, chunk) pairs whose decompressed elements move are recorded, for sparsity selectors 0 and 1 (idesc bits 0-1;
//   selector 2 failed the launch at M 128, see NSEL).
//   Then every (row, chunk) gets one of the meaningful index values at the place found, and D shows where each packed
//   element lands (the packed order).
// arith-<dtype>: random operands and meaningful metadata placed as found, D compared cell by cell with a port of
//   MMA-Sim's dense function (microsoft/MMA-Sim 44b3ac0, nv_ptx/sim.py TCGen05MMA: MMA_T_FDPA, F 25, RZ-FP32, L_max
//   32 / itemsize, e_zero -133; arithmetic/fdpa.py t_fdpa) on the decompressed A, and with alternatives.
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
#include <csignal>
#include <unistd.h>

#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { printf("CUDA_ERROR %s at %s:%d\n", cudaGetErrorString(e_), __FILE__, __LINE__); exit(2); } } while (0)

constexpr int ROWS = 128;        // M, D lanes
constexpr int NC = 64;           // N, D columns 0..63
constexpr int AB = 32;           // packed A bytes per row
constexpr int BB = 64;           // B bytes per column (dense K elements)
constexpr int ME = 256;          // first column of the metadata region
constexpr int MC = 8;            // metadata region columns 256..263
constexpr int SF0 = 272;         // scale region (KIND 2): columns 272..287
constexpr int SFN = 16;
constexpr uint32_t SENT = 0xDEADBEEFu;

struct Params {
  uint32_t idesc;   // Table 51
  int acc;          // enable-input-d
  int meta;         // metadata operand column
  int aswz;         // 0: A without swizzle; 1: A 128-byte swizzled
  int aks;          // with aswz 1: which 32-byte K slice of the 128-byte row holds the packed A (descriptor start + 32 aks)
  int sfa, sfb;     // KIND 2: scale-A and scale-B columns
};

__device__ __forceinline__ uint32_t smem_u32(const void* p) { return (uint32_t)__cvta_generic_to_shared(p); }

// sm100 shared-memory matrix descriptor (S:39875-39968): start, LBO, SBO, version 0b001 at bit 46, swizzle at 61-63.
__device__ __forceinline__ uint64_t make_desc(uint32_t addr, uint32_t lbo, uint32_t sbo, uint32_t swz) {
  return (uint64_t)((addr & 0x3FFFFu) >> 4) | ((uint64_t)((lbo >> 4) & 0x3FFFu) << 16) |
         ((uint64_t)((sbo >> 4) & 0x3FFFu) << 32) | ((uint64_t)1 << 46) | ((uint64_t)swz << 61);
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
__device__ __forceinline__ void tst8(uint32_t a, const uint32_t* v) {
  asm volatile("tcgen05.st.sync.aligned.32x32b.x8.b32 [%0], {%1,%2,%3,%4,%5,%6,%7,%8};"
               :: "r"(a), "r"(v[0]), "r"(v[1]), "r"(v[2]), "r"(v[3]), "r"(v[4]), "r"(v[5]), "r"(v[6]), "r"(v[7]) : "memory");
}
__device__ __forceinline__ void tld32(uint32_t a, uint32_t* v) {
  asm volatile("tcgen05.ld.sync.aligned.32x32b.x32.b32 " OREGS32 ", [%32];" : W32(v) : "r"(a) : "memory");
}

template <int KIND, int G>
__device__ __forceinline__ void mma_sp(uint32_t d, uint64_t da, uint64_t db, uint32_t meta, uint32_t idesc, int acc) {
#define MMA_ASM(SPELL) asm volatile("{\n\t.reg .pred p;\n\tsetp.ne.b32 p, %5, 0;\n\t" SPELL " [%0], %1, %2, [%3], %4, p;\n\t}" \
    :: "r"(d), "l"(da), "l"(db), "r"(meta), "r"(idesc), "r"(acc) : "memory")
  if constexpr (KIND == 0 && G == 1) MMA_ASM("tcgen05.mma.sp.cta_group::1.kind::f16");
  else if constexpr (KIND == 0) MMA_ASM("tcgen05.mma.sp.cta_group::2.kind::f16");
  else if constexpr (G == 1) MMA_ASM("tcgen05.mma.sp.cta_group::1.kind::tf32");
  else MMA_ASM("tcgen05.mma.sp.cta_group::2.kind::tf32");
#undef MMA_ASM
}
template <int G>
__device__ __forceinline__ void mma_sp_bs(uint32_t d, uint64_t da, uint64_t db, uint32_t meta, uint32_t idesc, int acc, uint32_t sfa, uint32_t sfb) {
#define BS_ASM(SPELL) asm volatile("{\n\t.reg .pred p;\n\tsetp.ne.b32 p, %5, 0;\n\t" SPELL " [%0], %1, %2, [%3], %4, [%6], [%7], p;\n\t}" \
    :: "r"(d), "l"(da), "l"(db), "r"(meta), "r"(idesc), "r"(acc), "r"(sfa), "r"(sfb) : "memory")
  if constexpr (G == 1) BS_ASM("tcgen05.mma.sp.cta_group::1.kind::mxf8f6f4.block_scale");
  else BS_ASM("tcgen05.mma.sp.cta_group::2.kind::mxf8f6f4.block_scale");
#undef BS_ASM
}
// G = 2: a cluster of two CTAs, rank r holding A rows [128 r, 128 r + 128), B columns [32 r, 32 r + 32),
// its rows' D, metadata and scales in its own Tensor Memory; rank 0's thread 0 issues the paired MMA (M 256) and
// commits to both CTAs' barriers (as mma-blockscale's paired rows, T1570).
template <int G>
__device__ __forceinline__ void cta_sync() {
  if constexpr (G == 1) __syncthreads();
  else asm volatile("barrier.cluster.arrive.release.aligned;\n\tbarrier.cluster.wait.acquire.aligned;" ::: "memory");
}

__device__ unsigned g_timeout;

// One CTA, 128 threads. A (packed, 32 bytes a row) in shared memory K-major: without swizzle, 16-byte granule (row, h)
// at (row/8)*256 + h*128 + (row%8)*16 (LBO 128, SBO 256: T324's calibrated layout); 128-byte swizzled, row r's line at
// r*128, its logical 16-byte chunk j at chunk j ^ (r%8) (SBO 1024), the packed A in chunks 2 aks and 2 aks + 1 and the
// other six chunks filled with 0x55 bytes, the descriptor starting 32 aks bytes in. B (64 bytes a column) K-major
// without swizzle: granule (n, g) at (n/8)*512 + g*128 + (n%8)*16 (LBO 128, SBO 512). D (columns 0..63) is preset from
// Dpre and the metadata region (columns 256..263) from META by tcgen05.st, then thread 0 issues the MMA and commits;
// every thread waits (time-bounded, 200 ms) and reads D back.
template <int KIND, int G>
__global__ void __launch_bounds__(128) probe(const uint8_t* __restrict__ A, const uint8_t* __restrict__ B,
                                             const uint32_t* __restrict__ Dpre, const uint32_t* __restrict__ META,
                                             const uint32_t* __restrict__ SFW, uint32_t* __restrict__ Dout, Params p) {
  __shared__ __align__(1024) uint8_t sA[ROWS * 128];
  __shared__ __align__(1024) uint8_t sB[NC * BB];
  __shared__ __align__(8) unsigned long long mbar;
  __shared__ uint32_t tmem_base;
  const int tid = threadIdx.x, warp = tid >> 5, lane = tid & 31;
  uint32_t rank = 0;
  if constexpr (G == 2) asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(rank));
  A += (size_t)rank * ROWS * AB;
  const int nb = NC / G;
  if (p.aswz == 0) {
    for (int i = tid; i < ROWS * 2; i += 128) {
      const int r = i >> 1, h = i & 1;
      *(uint4*)(sA + (r / 8) * 256 + h * 128 + (r % 8) * 16) = *(const uint4*)(A + r * AB + h * 16);
    }
  } else {
    for (int i = tid; i < ROWS * 8; i += 128) {
      const int r = i >> 3, j = i & 7;
      uint4 v = make_uint4(0x55555555u, 0x55555555u, 0x55555555u, 0x55555555u);
      if (j / 2 == p.aks) v = *(const uint4*)(A + r * AB + (j & 1) * 16);
      *(uint4*)(sA + r * 128 + ((j ^ (r % 8)) * 16)) = v;
    }
  }
  for (int i = tid; i < nb * 4; i += 128) {
    const int n = i >> 2, g = i & 3;
    *(uint4*)(sB + (n / 8) * 512 + g * 128 + (n % 8) * 16) = *(const uint4*)(B + ((size_t)rank * nb + n) * BB + g * 16);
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
  const int row = (int)rank * ROWS + warp * 32 + lane;   // index into the per-CTA-stacked buffers
  for (int q = 0; q < NC / 32; ++q) {
    uint32_t v[32];
    for (int j = 0; j < 32; ++j) v[j] = Dpre[row * NC + q * 32 + j];
    tst32(lanebase + q * 32, v);
  }
  {
    uint32_t v[MC];
    for (int j = 0; j < MC; ++j) v[j] = META[row * MC + j];
    tst8(lanebase + ME, v);
  }
  if constexpr (KIND == 2) {
    uint32_t v[8];
    for (int h = 0; h < SFN / 8; ++h) {
      for (int j = 0; j < 8; ++j) v[j] = SFW[row * SFN + 8 * h + j];
      tst8(lanebase + SF0 + 8 * h, v);
    }
  }
  asm volatile("tcgen05.wait::st.sync.aligned;" ::: "memory");
  asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
  cta_sync<G>();
  asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
  if (tid == 0 && rank == 0) {
    const uint64_t da = p.aswz ? make_desc(smem_u32(sA) + 32u * p.aks, 16u, 1024u, 2u) : make_desc(smem_u32(sA), 128u, 256u, 0u);
    const uint64_t db = make_desc(smem_u32(sB), 128u, 512u, 0u);
    if constexpr (KIND == 2) mma_sp_bs<G>(tbase, da, db, tbase + p.meta, p.idesc, p.acc, tbase + p.sfa, tbase + p.sfb);
    else mma_sp<KIND, G>(tbase, da, db, tbase + p.meta, p.idesc, p.acc);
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
  for (int q = 0; q < NC / 32; ++q) {
    uint32_t v[32];
    tld32(lanebase + q * 32, v);
    asm volatile("tcgen05.wait::ld.sync.aligned;" ::: "memory");
    for (int j = 0; j < 32; ++j) Dout[row * NC + q * 32 + j] = v[j];
  }
  asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
  cta_sync<G>();
  asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
  if (warp == 0) {
    if constexpr (G == 1) asm volatile("tcgen05.dealloc.cta_group::1.sync.aligned.b32 %0, 512;" :: "r"(tbase) : "memory");
    else asm volatile("tcgen05.dealloc.cta_group::2.sync.aligned.b32 %0, 512;" :: "r"(tbase) : "memory");
  }
}

// ======================================================================================================== host side

static int GG = 1;            // CTAs: 1, or 2 for the paired (-pair) modes
#define MR (ROWS * GG)         // A rows, D rows and Tensor Memory lanes over all CTAs (lane l of CTA l / 128)
static const char* PDTN[4] = {"f16-pair", "bf16-pair", "tf32-pair", "e4m3-pair"};
#define DNAME(dt) (GG == 2 ? PDTN[dt] : DTN[dt])

typedef __int128 i128;

// A term of a fused sum: value = (neg ? -1 : 1) * sig * 2^(e - frac); e is its anchor (MMA-Sim's raw exponent).
struct Term { bool neg; uint64_t sig; int e; int frac; };

// MMA-Sim's truncated_fused_sum and the final RZ-FP32 (ldexp_and_normalize "RZ-FP32", then + 0.0): the anchor is the
// largest e (zero terms take e_zero), every term truncated toward zero to a multiple of 2^(emax - F), summed exactly,
// rounded toward zero into f32 (subnormals at 2^-149; 2^128 or more is an infinity; zero is +0). As mma-blockscale's.
static uint32_t rz32(i128 S, int X) {
  if (S == 0) return 0u;
  const bool neg = S < 0;
  unsigned __int128 m = neg ? (unsigned __int128)(-S) : (unsigned __int128)S;
  int b = 127; while (!((m >> b) & 1)) --b;
  const int E = b + X;
  uint32_t out;
  if (E >= 128) out = 0x7F800000u;
  else if (E >= -126) {
    unsigned __int128 t = b > 23 ? (m >> (b - 23)) : (m << (23 - b));
    out = ((uint32_t)(E + 127) << 23) | ((uint32_t)t & 0x7FFFFFu);
  } else {
    const int sh = X + 149;
    unsigned __int128 t = sh >= 0 ? (m << sh) : (-sh >= 128 ? 0 : (m >> (-sh)));
    out = (uint32_t)t;
    if (out == 0) return 0u;
  }
  return (neg ? 0x80000000u : 0u) | out;
}
static i128 trunc_shift(uint64_t sig, int sh) {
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

// Operand formats (MMA-Sim's frexp_and_normalize: 1 <= s < 2, subnormals at the format's least exponent).
enum { DT_F16, DT_BF16, DT_TF32, DT_E4M3 };
static const char* DTN[4] = {"f16", "bf16", "tf32", "e4m3"};
struct Dec { bool neg; uint64_t sig; int e; int frac; };
static Dec dec(int dt, uint32_t x, bool low = false) {
  if (dt == DT_F16) { int E = (x >> 10) & 31; uint32_t m = x & 0x3FF; return E ? Dec{bool((x >> 15) & 1), 1024u + m, E - 15, 10} : Dec{bool((x >> 15) & 1), m, -14, 10}; }
  if (dt == DT_E4M3) { int E = (x >> 3) & 15; uint32_t m = x & 7; return E ? Dec{bool((x >> 7) & 1), 8u + m, E - 7, 3} : Dec{bool((x >> 7) & 1), m, -6, 3}; }
  if (dt == DT_BF16) { int E = (x >> 7) & 255; uint32_t m = x & 0x7F; return E ? Dec{bool((x >> 15) & 1), 128u + m, E - 127, 7} : Dec{bool((x >> 15) & 1), m, -126, 7}; }
  if (!low) x &= 0xFFFFE000u;   // tf32: the low 13 bits dropped (truncate_fp32_to_tf32)
  int E = (x >> 23) & 255; uint32_t m = x & 0x7FFFFF;
  return E ? Dec{bool(x >> 31), (1u << 23) | m, E - 127, 23} : Dec{bool(x >> 31), m, -126, 23};
}
static Term cterm(uint32_t c) { Dec d = dec(DT_TF32, c, true); return Term{d.neg, d.sig, d.e, 23}; }
static float bf(uint32_t u) { float f; memcpy(&f, &u, 4); return f; }
static uint32_t fb(float f) { uint32_t u; memcpy(&u, &f, 4); return u; }

static int kind_of(int dt) { return dt == DT_TF32 ? 1 : dt == DT_E4M3 ? 2 : 0; }
static int KD(int kind) { return kind == 1 ? 16 : kind == 2 ? 64 : 32; }   // dense K per instruction
static int WD(int kind) { return kind == 1 ? 2 : 4; }                       // chunk width
static int NCH(int kind) { return KD(kind) / WD(kind); }                   // chunks (index nibbles) a row: 8, 8, 16
constexpr int NCHX = 16;                                                     // map stride: (m, c) at m * NCHX + c
static int EPC(int kind) { return kind == 1 ? 1 : 2; }                      // packed elements a chunk
static int PK(int kind) { return KD(kind) / 2; }                            // packed elements a row
static int ES(int kind) { return kind == 1 ? 4 : kind == 2 ? 1 : 2; }       // element bytes
static int LMAX(int kind) { return 32 / ES(kind); }     // MMA-Sim's L_max = 32 // itemsize: 16 (f16, bf16), 8 (tf32), 32 (e4m3)

// The meaningful index values (S:43766-43781, S:43795-43817) and the reading of where packed element t of a chunk goes.
static const uint8_t VALID16[7] = {0x4, 0x8, 0xC, 0x9, 0xD, 0x6, 0xE};
static const uint8_t VALID32[2] = {0x4, 0xE};
static const uint8_t* VALID(int kind) { return kind == 1 ? VALID32 : VALID16; }
static int NVALID(int kind) { return kind == 1 ? 2 : 7; }
// f16: packed element 2c goes to 4c + (v & 3), 2c + 1 to 4c + (v >> 2). tf32: packed element c goes to 2c + (v & 3) / 2
// (0b0100 the first, 0b1110 the second: the 2:4 reading over 16-bit halves).
static int pos_of(int kind, uint8_t v, int t) { return kind == 1 ? ((v & 3) >> 1) : (t == 0 ? (v & 3) : (v >> 2)); }

static uint32_t idesc_of(int dt, int sel, int ida = 0, int idb = 0) {   // Table 51: D F32, A and B types, N >> 3 at 17, M >> 4 at 24, sparse, selector
  // Table 52 (mxf8f6f4.block_scale): E4M3 A and B (0), SFB ID at 4-5, N >> 3 at 17, UE8M0 (bit 23), M >> 7 at 27, SFA ID at 29-30, sparse.
  if (dt == DT_E4M3) return ((uint32_t)idb << 4) | ((uint32_t)(NC >> 3) << 17) | (1u << 23) | ((uint32_t)(MR >> 7) << 27) | ((uint32_t)ida << 29) | (1u << 2) | (uint32_t)sel;
  const uint32_t at = dt == DT_TF32 ? 2u : (uint32_t)dt;
  return (1u << 4) | (at << 7) | (at << 10) | ((uint32_t)(NC >> 3) << 17) | ((uint32_t)(MR >> 4) << 24) | (1u << 2) | (uint32_t)sel;
}

static uint8_t *dA, *dB; static uint32_t *dDpre, *dMETA, *dSFW, *dDout;
static std::vector<uint8_t> hA(2 * ROWS * AB), hB(NC * BB);
static std::vector<uint32_t> hDpre(2 * ROWS * NC), hMETA(2 * ROWS * MC), hSFW(2 * ROWS * SFN, 0x7F7F7F7Fu), hDout(2 * ROWS * NC);
static long launches = 0;

static bool run(int kind, const Params& p, bool all) {
  if (all) {
    CK(cudaMemcpy(dA, hA.data(), hA.size(), cudaMemcpyHostToDevice));
    CK(cudaMemcpy(dB, hB.data(), hB.size(), cudaMemcpyHostToDevice));
    CK(cudaMemcpy(dDpre, hDpre.data(), hDpre.size() * 4, cudaMemcpyHostToDevice));
  }
  CK(cudaMemcpy(dMETA, hMETA.data(), hMETA.size() * 4, cudaMemcpyHostToDevice));
  if (kind == 2) CK(cudaMemcpy(dSFW, hSFW.data(), hSFW.size() * 4, cudaMemcpyHostToDevice));
  unsigned zero = 0; CK(cudaMemcpyToSymbol(g_timeout, &zero, 4));
  CK(cudaMemset(dDout, 0xA5, hDout.size() * 4));
  if (GG == 1) {
    if (kind == 0) probe<0, 1><<<1, 128>>>(dA, dB, dDpre, dMETA, dSFW, dDout, p);
    else if (kind == 1) probe<1, 1><<<1, 128>>>(dA, dB, dDpre, dMETA, dSFW, dDout, p);
    else probe<2, 1><<<1, 128>>>(dA, dB, dDpre, dMETA, dSFW, dDout, p);
  } else {
    cudaLaunchConfig_t lc = {}; lc.gridDim = dim3(2); lc.blockDim = dim3(128); lc.dynamicSmemBytes = 0; lc.stream = 0;
    cudaLaunchAttribute at[1];
    at[0].id = cudaLaunchAttributeClusterDimension; at[0].val.clusterDim.x = 2; at[0].val.clusterDim.y = 1; at[0].val.clusterDim.z = 1;
    lc.attrs = at; lc.numAttrs = 1;
    const uint8_t *a = dA, *b = dB; const uint32_t *dp = dDpre, *me = dMETA, *sf = dSFW;
    if (kind == 0) CK(cudaLaunchKernelEx(&lc, probe<0, 2>, a, b, dp, me, sf, dDout, p));
    else if (kind == 1) CK(cudaLaunchKernelEx(&lc, probe<1, 2>, a, b, dp, me, sf, dDout, p));
    else CK(cudaLaunchKernelEx(&lc, probe<2, 2>, a, b, dp, me, sf, dDout, p));
  }
  CK(cudaGetLastError());
  CK(cudaDeviceSynchronize());
  ++launches;
  unsigned to = 0; CK(cudaMemcpyFromSymbol(&to, g_timeout, 4));
  if (to) { printf("TIMEOUT kind=%d idesc=%08x\n", kind, p.idesc); return false; }
  CK(cudaMemcpy(hDout.data(), dDout, hDout.size() * 4, cudaMemcpyDeviceToHost));
  return true;
}

static void set_nib(std::vector<uint32_t>& M, int lane, int col, int nib, uint8_t v) {
  uint32_t& w = M[lane * MC + col]; w = (w & ~(0xFu << (4 * nib))) | ((uint32_t)v << (4 * nib));
}
static void put_elem(uint8_t* base, int kind, int j, uint32_t code) {
  if (kind == 1) memcpy(base + 4 * j, &code, 4); else if (kind == 2) base[j] = (uint8_t)code; else { uint16_t h = (uint16_t)code; memcpy(base + 2 * j, &h, 2); }
}
static uint32_t one_code(int dt) { return dt == DT_F16 ? 0x3C00u : dt == DT_BF16 ? 0x3F80u : dt == DT_E4M3 ? 0x38u : 0x3F800000u; }
static uint32_t int_code(int dt, int v) {   // small integers, exact in every format
  const uint32_t f = fb((float)v);
  return dt == DT_TF32 ? f : dt == DT_BF16 ? (f >> 16) : (uint32_t)(((((f >> 23) & 255) - 127 + 15) << 10) | ((f >> 13) & 0x3FF));
}

// Where each (row m, chunk c) reads its index nibble, per kind and selector: (lane, column offset in the region, nibble).
struct Src { int lane, col, nib; };
typedef std::vector<Src> Map;   // index m * NCHX + c
// The reading (CUTLASS's tmem_e_frg, M 128: 16-bit types' atom ((8,2,8),(16,2)):((1,2048,16),(128,8)) over DP x bit,
// tf32's the same over 2-bit units): row m's chunk c at lane (m % 8) + 8 (c / 4) + 16 (m / 16), bits 4 (c % 4) + 16 ((m / 8) % 2),
// in the column the selector names (COLSEL, below), so rows m and m + 8 share a lane, the low and high half-words.
static int COLSEL[4] = {0, 1, 2, 3};
// KIND 2 (8-bit types, CUTLASS's atom (128,64):(1,128) over DP x bit): row m's chunk c at lane m, column c / 8, nibble c % 8;
// the selector is assumed 0 (S:43900-43935) and only 0 is run.
// Selectors run: 0 and 1. At M 128 kind::f16, selector 2 failed the launch ("an illegal instruction was encountered",
// T1681 run 1), so 2 and 3 are not launched again.
constexpr int NSEL = 2;
static Src formula(int kind, int m, int c, int sel) {
  if (kind == 2) return Src{m, c / 8, c % 8};
  return Src{(m % 8) + 8 * (c / 4) + 16 * (m / 16), COLSEL[sel], (c % 4) + 4 * ((m / 8) % 2)};
}
static Map formula_map(int kind, int sel) { Map mp(MR * NCHX); for (int m = 0; m < MR; ++m) for (int c = 0; c < NCH(kind); ++c) mp[m * NCHX + c] = formula(kind, m, c, sel); return mp; }
static std::string map_file(int kind, int sel) { return "map_k" + std::to_string(kind) + (GG == 2 ? "g2" : "") + "_s" + std::to_string(sel) + ".txt"; }
static bool load_map(int kind, int sel, Map& mp) {
  FILE* f = fopen(map_file(kind, sel).c_str(), "r"); if (!f) return false;
  mp.assign(MR * NCHX, Src{-1, -1, -1}); int m, c, l, co, n, got = 0;
  while (fscanf(f, "%d %d %d %d %d", &m, &c, &l, &co, &n) == 5) if (m >= 0 && m < MR && c >= 0 && c < NCH(kind)) { mp[m * NCHX + c] = Src{l, co, n}; ++got; }
  fclose(f);
  return got == MR * NCH(kind);
}

// ---------------------------------------------------------------------------------------- placement and packed order
// Identity B and packed element j of every row = j + 1, so D[m][n] (n < KD) is the decompressed A: j + 1 where packed
// element j landed, 0 elsewhere.
static const int KDT[3] = {DT_F16, DT_TF32, DT_E4M3};
// Packed element j's code and value: j + 1 (f16, tf32); E4M3 code 0x38 + j (1, 1.125, ..., 30: distinct, exact) for KIND 2.
static uint32_t packed_code(int kind, int j) { return kind == 2 ? 0x38u + (uint32_t)j : int_code(KDT[kind], j + 1); }
static float packed_val(int kind, int j) { if (kind != 2) return (float)(j + 1); const Dec d = dec(DT_E4M3, packed_code(kind, j)); return ldexpf((float)d.sig, d.e - d.frac); }
static void place_operands(int kind) {
  const int dt = KDT[kind];
  memset(hA.data(), 0, hA.size()); memset(hB.data(), 0, hB.size());
  for (auto& w : hSFW) w = 0x7F7F7F7Fu;
  for (int m = 0; m < MR; ++m) for (int j = 0; j < PK(kind); ++j) put_elem(&hA[m * AB], kind, j, packed_code(kind, j));
  for (int n = 0; n < NC; ++n) if (n < KD(kind)) put_elem(&hB[n * BB], kind, n, one_code(dt));
  for (auto& x : hDpre) x = SENT;
}
// Where packed element t of chunk c of row m landed (dense position within the chunk), or -1 (absent), -2 (twice).
static int landed(int kind, const std::vector<uint32_t>& D, int m, int c, int t) {
  const float want = packed_val(kind, EPC(kind) * c + t); int at = -1;
  for (int q = 0; q < WD(kind); ++q) if (bf(D[m * NC + WD(kind) * c + q]) == want) at = at == -1 ? q : -2;
  return at;
}

// KIND 2's scales. The reading (T1570's for mxf8f6f4 at dense K 32, one scale pair for the instruction's whole dense K
// 64, i.e. a block of 32 packed elements): row r's scale at lane r, column sfa + r / 32, byte SFA_ID; column j's at lane
// 32 p + j % 32, column sfb + j / 32, byte SFB_ID, for rows 32 p .. 32 p + 31. With IDs 0, sfa = 272, sfb = 280. Run 3
// predicted two blocks of 32 dense elements, block q at byte ID + q; every changing byte scaled both blocks (D 160).
static int sfa_lane_col(int r) { return (r % ROWS) / 32; }   // column offset in the region (r: row over all CTAs, read in CTA r / 128)
static void put_sf(int lane, int col, int byte, uint8_t v) { uint32_t& w = hSFW[lane * SFN + col]; w = (w & ~(0xFFu << (8 * byte))) | ((uint32_t)v << (8 * byte)); }
static bool scale_sweep(FILE* raw) {
  // Metadata 0b0100 everywhere (packed elements at dense positions 0 and 1 of each chunk), A all 1.0, B 1.0 at dense k < 32
  // and 4.0 at k >= 32: D = 16 + 64 = 80. Doubling dense block 0's scale gives 96, block 1's 144, one scale over both 160.
  for (auto& w : hMETA) w = 0x44444444u;
  memset(hA.data(), 0, hA.size()); memset(hB.data(), 0, hB.size());
  for (int m = 0; m < MR; ++m) for (int j = 0; j < 32; ++j) put_elem(&hA[m * AB], 2, j, 0x38);
  for (int n = 0; n < NC; ++n) for (int k = 0; k < 64; ++k) put_elem(&hB[n * BB], 2, k, k < 32 ? 0x38 : 0x48);
  for (auto& w : hSFW) w = 0x7F7F7F7Fu;
  for (auto& x : hDpre) x = SENT;
  Params p{idesc_of(DT_E4M3, 0), 0, ME, 0, 0, SF0, SF0 + 8};
  if (!run(2, p, true)) return false;
  const std::vector<uint32_t> base = hDout;
  size_t baseoff = 0; for (int i = 0; i < MR * NC; ++i) baseoff += base[i] != fb(80.f);
  size_t match = 0, changed = 0, n96 = 0, n144 = 0, n160 = 0, nother = 0, shown = 0;
  for (int lane = 0; lane < MR; ++lane) for (int col = 0; col < SFN; ++col) for (int byte = 0; byte < 4; ++byte) {
    put_sf(lane, col, byte, 0x80);
    if (!run(2, p, false)) return false;
    put_sf(lane, col, byte, 0x7F);
    std::map<int, uint32_t> obs, pre;
    for (int i = 0; i < MR * NC; ++i) if (hDout[i] != base[i]) obs[i] = hDout[i];
    const uint32_t qv = fb(160.f);
    if (byte == 0 && col < 4 && sfa_lane_col(lane) == col) for (int n = 0; n < NC; ++n) pre[lane * NC + n] = qv;
    if (byte == 0 && col >= 8 && col < 8 + NC / 32) {
      const int j = 32 * (col - 8) + lane % 32, pp = lane / 32;
      for (int r = 32 * pp; r < 32 * pp + 32; ++r) pre[r * NC + j] = qv;
    }
    if (!obs.empty()) {
      ++changed;
      std::set<uint32_t> vals; for (auto& o : obs) vals.insert(o.second);
      for (uint32_t v : vals) { if (v == fb(96.f)) ++n96; else if (v == fb(144.f)) ++n144; else if (v == fb(160.f)) ++n160; else ++nother; }
      fprintf(raw, "kind=e4m3 scale lane=%d col=%d byte=%d -> cells=%zu first=(%d,%d) value=%g\n", lane, SF0 + col, byte, obs.size(),
              obs.begin()->first / NC, obs.begin()->first % NC, bf(obs.begin()->second));
    }
    const bool ok = obs == pre;
    match += ok;
    if (!ok && shown++ < 8)
      printf("  SCALE_DIFFER lane=%d col=%d byte=%d observed_cells=%zu predicted_cells=%zu observed_first=%s\n", lane, SF0 + col, byte, obs.size(), pre.size(),
             obs.empty() ? "-" : (std::to_string(obs.begin()->first / NC) + "," + std::to_string(obs.begin()->first % NC) + "=" + std::to_string(bf(obs.begin()->second))).c_str());
  }
  const size_t total = (size_t)MR * SFN * 4;
  const bool pass = baseoff == 0 && match == total;
  printf("SCALEMAP kind=%s baseline_off=%zu bytes=%zu as_predicted=%zu changing=%zu values: block0(96)=%zu block1(144)=%zu both(160)=%zu other=%zu %s\n",
         DNAME(DT_E4M3), baseoff, total, match, changed, n96, n144, n160, nother, pass ? "MATCH" : "DIFFER");
  return pass;
}

static int place(int kind, FILE* raw) {
  const int dt = KDT[kind], nch = NCH(kind), epc = EPC(kind);
  bool pass = true;
  place_operands(kind);
  const uint8_t VB = 0x4, VP = 0xE;
  for (int sel = 0; sel < (kind == 2 ? 1 : NSEL); ++sel) {
    Params p{idesc_of(dt, sel), 0, ME, 0, 0, SF0, SF0 + 8};
    for (auto& w : hMETA) w = 0x44444444u;
    if (!run(kind, p, true)) return 2;
    const std::vector<uint32_t> base = hDout;
    // The baseline must be the 0b0100 reading in every chunk of every row, and zero beyond K.
    size_t badbase = 0;
    for (int m = 0; m < MR; ++m) {
      for (int c = 0; c < nch; ++c) for (int t = 0; t < epc; ++t) badbase += landed(kind, base, m, c, t) != pos_of(kind, VB, t);
      for (int n = KD(kind); n < NC; ++n) badbase += base[m * NC + n] != 0u;
    }
    printf("BASELINE kind=%s sel=%d all-0b0100 off=%zu\n", DNAME(dt), sel, badbase);
    std::vector<std::vector<Src>> srcs(MR * NCHX);
    size_t inert = 0, multi = 0, outside = 0, lanes_hit[2 * ROWS] = {0};
    std::set<int> cols;
    for (int lane = 0; lane < MR; ++lane) for (int col = 0; col < MC; ++col) for (int nib = 0; nib < 8; ++nib) {
      set_nib(hMETA, lane, col, nib, VP);
      if (!run(kind, p, false)) return 2;
      set_nib(hMETA, lane, col, nib, VB);
      std::set<std::pair<int, int>> ch; size_t out = 0;
      for (int m = 0; m < MR; ++m) for (int n = 0; n < NC; ++n) if (hDout[m * NC + n] != base[m * NC + n]) {
        if (n < KD(kind)) ch.insert({m, n / WD(kind)}); else ++out;
      }
      outside += out;
      if (ch.empty() && !out) { ++inert; continue; }
      fprintf(raw, "kind=%s sel=%d lane=%d col=%d nib=%d ->", DNAME(dt), sel, lane, ME + col, nib);
      for (auto& h : ch) fprintf(raw, " (%d,%d)", h.first, h.second);
      if (out) fprintf(raw, " outside=%zu", out);
      fprintf(raw, "\n");
      if (ch.size() != 1 || out) { ++multi; continue; }
      const int m = ch.begin()->first, c = ch.begin()->second;
      // The moved chunk must read exactly 0b1110 (both elements where the perturbed value puts them).
      bool exact = true;
      for (int t = 0; t < epc; ++t) exact = exact && landed(kind, hDout, m, c, t) == pos_of(kind, VP, t);
      if (!exact) { ++multi; continue; }
      srcs[m * NCHX + c].push_back(Src{lane, col, nib}); cols.insert(col); ++lanes_hit[lane];
    }
    size_t one = 0, none = 0, many = 0, fmatch = 0;
    Map found(MR * NCHX, Src{-1, -1, -1});
    for (int m = 0; m < MR; ++m) for (int c = 0; c < nch; ++c) {
      const int i = m * NCHX + c;
      if (srcs[i].size() == 1) { ++one; found[i] = srcs[i][0]; } else if (srcs[i].empty()) ++none; else ++many;
    }
    // The column the selector names: the one column found (the formula's column is the measured one).
    const int col = cols.size() == 1 ? *cols.begin() : -1;
    if (col >= 0) COLSEL[sel] = col;
    for (int m = 0; m < MR; ++m) for (int c = 0; c < nch; ++c) {
      const Src f = formula(kind, m, c, sel), g = found[m * NCHX + c];
      fmatch += g.lane == f.lane && g.col == f.col && g.nib == f.nib;
    }
    std::string cs; for (int x : cols) cs += (cs.empty() ? "" : ",") + std::to_string(ME + x);
    const size_t nrc = (size_t)MR * nch;
    const bool ok = badbase == 0 && one == nrc && multi == 0 && outside == 0 && fmatch == nrc;
    pass = pass && ok;
    printf("PLACEMENT kind=%s sel=%d columns_read={%s} rows_x_chunks_with_one_source=%zu/%zu none=%zu several=%zu "
           "nibbles_inert=%zu nibbles_irregular=%zu formula_match=%zu/%zu %s\n", DNAME(dt), sel, cs.c_str(), one, nrc, none, many, inert, multi, fmatch, nrc,
           ok ? "MATCH" : "DIFFER");
    for (int m = 0; m < 17; m += (m == 0 ? 7 : m == 7 ? 1 : 8)) {   // rows 0, 7, 8, 16 as examples
      printf("MAP kind=%s sel=%d row=%d", DNAME(dt), sel, m);
      for (int c = 0; c < nch; ++c) { const Src g = found[m * NCHX + c]; printf(" c%d:(lane %d,col %d,nib %d)", c, g.lane, g.col < 0 ? -1 : ME + g.col, g.nib); }
      printf("\n");
    }
    if (one == nrc) {
      FILE* f = fopen(map_file(kind, sel).c_str(), "w");
      for (int m = 0; m < MR; ++m) for (int c = 0; c < nch; ++c) { const Src& g = found[m * NCHX + c]; fprintf(f, "%d %d %d %d %d\n", m, c, g.lane, g.col, g.nib); }
      fclose(f);
    }
  }
  // Packed order (selector 0's map): every (row, chunk) gets a meaningful value, cycling through all of them.
  Map mp;
  if (!load_map(kind, 0, mp)) { printf("ORDER kind=%s no map\n", DNAME(dt)); return 1; }
  for (auto& w : hMETA) w = 0x44444444u;
  for (int m = 0; m < MR; ++m) for (int c = 0; c < nch; ++c) { const Src& g = mp[m * NCHX + c]; set_nib(hMETA, g.lane, g.col, g.nib, VALID(kind)[(m + c) % NVALID(kind)]); }
  Params p{idesc_of(dt, 0), 0, ME, 0, 0, SF0, SF0 + 8};
  if (!run(kind, p, true)) return 2;
  for (int vi = 0; vi < NVALID(kind); ++vi) {
    const uint8_t v = VALID(kind)[vi]; size_t cells = 0, match = 0; std::map<std::pair<int, int>, size_t> seen;
    for (int m = 0; m < MR; ++m) for (int c = 0; c < nch; ++c) if ((m + c) % NVALID(kind) == vi) {
      ++cells;
      const int p0 = landed(kind, hDout, m, c, 0), p1 = epc == 1 ? -1 : landed(kind, hDout, m, c, 1);
      ++seen[{p0, p1}];
      match += p0 == pos_of(kind, v, 0) && (epc == 1 || p1 == pos_of(kind, v, 1));
    }
    std::string ss; for (auto& s : seen) ss += " (" + std::to_string(s.first.first) + "," + std::to_string(s.first.second) + ")x" + std::to_string(s.second);
    printf("ORDER kind=%s value=0x%X reading=(%d,%d) chunks=%zu match=%zu observed:%s %s\n", DNAME(dt), v, pos_of(kind, v, 0), epc == 1 ? -1 : pos_of(kind, v, 1),
           cells, match, ss.c_str(), match == cells ? "MATCH" : "DIFFER");
    pass = pass && match == cells;
  }
  if (kind == 2) pass = scale_sweep(raw) && pass;
  printf("VERDICT place-%s %s (launches %ld)\n", DNAME(dt), pass ? "PASS" : "FAIL", launches);
  return pass ? 0 : 1;
}

// ------------------------------------------------------------------------------------------------------- arithmetic
// Candidates, on the decompressed A (zeros at the dropped positions, taking e_zero -133 as MMA-Sim's zeros do).
// one-window (the reading): MMA-Sim's t_fdpa (st_fdpa for KIND 2, each product times its dense block's two scales) over
// the instruction's whole dense K (32, 16, 64) and C at once, F 25, RZ-FP32: MMA-Sim's dense function with L_max the
// sparse instruction's dense K. mmasim-steps: MMA-Sim's MMA_T_FDPA / MMA_ST_FDPA as written, steps of L_max = 32 // itemsize
// (16 for f16/bf16, 8 for tf32, 32 for e4m3) with RZ-FP32 between them, so two steps here: run 2 (seed 0x5ba25e)
// predicted this and the hardware refuted it. kept-only: one window of the kept products and C only (the dropped zeros
// not anchoring; it differs from one-window only when every term is below 2^-133, never for f16). sim-F24/F26 and
// one-F24/F26: windows one bit narrower or wider. exact: F 90 (exact over these campaigns' ranges), RZ. lowbits (tf32):
// the operands' low 13 bits kept.
// twoscale (KIND 2): one window, dense block q (32 elements) under bytes SFA_ID + q and SFB_ID + q.
enum { V_SIM, V_ONE, V_KEPT, V_SIM24, V_SIM26, V_ONE24, V_ONE26, V_EXACT, V_SIMLOW, V_ONELOW, V_TWOSCALE, V_N };
static const char* VN[V_N] = {"mmasim-steps", "one-window", "kept-only", "sim-F24", "sim-F26", "one-F24", "one-F26", "exact", "sim-lowbits", "one-lowbits", "twoscale"};
static std::vector<int> cands(int dt) {
  std::vector<int> v = {V_SIM, V_ONE, V_KEPT, V_SIM24, V_SIM26, V_ONE24, V_ONE26, V_EXACT};
  if (dt == DT_TF32) { v.push_back(V_SIMLOW); v.push_back(V_ONELOW); }
  if (dt == DT_E4M3) v.push_back(V_TWOSCALE);
  return v;
}
// ad: the decompressed A row (dense K codes, 0 where dropped), kept: which positions hold packed elements.
// es[q]: the scale exponent sum of dense block q (KIND 2: blocks of 32; 0 otherwise).
static uint32_t pred(int dt, const uint32_t* ad, const bool* kept, const uint32_t* bcol, uint32_t c, int v, const int* es = nullptr) {
  const int kind = kind_of(dt), K = KD(kind);
  const bool low = v == V_SIMLOW || v == V_ONELOW;
  const int F = (v == V_SIM24 || v == V_ONE24) ? 24 : (v == V_SIM26 || v == V_ONE26) ? 26 : v == V_EXACT ? 90 : 25;
  const bool two = v == V_SIM || v == V_SIM24 || v == V_SIM26 || v == V_SIMLOW;
  const int L = two ? LMAX(kind) : K;
  uint32_t acc = c;
  std::vector<Term> ts;
  for (int i = 0; i < K; i += L) {
    ts.clear();
    for (int k = i; k < i + L; ++k) {
      if (v == V_KEPT && !kept[k]) continue;
      const Dec a = dec(dt, ad[k], low), b = dec(dt, bcol[k], low);
      ts.push_back(Term{a.neg != b.neg, a.sig * b.sig, a.e + b.e + (es ? es[k / 32] : 0), a.frac + b.frac});
    }
    ts.push_back(cterm(acc));
    acc = fused(ts, F, -133);
  }
  return acc;
}

static uint64_t rng = 0xc0ffee5;   // run 2 used 0x5ba25e
static uint64_t nx() { rng = rng * 6364136223846793005ULL + 1442695040888963407ULL; return rng >> 11; }
static int ri(int lo, int hi) { return lo + (int)(nx() % (uint64_t)(hi - lo + 1)); }
// A random operand code with exponent in [elo, ehi] (below the format's least normal exponent: a subnormal).
static uint32_t rand_code(int dt, int elo, int ehi) {
  int e = ri(elo, ehi); const uint32_t s = (uint32_t)(nx() & 1);
  if (dt == DT_E4M3) {
    if (e < -6) return (s << 7) | (uint32_t)(nx() % 7 + 1);
    e = std::min(e, 8); return (s << 7) | ((uint32_t)(e + 7) << 3) | (uint32_t)(nx() % (e == 8 ? 7 : 8));   // never 0x7F (NaN)
  }
  if (dt == DT_F16) { if (e < -14) return (s << 15) | (uint32_t)(nx() & 0x3FF) | 1u; e = std::min(e, 15); return (s << 15) | ((uint32_t)(e + 15) << 10) | (uint32_t)(nx() & 0x3FF); }
  if (dt == DT_BF16) { if (e < -126) return (s << 15) | (uint32_t)(nx() & 0x7F) | 1u; e = std::min(e, 127); return (s << 15) | ((uint32_t)(e + 127) << 7) | (uint32_t)(nx() & 0x7F); }
  if (e < -126) return (s << 31) | (uint32_t)(nx() & 0x7FFFFF) | 1u;
  e = std::min(e, 127); return (s << 31) | ((uint32_t)(e + 127) << 23) | (uint32_t)(nx() & 0x7FFFFF);
}
static uint32_t rand_f32(int elo, int ehi) { return rand_code(DT_TF32, elo, ehi); }
static uint32_t neg_code(int dt, uint32_t x) { return x ^ (dt == DT_TF32 ? 0x80000000u : dt == DT_E4M3 ? 0x80u : 0x8000u); }

struct Prob { std::vector<uint32_t> Ap, Bk, C; std::vector<uint8_t> meta, SA, SB; int acc; };   // Ap[m*PK+j], Bk[n*KD+k], C[m*NC+n], meta[m*NCHX+c], SA[m*2+q], SB[n*2+q]
static const char* CAMPS[] = {"rand", "rand-acc", "window", "cancel", "spread", "C-dominant", "subnormal", "wide"};
constexpr int NCAMP = 8;
static void gen(int dt, int camp, Prob& P) {
  const int kind = kind_of(dt), K = KD(kind), pk = PK(kind), L = LMAX(kind);
  P.Ap.assign(MR * pk, 0); P.Bk.assign(NC * K, 0); P.C.assign(MR * NC, 0); P.meta.assign(MR * NCHX, 0x4);
  P.SA.assign(MR * 2, 127); P.SB.assign(NC * 2, 127);
  for (int m = 0; m < MR; ++m) for (int c = 0; c < NCH(kind); ++c) P.meta[m * NCHX + c] = VALID(kind)[ri(0, NVALID(kind) - 1)];
  if (kind == 2) {   // UE8M0 scales 2^-10 .. 2^10; spread: block 0's 2^15..2^20, block 1's 2^-20..2^-15
    for (int i = 0; i < MR * 2; ++i) P.SA[i] = (uint8_t)(127 + (camp == 4 ? (i % 2 ? -ri(15, 20) : ri(15, 20)) : ri(-10, 10)));
    for (int i = 0; i < NC * 2; ++i) P.SB[i] = (uint8_t)(127 + ri(-10, 10));
  }
  int ae0 = -6, ae1 = 6, be0 = -6, be1 = 6, ce0 = -4, ce1 = 10; P.acc = 1;
  switch (camp) {
    case 0: P.acc = 0; break;
    case 2: ae0 = -4; ae1 = 2; be0 = -4; be1 = 2; ce0 = 14; ce1 = 24; break;
    case 3: ae0 = -10; ae1 = -4; be0 = -4; be1 = 0; ce0 = -10; ce1 = -6; break;
    case 4: be0 = -2; be1 = 2; ce0 = -6; ce1 = 0; break;
    case 5: ae0 = -2; ae1 = 4; be0 = -2; be1 = 2; ce0 = 24; ce1 = 30; break;
    case 6: if (dt == DT_F16) { ae0 = -24; ae1 = -12; be0 = -14; be1 = -4; ce0 = -40; ce1 = -28; }
            else { ae0 = -133; ae1 = -120; be0 = -4; be1 = 4; ce0 = -140; ce1 = -120; } break;
    case 7: if (dt == DT_F16) { ae0 = -14; ae1 = 15; be0 = -14; be1 = 15; } else { ae0 = -60; ae1 = 60; be0 = -60; be1 = 60; } ce0 = -30; ce1 = 30; break;
  }
  if (dt == DT_E4M3) {   // E4M3's range: exponents -9 (subnormal) .. 8
    if (camp == 6) { ae0 = -9; ae1 = -4; be0 = -9; be1 = 0; ce0 = -40; ce1 = -20; }
    if (camp == 7) { ae0 = -9; ae1 = 8; be0 = -9; be1 = 8; }
  }
  for (int m = 0; m < MR; ++m) for (int j = 0; j < pk; ++j) P.Ap[m * pk + j] = rand_code(dt, ae0, ae1);
  for (int n = 0; n < NC; ++n) for (int k = 0; k < K; ++k) P.Bk[n * K + k] = rand_code(dt, be0, be1);
  for (auto& c : P.C) c = P.acc ? rand_f32(ce0, ce1) : 0u;
  if (camp == 3) {
    // Rows with m % 2 == h: packed elements x and -x at dense positions p0 = h L and p1 = h L + 1 (f16: chunk 4h read as
    // 0b0100) or h L + 2 (tf32: chunks 4h, 4h + 1 read as 0b0100), B equal at p0 and p1 in every column, so the two
    // products cancel exactly in dense half h while anchoring a one-K-window sum 2^10 and more above the other terms.
    const int p1o = kind == 1 ? 2 : 1;
    for (int n = 0; n < NC; ++n) for (int h = 0; h < 2; ++h) { const uint32_t b = rand_code(dt, 4, dt == DT_E4M3 ? 6 : 8); P.Bk[n * K + h * L] = b; P.Bk[n * K + h * L + p1o] = b; }
    for (int m = 0; m < MR; ++m) {
      const int h = m % 2, c0 = h * L / WD(kind);
      const uint32_t x = rand_code(dt, dt == DT_E4M3 ? 5 : 6, dt == DT_E4M3 ? 8 : 10);
      if (kind == 1) { P.meta[m * NCHX + c0] = 0x4; P.meta[m * NCHX + c0 + 1] = 0x4; P.Ap[m * pk + c0] = x; P.Ap[m * pk + c0 + 1] = neg_code(dt, x); }
      else { P.meta[m * NCHX + c0] = 0x4; P.Ap[m * pk + 2 * c0] = x; P.Ap[m * pk + 2 * c0 + 1] = neg_code(dt, x); }
    }
  }
  if (camp == 4) {   // dense half (m % 2) large, the other half small
    for (int m = 0; m < MR; ++m) for (int j = 0; j < pk; ++j) {
      const int half = j / (pk / 2);
      P.Ap[m * pk + j] = half == m % 2 ? rand_code(dt, 8, 12) : rand_code(dt, -12, -8);
    }
  }
}
// Decompress row m of P into dense codes (by the reading pos_of).
static void decompress(int kind, const Prob& P, int m, uint32_t* ad, bool* kept) {
  const int K = KD(kind), w = WD(kind);
  for (int k = 0; k < K; ++k) { ad[k] = 0; kept[k] = false; }
  for (int c = 0; c < NCH(kind); ++c) for (int t = 0; t < EPC(kind); ++t) {
    const int k = w * c + pos_of(kind, P.meta[m * NCHX + c], t);
    ad[k] = P.Ap[m * PK(kind) + EPC(kind) * c + t]; kept[k] = true;
  }
}
static void materialize(int kind, const Prob& P, const Map& mp) {
  const int K = KD(kind);
  memset(hA.data(), 0, hA.size()); memset(hB.data(), 0, hB.size());
  for (int m = 0; m < MR; ++m) for (int j = 0; j < PK(kind); ++j) put_elem(&hA[m * AB], kind, j, P.Ap[m * PK(kind) + j]);
  for (int n = 0; n < NC; ++n) for (int k = 0; k < K; ++k) put_elem(&hB[n * BB], kind, k, P.Bk[n * K + k]);
  for (int i = 0; i < MR * NC; ++i) hDpre[i] = P.acc ? P.C[i] : SENT;
  for (int l = 0; l < MR; ++l) for (int co = 0; co < MC; ++co) for (int nb = 0; nb < 8; ++nb) set_nib(hMETA, l, co, nb, VALID(kind)[ri(0, NVALID(kind) - 1)]);
  for (int m = 0; m < MR; ++m) for (int c = 0; c < NCH(kind); ++c) { const Src& g = mp[m * NCHX + c]; set_nib(hMETA, g.lane, g.col, g.nib, P.meta[m * NCHX + c]); }
  if (kind == 2) {   // every scale byte random (2^-10 .. 2^10), then the read ones as the reading places them
    for (int l = 0; l < MR; ++l) for (int co = 0; co < SFN; ++co) for (int b = 0; b < 4; ++b) put_sf(l, co, b, (uint8_t)(127 + ri(-10, 10)));
    for (int r = 0; r < MR; ++r) for (int q = 0; q < 2; ++q) put_sf(r, sfa_lane_col(r), q, P.SA[r * 2 + q]);
    for (int j = 0; j < NC; ++j) for (int pp = 0; pp < 4 * GG; ++pp) for (int q = 0; q < 2; ++q) put_sf(32 * pp + j % 32, 8 + j / 32, q, P.SB[j * 2 + q]);
  }
}

struct Tally { size_t cells = 0, mm[V_N] = {0}, sep[V_N] = {0}, sent = 0; };
static void compare(int dt, const Prob& P, Tally& t, const std::string& tag, int trial, const char* camp) {
  const int kind = kind_of(dt), K = KD(kind);
  const std::vector<int> cv = cands(dt);
  Tally u; int shown = 0;
  uint32_t ad[64]; bool kept[64];
  for (int m = 0; m < MR; ++m) {
    decompress(kind, P, m, ad, kept);
    for (int n = 0; n < NC; ++n) {
      const uint32_t got = hDout[m * NC + n];
      uint32_t pv[V_N];
      int es2[2] = {0, 0};
      for (int q = 0; q < 2; ++q) es2[q] = (int)P.SA[m * 2 + q] - 127 + (int)P.SB[n * 2 + q] - 127;
      const int es1[2] = {es2[0], es2[0]};   // the reading: bytes SFA_ID, SFB_ID over the whole dense K
      for (int v : cv) pv[v] = pred(dt, ad, kept, &P.Bk[n * K], P.acc ? P.C[m * NC + n] : 0u, v, kind == 2 ? (v == V_TWOSCALE ? es2 : es1) : nullptr);
      ++u.cells; u.sent += got == SENT;
      for (int v : cv) { u.mm[v] += got != pv[v]; u.sep[v] += pv[v] != pv[V_ONE]; }
      if (got != pv[V_ONE] && shown++ < 3)
        printf("  MISMATCH %s trial %d row %d col %d got %08x one-window %08x mmasim-steps %08x exact %08x C %08x\n", tag.c_str(), trial, m, n, got, pv[V_ONE], pv[V_SIM], pv[V_EXACT],
               P.acc ? P.C[m * NC + n] : 0u);
    }
  }
  printf("ARITH %s trial=%d camp=%s acc=%d cells=%zu sentinel=%zu", tag.c_str(), trial, camp, P.acc, u.cells, u.sent);
  for (int v : cv) printf(" mm_%s=%zu", VN[v], u.mm[v]);
  printf(" |");
  for (int v : cv) if (v != V_ONE) printf(" sep_%s=%zu", VN[v], u.sep[v]);
  printf("\n");
  t.cells += u.cells; t.sent += u.sent;
  for (int v : cv) { t.mm[v] += u.mm[v]; t.sep[v] += u.sep[v]; }
}

static int arith(int dt) {
  const int kind = kind_of(dt);
  Map maps[NSEL]; bool measured[NSEL];
  for (int s = 0; s < NSEL; ++s) { measured[s] = load_map(kind, s, maps[s]); if (!measured[s]) maps[s] = formula_map(kind, s); }
  printf("MAPSRC dtype=%s sel0=%s sel1=%s\n", DNAME(dt), measured[0] ? "measured" : "formula", measured[1] ? "measured" : "formula");
  struct Lay { const char* name; int aswz, aks; };
  const Lay lays[3] = {{"noswz", 0, 0}, {"sw128-k0", 1, 0}, {"sw128-k1", 1, 1}};
  Tally T; bool ok = true;
  for (int li = 0; li < 3; ++li) for (int sel = 0; sel < NSEL; ++sel) for (int camp = 0; camp < NCAMP; ++camp) {
    if (sel && (li || kind == 2)) continue;   // selector 1: without swizzle, every campaign (KIND 2: selector 0 only)
    for (int trial = 0; trial < 2; ++trial) {
      Prob P; gen(dt, camp, P); materialize(kind, P, maps[sel]);
      Params p{idesc_of(dt, sel), P.acc, ME, lays[li].aswz, lays[li].aks, SF0, SF0 + 8};
      if (!run(kind, p, true)) { ok = false; continue; }
      const std::string tag = std::string("dtype=") + DNAME(dt) + " a=" + lays[li].name + " sel=" + std::to_string(sel);
      compare(dt, P, T, tag, trial, CAMPS[camp]);
    }
  }
  const std::vector<int> cv = cands(dt);
  printf("ARITH_TOTAL dtype=%s cells=%zu sentinel=%zu", DNAME(dt), T.cells, T.sent);
  bool alts = true;
  for (int v : cv) { printf(" mm_%s=%zu", VN[v], T.mm[v]); if (v != V_ONE && v != V_KEPT) alts = alts && T.mm[v] > 0; }
  printf("\n");
  // kept-only differs from one-window only where every term is below e_zero (2^-133), so it is reported, not required to fail.
  const bool pass = ok && T.mm[V_ONE] == 0 && T.sent == 0 && alts;
  printf("VERDICT arith-%s %s (one-window mismatches %zu of %zu cells; every alternative but kept-only fails: %s)\n", DNAME(dt), pass ? "PASS" : "FAIL",
         T.mm[V_ONE], T.cells, alts ? "yes" : "no");
  return pass ? 0 : 1;
}

static void on_alarm(int) { const char m[] = "TIMEOUT watchdog\n"; (void)!write(1, m, sizeof m - 1); _exit(3); }

int main(int argc, char** argv) {
  // usage: test place-f16 | place-tf32 | place-e4m3 | arith-f16 | arith-bf16 | arith-tf32 | arith-e4m3, each also with
  // -pair (cta_group::2, M 256)   (one mode a process; run.sh bounds each by 120 s)
  setvbuf(stdout, nullptr, _IOLBF, 0);
  signal(SIGALRM, on_alarm); alarm(115);
  std::string what = argc > 1 ? argv[1] : "";
  cudaDeviceProp prop; CK(cudaGetDeviceProperties(&prop, 0));
  printf("DEVICE %s cc %d.%d\n", prop.name, prop.major, prop.minor);
  if (prop.major != 10) { printf("SKIP needs tcgen05\n"); return 0; }
  CK(cudaMalloc(&dA, hA.size())); CK(cudaMalloc(&dB, hB.size())); CK(cudaMalloc(&dDpre, hDpre.size() * 4));
  CK(cudaMalloc(&dMETA, hMETA.size() * 4)); CK(cudaMalloc(&dSFW, hSFW.size() * 4)); CK(cudaMalloc(&dDout, hDout.size() * 4));
  {
    // Self-check on hand values: 16 products of 1 * 1 give 16; C = 2^30 with products 2^-10 keeps C under every window
    // but exact; a cancelling pair 2^10 - 2^10 in step 1 beside 2^-20 terms in step 2: two steps keep them (sim), one
    // window drops them (2^-20 < 2^(10-25)).
    uint32_t ad[32], bc[32]; bool kept[32];
    for (int k = 0; k < 32; ++k) { ad[k] = k % 2 ? 0 : 0x3C00u; kept[k] = !(k % 2); bc[k] = 0x3C00u; }
    bool ok = pred(DT_F16, ad, kept, bc, 0, V_SIM) == fb(16.f) && pred(DT_F16, ad, kept, bc, 0, V_ONE) == fb(16.f);
    for (int k = 0; k < 32; ++k) ad[k] = kept[k] ? 0x1400u : 0;   // 2^-10
    ok = ok && pred(DT_F16, ad, kept, bc, fb(ldexpf(1.f, 30)), V_SIM) == fb(ldexpf(1.f, 30));
    for (int k = 0; k < 32; ++k) ad[k] = 0;
    ad[0] = 0x6400u; ad[2] = 0xE400u;                                   // +-2^10 in dense half 0
    for (int k = 16; k < 32; k += 2) ad[k] = 0x0100u;                  // 2^-16 (subnormal f16 2^-14 * 2^-2): products 2^-16
    const float small = 8 * ldexpf(1.f, -16);
    ok = ok && pred(DT_F16, ad, kept, bc, 0, V_SIM) == fb(small) && pred(DT_F16, ad, kept, bc, 0, V_ONE) == 0u;
    printf("PREDICTOR_SELFCHECK %s\n", ok ? "OK" : "FAIL");
    if (!ok) return 2;
  }
  int rc = 2;
  if (what.size() > 5 && what.substr(what.size() - 5) == "-pair") { GG = 2; what = what.substr(0, what.size() - 5); }
  if (what == "place-f16" || what == "place-tf32" || what == "place-e4m3") {
    FILE* raw = fopen((what + (GG == 2 ? "-pair" : "") + "-raw.txt").c_str(), "w");   // map files: map_k<kind>[g2]_s<sel>.txt
    if (!raw) { printf("cannot open raw file\n"); return 2; }
    rc = place(what == "place-f16" ? 0 : what == "place-tf32" ? 1 : 2, raw);
    fclose(raw);
  } else if (what == "arith-f16") rc = arith(DT_F16);
  else if (what == "arith-bf16") rc = arith(DT_BF16);
  else if (what == "arith-tf32") rc = arith(DT_TF32);
  else if (what == "arith-e4m3") rc = arith(DT_E4M3);
  else printf("unknown mode %s\n", what.c_str());
  return rc;
}
