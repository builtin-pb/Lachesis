// tmem-shapes: where each tcgen05.ld / tcgen05.st data-movement shape puts every register's bits in Tensor Memory, and
// where tcgen05.cp's .4x256b and .64x128b put each shared-memory word (README.md). One CTA of 128 threads (a
// warpgroup) allocates all 512 columns. Lanes and columns are named by .32x32b.x16 (lane l of the warp's quarter,
// register j at column c0 + j), the frame every mode labels and reads back with.
//
//   ld modes: every cell (lane L, column C) holds lab = L<<9 | C in its low 16 bits and lab ^ 0xA5A5 in its high 16 bits;
//             each warp runs the tested load at its taddr and stores every register; the host decodes each register half
//             into (lane, column, cell half).
//   st modes: every cell holds SENT; each warp stores registers naming (warp, thread, register, half) with the tested
//             store; every cell is read back and decoded into the register half that landed there.
//   cp modes: shared memory word at byte offset o from the dynamic base holds o; one copy at lane 0, column CP_COL with a
//             no-swizzle K-major descriptor; every cell is read back and mapped to its source offset.
//
// Warp w's taddr: lane 32w + (16 if the shape has 16 lanes and w is odd), column A (warps 0, 1) or B (warps 2, 3).
// The reading under test is CUTLASS's copy atoms (pred() below); PASS only if every register half and every cell matches.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <chrono>
#include <string>
#include <thread>
#include <vector>
#include <unistd.h>
#include <cuda_runtime.h>

#define NCOLS 512u
#define SENT_ST 0x3C3C1E1Eu      // st modes' preset: both halves have bit 15 clear, so no half decodes as a register's
#define SENT_CP 0xDEADBEEFu      // cp modes' preset: >= 2^20, so never a shared-memory label
#define WAIT_NS 2000000000ull    // the cp modes' mbarrier wait gives up after 2 s (globaltimer)
#define HOST_WAIT_S 20           // the host abandons a launch after 20 s
#define MAXR 128                 // registers per thread at most (Table 59, S:41762-41838)

// ---------------------------------------------------------------- the tested instructions
// Register lists "%0,...,%(N-1)" and operand lists for N = 1, 2, ..., 128.
#define RG0 "%0,%1,%2,%3,%4,%5,%6,%7"
#define RG1 "%8,%9,%10,%11,%12,%13,%14,%15"
#define RG2 "%16,%17,%18,%19,%20,%21,%22,%23"
#define RG3 "%24,%25,%26,%27,%28,%29,%30,%31"
#define RG4 "%32,%33,%34,%35,%36,%37,%38,%39"
#define RG5 "%40,%41,%42,%43,%44,%45,%46,%47"
#define RG6 "%48,%49,%50,%51,%52,%53,%54,%55"
#define RG7 "%56,%57,%58,%59,%60,%61,%62,%63"
#define RG8 "%64,%65,%66,%67,%68,%69,%70,%71"
#define RG9 "%72,%73,%74,%75,%76,%77,%78,%79"
#define RG10 "%80,%81,%82,%83,%84,%85,%86,%87"
#define RG11 "%88,%89,%90,%91,%92,%93,%94,%95"
#define RG12 "%96,%97,%98,%99,%100,%101,%102,%103"
#define RG13 "%104,%105,%106,%107,%108,%109,%110,%111"
#define RG14 "%112,%113,%114,%115,%116,%117,%118,%119"
#define RG15 "%120,%121,%122,%123,%124,%125,%126,%127"
#define RL1 "%0"
#define RL2 "%0,%1"
#define RL4 "%0,%1,%2,%3"
#define RL8 RG0
#define RL16 RG0 "," RG1
#define RL32 RL16 "," RG2 "," RG3
#define RL64 RL32 "," RG4 "," RG5 "," RG6 "," RG7
#define RL128 RL64 "," RG8 "," RG9 "," RG10 "," RG11 "," RG12 "," RG13 "," RG14 "," RG15
#define RO1(b) "=r"(r[b])
#define RO2(b) RO1(b), RO1(b + 1)
#define RO4(b) RO2(b), RO2(b + 2)
#define RO8(b) RO4(b), RO4(b + 4)
#define RO16(b) RO8(b), RO8(b + 8)
#define RO32(b) RO16(b), RO16(b + 16)
#define RO64(b) RO32(b), RO32(b + 32)
#define RO128(b) RO64(b), RO64(b + 64)
#define RI1(b) "r"(r[b])
#define RI2(b) RI1(b), RI1(b + 1)
#define RI4(b) RI2(b), RI2(b + 2)
#define RI8(b) RI4(b), RI4(b + 4)
#define RI16(b) RI8(b), RI8(b + 8)
#define RI32(b) RI16(b), RI16(b + 16)
#define RI64(b) RI32(b), RI32(b + 32)
#define RI128(b) RI64(b), RI64(b + 64)
#define PKS_ld_np ""
#define PKS_ld_pk ".pack::16b"
#define PKS_st_np ""
#define PKS_st_pk ".unpack::16b"

enum Shape { SH_32x32b, SH_16x64b, SH_16x128b, SH_16x256b, SH_16x32bx2 };

// One struct per tested instruction: kind (ld/st), shape, .num, register count N (Table 59), pack, immHalfSplitoff.
#define DEFOP(K, SH, NUM, N, PK, SPLIT)                                                                            \
  struct K##_##SH##_##NUM##_##PK##_s##SPLIT {                                                                      \
    static constexpr bool ld = sizeof(#K) == 3 && #K[0] == 'l';                                                    \
    static constexpr Shape shape = SH_##SH;                                                                        \
    static constexpr int n = N, split = SPLIT;                                                                     \
    static constexpr bool pack = sizeof(#PK) == 3 && #PK[0] == 'p';                                               \
    __device__ __forceinline__ static void run(uint32_t a, uint32_t* r) {                                         \
      if constexpr (ld && SPLIT == 0)                                                                              \
        asm volatile("tcgen05.ld.sync.aligned." #SH "." #NUM PKS_ld_##PK ".b32 {" RL##N "}, [%" #N "];"             \
                     : RO##N(0) : "r"(a) : "memory");                                                               \
      else if constexpr (ld)                                                                                       \
        asm volatile("tcgen05.ld.sync.aligned." #SH "." #NUM PKS_ld_##PK ".b32 {" RL##N "}, [%" #N "], " #SPLIT ";" \
                     : RO##N(0) : "r"(a) : "memory");                                                               \
      else if constexpr (SPLIT == 0)                                                                               \
        asm volatile("tcgen05.st.sync.aligned." #SH "." #NUM PKS_st_##PK ".b32 [%" #N "], {" RL##N "};"             \
                     :: RI##N(0), "r"(a) : "memory");                                                               \
      else                                                                                                         \
        asm volatile("tcgen05.st.sync.aligned." #SH "." #NUM PKS_st_##PK ".b32 [%" #N "], " #SPLIT ", {" RL##N "};" \
                     :: RI##N(0), "r"(a) : "memory");                                                               \
    }                                                                                                              \
  };

// The combinations: .x1, .x2, .x4, .x8 and the largest .num with at most 128 registers (Table 59), each without and
// with pack/unpack; .16x32bx2 at immHalfSplitoff = W (CUTLASS's, copy_sm100.hpp) and 2W, W the columns one half spans
// (.num, doubled under pack); 2W does not fit 512 columns for packed .x128, so that one has W only.
#define NUMS_1(X, K, SH, PK) X(K, SH, x1, 1, PK, 0) X(K, SH, x2, 2, PK, 0) X(K, SH, x4, 4, PK, 0) X(K, SH, x8, 8, PK, 0) \
  X(K, SH, x128, 128, PK, 0)
#define NUMS_2(X, K, SH, PK) X(K, SH, x1, 2, PK, 0) X(K, SH, x2, 4, PK, 0) X(K, SH, x4, 8, PK, 0) X(K, SH, x8, 16, PK, 0) \
  X(K, SH, x64, 128, PK, 0)
#define NUMS_4(X, K, SH, PK) X(K, SH, x1, 4, PK, 0) X(K, SH, x2, 8, PK, 0) X(K, SH, x4, 16, PK, 0) X(K, SH, x8, 32, PK, 0) \
  X(K, SH, x32, 128, PK, 0)
#define SPLITS(X, K)                                                                                                    \
  X(K, 16x32bx2, x1, 1, np, 1) X(K, 16x32bx2, x1, 1, np, 2) X(K, 16x32bx2, x2, 2, np, 2) X(K, 16x32bx2, x2, 2, np, 4)   \
  X(K, 16x32bx2, x4, 4, np, 4) X(K, 16x32bx2, x4, 4, np, 8) X(K, 16x32bx2, x8, 8, np, 8) X(K, 16x32bx2, x8, 8, np, 16) \
  X(K, 16x32bx2, x128, 128, np, 128) X(K, 16x32bx2, x128, 128, np, 256)                                                \
  X(K, 16x32bx2, x1, 1, pk, 2) X(K, 16x32bx2, x1, 1, pk, 4) X(K, 16x32bx2, x2, 2, pk, 4) X(K, 16x32bx2, x2, 2, pk, 8)   \
  X(K, 16x32bx2, x4, 4, pk, 8) X(K, 16x32bx2, x4, 4, pk, 16) X(K, 16x32bx2, x8, 8, pk, 16)                             \
  X(K, 16x32bx2, x8, 8, pk, 32) X(K, 16x32bx2, x128, 128, pk, 256)
#define KIND(X, K)                                                                                    \
  NUMS_1(X, K, 32x32b, np) NUMS_1(X, K, 32x32b, pk) NUMS_1(X, K, 16x64b, np) NUMS_1(X, K, 16x64b, pk) \
  NUMS_2(X, K, 16x128b, np) NUMS_2(X, K, 16x128b, pk) NUMS_4(X, K, 16x256b, np) NUMS_4(X, K, 16x256b, pk) SPLITS(X, K)
#define OPS(X) KIND(X, ld) KIND(X, st)

OPS(DEFOP)

// ---------------------------------------------------------------- device
__device__ __forceinline__ uint64_t gtime() {
  uint64_t t; asm volatile("mov.u64 %0, %%globaltimer;" : "=l"(t)); return t;
}
__device__ __forceinline__ void tc_sync() {
  asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
  __syncthreads();
  asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
}
__device__ __forceinline__ uint32_t tc_alloc(uint32_t* slot) {
  if (threadIdx.x / 32 == 0) {
    asm volatile("tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [%0], %1;"
                 :: "r"((uint32_t)__cvta_generic_to_shared(slot)), "n"(NCOLS) : "memory");
    asm volatile("tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;" ::: "memory");
  }
  tc_sync();
  return *slot;
}
__device__ __forceinline__ void tc_dealloc(uint32_t base) {
  tc_sync();
  if (threadIdx.x / 32 == 0)
    asm volatile("tcgen05.dealloc.cta_group::1.sync.aligned.b32 %0, %1;" :: "r"(base), "n"(NCOLS) : "memory");
}
// The frame: .32x32b.x16 at the warp's quarter, thread l at lane 32w + l, register j at column c0 + j. Its .num is
// none of the tested ones, so every tested instruction is its own SASS instruction (run.sh checks each kernel's).
#define FR 16
__device__ __forceinline__ void stf(uint32_t a, const uint32_t* r) {
  asm volatile("tcgen05.st.sync.aligned.32x32b.x16.b32 [%16], {" RL16 "};" :: RI16(0), "r"(a) : "memory");
}
__device__ __forceinline__ void ldf(uint32_t a, uint32_t* r) {
  asm volatile("tcgen05.ld.sync.aligned.32x32b.x16.b32 {" RL16 "}, [%16];" : RO16(0) : "r"(a) : "memory");
  asm volatile("tcgen05.wait::ld.sync.aligned;" ::: "memory");
}
__host__ __device__ __forceinline__ uint32_t lab(uint32_t L, uint32_t C) {   // the ld modes' cell label
  const uint32_t x = (L << 9) | C; return x | ((x ^ 0xA5A5u) << 16);
}
__host__ __device__ __forceinline__ uint32_t enc(uint32_t w, uint32_t l, uint32_t j, uint32_t h) {   // st modes' half
  return 0x8000u | (h << 14) | (w << 12) | (l << 7) | j;
}

enum { I_BASE = 0, I_DONE, I_TIMEOUT, I_LABELBAD, I_S, I_DYN };

// ld and st modes. out: ld, out[thread * MAXR + j] = register j; st, out[lane * NCOLS + column] = the cell read back.
template <class OP>
__global__ void __launch_bounds__(128) shk(uint32_t A, uint32_t B, uint32_t* out, uint32_t* info) {
  __shared__ uint32_t slot;
  const uint32_t tid = threadIdx.x, w = tid / 32, l = tid % 32;
  const uint32_t base = tc_alloc(&slot);
  if (tid == 0) info[I_BASE] = base;
  const uint32_t quarter = base + ((32u * w) << 16);
  uint32_t v[FR];
  for (uint32_t c0 = 0; c0 < NCOLS; c0 += FR) {   // preset every cell of the warp's lanes
    for (int j = 0; j < FR; ++j) v[j] = OP::ld ? lab(32 * w + l, c0 + j) : SENT_ST;
    stf(quarter + c0, v);
  }
  asm volatile("tcgen05.wait::st.sync.aligned;" ::: "memory");
  tc_sync();
  const uint32_t loff = OP::shape == SH_32x32b ? 0u : 16u * (w % 2);
  const uint32_t taddr = base + ((32u * w + loff) << 16) + (w < 2 ? A : B);
  uint32_t r[MAXR];
  if constexpr (OP::ld) {
    OP::run(taddr, r);
    asm volatile("tcgen05.wait::ld.sync.aligned;" ::: "memory");
#pragma unroll
    for (int j = 0; j < OP::n; ++j) out[tid * MAXR + j] = r[j];
  } else {
#pragma unroll
    for (int j = 0; j < OP::n; ++j) r[j] = enc(w, l, j, 0) | (enc(w, l, j, 1) << 16);
    OP::run(taddr, r);
    asm volatile("tcgen05.wait::st.sync.aligned;" ::: "memory");
    tc_sync();
    for (uint32_t c0 = 0; c0 < NCOLS; c0 += FR) {
      ldf(quarter + c0, v);
      for (int j = 0; j < FR; ++j) out[(32 * w + l) * NCOLS + c0 + j] = v[j];
    }
  }
  tc_dealloc(base);
  if (tid == 0) info[I_DONE] = 1;
}

// cp modes. The copies under test and the model's controls; all .cta_group::1 (one CTA).
enum CpShape { CP_4x256b, CP_64x128b_02_13, CP_64x128b_01_23, CP_128x128b, CP_128x256b };
#define CP_COL 40u            // the copy's column (lane 0)
#define CP_SOFF 4096u         // the source window's offset from the 1024-aligned dynamic shared base
#define CP_LBO 128u           // no-swizzle K-major: LBO the byte step between 16-byte column groups,
#define CP_SBO 256u           // SBO between 8-row groups (S:39614-39620; Lachesis/Model/Step.lean Desc.address)
#define CP_DESC_HI ((1ull << 46) | ((uint64_t)(CP_SBO >> 4) << 32) | ((uint64_t)(CP_LBO >> 4) << 16))

template <int SH>
__global__ void __launch_bounds__(128) cpk(uint32_t dyn, uint32_t* out, uint32_t* info) {
  extern __shared__ __align__(16) uint32_t dsm[];
  __shared__ __align__(8) uint64_t bar;
  __shared__ uint32_t slot;
  const uint32_t tid = threadIdx.x, w = tid / 32, l = tid % 32;
  const uint32_t lo = (uint32_t)__cvta_generic_to_shared(dsm);
  const uint32_t S = ((lo + 1023u) & ~1023u) + CP_SOFF;
  const uint32_t barA = (uint32_t)__cvta_generic_to_shared(&bar);
  for (uint32_t i = tid; i < dyn / 4; i += 128) dsm[i] = 4u * i;   // label: byte offset from the dynamic base
  asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
  if (tid == 0) {
    info[I_S] = S - lo; info[I_DYN] = dyn;
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(barA) : "memory");
    asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  }
  const uint32_t base = tc_alloc(&slot);
  if (tid == 0) info[I_BASE] = base;
  const uint32_t quarter = base + ((32u * w) << 16);
  uint32_t v[FR];
  for (int j = 0; j < FR; ++j) v[j] = SENT_CP;
  for (uint32_t c0 = 0; c0 < NCOLS; c0 += FR) stf(quarter + c0, v);
  asm volatile("tcgen05.wait::st.sync.aligned;" ::: "memory");
  tc_sync();
  if (tid == 0) {
    const uint64_t desc = CP_DESC_HI | (uint64_t)((S >> 4) & 0x3FFFu);   // matrix-descriptor-encode(S)
    const uint32_t ta = base + CP_COL;
    if constexpr (SH == CP_4x256b)
      asm volatile("tcgen05.cp.cta_group::1.4x256b [%0], %1;" :: "r"(ta), "l"(desc) : "memory");
    else if constexpr (SH == CP_64x128b_02_13)
      asm volatile("tcgen05.cp.cta_group::1.64x128b.warpx2::02_13 [%0], %1;" :: "r"(ta), "l"(desc) : "memory");
    else if constexpr (SH == CP_64x128b_01_23)
      asm volatile("tcgen05.cp.cta_group::1.64x128b.warpx2::01_23 [%0], %1;" :: "r"(ta), "l"(desc) : "memory");
    else if constexpr (SH == CP_128x128b)
      asm volatile("tcgen05.cp.cta_group::1.128x128b [%0], %1;" :: "r"(ta), "l"(desc) : "memory");
    else
      asm volatile("tcgen05.cp.cta_group::1.128x256b [%0], %1;" :: "r"(ta), "l"(desc) : "memory");
    asm volatile("tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [%0];" :: "r"(barA) : "memory");
  }
  __syncwarp();
  uint32_t done = 0;
  const uint64_t t0 = gtime();
  while (!done) {
    asm volatile("{ .reg .pred p; mbarrier.try_wait.parity.shared::cta.b64 p, [%1], %2; selp.u32 %0, 1, 0, p; }"
                 : "=r"(done) : "r"(barA), "r"(0u) : "memory");
    if (!done && gtime() - t0 > WAIT_NS) break;
  }
  if (!done) atomicAdd(&info[I_TIMEOUT], 1u);
  tc_sync();
  for (uint32_t c0 = 0; c0 < NCOLS; c0 += FR) {
    ldf(quarter + c0, v);
    for (int j = 0; j < FR; ++j) out[(32 * w + l) * NCOLS + c0 + j] = v[j];
  }
  uint32_t bad = 0;
  for (uint32_t i = tid; i < dyn / 4; i += 128) bad += dsm[i] != 4u * i;
  if (bad) atomicAdd(&info[I_LABELBAD], bad);
  tc_dealloc(base);
  if (tid == 0) info[I_DONE] = 1;
}

// ---------------------------------------------------------------- host
static const char* g_mode = "setup";
#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) {                                      \
    printf("CUDA_ERROR %s: %s (line %d)\nVERDICT %s FAIL cuda\n", #x, cudaGetErrorString(e_), __LINE__, g_mode); \
    fflush(stdout); _exit(1); } } while (0)

struct Mode {
  std::string name;
  int kind;                 // 0 ld, 1 st, 2 cp
  Shape shape; int num, n, split; bool pack;
  int cp;                   // CpShape for cp modes
  const void* fn;
};

template <class OP>
static Mode mkmode(const char* k, const char* sh, const char* num) {
  std::string name = std::string(k) + "-" + sh + "-" + num;
  if (OP::pack) name += OP::ld ? "-pack" : "-unpack";
  if (OP::split) name += "-s" + std::to_string(OP::split);
  return Mode{name, OP::ld ? 0 : 1, OP::shape, atoi(num + 1), OP::n, OP::split, OP::pack, -1, (const void*)shk<OP>};
}
static std::vector<Mode> all_modes() {
  std::vector<Mode> ms;
#define MKMODE(K, SH, NUM, N, PK, SPLIT) ms.push_back(mkmode<K##_##SH##_##NUM##_##PK##_s##SPLIT>(#K, #SH, #NUM));
  OPS(MKMODE)
  const char* cpn[] = {"cp-4x256b", "cp-64x128b-02_13", "cp-64x128b-01_23", "cp-128x128b", "cp-128x256b"};
  const void* cpf[] = {(const void*)cpk<0>, (const void*)cpk<1>, (const void*)cpk<2>, (const void*)cpk<3>, (const void*)cpk<4>};
  for (int i = 0; i < 5; ++i) ms.push_back(Mode{cpn[i], 2, SH_32x32b, 0, 0, 0, false, i, cpf[i]});
  return ms;
}

// The columns a warp's access spans from its taddr, and the two column bases: A = 40 (warps 0, 1) and B (warps 2, 3), the
// last multiple of 8 the access fits below 512 at; an access spanning all 512 columns starts at 0.
static int span(const Mode& m) {
  const int w = m.pack ? 2 : 1;
  if (m.shape == SH_16x32bx2) return m.split + m.num * w;
  const int per[] = {1, 2, 4, 8};
  return per[m.shape] * m.num * w;
}
static int colB(const Mode& m) { return ((int)NCOLS - span(m)) & ~7; }
static int colA(const Mode& m) { return 40 + span(m) <= (int)NCOLS ? 40 : colB(m); }
static int loff(const Mode& m, int w) { return m.shape == SH_32x32b ? 0 : 16 * (w % 2); }
static int cbase(const Mode& m, int w) { return w < 2 ? colA(m) : colB(m); }

// A register half's place: Tensor Memory lane and column relative to the warp's taddr, and the cell's half.
struct Loc { int row, col, half; };
static bool same(Loc a, Loc b) { return a.row == b.row && a.col == b.col && a.half == b.half; }

// The reading under test: CUTLASS's copy atoms, cutlass-cb424739 include/cute/atom/copy_traits_sm100.hpp. Each
// Copy_Traits<SM100_TMEM_LOAD_*> DstLayout maps (thread l, value bit v) to a bit b of the atom's row-major (16 or 32
// lanes) x (row bits) block, ValID maps b to Tensor Memory: lane b / rowbits, column (b % rowbits) / 32; register j holds
// value bits 32j..32j+31; the STORE traits reuse the LOAD layouts (SrcLayout = LOAD's DstLayout, line 1738).
//   .32x32b  (32dp32b1x, line 1458, DstLayout (32,32):(32,1)):                  lane l,                    column j
//   .16x64b  (16dp64b1x/2x, lines 914, 948, ((2,2,8),(32,2)):((8R,32,R),(1,64))): lane l/4 + 8(l%2),          column (l/2)%2 + 2j
//   .16x128b (16dp128b1x/2x, lines 676, 710, ((4,8),(32,2,2)):((32,R),(1,8R,128))): lane l/4 + 8(j%2),         column l%4 + 4(j/2)
//   .16x256b (16dp256b1x/2x, lines 467, 506, ((4,8),(64,2,2)):((64,R),(1,8R,256))): lane l/4 + 8((j/2)%2),     column 2(l%4) + j%2 + 8(j/4)
//   .16x32bx2 (16dp32b1x/2x, lines 1186, 1220, ((16,2),32n):((R,32n),1)): lane l%16, column j in half l/16, which
//            CUTLASS places at immHalfSplitoff = n (2n packed; copy_sm100.hpp lines 2662-2738), so half b at b*split.
// (R the atom's row bits.) Packed (the _16b atoms, e.g. line 489): ValID ((16,R/16),16):((1,32),DP_b), so 16-bit
// chunk k of a row is the low half of column k: register half h of logical column c is the low half of column 2c + h.
static Loc pred(const Mode& m, int l, int j, int h) {
  if (m.shape == SH_16x32bx2) {
    const int c = (l / 16) * m.split + (m.pack ? 2 * j + h : j);
    return Loc{l % 16, c, m.pack ? 0 : h};
  }
  int row = 0, c = 0;
  switch (m.shape) {
    case SH_32x32b:  row = l;                       c = j; break;
    case SH_16x64b:  row = l / 4 + 8 * (l % 2);     c = (l / 2) % 2 + 2 * j; break;
    case SH_16x128b: row = l / 4 + 8 * (j % 2);     c = l % 4 + 4 * (j / 2); break;
    case SH_16x256b: row = l / 4 + 8 * ((j / 2) % 2); c = 2 * (l % 4) + j % 2 + 8 * (j / 4); break;
    default: break;
  }
  return m.pack ? Loc{row, 2 * c + h, 0} : Loc{row, c, h};
}
// Alternatives the run must separate from the reading: packed, the pack that does not widen (register half h is half h
// of logical column c's cell); unpacked, a different thread order per shape. None for unpacked .32x32b, the frame.
static const char* alt_name(const Mode& m) {
  if (m.pack) return "pack without widening: register half h at half h of column c";
  switch (m.shape) {
    case SH_16x64b:   return "lane l/2, column l%2 + 2j";
    case SH_16x128b:  return "lane l/2, column 2(l%2) + j%2 + 4(j/2)";
    case SH_16x256b:  return "lane l/4 + 8(j%2), column 2(l%4) + (j/2)%2 + 8(j/4)";
    case SH_16x32bx2: return "lane l/2, half l%2";
    default:          return nullptr;
  }
}
static Loc alt(const Mode& m, int l, int j, int h) {
  if (m.pack) {
    if (m.shape == SH_16x32bx2) return Loc{l % 16, (l / 16) * m.split + j, h};
    Mode u = m; u.pack = false; return pred(u, l, j, h);
  }
  switch (m.shape) {
    case SH_16x64b:   return Loc{l / 2, l % 2 + 2 * j, h};
    case SH_16x128b:  return Loc{l / 2, 2 * (l % 2) + j % 2 + 4 * (j / 2), h};
    case SH_16x256b:  return Loc{l / 4 + 8 * (j % 2), 2 * (l % 4) + (j / 2) % 2 + 8 * (j / 4), h};
    case SH_16x32bx2: return Loc{l / 2, (l % 2) * m.split + j, h};
    default:          return pred(m, l, j, h);
  }
}

#define NONE Loc{-1000, -1000, -1}
#define MULTI Loc{-2000, -2000, -2}
typedef std::vector<Loc> Map;   // index ((w * 32 + l) * MAXR + j) * 2 + h
static size_t ix(int w, int l, int j, int h) { return (((size_t)w * 32 + l) * MAXR + j) * 2 + h; }

static void entry(char* s, Loc a) {
  if (a.half == -1) sprintf(s, " -");
  else if (a.half == -2) sprintf(s, " *");
  else sprintf(s, " %d.%d%s", a.row, a.col, a.half ? "h" : "");
}
// The measured map, register by register: for each thread l of warp w, where register j's low half (h0) came from or
// went (row.col relative to the warp's taddr, "h" for a cell's high half, "-" nowhere, "*" several places); the high
// half (h1) as one summary when every thread's sits in the same cell's high half or the next column's low half.
static void print_map(const Mode& m, const Map& M) {
  for (int w = 0; w < 4; ++w) {
    bool eq = w > 0;
    for (int l = 0; eq && l < 32; ++l)
      for (int j = 0; eq && j < m.n; ++j)
        for (int h = 0; h < 2; ++h) eq = eq && same(M[ix(w, l, j, h)], M[ix(0, l, j, h)]);
    if (eq) { printf("MAP w%d = w0\n", w); continue; }
    for (int j = 0; j < m.n; ++j) {
      std::string line = "MAP w" + std::to_string(w) + " r" + std::to_string(j) + " h0:";
      char e[48];
      bool cellhi = true, nextlo = true;
      for (int l = 0; l < 32; ++l) {
        const Loc a = M[ix(w, l, j, 0)], b = M[ix(w, l, j, 1)];
        entry(e, a); line += e;
        cellhi = cellhi && a.half == 0 && same(b, Loc{a.row, a.col, 1});
        nextlo = nextlo && a.half == 0 && same(b, Loc{a.row, a.col + 1, 0});
      }
      if (cellhi) line += " | h1: same cell, high half";
      else if (nextlo) line += " | h1: next column, low half";
      else { line += " | h1:"; for (int l = 0; l < 32; ++l) { entry(e, M[ix(w, l, j, 1)]); line += e; } }
      printf("%s\n", line.c_str());
    }
  }
}

// Compare the measured map with a reading: register halves placed differently.
static uint32_t differ(const Mode& m, const Map& M, Loc (*rd)(const Mode&, int, int, int), bool show) {
  uint32_t d = 0;
  for (int w = 0; w < 4; ++w)
    for (int l = 0; l < 32; ++l)
      for (int j = 0; j < m.n; ++j)
        for (int h = 0; h < 2; ++h) {
          const Loc p = rd(m, l, j, h), g = M[ix(w, l, j, h)];
          if (same(p, g)) continue;
          if (show && d < 16) {
            char a[48], b[48]; entry(a, g); entry(b, p);
            printf("DIFF w%d l%d r%d h%d: measured%s pred%s\n", w, l, j, h, a, b);
          }
          ++d;
        }
  return d;
}

static void verdict(const Mode& m, const std::vector<const char*>& why) {
  if (why.empty()) printf("VERDICT %s PASS\n", m.name.c_str());
  else { printf("VERDICT %s FAIL", m.name.c_str()); for (const char* w : why) printf(" [%s]", w); printf("\n"); }
  fflush(stdout);
}
static void head(const Mode& m, const uint32_t* info, std::vector<const char*>& why) {
  printf("MODE %s registers %d span %d columns; taddr w0 lane +%d col %d, w1 lane +%d col %d, w2 lane +%d col %d, "
         "w3 lane +%d col %d (lane relative to 32w)\n", m.name.c_str(), m.n, span(m), loff(m, 0), cbase(m, 0),
         loff(m, 1), cbase(m, 1), loff(m, 2), cbase(m, 2), loff(m, 3), cbase(m, 3));
  printf("INFO tmem base 0x%08x done %u\n", info[I_BASE], info[I_DONE]);
  if (info[I_BASE] != 0) why.push_back("tmem base not lane 0 column 0");
  if (info[I_DONE] != 1) why.push_back("kernel did not finish");
}
static void tail(const Mode& m, const Map& M, uint32_t d, std::vector<const char*>& why) {
  const uint32_t halves = 4 * 32 * m.n * 2;
  printf("PRED CUTLASS: %u of %u register halves differ\n", d, halves);
  if (d) why.push_back("register halves differ from the reading");
  if (const char* an = alt_name(m)) {
    const uint32_t a = differ(m, M, alt, false);
    printf("ALT %s: %u of %u register halves differ (%s)\n", an, a, halves, a ? "separated" : "NOT separated");
  }
  print_map(m, M);
}

static bool judge_ld(const Mode& m, const std::vector<uint32_t>& raw, const uint32_t* info) {
  std::vector<const char*> why;
  head(m, info, why);
  Map M(4 * 32 * MAXR * 2, NONE);
  uint32_t bad = 0;
  for (int w = 0; w < 4; ++w)
    for (int l = 0; l < 32; ++l)
      for (int j = 0; j < m.n; ++j)
        for (int h = 0; h < 2; ++h) {
          const uint32_t v = (raw[(32 * w + l) * MAXR + j] >> (16 * h)) & 0xFFFFu, u = v ^ 0xA5A5u;
          // a half names its cell as the low half (L<<9 | C) or the high half (that ^ 0xA5A5); the two readings put
          // L in quarters differing by 2 (bit 6 of L flips), so at most one lies in the warp's own lanes
          int L = -1, C = 0, ch = 0;
          if ((int)(v >> 14) == w) { L = v >> 9; C = v & 511; ch = 0; }
          else if ((int)(u >> 14) == w) { L = u >> 9; C = u & 511; ch = 1; }
          if (L < 0) { if (bad++ < 8) printf("UNDECODED w%d l%d r%d h%d: 0x%04x\n", w, l, j, h, v); continue; }
          M[ix(w, l, j, h)] = Loc{L - 32 * w - loff(m, w), C - cbase(m, w), ch};
        }
  if (bad) why.push_back("register halves outside the warp's labelled lanes");
  printf("INFO undecoded register halves %u\n", bad);
  tail(m, M, differ(m, M, pred, true), why);
  verdict(m, why);
  return why.empty();
}

static bool judge_st(const Mode& m, const std::vector<uint32_t>& raw, const uint32_t* info) {
  std::vector<const char*> why;
  head(m, info, why);
  // the reading's image: every cell half SENT_ST's, the reading's register half, or (packed: the other half of a
  // cell a register half reaches) unjudged, -1
  const size_t cells = 128 * NCOLS;
  std::vector<int64_t> exp(cells * 2);
  for (size_t i = 0; i < cells * 2; ++i) exp[i] = (SENT_ST >> (16 * (i % 2))) & 0xFFFFu;
  std::vector<char> hit(cells * 2, 0);
  uint32_t outside = 0;
  for (int w = 0; w < 4; ++w)
    for (int l = 0; l < 32; ++l)
      for (int j = 0; j < m.n; ++j)
        for (int h = 0; h < 2; ++h) {
          const Loc p = pred(m, l, j, h);
          const int L = 32 * w + loff(m, w) + p.row, C = cbase(m, w) + p.col;
          if (L < 32 * w || L >= 32 * w + 32 || C < 0 || C >= (int)NCOLS) { ++outside; continue; }
          const size_t c = (size_t)L * NCOLS + C;
          exp[c * 2 + p.half] = enc(w, l, j, h); hit[c * 2 + p.half] = 1;
          if (m.pack && !hit[c * 2 + 1]) exp[c * 2 + 1] = -1;
        }
  if (outside) why.push_back("reading leaves the warp's lanes or the allocation (test fault)");
  Map M(4 * 32 * MAXR * 2, NONE);
  uint32_t mism = 0, foreign = 0, other = 0, kept = 0, cen[4] = {0, 0, 0, 0}, firstother = 0;
  for (size_t c = 0; c < cells; ++c) {
    const int L = (int)(c / NCOLS), C = (int)(c % NCOLS), w = L / 32;
    // unpack: the high half of a cell whose low half a register half reached is classified (kept SENT's half, zero,
    // 0xffff as a sign extension of the low half's set bit 15, other) and decoded as a register half only if other
    const uint32_t lo16 = raw[c] & 0xFFFFu, hi16 = raw[c] >> 16;
    const bool lowreg = (lo16 & 0x8000u) && (int)((lo16 >> 12) & 3) == w && (int)(lo16 & 127) < m.n;
    int k = -1;
    if (m.pack && lowreg) {
      k = hi16 == (SENT_ST >> 16) ? 0 : hi16 == 0 ? 1 : hi16 == 0xFFFFu ? 2 : 3;
      if (k == 3 && !cen[3]) firstother = raw[c];
      cen[k]++;
    }
    for (int ch = 0; ch < 2; ++ch) {
      const uint32_t v = ch ? hi16 : lo16;
      if (exp[c * 2 + ch] >= 0 && v != (uint32_t)exp[c * 2 + ch]) {
        if (mism++ < 16) printf("CELLDIFF lane %d col %d half %d: got 0x%04x reading 0x%04llx\n", L, C, ch, v,
                                (unsigned long long)exp[c * 2 + ch]);
      }
      if (ch == 1 && k >= 0 && k < 3) continue;
      if (v & 0x8000u) {
        const int hh = (v >> 14) & 1, ww = (v >> 12) & 3, l = (v >> 7) & 31, j = v & 127;
        if (ww != w || j >= m.n) { ++foreign; continue; }
        Loc& e = M[ix(w, l, j, hh)];
        const Loc here{L - 32 * w - loff(m, w), C - cbase(m, w), ch};
        e = e.half == -1 ? here : MULTI;
      } else if (v != ((SENT_ST >> (16 * ch)) & 0xFFFFu)) ++other;
    }
    if (raw[c] == SENT_ST) ++kept;
  }
  printf("INFO cells %zu: %u kept SENT, %u halves foreign (another warp's or register index >= %d), %u halves neither "
         "a register's nor SENT's\n", cells, kept, foreign, m.n, other);
  if (m.pack)
    printf("CENSUS unpack: high halves of cells whose low half a register half reached: %u kept SENT's half, %u zero, "
           "%u 0xffff, %u other (first cell 0x%08x)\n", cen[0], cen[1], cen[2], cen[3], firstother);
  printf("INFO cell halves differing from the reading's image: %u\n", mism);
  if (mism) why.push_back("cells differ from the reading");
  if (foreign) why.push_back("foreign halves");
  tail(m, M, differ(m, M, pred, true), why);
  verdict(m, why);
  return why.empty();
}

// cp modes. rows x words of each shape (S:39350-39371: .4x256b 4 lanes of 8 words, .64x128b 64 of 4, .128x128b 128
// of 4, .128x256b 128 of 8). The model's reading (Lachesis/Model/Step.lean, Instr.tcCp's step with CpShape.copies,
// CpShape.words and Desc.address, K-major without swizzling) is given for the .128x* controls only: row r at lane r,
// word k at column CP_COL + k, from S + SBO*(r/8) + 16*(r%8) + LBO*(k/4) + 4*(k%4).
static const int CP_ROWS[] = {4, 64, 64, 128, 128}, CP_WORDS[] = {8, 4, 4, 4, 8};
static uint32_t canon(uint32_t r, uint32_t k) { return CP_SBO * (r / 8) + 16 * (r % 8) + CP_LBO * (k / 4) + 4 * (k % 4); }

// The map, one line per run of lanes: each lane's runs of columns holding consecutive source words, their source
// offset relative to S moving by a constant step per lane; lanes with no run hold SENT throughout.
struct Seg { uint32_t c0, len; int kind; int64_t off; uint32_t raw; };   // kind 0 label, 1 other
static void print_cp_map(const std::vector<uint32_t>& raw, uint32_t S, uint32_t dyn) {
  std::vector<std::vector<Seg>> lanes(128);
  for (uint32_t L = 0; L < 128; ++L)
    for (uint32_t col = 0; col < NCOLS; ++col) {
      const uint32_t v = raw[L * NCOLS + col];
      if (v == SENT_CP) continue;
      const int k = (v % 4 == 0 && v < dyn) ? 0 : 1;
      std::vector<Seg>& s = lanes[L];
      const int64_t off = (int64_t)v - (int64_t)S;
      if (k == 0 && !s.empty() && s.back().kind == 0 && s.back().c0 + s.back().len == col &&
          s.back().off + 4 * (int64_t)s.back().len == off) { s.back().len++; continue; }
      s.push_back(Seg{col, 1, k, off, v});
    }
  uint32_t L0 = 0;
  while (L0 < 128) {
    const std::vector<Seg>& a = lanes[L0];
    std::vector<int64_t> step(a.size(), 0);
    uint32_t L1 = L0;
    while (L1 + 1 < 128) {
      const std::vector<Seg>& p = lanes[L1];
      const std::vector<Seg>& n = lanes[L1 + 1];
      bool ok = n.size() == a.size();
      for (size_t i = 0; ok && i < a.size(); ++i) {
        ok = n[i].c0 == a[i].c0 && n[i].len == a[i].len && n[i].kind == a[i].kind && (a[i].kind == 0 || n[i].raw == a[i].raw);
        if (ok && a[i].kind == 0) {
          const int64_t d = n[i].off - p[i].off;
          if (L1 == L0) step[i] = d; else ok = d == step[i];
        }
      }
      if (!ok) break;
      ++L1;
    }
    printf("MAP lanes %3u-%3u:", L0, L1);
    if (a.empty()) printf(" SENT");
    for (size_t i = 0; i < a.size(); ++i) {
      if (a[i].kind == 0)
        printf(" cols %u-%u <- S%+lld%+lld*(lane-%u)", a[i].c0, a[i].c0 + a[i].len - 1, (long long)a[i].off,
               (long long)step[i], L0);
      else printf(" col %u <- other 0x%08x", a[i].c0, a[i].raw);
    }
    printf("\n");
    L0 = L1 + 1;
  }
}

static bool judge_cp(const Mode& m, const std::vector<uint32_t>& raw, const uint32_t* info) {
  std::vector<const char*> why;
  const uint32_t S = info[I_S], dyn = info[I_DYN], rows = CP_ROWS[m.cp], words = CP_WORDS[m.cp];
  const bool control = m.cp >= CP_128x128b;
  printf("MODE %s column %u, descriptor start S = dynamic base + 0x%x, LBO %u, SBO %u, no swizzle; %u rows x %u words\n",
         m.name.c_str(), CP_COL, S, CP_LBO, CP_SBO, rows, words);
  printf("INFO tmem base 0x%08x done %u wait timeouts %u labels moved %u labelled bytes %u\n", info[I_BASE],
         info[I_DONE], info[I_TIMEOUT], info[I_LABELBAD], dyn);
  if (info[I_BASE] != 0) why.push_back("tmem base not lane 0 column 0");
  if (info[I_DONE] != 1) why.push_back("kernel did not finish");
  if (info[I_TIMEOUT]) why.push_back("wait timed out");
  if (info[I_LABELBAD]) why.push_back("shared labels changed");
  if (S + canon(rows - 1, words - 1) + 4 > dyn) why.push_back("source window outside the labelled range");
  uint32_t lab = 0, other = 0, sent = 0, incanon = 0, mism = 0;
  std::vector<char> seen(dyn / 4, 0), canonical(dyn / 4, 0);
  for (uint32_t r = 0; r < rows; ++r)
    for (uint32_t k = 0; k < words; ++k) canonical[(S + canon(r, k)) / 4] = 1;
  for (uint32_t L = 0; L < 128; ++L)
    for (uint32_t c = 0; c < NCOLS; ++c) {
      const uint32_t v = raw[L * NCOLS + c];
      if (v == SENT_CP) ++sent;
      else if (v % 4 == 0 && v < dyn) { ++lab; seen[v / 4] = 1; incanon += canonical[v / 4]; }
      else ++other;
      if (control) {
        const bool in = L < rows && c >= CP_COL && c < CP_COL + words;
        const uint32_t e = in ? S + canon(L, c - CP_COL) : SENT_CP;
        if (v != e && mism++ < 16)
          printf("CELLDIFF lane %u col %u: got 0x%08x model 0x%08x\n", L, c, v, e);
      }
    }
  uint32_t distinct = 0, dcanon = 0;
  for (uint32_t i = 0; i < dyn / 4; ++i) { distinct += seen[i]; dcanon += seen[i] && canonical[i]; }
  printf("INFO cells: %u labelled (%u from the canonical window), %u other, %u SENT; distinct source words %u "
         "(%u of the canonical window's %u)\n", lab, incanon, other, sent, distinct, dcanon, rows * words);
  if (other) why.push_back("cells neither a label nor SENT");
  if (control) {
    printf("PRED model: %u of %u cells differ\n", mism, 128 * NCOLS);
    if (mism) why.push_back("cells differ from the model's reading");
  } else if (distinct != rows * words) why.push_back("distinct source words differ from the shape's rows x words");
  printf("MAP (source offsets relative to S; step per lane):\n");
  print_cp_map(raw, S, dyn);
  verdict(m, why);
  return why.empty();
}

static bool run_mode(const Mode& m, uint32_t* d_out, uint32_t* d_info, uint32_t cpdyn) {
  g_mode = m.name.c_str();
  const size_t words = 128 * NCOLS;   // >= 128 threads x MAXR registers
  CK(cudaMemset(d_out, 0, words * sizeof(uint32_t)));
  CK(cudaMemset(d_info, 0, 16 * sizeof(uint32_t)));
  if (m.kind == 2) {
    void* args[] = {&cpdyn, &d_out, &d_info};
    CK(cudaLaunchKernel(m.fn, dim3(1), dim3(128), args, cpdyn, 0));
  } else {
    uint32_t A = colA(m), B = colB(m);
    void* args[] = {&A, &B, &d_out, &d_info};
    CK(cudaLaunchKernel(m.fn, dim3(1), dim3(128), args, 0, 0));
  }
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
    std::this_thread::sleep_for(std::chrono::milliseconds(1));
  }
  std::vector<uint32_t> raw(words);
  uint32_t info[16];
  CK(cudaMemcpy(raw.data(), d_out, words * sizeof(uint32_t), cudaMemcpyDeviceToHost));
  CK(cudaMemcpy(info, d_info, sizeof(info), cudaMemcpyDeviceToHost));
  return m.kind == 0 ? judge_ld(m, raw, info) : m.kind == 1 ? judge_st(m, raw, info) : judge_cp(m, raw, info);
}

int main(int argc, char** argv) {
  const std::vector<Mode> modes = all_modes();
  if (argc != 2) {
    printf("usage: tmemshapes <mode>; modes:");
    for (const Mode& m : modes) printf(" %s", m.name.c_str());
    printf("\n");
    return 2;
  }
  g_mode = argv[1];
  const Mode* m = nullptr;
  for (const Mode& x : modes) if (x.name == argv[1]) m = &x;
  if (!m) { printf("no such mode %s; run without arguments for the list\n", argv[1]); return 2; }
  cudaDeviceProp prop; CK(cudaGetDeviceProperties(&prop, 0));
  printf("device %s cc %d.%d\n", prop.name, prop.major, prop.minor);
  if (prop.major != 10 || prop.minor != 3) { printf("SKIP built for sm_103a (B300)\n"); return 0; }
  uint32_t cpdyn = 0;
  if (m->kind == 2) {   // label every byte of dynamic shared memory the CTA may own
    int optin = 0; CK(cudaDeviceGetAttribute(&optin, cudaDevAttrMaxSharedMemoryPerBlockOptin, 0));
    cudaFuncAttributes fa; CK(cudaFuncGetAttributes(&fa, m->fn));
    cpdyn = (uint32_t)((optin - (int)fa.sharedSizeBytes) & ~1023);
    CK(cudaFuncSetAttribute(m->fn, cudaFuncAttributeMaxDynamicSharedMemorySize, (int)cpdyn));
  }
  uint32_t *d_out, *d_info;
  CK(cudaMalloc(&d_out, 128 * NCOLS * sizeof(uint32_t)));
  CK(cudaMalloc(&d_info, 16 * sizeof(uint32_t)));
  const bool ok = run_mode(*m, d_out, d_info, cpdyn);
  g_mode = "teardown";
  CK(cudaFree(d_out)); CK(cudaFree(d_info));
  return ok ? 0 : 1;
}
