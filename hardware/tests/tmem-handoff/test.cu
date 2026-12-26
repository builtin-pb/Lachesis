// ours: does the Tensor Memory allocator's hand-off order one incarnation's tcgen05 accesses of a cell before the
// next incarnation's? One CTA per SM (120 KiB of dynamic shared memory). Warp 0 (A) and warp 4 (B) share
// sub-partition 0, so lane quarter 0 (lanes 0-31). Every tcgen05 instruction is run by the whole warp. Each trial:
//   A: alloc COLS, publishes HELD; waits for B's ENTER, runs the arm's body on column 0 (lane i stores or loads its own
//      lane i), stamps %clock64, deallocs, publishes FREED (a relaxed shared flag: no PTX order).
//   B: waits HELD, publishes ENTER, waits FREED, allocs COLS (granted at A's base), stamps %clock64, stores b to column 0
//      (not in wr_flag, wr_early), wait::st, loads it back (rb1), wait::ld, spins 4000 cycles, loads again (rb2),
//      wait::ld, deallocs.
//   With -DBLOCKED=1, B calls alloc at once after ENTER and blocks in it until A's free (I15d's literal shape). ptxas's
//   dealloc clears its per-CTA allocation record (ATOMS.AND) after the hardware free (UTCATOMSWS.AND), and the blocked
//   grant sets the same bits (ATOMS.OR) in between, so B's own dealloc fails ptxas's record check (BPT.TRAP): that
//   build is only the trap's diagnostic.
// A's value a and B's value b carry a tag, the lane, the launch's epoch and the trial.
// Arms (template ARM); A's body, all on A's grant at column 0 (32 columns of backlog at 32, 64, ...):
//   rd         st a; wait::st; 2 backlog ld.x32; ld.x1 (ra); wait::ld; dealloc.   Question: ra == b never.
//   rd_nowait  rd without wait::ld (PTX leaves the load pending at the free: calibration).
//   rd_flag    rd with PRE raised after the ld issues, before wait::ld; B, seeing PRE, stores b at A's address before
//              calling alloc (an allocator-free hand-off of a pending load: does a window exist at all?).
//   rd_early   PRE raised after wait::st, then a spin of (t * 977) % 2048 cycles before the loads; B's store as in
//              rd_flag (the detector: a store landing before A's load is seen).
//   wr         4 backlog st.x32; st a; wait::st; dealloc.   Question: B's readbacks == a never.
//   wr_nowait  wr without wait::st (calibration).
//   wr_flag    wr with PRE raised after st a, before wait::st; B, seeing PRE, stores b at A's address before calling
//              alloc and does not store after its grant (does a store issued after A's, by another warp of the
//              sub-partition, ever land first?).
//   wr_early   PRE raised first, then the spin, then wr's body; B as in wr_flag (the detector: A's store landing after
//              B's is seen by B's readbacks).
//   cp         A's whole warp fills a 16 KiB shared source with a (one value, no lane), fence.proxy.async.shared::cta,
//              __syncwarp; lane 0 issues COLS/8 - 1 backlog tcgen05.cp .128x256b to columns 8 and up (the rest of the
//              grant), then one to columns 0-7, and
//              tcgen05.commit to an mbarrier; the warp waits on it (try_wait.parity loop), tcgen05.fence::after_thread_
//              sync, deallocs. Question: B's readbacks == a never (an asynchronous writer completed before the free).
//   cp_nowait  cp with the wait moved after the dealloc (the copies pending at the free: calibration).
//   cp_flag    cp with PRE raised by lane 0 right after its commit; B, seeing PRE, stores b at A's address before
//              calling alloc and does not store after its grant (an allocator-free hand-off of pending copies).
//   cp_early   PRE raised first, then the spin, then cp's body; B as in cp_flag (the copies' detector: B reads a).
//   mma        lane 0 issues NMMA (32) tcgen05.mma kind::f16 M128 N256 K16 into D at A's columns 0-255 (the first
//              without, the rest with, the accumulator), operands all zero (D = 0.0, a = 0), then tcgen05.commit to the
//              mbarrier; the warp waits, tcgen05.fence::after_thread_sync, deallocs. Question: B's readbacks never 0.
//              A freed column that loses its contents (T1195) also reads 0, so in rows without B's post-grant store
//              (flag, early) a loss counts as a fire. With -DONES=1 the operands are f16 1.0: A's MMAs write 16k after k
//              of them (512.0 after all 32), a fire is any value neither b nor 0, and a 0 counts as other (a loss).
//   mma_nowait mma with the wait moved after the dealloc (the MMAs pending at the free: calibration).
//   mma_flag   mma with PRE raised by lane 0 right after its commit; B as in cp_flag (an allocator-free hand-off of
//              pending MMAs).   mma_early   PRE, the spin, then mma's body; B as in cp_flag (the MMAs' detector).
//   mma_flagd  mma_flag with B spinning FLAGD (default 450) cycles after seeing PRE, before its store (the delay control:
//              B's store as late after A's commit as the allocator hand-off's post-grant store in mma_nowait). In the
//              MMA rows A's lane 0 stamps %clock64 right after its commit and B right before its measured store (its
//              pre-grant store in the flag rows, its post-grant one otherwise); the host prints that lag's quantiles.
// Floods (template FLOOD): 0 none (COLS 512); 1 warps 1-3, 5-11 stream st.volatile.shared (COLS 512); 2 COLS 256, warp
// 8 holds the other 256 columns for the whole launch (allocated before A's first grant) and warps 1-3, 5-11 stream
// tcgen05.st/ld x32 over them in their own lane quarters, warp 8 in sub-partition 0 beside A and B; 3 COLS 256, warp 8
// holds the other 256 columns and its lane 0 streams rounds of 16 tcgen05.mma (as the MMA rows', into its own columns),
// each round committed to its own mbarrier and awaited by the warp, so A's copies and MMAs queue behind them.
// Per trial the host gets: A's lanes reading b (fire) or neither a nor b (other); B's readbacks reading a (fire) or
// neither (other); B's grant stamp less A's pre-dealloc stamp (same SM clock); A's and B's bases.
// Build: nvcc -O3 -gencode arch=compute_103a,code=sm_103a test.cu (-arch=sm_103a emits sm_103 PTX, which has no
// tcgen05), or code=compute_103a for the driver's JIT; run.sh builds all three.
// Run:   ./test <launches> [row ...]   (rows as printed, e.g. wr_nowait_f2; default every row).
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <cuda_runtime.h>

#ifndef TRIALS
#define TRIALS 1024
#endif
#define THREADS (32 * 12)
#define DYN (120 * 1024)
#define REC 12         // per trial: nA_fire, nA_other, nB1_fire, nB1_other, nB2_fire, nB2_other, A stamp, A base,
                       // B stamp, B base, A's stamp after its commit (cp, mma rows), B's stamp before its measured store
#ifndef ONES
#define ONES 0         // 1: the MMA operands are f16 1.0, so A's MMAs write 16k (k MMAs) and a lost column's 0 is apart
#endif
#ifndef FLAGD
#define FLAGD 450      // mma_flagd's spin
#endif
#define CTASTAT 8      // per CTA: smid, first A other, first B other, sink, timeouts
#define O_SLOTA 0
#define O_SLOTB 4
#define O_SLOTF 8
#define O_HELD 16
#define O_ENTER 20
#define O_PRE 24
#define O_DONE 28
#define O_FREED 32
#define O_MBAR 128    // the cp and MMA rows' commit barrier (count 1, one phase per trial)
#define O_MBAR2 136   // flood 3's commit barrier
#define O_SRC 16384   // the cp rows' 16 KiB source, every word the trial's value
#define O_MA 65536    // the MMA rows' A operand (16 KiB) and B operand (32 KiB): zeros, or f16 1.0 with ONES
#define O_MB 81920
#ifndef NMMA
#define NMMA 32       // accumulating MMAs per trial
#endif
#ifndef BLOCKED
#define BLOCKED 0     // 1: B calls alloc at once and blocks until A's free (traps in ptxas's bookkeeping: README)
#endif
#define O_FLOOD 4096
#define CAP (1u << 26)

enum Arm {
  RD, RD_NOWAIT, RD_FLAG, RD_EARLY, WR, WR_NOWAIT, WR_FLAG, WR_EARLY, CP, CP_NOWAIT, CP_FLAG, CP_EARLY, MMA, MMA_NOWAIT,
  MMA_FLAG, MMA_EARLY, MMA_FLAGD, NARM
};
static const char* kArm[NARM] = {"rd",      "rd_nowait", "rd_flag", "rd_early",  "wr",      "wr_nowait", "wr_flag",
                                 "wr_early", "cp",       "cp_nowait", "cp_flag", "cp_early", "mma",     "mma_nowait",
                                 "mma_flag", "mma_early", "mma_flagd"};

#define CK(x)                                                                                    \
  do {                                                                                           \
    cudaError_t e_ = (x);                                                                        \
    if (e_ != cudaSuccess) {                                                                     \
      printf("CUDA error %s at %s:%d\n", cudaGetErrorString(e_), __FILE__, __LINE__);            \
      exit(1);                                                                                   \
    }                                                                                            \
  } while (0)

__device__ __forceinline__ unsigned long long clk() {
  unsigned long long c;
  asm volatile("mov.u64 %0, %%clock64;" : "=l"(c)::"memory");
  return c;
}
__device__ __forceinline__ void spin(unsigned d) {
  const unsigned long long s = clk();
  while (clk() - s < d) {
  }
}
__device__ __forceinline__ uint32_t lds(uint32_t a) {
  uint32_t v;
  asm volatile("ld.volatile.shared.u32 %0, [%1];" : "=r"(v) : "r"(a) : "memory");
  return v;
}
__device__ __forceinline__ void sts(uint32_t a, uint32_t v) {
  asm volatile("st.volatile.shared.u32 [%0], %1;" ::"r"(a), "r"(v) : "memory");
}
// Waits until the word holds v; a poll count past CAP is counted and the wait goes on.
__device__ __forceinline__ void waitfor(uint32_t a, uint32_t v, unsigned* to) {
  unsigned n = 0;
  while (lds(a) != v)
    if (++n == CAP) atomicAdd(to, 1u);
}
template <int C> __device__ __forceinline__ void talloc(uint32_t slot) {
  asm volatile("tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [%0], %1;" ::"r"(slot), "n"(C) : "memory");
}
template <int C> __device__ __forceinline__ void tfree(uint32_t t) {
  asm volatile("tcgen05.dealloc.cta_group::1.sync.aligned.b32 %0, %1;" ::"r"(t), "n"(C) : "memory");
}
__device__ __forceinline__ void st1(uint32_t t, uint32_t v) {
  asm volatile("tcgen05.st.sync.aligned.32x32b.x1.b32 [%0], {%1};" ::"r"(t), "r"(v) : "memory");
}
__device__ __forceinline__ uint32_t ld1(uint32_t t) {
  uint32_t v;
  asm volatile("tcgen05.ld.sync.aligned.32x32b.x1.b32 {%0}, [%1];" : "=r"(v) : "r"(t) : "memory");
  return v;
}
// tcgen05.cp .128x256b of 4 KiB at src (no swizzle, LBO 128, SBO 256: inside the 16 KiB source whatever the
// layout reads), lanes 0-127, 8 columns from t.
__device__ __forceinline__ void cp(uint32_t t, uint32_t src) {
  const uint64_t d = (uint64_t)((src & 0x3ffff) >> 4) | ((uint64_t)(128 >> 4) << 16) | ((uint64_t)(256 >> 4) << 32) |
                     (1ull << 46);
  asm volatile("tcgen05.cp.cta_group::1.128x256b [%0], %1;" ::"r"(t), "l"(d) : "memory");
}
// kind::f16, M 128, N 256, K 16, D f32 at t; A and B K-major with 128-byte swizzle (tmem-lane's encoding). Every
// operand byte is zero, so D is 0.0 whatever cells the descriptors read.
__device__ __forceinline__ void mma(uint32_t t, uint32_t sa, uint32_t sb, bool acc) {
  const uint64_t ad = (uint64_t)((sa & 0x3ffff) >> 4) | 0x4000404000010000ull;
  const uint64_t bd = (uint64_t)((sb & 0x3ffff) >> 4) | 0x4000404000010000ull;
  const uint32_t idesc = 0x08000010u | (32u << 17);
  asm volatile(
      "{\n\t.reg .pred p;\n\tsetp.ne.u32 p, %4, 0;\n\ttcgen05.mma.cta_group::1.kind::f16 [%0], %1, %2, %3, p;\n\t}" ::"r"(t),
      "l"(ad), "l"(bd), "r"(idesc), "r"((uint32_t)acc)
      : "memory");
}
__device__ __forceinline__ void commit(const void* mbar) {
  asm volatile("tcgen05.commit.cta_group::1.mbarrier::arrive::one.b64 [%0];" ::"l"(mbar) : "memory");
}
__device__ __forceinline__ void mbwait(uint32_t mbar, uint32_t par) {
  asm volatile(
      "{\n\t.reg .pred p;\nW%=:\n\tmbarrier.try_wait.parity.shared::cta.b64 p, [%0], %1;\n\t@!p bra W%=;\n\t}" ::"r"(mbar),
      "r"(par)
      : "memory");
}
__device__ __forceinline__ void wst() { asm volatile("tcgen05.wait::st.sync.aligned;" ::: "memory"); }
__device__ __forceinline__ void wld() { asm volatile("tcgen05.wait::ld.sync.aligned;" ::: "memory"); }

// 32 consecutive columns from t, one value v repeated.
__device__ __forceinline__ void st32(uint32_t t, uint32_t v) {
  asm volatile(
      "tcgen05.st.sync.aligned.32x32b.x32.b32 [%0], {%1, %1, %1, %1, %1, %1, %1, %1, %1, %1, %1, %1, %1, %1, %1, %1, "
      "%1, %1, %1, %1, %1, %1, %1, %1, %1, %1, %1, %1, %1, %1, %1, %1};" ::"r"(t),
      "r"(v)
      : "memory");
}
// 32 consecutive columns from t, folded into one value by the caller.
struct V32 {
  uint32_t r[32];
};
__device__ __forceinline__ void ld32(uint32_t t, V32& o) {
  asm volatile(
      "tcgen05.ld.sync.aligned.32x32b.x32.b32 {%0, %1, %2, %3, %4, %5, %6, %7, %8, %9, %10, %11, %12, %13, %14, %15, "
      "%16, %17, %18, %19, %20, %21, %22, %23, %24, %25, %26, %27, %28, %29, %30, %31}, [%32];"
      : "=r"(o.r[0]), "=r"(o.r[1]), "=r"(o.r[2]), "=r"(o.r[3]), "=r"(o.r[4]), "=r"(o.r[5]), "=r"(o.r[6]),
        "=r"(o.r[7]), "=r"(o.r[8]), "=r"(o.r[9]), "=r"(o.r[10]), "=r"(o.r[11]), "=r"(o.r[12]), "=r"(o.r[13]),
        "=r"(o.r[14]), "=r"(o.r[15]), "=r"(o.r[16]), "=r"(o.r[17]), "=r"(o.r[18]), "=r"(o.r[19]), "=r"(o.r[20]),
        "=r"(o.r[21]), "=r"(o.r[22]), "=r"(o.r[23]), "=r"(o.r[24]), "=r"(o.r[25]), "=r"(o.r[26]), "=r"(o.r[27]),
        "=r"(o.r[28]), "=r"(o.r[29]), "=r"(o.r[30]), "=r"(o.r[31])
      : "r"(t)
      : "memory");
}
__device__ __forceinline__ uint32_t fold(const V32& o) {
  uint32_t s = 0;
#pragma unroll
  for (int i = 0; i < 32; ++i) s = s * 31u + o.r[i];
  return s;
}

__device__ __forceinline__ uint32_t val(uint32_t tag, uint32_t lane, uint32_t epoch, uint32_t t) {
  return (tag << 28) | (lane << 23) | ((epoch & 0x1fffu) << 10) | (t & 0x3ffu);
}

template <int ARM, int FLOOD>
__global__ void __launch_bounds__(THREADS, 1) handoff(uint32_t epoch, uint32_t* rec, uint32_t* cst) {
  constexpr int COLS = FLOOD >= 2 ? 256 : 512;
  constexpr bool RDF = ARM == RD || ARM == RD_NOWAIT || ARM == RD_FLAG || ARM == RD_EARLY;
  constexpr bool CPF = ARM == CP || ARM == CP_NOWAIT || ARM == CP_FLAG || ARM == CP_EARLY;
  constexpr bool MMF = ARM == MMA || ARM == MMA_NOWAIT || ARM == MMA_FLAG || ARM == MMA_EARLY || ARM == MMA_FLAGD;
  constexpr int BACKCP = COLS / 8 - 1;  // backlog copies filling the rest of the grant
  constexpr bool PREGRANT =
      ARM == RD_FLAG || ARM == RD_EARLY || ARM == WR_FLAG || ARM == WR_EARLY || ARM == CP_FLAG || ARM == CP_EARLY ||
      ARM == MMA_FLAG || ARM == MMA_EARLY || ARM == MMA_FLAGD;
  constexpr bool NOPOST = ARM == WR_FLAG || ARM == WR_EARLY || ARM == CP_FLAG || ARM == CP_EARLY || ARM == MMA_FLAG ||
                          ARM == MMA_EARLY || ARM == MMA_FLAGD;  // B does not store after its grant
  extern __shared__ __align__(1024) uint8_t smem[];
  const uint32_t base = (uint32_t)__cvta_generic_to_shared(smem);
  const unsigned warp = threadIdx.x >> 5, lane = threadIdx.x & 31;
  uint32_t* myrec = rec + (size_t)blockIdx.x * TRIALS * REC;
  uint32_t* mycst = cst + blockIdx.x * CTASTAT;
  if (threadIdx.x < 32) sts(base + 4 * threadIdx.x, 0);
  if (threadIdx.x == 0) {
    uint32_t sm;
    asm volatile("mov.u32 %0, %%smid;" : "=r"(sm));
    mycst[0] = sm;
  }
  if (threadIdx.x == 0) {
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" ::"r"(base + O_MBAR) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" ::"r"(base + O_MBAR2) : "memory");
    asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  }
  if (MMF || FLOOD == 3) {
    for (uint32_t o = O_MA + 16 * threadIdx.x; o < O_MB + 32768; o += 16 * THREADS)
      asm volatile("st.shared.v4.u32 [%0], {%1, %1, %1, %1};" ::"r"(base + o), "r"(ONES ? 0x3c003c00u : 0u) : "memory");
    asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
  }
  if (FLOOD >= 2 && warp == 8) talloc<256>(base + O_SLOTF);
  __syncthreads();
  if (warp == 0) {
    // A
    uint32_t sink = 0;
#pragma unroll 1
    for (uint32_t t = 0; t < TRIALS; ++t) {
      asm volatile("bar.sync 1, 64;" ::: "memory");
      const uint32_t a = MMF ? 0u : CPF ? val(0xC, 0, epoch, t) : val(0xA, lane, epoch, t), b = val(0xB, lane, epoch, t);
      talloc<COLS>(base + O_SLOTA);
      const uint32_t ta = __shfl_sync(0xffffffffu, lane == 0 ? lds(base + O_SLOTA) : 0u, 0);
      if (lane == 0) sts(base + O_HELD, t + 1);
      waitfor(base + O_ENTER, t + 1, mycst + 4);
      uint32_t ra = 0;
      V32 k1, k2;
      if (ARM == WR_EARLY || ARM == CP_EARLY || ARM == MMA_EARLY) {
        if (lane == 0) sts(base + O_PRE, t + 1);
        spin((t * 977u) % 2048u);
      }
      if (CPF) {
#pragma unroll 4
        for (int i = 0; i < 32; ++i)
          asm volatile("st.shared.v4.u32 [%0], {%1, %1, %1, %1};" ::"r"(base + O_SRC + 16 * (lane + 32 * i)), "r"(a)
                       : "memory");
        asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
        __syncwarp();
        if (lane == 0) {
#pragma unroll 1
          for (int k = 1; k <= BACKCP; ++k) cp(ta + 8 * k, base + O_SRC);
          cp(ta, base + O_SRC);
          commit(smem + O_MBAR);
          if (ARM == CP_FLAG) sts(base + O_PRE, t + 1);
        }
        __syncwarp();
        if (ARM != CP_NOWAIT) {
          mbwait(base + O_MBAR, t & 1);
          asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
        }
      } else if (MMF) {
        if (lane == 0) {
#pragma unroll 1
          for (int k = 0; k < NMMA; ++k) mma(ta, base + O_MA, base + O_MB, k != 0);
          commit(smem + O_MBAR);
          myrec[t * REC + 10] = (uint32_t)clk();
          if (ARM == MMA_FLAG || ARM == MMA_FLAGD) sts(base + O_PRE, t + 1);
        }
        __syncwarp();
        if (ARM != MMA_NOWAIT) {
          mbwait(base + O_MBAR, t & 1);
          asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
        }
      } else if (RDF) {
        st1(ta, a);
        wst();
        if (ARM == RD_EARLY) {
          if (lane == 0) sts(base + O_PRE, t + 1);
          spin((t * 977u) % 2048u);
        }
        ld32(ta + 32, k1);
        ld32(ta + 64, k2);
        ra = ld1(ta);
        if (ARM == RD_FLAG && lane == 0) sts(base + O_PRE, t + 1);
        if (ARM != RD_NOWAIT) wld();
      } else {
        st32(ta + 32, a);
        st32(ta + 64, a);
        st32(ta + 96, a);
        st32(ta + 128, a);
        st1(ta, a);
        if (ARM == WR_FLAG && lane == 0) sts(base + O_PRE, t + 1);
        if (ARM != WR_NOWAIT) wst();
      }
      const unsigned long long tf = clk();
      tfree<COLS>(ta);
      if (!BLOCKED && lane == 0) sts(base + O_FREED, t + 1);
      if (ARM == CP_NOWAIT || ARM == MMA_NOWAIT) mbwait(base + O_MBAR, t & 1);
      if (RDF) {
        sink += fold(k1) ^ fold(k2);
        const unsigned fire = __popc(__ballot_sync(0xffffffffu, ra == b));
        const unsigned oth = __popc(__ballot_sync(0xffffffffu, ra != a && ra != b));
        if (lane == 0) {
          myrec[t * REC + 0] = fire;
          myrec[t * REC + 1] = oth;
          if (oth && mycst[1] == 0) mycst[1] = ra != a && ra != b ? ra : 1;
        }
      }
      if (lane == 0) {
        myrec[t * REC + 6] = (uint32_t)tf;
        myrec[t * REC + 7] = ta;
      }
    }
    if (lane == 0) mycst[3] = sink;
  } else if (warp == 4) {
    // B
#pragma unroll 1
    for (uint32_t t = 0; t < TRIALS; ++t) {
      asm volatile("bar.sync 1, 64;" ::: "memory");
      const uint32_t a = MMF ? 0u : CPF ? val(0xC, 0, epoch, t) : val(0xA, lane, epoch, t), b = val(0xB, lane, epoch, t);
      waitfor(base + O_HELD, t + 1, mycst + 4);
      if (lane == 0) sts(base + O_ENTER, t + 1);
      if (PREGRANT) {
        waitfor(base + O_PRE, t + 1, mycst + 4);
        if (ARM == MMA_FLAGD) spin(FLAGD);
        const uint32_t ta = __shfl_sync(0xffffffffu, lane == 0 ? lds(base + O_SLOTA) : 0u, 0);
        if (lane == 0) myrec[t * REC + 11] = (uint32_t)clk();
        st1(ta, b);
        wst();
      }
      if (!BLOCKED) waitfor(base + O_FREED, t + 1, mycst + 4);
      talloc<COLS>(base + O_SLOTB);
      const uint32_t tb = __shfl_sync(0xffffffffu, lane == 0 ? lds(base + O_SLOTB) : 0u, 0);
      const unsigned long long tg = clk();
      if (!NOPOST) {
        if (lane == 0) myrec[t * REC + 11] = (uint32_t)tg;
        st1(tb, b);
        wst();
      }
      const uint32_t r1 = ld1(tb);
      wld();
      spin(4000);
      const uint32_t r2 = ld1(tb);
      wld();
      tfree<COLS>(tb);
      // With ONES, an MMA row's fire is any value neither b nor 0 (a partial or final sum of A's MMAs), other is 0.
      const bool mo = ONES && MMF;
      const unsigned f1 = __popc(__ballot_sync(0xffffffffu, mo ? r1 != b && r1 != 0u : r1 == a));
      const unsigned o1 = __popc(__ballot_sync(0xffffffffu, mo ? r1 == 0u : r1 != a && r1 != b));
      const unsigned f2 = __popc(__ballot_sync(0xffffffffu, mo ? r2 != b && r2 != 0u : r2 == a));
      const unsigned o2 = __popc(__ballot_sync(0xffffffffu, mo ? r2 == 0u : r2 != a && r2 != b));
      if (lane == 0) {
        myrec[t * REC + 2] = f1;
        myrec[t * REC + 3] = o1;
        myrec[t * REC + 4] = f2;
        myrec[t * REC + 5] = o2;
        myrec[t * REC + 8] = (uint32_t)tg;
        myrec[t * REC + 9] = tb;
        if ((o1 || o2) && mycst[2] == 0) mycst[2] = r1 != a && r1 != b ? r1 : r2;
      }
    }
  } else if (FLOOD == 1) {
    const uint32_t mine = base + O_FLOOD + 4 * (32 * warp + lane);
    uint32_t i = 0;
    while (lds(base + O_DONE) == 0) {
#pragma unroll
      for (int k = 0; k < 32; ++k) sts(mine, ++i);
    }
  } else if (FLOOD == 2) {
    const uint32_t tf = lds(base + O_SLOTF) + ((32u * (warp & 3u)) << 16);
    uint32_t i = 0, s = 0;
    V32 k;
    while (lds(base + O_DONE) == 0) {
#pragma unroll 1
      for (int c = 0; c < 256; c += 32) {
        st32(tf + c, ++i);
        ld32(tf + ((c + 128) & 255), k);
        s += fold(k);
      }
      wst();
      wld();
    }
    if (s == 0x5eed) mycst[5] = s;
  } else if (FLOOD == 3 && warp == 8) {
    const uint32_t tf = lds(base + O_SLOTF);
    uint32_t par = 0;
    while (lds(base + O_DONE) == 0) {
      if (lane == 0) {
#pragma unroll 1
        for (int k = 0; k < 16; ++k) mma(tf, base + O_MA, base + O_MB, true);
        commit(smem + O_MBAR2);
      }
      __syncwarp();
      mbwait(base + O_MBAR2, par);
      par ^= 1;
    }
  }
  if (warp == 0 && lane == 0) sts(base + O_DONE, 1);
  if (FLOOD >= 2) {
    asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
    __syncthreads();
    asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
    if (warp == 8) tfree<256>(lds(base + O_SLOTF));
  }
}

static uint32_t g_epoch = 1;

struct Acc {
  unsigned long long trials = 0, aF = 0, aO = 0, b1F = 0, b1O = 0, b2F = 0, b2O = 0, tA = 0, tB = 0, mism = 0, to = 0;
  unsigned long long binA[5] = {0, 0, 0, 0, 0}, binB[5] = {0, 0, 0, 0, 0}, binAll[5] = {0, 0, 0, 0, 0};
  std::vector<int> lat, lag, lagF;
  uint32_t sampA = 0, sampB = 0;
  int smin = 1 << 30, smax = -1, sdistinct = 0;
};
static int bin(int l) { return l < 0 ? 0 : l < 256 ? 1 : l < 1024 ? 2 : l < 4096 ? 3 : 4; }

template <int ARM, int FLOOD>
static void row(const std::vector<std::string>& want, int sms, int L, uint32_t* drec, uint32_t* dcst) {
  char name[64];
  snprintf(name, sizeof name, "%s_f%d", kArm[ARM], FLOOD);
  if (!want.empty() && std::find(want.begin(), want.end(), std::string(name)) == want.end()) return;
  auto k = handoff<ARM, FLOOD>;
  CK(cudaFuncSetAttribute(k, cudaFuncAttributeMaxDynamicSharedMemorySize, DYN));
  const size_t nrec = (size_t)sms * TRIALS * REC;
  std::vector<uint32_t> h(nrec), c(sms * CTASTAT);
  Acc s;
  cudaEvent_t e0, e1;
  CK(cudaEventCreate(&e0));
  CK(cudaEventCreate(&e1));
  CK(cudaEventRecord(e0));
  for (int l = 0; l < L; ++l) {
    CK(cudaMemset(drec, 0, nrec * 4));
    CK(cudaMemset(dcst, 0, sms * CTASTAT * 4));
    k<<<sms, THREADS, DYN>>>(g_epoch++, drec, dcst);
    CK(cudaGetLastError());
    CK(cudaDeviceSynchronize());
    CK(cudaMemcpy(h.data(), drec, nrec * 4, cudaMemcpyDeviceToHost));
    CK(cudaMemcpy(c.data(), dcst, sms * CTASTAT * 4, cudaMemcpyDeviceToHost));
    std::vector<int> seen(1024, 0);
    for (int b = 0; b < sms; ++b) {
      const uint32_t* cc = &c[b * CTASTAT];
      if (cc[0] < 1024) seen[cc[0]]++;
      s.to += cc[4];
      if (cc[1] && !s.sampA) s.sampA = cc[1];
      if (cc[2] && !s.sampB) s.sampB = cc[2];
      for (int t = 0; t < TRIALS; ++t) {
        const uint32_t* r = &h[((size_t)b * TRIALS + t) * REC];
        const int lat = (int)(r[8] - r[6]);
        s.trials++;
        s.aF += r[0];
        s.aO += r[1];
        s.b1F += r[2];
        s.b1O += r[3];
        s.b2F += r[4];
        s.b2O += r[5];
        if (r[7] != r[9]) s.mism++;
        s.binAll[bin(lat)]++;
        if (r[0]) s.tA++, s.binA[bin(lat)]++;
        if (r[2] || r[4]) s.tB++, s.binB[bin(lat)]++;
        if ((t & 15) == 0) s.lat.push_back(lat);
        const int lag = (int)(r[11] - r[10]);
        if ((t & 15) == 0) s.lag.push_back(lag);
        if (r[2] || r[4]) s.lagF.push_back(lag);
      }
    }
    int d = 0, mx = 0;
    for (int v : seen) d += v > 0, mx = std::max(mx, v);
    s.sdistinct = std::max(s.sdistinct, d);
    s.smax = std::max(s.smax, mx);
  }
  CK(cudaEventRecord(e1));
  CK(cudaEventSynchronize(e1));
  float ms = 0;
  CK(cudaEventElapsedTime(&ms, e0, e1));
  std::sort(s.lat.begin(), s.lat.end());
  auto q = [&](double f) { return s.lat.empty() ? 0 : s.lat[(size_t)(f * (s.lat.size() - 1))]; };
  printf("row %-14s trials %llu lanes %llu | A_reads_b %llu (trials %llu) A_other %llu | B1_reads_a %llu B2_reads_a %llu "
         "(trials %llu) B1_other %llu B2_other %llu | base_mismatch %llu timeouts %llu sms %d max_per_sm %d ms %.0f\n",
         name, s.trials, s.trials * 32, s.aF, s.tA, s.aO, s.b1F, s.b2F, s.tB, s.b1O, s.b2O, s.mism, s.to, s.sdistinct,
         s.smax, ms);
  printf("lat %-14s p01 %d p10 %d p50 %d p90 %d p99 %d | bins <0,<256,<1024,<4096,>=4096 all %llu %llu %llu %llu %llu "
         "A %llu %llu %llu %llu %llu B %llu %llu %llu %llu %llu | sampleA %08x sampleB %08x\n",
         name, q(0.01), q(0.1), q(0.5), q(0.9), q(0.99), s.binAll[0], s.binAll[1], s.binAll[2], s.binAll[3],
         s.binAll[4], s.binA[0], s.binA[1], s.binA[2], s.binA[3], s.binA[4], s.binB[0], s.binB[1], s.binB[2],
         s.binB[3], s.binB[4], s.sampA, s.sampB);
  std::sort(s.lag.begin(), s.lag.end());
  std::sort(s.lagF.begin(), s.lagF.end());
  auto qq = [](const std::vector<int>& v, double f) { return v.empty() ? 0 : v[(size_t)(f * (v.size() - 1))]; };
  printf("lag %-14s B's measured store less A's post-commit stamp: all p01 %d p10 %d p50 %d p90 %d p99 %d | B-fired "
         "trials %zu p00 %d p10 %d p50 %d p90 %d p100 %d\n",
         name, qq(s.lag, 0.01), qq(s.lag, 0.1), qq(s.lag, 0.5), qq(s.lag, 0.9), qq(s.lag, 0.99), s.lagF.size(),
         qq(s.lagF, 0), qq(s.lagF, 0.1), qq(s.lagF, 0.5), qq(s.lagF, 0.9), qq(s.lagF, 1));
  fflush(stdout);
}

template <int FLOOD>
static void rows(const std::vector<std::string>& w, int sms, int L, uint32_t* r, uint32_t* c) {
  row<WR_EARLY, FLOOD>(w, sms, L, r, c);
  row<RD_EARLY, FLOOD>(w, sms, L, r, c);
  row<WR_FLAG, FLOOD>(w, sms, L, r, c);
  row<RD_FLAG, FLOOD>(w, sms, L, r, c);
  row<WR_NOWAIT, FLOOD>(w, sms, L, r, c);
  row<RD_NOWAIT, FLOOD>(w, sms, L, r, c);
  row<WR, FLOOD>(w, sms, L, r, c);
  row<RD, FLOOD>(w, sms, L, r, c);
  row<CP_EARLY, FLOOD>(w, sms, L, r, c);
  row<MMA_NOWAIT, FLOOD>(w, sms, L, r, c);
  row<MMA, FLOOD>(w, sms, L, r, c);
  row<MMA_EARLY, FLOOD>(w, sms, L, r, c);
  row<MMA_FLAG, FLOOD>(w, sms, L, r, c);
  row<MMA_FLAGD, FLOOD>(w, sms, L, r, c);
  row<CP_FLAG, FLOOD>(w, sms, L, r, c);
  row<CP_NOWAIT, FLOOD>(w, sms, L, r, c);
  row<CP, FLOOD>(w, sms, L, r, c);
}

int main(int argc, char** argv) {
  const int launches = argc > 1 ? atoi(argv[1]) : 16;
  std::vector<std::string> want;
  for (int i = 2; i < argc; ++i) want.push_back(argv[i]);
  int dev = 0, sms = 0, drv = 0;
  cudaDeviceProp p;
  CK(cudaGetDevice(&dev));
  CK(cudaGetDeviceProperties(&p, dev));
  CK(cudaDeviceGetAttribute(&sms, cudaDevAttrMultiProcessorCount, dev));
  CK(cudaDriverGetVersion(&drv));
  printf("device %s sms %d driver %d trials_per_cta %d launches %d threads %d dyn %d\n", p.name, sms, drv, TRIALS,
         launches, THREADS, DYN);
  uint32_t *drec, *dcst;
  CK(cudaMalloc(&drec, (size_t)sms * TRIALS * REC * 4));
  CK(cudaMalloc(&dcst, sms * CTASTAT * 4));
  rows<0>(want, sms, launches, drec, dcst);
  rows<1>(want, sms, launches, drec, dcst);
  rows<2>(want, sms, launches, drec, dcst);
  rows<3>(want, sms, launches, drec, dcst);
  CK(cudaFree(drec));
  CK(cudaFree(dcst));
  return 0;
}
