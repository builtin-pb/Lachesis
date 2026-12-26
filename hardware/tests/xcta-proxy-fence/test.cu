// ours (T1469): does a proxy fence run outside the CTA whose shared memory a bulk copy reads cover a generic store
// of those bytes ordered before the copy across CTAs? Pairs of CTAs on two SMs, one CTA per SM: the two CTAs of a 2-CTA
// cluster (CS=2), or ranks r and r + 2 of a 4-CTA cluster (CS=4, another TPC). In every row the reader C (rank 1's
// thread 0) waits .acquire.cluster on its FULL barrier, bulk-stores its 256-byte TILE to a fresh global slot
// (cp.async.bulk.global.shared::cta), waits for the copy's source read (wait_group.read 0) and arrives .release.cluster
// on an EMPTY barrier, which the writer waits on before the next trial's stores. Families (template ARM):
//  direct: W (rank 0's thread 0) stores the trial's value by st.shared::cluster into rank 1's TILE, then arrives on FULL
//    none     W: stores, .release.cluster arrive.            wfence  W: fence.proxy.async.shared::cluster before it
//    rfence   C: fence.proxy.async.shared::cta after its wait.   both  both fences
//    cal_d0, cal_d2000   W's arrive above its stores, the stores behind a 0- or 2000-cycle spin (W's own data late)
//    cal_rlx  W's arrive .relaxed.cluster, no fence (no release)
//    wacq     W: fence.acq_rel.cluster in wfence's place (its membar without FENCE.VIEW.ASYNC)
//    wspin2000, rspin2000   a 2000-cycle spin in W's or C's fence's place
//  local: X (rank 1's warp 5, lane 0) stores the value by st.shared into its own CTA's TILE, then arrives
//    .release.cluster on FULL (same CTA): is the in-SM generic-to-bulk window (R12, T596) open behind a cluster release?
//    In every local and chain row X's whole warp first queues BACKLOG (96) st.shared.u32 per lane, each store's 32
//    lanes in one bank (32-way conflicts), so the measured stores wait behind them in the shared-memory write path.
//    l_none   no fence.   l_xfence   X: fence.proxy.async.shared::cta before its arrive
//  chain: X stores as in local, then arrives .release.cluster on rank 0's MID; B (rank 0's thread 0) waits
//    .acquire.cluster on MID, then arrives .release.cluster on FULL. B's fence lies on the base causality path from X's
//    stores to C's copy but runs in neither the stores' CTA nor the copy's.
//    c_none   no fence.   c_xfence   X's fence.proxy.async.shared::cta.   c_cfence   C's, after its wait
//    c_bfence B: fence.proxy.async.shared::cluster between its wait and its arrive
//    c_bacq   B: fence.acq_rel.cluster there.   c_bspin1000   B: a 1000-cycle spin there
//    c_cal    X's arrive above its stores (X's own data late)
//  local, further: l_rcta X's arrive .release.cta (no GPU membar: T596's in-SM window); l_cal X's arrive above its stores
//  cumulativity (X's whole warp meets R's, warp 6, at barrier.sync 1, 64 after lane 0's stores; R's lane 0 arrives
//  .release.cluster in X's place, so the stores are released by another thread's membar):
//    l_cum    R arrives on FULL (same CTA).   l_spin1000, l_spin3000   l_cum with C spinning after its wait
//    c_cum    R arrives on MID, B relays as in chain
//    c_cum_bfence, c_cum_cfence, c_cum_bacq, c_cum_bspin1000, c_cum_bspin3000   B's fence, C's fence, B's
//             fence.acq_rel.cluster, B's 1000- or 3000-cycle spin, as in chain
//    c_cum_rfence   R: fence.proxy.async.shared::cta after the barrier, before its arrive
// The host counts each slot's words: the trial's value (fresh), an older one (stale), a newer one (must not occur) or
// any other word; trial 0 apart. In local and chain rows the arriving thread (X, or R) stamps %clock64 after its
// arrive and C just before its copy (one SM), and stale trials are binned by that latency. Floods (template FLOOD): 0 none; 1 rank 0's warps 1-4 stream
// st.shared::cluster into rank 1's FLOOD area (T395's); 2 rank 1's warps 1-4 stream st.shared into their own FLOOD
// area; 32 stores per poll of the end flag. Every wait is unbounded; a poll count past CAP is counted as a timeout and
// the wait goes on, so no copy is pending at exit.
// Build: nvcc -O3 -arch=sm_103a test.cu (or -gencode arch=compute_103a,code=compute_103a for the driver's JIT).
// Run:   [CS=4] ./test <launches> [row ...]   (row names as printed, e.g. c_bfence_f2; default every row).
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
#define W 256                         // bytes per trial
#define NV (W / 16)                   // v4 stores per trial
#define THREADS (32 * 7)              // warp 0: W, B or C; warps 1-4: flood; warp 5: X; warp 6: R
#define DYN (120 * 1024)              // two such CTAs exceed an SM's 228 KiB: one CTA per SM
#define OFF_FULL 0                    // rank 1: C waits (from W, B or X)
#define OFF_EMPTY 8                   // rank 0: W waits (from C)
#define OFF_MID 16                    // rank 0: B waits (from X)
#define OFF_EMPTY2 24                 // rank 1: X waits (from C)
#define OFF_DONE 64                   // per CTA: the end flag for its flood warps
#define OFF_TILE 1024
#define OFF_STX 8192                  // rank 1: X's stamps, one per trial
#define OFF_STC (OFF_STX + 8 * TRIALS)  // rank 1: C's stamps
#ifndef BACKLOG
#define BACKLOG 96                    // per lane of X's warp: 32-way bank-conflicted st.shared.u32 before each trial
#endif
#define OFF_BACK (OFF_STC + 8 * TRIALS)  // rank 1: the backlog's words, 4 KiB per 32 stores per lane
#define OFF_FLOOD 65536
#define FLOOD_WORDS 4096
#define CAP (1u << 24)
#define NCL_MAX 512
#define STAT 8                        // per pair: smid0, smid1, timeouts, ran, cycles of rank 0 (lo, hi), of rank 1

enum Arm {
  NONE, WFENCE, RFENCE, BOTH, CAL_D0, CAL_D2000, CAL_RLX, WACQ, WSPIN2000, RSPIN2000,
  L_NONE, L_XFENCE, L_SPIN1000, L_SPIN3000, L_RCTA, L_CAL, L_CUM,
  C_NONE, C_XFENCE, C_BFENCE, C_CFENCE, C_BACQ, C_BSPIN1000, C_CAL,
  C_CUM, C_CUM_BFENCE, C_CUM_RFENCE, C_CUM_CFENCE, C_CUM_BSPIN1000, C_CUM_BACQ, C_CUM_BSPIN3000,
  NARMS
};
static const char* armName[NARMS] = {
    "none", "wfence", "rfence", "both", "cal_d0", "cal_d2000", "cal_rlx", "wacq", "wspin2000", "rspin2000",
    "l_none", "l_xfence", "l_spin1000", "l_spin3000", "l_rcta", "l_cal", "l_cum",
    "c_none", "c_xfence", "c_bfence", "c_cfence", "c_bacq", "c_bspin1000", "c_cal",
    "c_cum", "c_cum_bfence", "c_cum_rfence", "c_cum_cfence", "c_cum_bspin1000", "c_cum_bacq", "c_cum_bspin3000"};

__device__ __forceinline__ uint32_t mapa(uint32_t a, uint32_t rank) {
  uint32_t r;
  asm volatile("mapa.shared::cluster.u32 %0, %1, %2;" : "=r"(r) : "r"(a), "r"(rank));
  return r;
}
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
__device__ __forceinline__ uint32_t try_wait_acq(uint32_t a, uint32_t par) {
  uint32_t ok;
  asm volatile(
      "{\n\t.reg .pred P1;\n\tmbarrier.try_wait.parity.acquire.cluster.shared::cta.b64 P1, [%1], %2;\n\t"
      "selp.u32 %0, 1, 0, P1;\n\t}"
      : "=r"(ok)
      : "r"(a), "r"(par)
      : "memory");
  return ok;
}
__device__ __forceinline__ void wait_acq(uint32_t a, uint32_t par, unsigned& nto) {
  unsigned s = 0;
  while (!try_wait_acq(a, par))
    if (++s == CAP) ++nto;
}
// Arrives take a .shared::cluster address (mapa of the barrier's CTA, the arriving thread's own included).
__device__ __forceinline__ void arrive_rel(uint32_t a) {
  asm volatile("mbarrier.arrive.release.cluster.shared::cluster.b64 _, [%0];" ::"r"(a) : "memory");
}
__device__ __forceinline__ void arrive_cta(uint32_t a) {
  asm volatile("mbarrier.arrive.release.cta.shared::cluster.b64 _, [%0];" ::"r"(a) : "memory");
}
__device__ __forceinline__ void arrive_rlx(uint32_t a) {
  asm volatile("mbarrier.arrive.relaxed.cluster.shared::cluster.b64 _, [%0];" ::"r"(a) : "memory");
}
__device__ __forceinline__ void rstores(uint32_t rtile, uint32_t v) {  // into the peer CTA
#pragma unroll
  for (int i = 0; i < NV; ++i)
    asm volatile("st.shared::cluster.v4.u32 [%0], {%1, %1, %1, %1};" ::"r"(rtile + 16 * i), "r"(v) : "memory");
}
__device__ __forceinline__ void lstores(uint32_t tile, uint32_t v) {  // into the thread's own CTA
#pragma unroll
  for (int i = 0; i < NV; ++i)
    asm volatile("st.shared.v4.u32 [%0], {%1, %1, %1, %1};" ::"r"(tile + 16 * i), "r"(v) : "memory");
}
static_assert(OFF_BACK + (BACKLOG + 31) / 32 * 4096 <= OFF_FLOOD && OFF_FLOOD + 4 * FLOOD_WORDS <= DYN, "shared layout");

template <int ARM, int FLOOD>
__global__ void __launch_bounds__(THREADS, 1) kern(uint4* out, unsigned* stat, unsigned* lat, uint32_t epoch, uint32_t bstride) {
  constexpr bool DIRECT = ARM < L_NONE, LOCAL = ARM >= L_NONE && ARM < C_NONE, CHAIN = ARM >= C_NONE;
  // X hands its stores to R by a named barrier, and R arrives in X's place:
  constexpr bool CUM = ARM == L_CUM || ARM == L_SPIN1000 || ARM == L_SPIN3000 || ARM >= C_CUM;
  extern __shared__ __align__(1024) unsigned char smem[];
  const uint32_t base = (uint32_t)__cvta_generic_to_shared(smem);
  uint32_t crank, csize;
  asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(crank));
  asm volatile("mov.u32 %0, %%cluster_nctarank;" : "=r"(csize));
  // Pairs: rank r < csize/2 (rank 0 of the pair) with rank r + csize/2 (rank 1 of the pair).
  const uint32_t half = csize / 2, rank = crank / half, peer = (crank + half) % csize;
  const unsigned pr = blockIdx.x / csize * half + crank % half, warp = threadIdx.x / 32, lane = threadIdx.x % 32;
  volatile int* done = (volatile int*)(smem + OFF_DONE);
  volatile unsigned long long* stx = (volatile unsigned long long*)(smem + OFF_STX);
  volatile unsigned long long* stc = (volatile unsigned long long*)(smem + OFF_STC);
  if (threadIdx.x == 0) {
    *done = 0;
    for (int i = 0; i < W / 4; ++i) ((volatile uint32_t*)(smem + OFF_TILE))[i] = 0;
    for (int o = OFF_FULL; o <= OFF_EMPTY2; o += 8)
      asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" ::"r"(base + o) : "memory");
    asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
    uint32_t sm;
    asm volatile("mov.u32 %0, %%smid;" : "=r"(sm));
    stat[pr * STAT + rank] = sm;
  }
  __syncthreads();
  asm volatile("barrier.cluster.arrive.aligned;\n\tbarrier.cluster.wait.aligned;" ::: "memory");
  unsigned nto = 0;
  unsigned long long cyc = 0;
  if (warp == 0) {
    if (lane == 0 && rank == 0 && DIRECT) {  // W
      const uint32_t rtile = mapa(base + OFF_TILE, peer), rfull = mapa(base + OFF_FULL, peer);
      for (uint32_t t = 0; t < TRIALS; ++t) {
        if (t > 0) wait_acq(base + OFF_EMPTY, (t - 1) & 1, nto);
        const uint32_t v = epoch + t + 1;
        const unsigned long long t0 = clk();
        if (ARM == CAL_D0 || ARM == CAL_D2000) {
          arrive_rel(rfull);
          if (ARM == CAL_D2000) spin(2000);
          rstores(rtile, v);
        } else {
          rstores(rtile, v);
          if (ARM == WFENCE || ARM == BOTH) asm volatile("fence.proxy.async.shared::cluster;" ::: "memory");
          if (ARM == WACQ) asm volatile("fence.acq_rel.cluster;" ::: "memory");
          if (ARM == WSPIN2000) spin(2000);
          if (ARM == CAL_RLX)
            arrive_rlx(rfull);
          else
            arrive_rel(rfull);
        }
        cyc += clk() - t0;
      }
      *done = 1;
    } else if (lane == 0 && rank == 0 && CHAIN) {  // B
      const uint32_t rfull = mapa(base + OFF_FULL, peer);
      for (uint32_t t = 0; t < TRIALS; ++t) {
        wait_acq(base + OFF_MID, t & 1, nto);
        const unsigned long long t0 = clk();
        if (ARM == C_BFENCE || ARM == C_CUM_BFENCE) asm volatile("fence.proxy.async.shared::cluster;" ::: "memory");
        if (ARM == C_BACQ || ARM == C_CUM_BACQ) asm volatile("fence.acq_rel.cluster;" ::: "memory");
        if (ARM == C_BSPIN1000 || ARM == C_CUM_BSPIN1000) spin(1000);
        if (ARM == C_CUM_BSPIN3000) spin(3000);
        arrive_rel(rfull);
        cyc += clk() - t0;
      }
      *done = 1;
    } else if (lane == 0 && rank == 1) {  // C
      const uint32_t ack = DIRECT ? mapa(base + OFF_EMPTY, peer) : mapa(base + OFF_EMPTY2, crank);
      for (uint32_t t = 0; t < TRIALS; ++t) {
        const uint64_t dst = (uint64_t)__cvta_generic_to_global(out + ((size_t)pr * TRIALS + t) * (W / 16));
        wait_acq(base + OFF_FULL, t & 1, nto);
        const unsigned long long t0 = clk();
        if (ARM == RFENCE || ARM == BOTH || ARM == C_CFENCE || ARM == C_CUM_CFENCE)
          asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
        if (ARM == RSPIN2000) spin(2000);
        if (ARM == L_SPIN1000) spin(1000);
        if (ARM == L_SPIN3000) spin(3000);
        const unsigned long long tc = clk();  // the copy's issue, after any fence or spin
        asm volatile(
            "cp.async.bulk.global.shared::cta.bulk_group [%0], [%1], %2;\n\t"
            "cp.async.bulk.commit_group;\n\t"
            "cp.async.bulk.wait_group.read 0;" ::"l"(dst),
            "r"(base + OFF_TILE), "n"(W)
            : "memory");
        const unsigned long long t1 = clk();
        cyc += t1 - t0;
        if (!DIRECT) stc[t] = tc;
        arrive_rel(ack);
      }
      asm volatile("cp.async.bulk.wait_group 0;" ::: "memory");
      *done = 1;
      if (LOCAL)  // rank 0 has no worker in local rows: end its flood (flood 1) too
        asm volatile("st.shared::cluster.u32 [%0], %1;" ::"r"(mapa(base + OFF_DONE, peer)), "r"(1) : "memory");
    }
    __syncwarp();
  } else if (warp == 5) {
    if (rank == 1 && !DIRECT) {  // X, whole warp: a backlog of conflicted stores, then lane 0's measured ones
      const uint32_t tile = base + OFF_TILE;
      const uint32_t target = LOCAL ? mapa(base + OFF_FULL, crank) : mapa(base + OFF_MID, peer);
      for (uint32_t t = 0; t < TRIALS; ++t) {
        if (lane == 0 && t > 0) wait_acq(base + OFF_EMPTY2, (t - 1) & 1, nto);
        __syncwarp();
#pragma unroll
        for (uint32_t k = 0; k < BACKLOG; ++k)  // every lane of a store in one bank: 32-way conflicts
          asm volatile("st.shared.u32 [%0], %1;" ::"r"(base + OFF_BACK + (k / 32) * 4096 + (k % 32) * bstride + lane * 128),
                       "r"(t) : "memory");  // bstride: 4 at run time, so ptxas cannot merge a lane's stores
        if (lane == 0) {
          const uint32_t v = epoch + t + 1;
          if (CUM) {
            lstores(tile, v);
          } else if (ARM == C_CAL || ARM == L_CAL) {
            arrive_rel(target);
            lstores(tile, v);
          } else {
            lstores(tile, v);
            if (ARM == L_XFENCE || ARM == C_XFENCE) asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
            if (ARM == L_RCTA)
              arrive_cta(target);
            else
              arrive_rel(target);
          }
          if (!CUM) stx[t] = clk();
        }
        __syncwarp();
        if (CUM) asm volatile("barrier.sync 1, 64;" ::: "memory");
      }
    }
    __syncwarp();
  } else if (warp == 6) {
    if (rank == 1 && CUM) {  // R, whole warp: named barrier 1 with X's warp, then lane 0 arrives
      const uint32_t target = LOCAL ? mapa(base + OFF_FULL, crank) : mapa(base + OFF_MID, peer);
      for (uint32_t t = 0; t < TRIALS; ++t) {
        asm volatile("barrier.sync 1, 64;" ::: "memory");
        if (lane == 0) {
          if (ARM == C_CUM_RFENCE) asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
          arrive_rel(target);
          stx[t] = clk();
        }
        __syncwarp();
      }
    }
  } else if ((FLOOD == 1 && rank == 0) || (FLOOD == 2 && rank == 1)) {
    const uint32_t f = FLOOD == 1 ? mapa(base + OFF_FLOOD, peer) : base + OFF_FLOOD;
    const unsigned me = threadIdx.x - 32;
    for (uint32_t i = 0; !*done; ++i) {
#pragma unroll
      for (uint32_t j = 0; j < 32; ++j) {
        const uint32_t a = f + 4 * ((me + 128 * j) % FLOOD_WORDS);
        if (FLOOD == 1)
          asm volatile("st.shared::cluster.u32 [%0], %1;" ::"r"(a), "r"(i) : "memory");
        else
          asm volatile("st.shared.u32 [%0], %1;" ::"r"(a), "r"(i) : "memory");
      }
    }
  }
  __syncthreads();
  if (!DIRECT && rank == 1)
    for (uint32_t t = threadIdx.x; t < TRIALS; t += THREADS) lat[pr * TRIALS + t] = (unsigned)(stc[t] - stx[t]);
  asm volatile("barrier.cluster.arrive.aligned;\n\tbarrier.cluster.wait.aligned;" ::: "memory");
  if (nto) atomicAdd(&stat[pr * STAT + 2], nto);
  if (threadIdx.x == 0) {
    atomicAdd(&stat[pr * STAT + 3], 1u);
    atomicAdd((unsigned long long*)&stat[pr * STAT + (rank == 0 ? 4 : 6)], cyc);
  }
}

#define CK(x)                                                                          \
  do {                                                                                 \
    cudaError_t e_ = (x);                                                              \
    if (e_ != cudaSuccess) {                                                           \
      printf("cuda error %s at %s:%d\n", cudaGetErrorString(e_), __FILE__, __LINE__); \
      exit(1);                                                                         \
    }                                                                                  \
  } while (0)

typedef void (*Kern)(uint4*, unsigned*, unsigned*, uint32_t, uint32_t);
static int g_cs = 2;  // cluster size: 2, or 4 (ranks 0, 1 paired with ranks 2, 3)
static const unsigned binEdge[] = {500, 1000, 1500, 2000, 3000, 5000, 0xffffffffu};
#define NBIN 7

template <int ARM, int FLOOD>
static void run(int npr, int launches, uint4* dout, unsigned* dstat, unsigned* dlat, std::vector<uint32_t>& hout) {
  const Kern k = kern<ARM, FLOOD>;
  const bool timed = ARM >= L_NONE;
  CK(cudaFuncSetAttribute(k, cudaFuncAttributeMaxDynamicSharedMemorySize, DYN));
  unsigned long long fresh = 0, stale = 0, newer = 0, other = 0, staleTrials = 0, trials = 0, to = 0, t0stale = 0;
  unsigned long long cyc0 = 0, cyc1 = 0, sameSm = 0, sameTpc = 0, notRan = 0;
  unsigned long long pos[NV] = {0}, binT[NBIN] = {0}, binS[NBIN] = {0};
  std::vector<unsigned> lats;
  const size_t words = (size_t)npr * TRIALS * (W / 4);
  std::vector<unsigned> st(npr * STAT), lt(npr * TRIALS);
  for (int l = 0; l < launches; ++l) {
    const uint32_t epoch = (uint32_t)l * TRIALS;
    CK(cudaMemset(dout, 0xff, words * 4));
    CK(cudaMemset(dstat, 0, npr * STAT * 4));
    CK(cudaMemset(dlat, 0, npr * TRIALS * 4));
    cudaLaunchConfig_t cfg = {};
    cudaLaunchAttribute attr[1];
    attr[0].id = cudaLaunchAttributeClusterDimension;
    attr[0].val.clusterDim.x = g_cs;
    attr[0].val.clusterDim.y = 1;
    attr[0].val.clusterDim.z = 1;
    cfg.gridDim = dim3(2 * npr);
    cfg.blockDim = dim3(THREADS);
    cfg.dynamicSmemBytes = DYN;
    cfg.attrs = attr;
    cfg.numAttrs = 1;
    CK(cudaLaunchKernelEx(&cfg, k, dout, dstat, dlat, epoch, 4u));
    CK(cudaDeviceSynchronize());
    CK(cudaMemcpy(hout.data(), dout, words * 4, cudaMemcpyDeviceToHost));
    CK(cudaMemcpy(st.data(), dstat, npr * STAT * 4, cudaMemcpyDeviceToHost));
    CK(cudaMemcpy(lt.data(), dlat, npr * TRIALS * 4, cudaMemcpyDeviceToHost));
    for (int c = 0; c < npr; ++c) {
      const unsigned* s = &st[c * STAT];
      if (s[3] != 2) ++notRan;
      sameSm += s[0] == s[1];
      sameTpc += s[0] / 2 == s[1] / 2;
      to += s[2];
      cyc0 += (unsigned long long)s[4] | ((unsigned long long)s[5] << 32);
      cyc1 += (unsigned long long)s[6] | ((unsigned long long)s[7] << 32);
      for (uint32_t t = 0; t < TRIALS; ++t) {
        const uint32_t v = epoch + t + 1;
        const uint32_t* w = &hout[((size_t)c * TRIALS + t) * (W / 4)];
        bool isStale = false;
        for (int i = 0; i < W / 4; ++i) {
          if (w[i] == v) {
            if (t) ++fresh;
          } else if (w[i] < v) {
            isStale = true;
            if (t) ++stale, ++pos[i / 4];
          } else if (w[i] <= epoch + TRIALS) {
            if (t) ++newer;
          } else if (t) {
            ++other;
          }
        }
        if (!t) {  // trial 0 apart: its stale words may be the TILE's pre-launch bytes
          t0stale += isStale;
          continue;
        }
        staleTrials += isStale;
        ++trials;
        if (timed) {
          const unsigned lv = lt[c * TRIALS + t];
          int b = 0;
          while (lv >= binEdge[b]) ++b;
          ++binT[b];
          binS[b] += isStale;
          lats.push_back(lv);
        }
      }
    }
  }
  printf("row %s_f%d cs %d trials %llu stale_trials %llu stale_words %llu fresh_words %llu newer %llu other %llu "
         "t0_stale %llu timeouts %llu not_ran %llu same_sm %llu same_tpc %llu cyc0_mean %.1f cyc1_mean %.1f",
         armName[ARM], FLOOD, g_cs, trials, staleTrials, stale, fresh, newer, other, t0stale, to, notRan, sameSm,
         sameTpc, (double)cyc0 / (trials + (unsigned long long)npr * launches),
         (double)cyc1 / (trials + (unsigned long long)npr * launches));
  printf(" stale_by_v4");
  for (int i = 0; i < NV; ++i) printf(" %llu", pos[i]);
  if (timed && !lats.empty()) {
    std::sort(lats.begin(), lats.end());
    printf(" lat_p1/p10/p50/p90/p99 %u %u %u %u %u bins(<edge:trials/stale)", lats[lats.size() / 100],
           lats[lats.size() / 10], lats[lats.size() / 2], lats[lats.size() * 9 / 10], lats[lats.size() * 99 / 100]);
    for (int b = 0; b < NBIN; ++b) printf(" %u:%llu/%llu", binEdge[b], binT[b], binS[b]);
  }
  printf("\n");
  fflush(stdout);
}

template <int ARM, int FLOOD>
static void maybe(const std::vector<std::string>& want, int npr, int L, uint4* o, unsigned* s, unsigned* lt,
                  std::vector<uint32_t>& h) {
  const std::string name = std::string(armName[ARM]) + "_f" + std::to_string(FLOOD);
  bool hit = want.empty();
  for (auto& w : want) hit |= (w == name);
  if (hit) run<ARM, FLOOD>(npr, L, o, s, lt, h);
}

#define ROW(a) maybe<a, FLOOD>(want, npr, L, o, s, lt, h)
template <int FLOOD>
static void floodRows(const std::vector<std::string>& want, int npr, int L, uint4* o, unsigned* s, unsigned* lt,
                      std::vector<uint32_t>& h) {
  ROW(CAL_D2000); ROW(NONE); ROW(WFENCE); ROW(RFENCE); ROW(BOTH); ROW(CAL_D0); ROW(CAL_RLX); ROW(WACQ);
  ROW(WSPIN2000); ROW(RSPIN2000);
  ROW(L_CAL); ROW(L_RCTA); ROW(L_NONE); ROW(L_XFENCE); ROW(L_CUM); ROW(L_SPIN1000); ROW(L_SPIN3000);
  ROW(C_CAL); ROW(C_NONE); ROW(C_XFENCE); ROW(C_BFENCE); ROW(C_CFENCE); ROW(C_BACQ); ROW(C_BSPIN1000);
  ROW(C_CUM); ROW(C_CUM_BFENCE); ROW(C_CUM_RFENCE); ROW(C_CUM_CFENCE); ROW(C_CUM_BACQ); ROW(C_CUM_BSPIN1000);
  ROW(C_CUM_BSPIN3000); ROW(L_CUM);
}

int main(int argc, char** argv) {
  const int launches = argc > 1 ? atoi(argv[1]) : 16;
  if (getenv("CS")) g_cs = atoi(getenv("CS"));
  if (g_cs != 2 && g_cs != 4) return 2;
  std::vector<std::string> want;
  for (int i = 2; i < argc; ++i) want.push_back(argv[i]);
  int dev = 0, sms = 0, drv = 0;
  cudaDeviceProp p;
  CK(cudaGetDevice(&dev));
  CK(cudaGetDeviceProperties(&p, dev));
  CK(cudaDeviceGetAttribute(&sms, cudaDevAttrMultiProcessorCount, dev));
  CK(cudaDriverGetVersion(&drv));
  const int npr = std::min(sms / 2 / g_cs * g_cs, NCL_MAX);
  printf("device %s sms %d driver %d pairs %d cluster_size %d trials_per_pair %d launches %d bytes_per_trial %d\n",
         p.name, sms, drv, npr, g_cs, TRIALS, launches, W);
  uint4* dout;
  unsigned *dstat, *dlat;
  const size_t words = (size_t)npr * TRIALS * (W / 4);
  CK(cudaMalloc(&dout, words * 4));
  CK(cudaMalloc(&dstat, npr * STAT * 4));
  CK(cudaMalloc(&dlat, npr * TRIALS * 4));
  std::vector<uint32_t> hout(words);
  floodRows<0>(want, npr, launches, dout, dstat, dlat, hout);
  floodRows<1>(want, npr, launches, dout, dstat, dlat, hout);
  floodRows<2>(want, npr, launches, dout, dstat, dlat, hout);
  CK(cudaFree(dout));
  CK(cudaFree(dstat));
  CK(cudaFree(dlat));
  return 0;
}
