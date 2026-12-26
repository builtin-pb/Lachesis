// commit-release (ours): is a tcgen05.commit's mbarrier arrive-on observed only after the Tensor Memory writes of the
// MMAs it tracks (S:45128-45148), for a direct waiter, a release/acquire relay, the first MMA of a group and a commit
// routed to a peer CTA's barrier; and does it carry what it does not track: another thread's MMA ordered before the
// commit by tcgen05 fences and a release/acquire, or its issuer's earlier generic stores?
//
// Geometry: two-CTA clusters, one CTA per SM (dynamic shared memory near the per-block limit), 256 threads. Rank 0's
// warp 0 allocates 512 Tensor Memory columns. Every barrier has count one and completes one phase per trial (parity t&1).
// One trial t:
//   A (rank 0, warp 0, lane 0) issues 8 pad MMAs (M128 N256 kind::f16, columns 0-255) and the target MMA (M128 N16,
//     columns 256-271, non-accumulating, A all 1.0 for even t and 2.0 for odd t, B all 1.0, K16: D = 16 or 32). In the
//     first-MMA rows the target comes first, then the pads. A stamps %clock64 right after the target, then signals per
//     row, then commits onto M2 and waits on it (drain), so every MMA is complete before the trial ends.
//   C (rank 0, warp 2, all lanes, Tensor Memory lanes 64-95) waits (try_wait.parity loop; .acquire.cta, .acquire.cluster
//     in peer rows) on M (R in relay and peer rows), runs tcgen05.fence::after_thread_sync, stamps, loads columns 256-271
//     (tcgen05.ld.32x32b.x16, wait::ld) and counts cells equal to the trial's value (fresh), the other value (stale), other.
//   W (rank 0, warp 3, lane 0; relay rows): waits on M (.acquire.cta), arrive.release.cta on R.
//   V (rank 1, warp 0, lane 0; peer and store rows): waits on its P (.acquire.cluster); peer rows: remote
//     arrive.release.cluster on rank 0's R; store rows: loads 8 words with ld.global.cg and counts words not t + 1.
//   B (other rows): waits on S (.acquire.cta), tcgen05.fence::after_thread_sync, tcgen05.commit onto M; B issued no
//     tcgen05 operation itself. B is warp 1 lane 0 (q_other_w1), warp 4 lane 0 (q_other_w4, warp 0's SM sub-partition)
//     or warp 0 lane 1 (q_other_lane, after the warp's tcgen05.fence::before_thread_sync, bar.warp.sync, after-fence).
//   End of trial: tcgen05.fence::before_thread_sync, barrier.cluster arrive.release/wait.acquire (every thread of both
//     CTAs), tcgen05.fence::after_thread_sync.
// Rows (A's signal after the target):
//   q_direct   commit onto M.                       k_direct    relaxed arrive on M (no commit): calibration.
//   k_direct_d as k_direct, C spinning a per-trial delay in [0, 4096) cycles after its wait: stale against time.
//   q_relay    commit onto M; W relays to R.        k_relay     relaxed arrive on M; W relays to R: calibration.
//   q_first    target first, pads, commit onto M.   k_first     target, relaxed arrive on M, pads: calibration.
//   q_peer     commit onto rank 1's P (mapa, .shared::cluster, no multicast); V relays to rank 0's R; C .acquire.cluster.
//   k_peer     relaxed remote arrive on P instead of the commit: calibration.
//   q_other_w1, q_other_w4, q_other_lane: before-fence, then release arrive on S (or bar.warp.sync), B commits onto M.
//   n_store    no MMAs: A stores t + 1 to 8 fresh global lines, then an empty commit onto rank 1's P (T553's negative).
//   c_store    as n_store with a remote arrive.release.cluster on P instead of the commit (PTX's order: control).
//   k_other_w1 as q_other_w1 with B's commit replaced by a relaxed arrive on M (the O rows' own calibration).
//   q_other_nofence: A stores a plain shared flag after the target (no tcgen05 fence, no release); B polls it, commits.
//   q_other_xsm, k_other_xsm: B in rank 1 (another SM): A's before-fence and remote release arrive on rank 1's S, B's
//              .acquire.cluster wait and after-fence, then B's commit (k: relaxed remote arrive) onto rank 0's M.
//   t_empty    no MMA: A's empty commit onto M; its gap is the empty commit's latency (its cell counts mean nothing).
//   k_first_order, q_first_order: pads, commit onto M0, an N64 target (columns 256-319), an N16 last MMA (320-335), then a
//              relaxed arrive (k, C spreading its read over [0, 4096) cycles) or the commit (q) onto M; C reads both.
//   k_first_order2, q_first_order2: no pads; an N256 target (columns 0-255), the N16 last MMA (256-271); likewise.
//   inversions: trials whose target cells were stale while the last MMA's were all fresh (the second load issues after the first returns, so in-order completion between them counts too).
// ours rows (added after T1463):
//   n_store_af as n_store with tcgen05.fence::after_thread_sync between the eight stores and the empty commit.
//   s_store_af as n_store_af with the stores spelled st.relaxed.gpu.global.u32.
//   l_acq_af, l_rlx_af (SASS only): A loads one global word (ld.acquire.gpu / ld.relaxed.gpu), after-fence, the empty
//              commit onto rank 1's P, then stores the loaded value (so the load is kept); V's counts mean nothing here.
// ours load-direction rows (T236's shape, eight words; the store burst and A's random delay as in n_store):
//   lb_rlx     A: ld.relaxed.gpu.global.u32 of the 8 fresh words, empty commit onto rank 1's P; after the commit A stores
//              each loaded value into word 16 of its line. V waits on P (.acquire.cluster), then st.relaxed.gpu t + 1 to
//              the 8 words. The host counts loaded values equal to t + 1 (V's store of this trial): load buffering.
//   lb_rlx_af  as lb_rlx with tcgen05.fence::after_thread_sync between the loads and the commit.
//   lb_acq_af  as lb_rlx_af with ld.acquire.gpu.global.u32.
// Gap = C's stamp - A's stamp (same SM clock), binned by BINW = 32 cycles (bin 0: negative; the last bin, printed 4096, holds every gap from 4096 up); per bin trials and stale trials.
// Rows are template instantiations: no runtime switch before an mbarrier probe (failure mode 5).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

enum { QDIRECT = 0, KDIRECT, KDIRECTD, QRELAY, KRELAY, QFIRST, KFIRST, QPEER, KPEER, QOTHERW1, QOTHERW4, QOTHERLANE, KOTHERW1, QOTHERNF, TEMPTY, NSTORE, CSTORE, QOTHERXSM, KOTHERXSM, KFIRSTORD, QFIRSTORD, KFIRSTORD2, QFIRSTORD2, NSTOREAF, SSTOREAF, LACQAF, LRLXAF, LBRLX, LBRLXAF, LBACQAF, NROWS };
static const char* ROWNAMES[] = {"q_direct", "k_direct", "k_direct_d", "q_relay", "k_relay", "q_first", "k_first", "q_peer", "k_peer",
                                 "q_other_w1", "q_other_w4", "q_other_lane", "k_other_w1", "q_other_nofence", "t_empty", "n_store", "c_store",
                                 "q_other_xsm", "k_other_xsm", "k_first_order", "q_first_order", "k_first_order2", "q_first_order2",
                                 "n_store_af", "s_store_af", "l_acq_af", "l_rlx_af",
                                 "lb_rlx", "lb_rlx_af", "lb_acq_af"};

#define LIMIT "1048576"
#define NBINS 130
#define BINW 32
#define OUTW 280  // words per CTA: 0 fresh, 1 stale, 2 other, 3 trials, 4 stale trials, 5 long waits, 6 smid, 7 store words,
                  // 8 stale store words, 9 gap sum, 10 gap min, 11 gap max, 16.. bins trials, 16+NBINS.. bins stale trials
// shared layout (dynamic): ones [0,16K) f16 1.0; twos [16K,32K) f16 2.0; barriers at 32K: M +0, M2 +8, R +16, S +24,
// P +32, I +40; TMEM slot +48; M0 +56; target stamps +64 (two u64, by parity); B's flag +80; B's stamps +88 (two u64); F +104
#define BAR 32768u
#define DYN_BYTES (120u * 1024u)
#define F16C 0x41800000u  // 16.0f
#define F32C 0x42000000u  // 32.0f

__device__ __forceinline__ unsigned saddr(const void* p) { return (unsigned)__cvta_generic_to_shared(p); }
__device__ __forceinline__ unsigned mapa(unsigned a, unsigned r) {
  unsigned x; asm volatile("mapa.shared::cluster.u32 %0, %1, %2;" : "=r"(x) : "r"(a), "r"(r)); return x;
}
__device__ __forceinline__ unsigned crank() { unsigned r; asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(r)); return r; }
__device__ __forceinline__ unsigned smid() { unsigned r; asm volatile("mov.u32 %0, %%smid;" : "=r"(r)); return r; }
__device__ __forceinline__ unsigned long long clk() { unsigned long long c; asm volatile("mov.u64 %0, %%clock64;" : "=l"(c) :: "memory"); return c; }
__device__ __forceinline__ unsigned long long desc(unsigned a) {  // no swizzle, LBO 128, SBO 256, sm100 version bit (T935)
  return (unsigned long long)((a & 0x3ffffu) >> 4) | ((unsigned long long)(128u >> 4) << 16) | ((unsigned long long)(256u >> 4) << 32) | (1ull << 46);
}
__device__ __forceinline__ void mma(unsigned t, unsigned long long a, unsigned long long b, unsigned id, unsigned acc) {
  asm volatile("{ .reg .pred p; setp.ne.b32 p, %4, 0; tcgen05.mma.cta_group::1.kind::f16 [%0], %1, %2, %3, p; }"
               :: "r"(t), "l"(a), "l"(b), "r"(id), "r"(acc) : "memory");
}
#ifndef FLOOD
#define FLOOD 0  // 1: rank 0's warps 5-7 stream 128-bit shared loads over a far 32 KiB region during each trial (T821's lever),
                 // contending with the MMAs' shared operand reads so they complete later (NVFLAGS=-DFLOOD=1);
                 // 2: rank 0's warp 5 lane 0 issues 64 M128 N128 MMAs into columns 384-511 each trial, commits them onto
                 // its own barrier F and waits, sharing the tensor pipe with A's MMAs (NVFLAGS=-DFLOOD=2)
#endif
#ifndef NPADS
#define NPADS 8  // pad MMAs ahead of the target (build.sh: NVFLAGS=-DNPADS=32 widens every window)
#endif
__device__ __forceinline__ void pads(unsigned taddr, unsigned long long d1) {
  #pragma unroll
  for (int k = 0; k < NPADS; ++k) mma(taddr, d1, d1, 0x08400010u, k > 0 ? 1u : 0u);  // M128 N256, columns 0-255
}
__device__ __forceinline__ void commit_local(unsigned b) {
  asm volatile("tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [%0];" :: "r"(b) : "memory");
}
// Unbounded parity wait; res = 1 if it took more than LIMIT polls.
#define WAITX(res, addr, par, semsc)                                                              \
  asm volatile("{\n\t.reg .pred q;\n\t.reg .u32 n;\n\tmov.u32 n, 0;\n\t"                          \
               "LW:\n\tmbarrier.try_wait.parity." semsc ".shared::cta.b64 q, [%1], %2;\n\t"        \
               "@q bra LD;\n\tadd.u32 n, n, 1;\n\tbra LW;\n\t"                                     \
               "LD:\n\tsetp.gt.u32 q, n, " LIMIT ";\n\tselp.u32 %0, 1, 0, q;\n\t}"                \
               : "=r"(res) : "r"(addr), "r"(par) : "memory")

template <int ROW>
__global__ void __cluster_dims__(2, 1, 1) __launch_bounds__(256, 1)
probe(int iters, unsigned* payload, unsigned* flood, unsigned long long* out) {
  extern __shared__ __align__(1024) unsigned char smem[];
  constexpr bool PEER = ROW == QPEER || ROW == KPEER;
  constexpr bool RELAY = ROW == QRELAY || ROW == KRELAY;
  constexpr bool FIRST = ROW == QFIRST || ROW == KFIRST;
  constexpr bool OTHER = ROW == QOTHERW1 || ROW == QOTHERW4 || ROW == QOTHERLANE || ROW == KOTHERW1 || ROW == QOTHERNF;
  constexpr bool LOADR = ROW == LACQAF || ROW == LRLXAF;
  constexpr bool LB = ROW == LBRLX || ROW == LBRLXAF || ROW == LBACQAF;
  constexpr bool STORE = ROW == NSTORE || ROW == CSTORE || ROW == NSTOREAF || ROW == SSTOREAF || LOADR || LB;
  constexpr bool SPREAD = ROW == KDIRECTD || ROW == KFIRSTORD || ROW == KFIRSTORD2;
  constexpr bool ORD2 = ROW == KFIRSTORD2 || ROW == QFIRSTORD2;  // no pads: an N256 target at column 0, the N16 last MMA at 256
  constexpr bool ORD = ROW == KFIRSTORD || ROW == QFIRSTORD || ORD2;
  constexpr unsigned TCOL = ORD2 ? 0u : 256u, LCOL = ORD2 ? 256u : 320u;
  constexpr bool XSM = ROW == QOTHERXSM || ROW == KOTHERXSM;
  constexpr bool LOCALB = ROW == QOTHERW1 || ROW == QOTHERW4 || ROW == QOTHERLANE || ROW == KOTHERW1 || ROW == QOTHERNF;
  constexpr unsigned BWARP = ROW == QOTHERW4 ? 4u : ROW == QOTHERLANE ? 0u : 1u, BLANE = ROW == QOTHERLANE ? 1u : 0u;
  const unsigned me = crank(), warp = threadIdx.x / 32, lane = threadIdx.x % 32, cid = blockIdx.x / 2;
  const unsigned base = saddr(smem), ones = base, twos = base + 16384u, bars = base + BAR;
  const unsigned bM = bars, bM2 = bars + 8, bR = bars + 16, bS = bars + 24, bP = bars + 32, bI = bars + 40, bM0 = bars + 56;
  volatile unsigned* bflag = (volatile unsigned*)(smem + BAR + 80);
  volatile unsigned long long* tbs = (volatile unsigned long long*)(smem + BAR + 88);
  volatile unsigned long long* tiss = (volatile unsigned long long*)(smem + BAR + 64);
  unsigned long long* o = out + (size_t)OUTW * blockIdx.x;
  for (unsigned i = threadIdx.x; i < 4096u; i += 256u) { ((unsigned*)smem)[i] = 0x3c003c00u; ((unsigned*)smem)[4096u + i] = 0x40004000u; }
  if (threadIdx.x == 0) {
    for (int k = 0; k < 6; ++k) asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(bars + 8u * k) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(bM0) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(bars + 104u) : "memory");  // F (FLOOD=2)
    *bflag = 0;
    asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
    o[6] = smid();
  }
  if (lane == 0 && (warp == 0 || warp == 1 || warp == 2 || warp == 4)) {  // %warpid of A's, B's (w1, w4) and C's warps (T1452)
    unsigned wid; asm volatile("mov.u32 %0, %%warpid;" : "=r"(wid));
    o[12 + (warp == 4 ? 3u : warp)] = wid;
  }
  asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
  __syncthreads();
  if (me == 0 && warp == 0) {
    asm volatile("tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [%0], 512;" :: "r"(bars + 48) : "memory");
    asm volatile("tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;" ::: "memory");
  }
  asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
  asm volatile("barrier.cluster.arrive.release.aligned; barrier.cluster.wait.acquire.aligned;" ::: "memory");
  asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
  const unsigned taddr = *(volatile unsigned*)(smem + BAR + 48);
  const unsigned long long d1 = desc(ones), d2 = desc(twos);
  const unsigned pRemote = mapa(bP, 1), rRemote = mapa(bR, 0);
  if (me == 0 && threadIdx.x == 0) {  // the target once with 2.0, so trial 0's stale value is 32
    unsigned r;
    mma(taddr + 256u, d2, d1, 0x08040010u, 0u);
    commit_local(bI);
    WAITX(r, bI, 0u, "acquire.cta");
  }
  asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
  asm volatile("barrier.cluster.arrive.release.aligned; barrier.cluster.wait.acquire.aligned;" ::: "memory");
  asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");

  unsigned long long fresh = 0, stale = 0, other = 0, trials = 0, stalet = 0, lng = 0, sw = 0, ssw = 0, gmax = 0, lastst = 0, inv = 0, gbn = 0, gbmax = 0;
  long long gbsum = 0, gbmin = 0x7fffffffffffffffll;
  long long gsum = 0, gmin = 0x7fffffffffffffffll;
  unsigned long long bt[NBINS], bs[NBINS];
  for (int b = 0; b < NBINS; ++b) { bt[b] = 0; bs[b] = 0; }
  unsigned* lines = payload + (size_t)cid * (size_t)iters * 8u * 32u;
  unsigned fl_sink = 0;  // fresh lines: trial t uses lines 8t..8t+7 (T553)
  for (int t = 0; t < iters; ++t) {
    const unsigned par = (unsigned)t & 1u;
    const unsigned fv = par ? F32C : F16C, sv = par ? F16C : F32C;
    unsigned long long tobs = 0;
    unsigned s = 0, f = 0, x = 0, w = 0, s2 = 0;
    (void)x;
    if (me == 0 && warp == 0) {
      if (lane == 0) {  // A
        const unsigned long long da = par ? d2 : d1;
        if (STORE) {
          unsigned* l = lines + (size_t)t * 8u * 32u;
          const unsigned long long t0 = clk(), d = ((((unsigned)t * 2654435761u) ^ (cid * 40503u)) >> 20) & 511u;
          while (clk() - t0 < d) {}  // land the stores inside the flood burst at a varying point
          if (LB) {  // load direction: the loads, (fence), the empty commit, then the loaded values stored after the commit
            unsigned v[8];
            #pragma unroll
            for (int j = 0; j < 8; ++j) {
              if (ROW == LBACQAF) asm volatile("ld.acquire.gpu.global.u32 %0, [%1];" : "=r"(v[j]) : "l"(__cvta_generic_to_global(l + 32 * j)) : "memory");
              else                asm volatile("ld.relaxed.gpu.global.u32 %0, [%1];" : "=r"(v[j]) : "l"(__cvta_generic_to_global(l + 32 * j)) : "memory");
            }
            if (ROW != LBRLX) asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
            asm volatile("tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [%0];" :: "r"(pRemote) : "memory");
            #pragma unroll
            for (int j = 0; j < 8; ++j) asm volatile("st.global.u32 [%0], %1;" :: "l"(__cvta_generic_to_global(l + 32 * j + 16)), "r"(v[j]) : "memory");
          } else {
          unsigned lv = 0;
          if (ROW == LACQAF) asm volatile("ld.acquire.gpu.global.u32 %0, [%1];" : "=r"(lv) : "l"(__cvta_generic_to_global(l + 1)) : "memory");
          else if (ROW == LRLXAF) asm volatile("ld.relaxed.gpu.global.u32 %0, [%1];" : "=r"(lv) : "l"(__cvta_generic_to_global(l + 1)) : "memory");
          else if (ROW == SSTOREAF) {
            #pragma unroll
            for (int j = 0; j < 8; ++j) asm volatile("st.relaxed.gpu.global.u32 [%0], %1;" :: "l"(__cvta_generic_to_global(l + 32 * j)), "r"((unsigned)t + 1u) : "memory");
          } else {
            #pragma unroll
            for (int j = 0; j < 8; ++j) asm volatile("st.global.u32 [%0], %1;" :: "l"(__cvta_generic_to_global(l + 32 * j)), "r"((unsigned)t + 1u) : "memory");
          }
          if (ROW == NSTOREAF || ROW == SSTOREAF || LOADR) asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
          if (ROW != CSTORE) asm volatile("tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [%0];" :: "r"(pRemote) : "memory");
          else               asm volatile("mbarrier.arrive.release.cluster.shared::cluster.b64 _, [%0];" :: "r"(pRemote) : "memory");
          if (LOADR) asm volatile("st.global.u32 [%0], %1;" :: "l"(__cvta_generic_to_global(l + 3)), "r"(lv) : "memory");  // keeps the load
          }
        } else if (FIRST) {  // the target opens the group after an earlier commit, so it is pending behind the earlier pads
          pads(taddr, d1);
          commit_local(bM0);
          mma(taddr + 256u, da, d1, 0x08040010u, 0u);
          tiss[par] = clk();
          if (ROW == KFIRST) asm volatile("mbarrier.arrive.relaxed.cta.shared::cta.b64 _, [%0];" :: "r"(bM) : "memory");
          pads(taddr, d1);
          if (ROW == QFIRST) commit_local(bM);
        } else if (ORD) {  // a larger target (N64 behind the pads, or N256 alone) then a smaller last MMA (N16): completion order
          if (!ORD2) { pads(taddr, d1); commit_local(bM0); }
          mma(taddr + TCOL, da, d1, ORD2 ? 0x08400010u : 0x08100010u, 0u);
          tiss[par] = clk();
          mma(taddr + LCOL, da, d1, 0x08040010u, 0u);
          if (ROW == KFIRSTORD || ROW == KFIRSTORD2) asm volatile("mbarrier.arrive.relaxed.cta.shared::cta.b64 _, [%0];" :: "r"(bM) : "memory");
          else commit_local(bM);
        } else if (ROW == TEMPTY) {  // no MMA: the empty commit's own latency
          tiss[par] = clk();
          commit_local(bM);
        } else {
          pads(taddr, d1);
          mma(taddr + 256u, da, d1, 0x08040010u, 0u);
          tiss[par] = clk();
          if (ROW == QDIRECT || ROW == QRELAY) commit_local(bM);
          else if (ROW == KDIRECT || ROW == KDIRECTD || ROW == KRELAY) asm volatile("mbarrier.arrive.relaxed.cta.shared::cta.b64 _, [%0];" :: "r"(bM) : "memory");
          else if (ROW == QPEER) asm volatile("tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [%0];" :: "r"(pRemote) : "memory");
          else if (ROW == KPEER) asm volatile("mbarrier.arrive.relaxed.cluster.shared::cluster.b64 _, [%0];" :: "r"(pRemote) : "memory");
          else if (ROW == QOTHERNF) *bflag = (unsigned)t + 1u;  // a plain shared store; no tcgen05 fence, no release
          else if (XSM) {  // B is in rank 1, on another SM
            asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
            asm volatile("mbarrier.arrive.release.cluster.shared::cluster.b64 _, [%0];" :: "r"(mapa(bS, 1)) : "memory");
          }
          else if (ROW == QOTHERW1 || ROW == QOTHERW4 || ROW == KOTHERW1) {
            asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
            asm volatile("mbarrier.arrive.release.cta.shared::cta.b64 _, [%0];" :: "r"(bS) : "memory");
          }
        }
      }
      if (ROW == QOTHERLANE) {  // B is lane 1 of A's warp
        asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
        __syncwarp();
        asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
        if (lane == BLANE) { commit_local(bM); tbs[par] = clk(); }
      }
      if (lane == 0) {  // A's drain
        commit_local(bM2);
        WAITX(w, bM2, par, "acquire.cta");
      }
    } else if (OTHER && ROW != QOTHERLANE && me == 0 && warp == BWARP && lane == BLANE) {  // B
      if (ROW == QOTHERNF) {  // polls the plain flag, then commits: nothing in PTX orders A's MMA before this commit
        while (*bflag != (unsigned)t + 1u) {}
        commit_local(bM);
        tbs[par] = clk();
      } else {
        WAITX(w, bS, par, "acquire.cta");
        asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
        if (ROW == KOTHERW1) asm volatile("mbarrier.arrive.relaxed.cta.shared::cta.b64 _, [%0];" :: "r"(bM) : "memory");
        else commit_local(bM);
        tbs[par] = clk();
      }
    } else if (XSM && me == 1 && warp == 0 && lane == 0) {  // B in rank 1: its commit tracks nothing; it arrives on rank 0's M
      WAITX(w, bS, par, "acquire.cluster");
      asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
      if (ROW == QOTHERXSM) asm volatile("tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [%0];" :: "r"(mapa(bM, 0)) : "memory");
      else asm volatile("mbarrier.arrive.relaxed.cluster.shared::cluster.b64 _, [%0];" :: "r"(mapa(bM, 0)) : "memory");
    } else if (RELAY && me == 0 && warp == 3 && lane == 0) {  // W
      WAITX(w, bM, par, "acquire.cta");
      asm volatile("mbarrier.arrive.release.cta.shared::cta.b64 _, [%0];" :: "r"(bR) : "memory");
    } else if ((PEER || STORE) && me == 1 && warp == 0 && lane == 0) {  // V
      WAITX(w, bP, par, "acquire.cluster");
      if (PEER) asm volatile("mbarrier.arrive.release.cluster.shared::cluster.b64 _, [%0];" :: "r"(rRemote) : "memory");
      else if (LB) {  // load direction: V's stores of t + 1 after its acquire wait (T236: st.relaxed.gpu)
        unsigned* l = lines + (size_t)t * 8u * 32u;
        #pragma unroll
        for (int j = 0; j < 8; ++j) asm volatile("st.relaxed.gpu.global.u32 [%0], %1;" :: "l"(__cvta_generic_to_global(l + 32 * j)), "r"((unsigned)t + 1u) : "memory");
      } else {
        const unsigned* l = lines + (size_t)t * 8u * 32u;
        #pragma unroll
        for (int j = 0; j < 8; ++j) {
          unsigned v;
          asm volatile("ld.global.cg.u32 %0, [%1];" : "=r"(v) : "l"(__cvta_generic_to_global(l + 32 * j)) : "memory");
          ssw += v != (unsigned)t + 1u;
        }
        sw += 8;
      }
    } else if (FLOOD == 2 && !STORE && me == 0 && warp == 5) {  // MMA flood (FLOOD=2 builds)
      if (lane == 0) {
        #pragma unroll 4
        for (int k = 0; k < 64; ++k) mma(taddr + 384u, d1, d1, 0x08200010u, k > 0 ? 1u : 0u);
        commit_local(bars + 104u);
        WAITX(w, bars + 104u, par, "acquire.cta");
      }
    } else if (FLOOD == 1 && !STORE && me == 0 && warp >= 5) {  // shared-load flood (FLOOD=1 builds)
      const unsigned far = base + 65536u + lane * 16u;
      unsigned a0 = 0, a1 = 0, a2 = 0, a3 = 0;
      #pragma unroll 8
      for (unsigned k = 0; k < 2048u; ++k) {
        unsigned x0, x1, x2, x3;
        asm volatile("ld.shared.v4.u32 {%0,%1,%2,%3}, [%4];" : "=r"(x0), "=r"(x1), "=r"(x2), "=r"(x3) : "r"(far + ((k * 512u + warp * 4096u) & 32767u)) : "memory");
        a0 ^= x0; a1 += x1; a2 ^= x2; a3 += x3;
      }
      fl_sink ^= a0 + a1 + a2 + a3;
    } else if (STORE && me == 0 && warp >= 4) {  // a global store burst from the writer's SM each trial (T553's lever)
      unsigned* fl = flood + ((size_t)blockIdx.x * 4u + (warp - 4u)) * 32u * 256u + lane;
      #pragma unroll 4
      for (int k = 0; k < 64; ++k) asm volatile("st.global.u32 [%0], %1;" :: "l"(__cvta_generic_to_global(fl + 32u * (unsigned)(k & 255))), "r"((unsigned)(t + k)) : "memory");
    } else if (!STORE && me == 0 && warp == 2) {  // C, whole warp
      if (RELAY) WAITX(w, bR, par, "acquire.cta");
      else if (PEER) WAITX(w, bR, par, "acquire.cluster");
      else if (XSM) WAITX(w, bM, par, "acquire.cluster");
      else WAITX(w, bM, par, "acquire.cta");
      if (SPREAD) {
        const unsigned long long t0 = clk(), d = ((((unsigned)t * 2654435761u) ^ (cid * 40503u)) >> 20) & 4095u;
        while (clk() - t0 < d) {}
      }
      asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
      tobs = clk();
      unsigned r[16];
      asm volatile("tcgen05.ld.sync.aligned.32x32b.x16.b32 {%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15}, [%16];\n\t"
                   "tcgen05.wait::ld.sync.aligned;"
                   : "=r"(r[0]), "=r"(r[1]), "=r"(r[2]), "=r"(r[3]), "=r"(r[4]), "=r"(r[5]), "=r"(r[6]), "=r"(r[7]),
                     "=r"(r[8]), "=r"(r[9]), "=r"(r[10]), "=r"(r[11]), "=r"(r[12]), "=r"(r[13]), "=r"(r[14]), "=r"(r[15])
                   : "r"(taddr + TCOL + (64u << 16)) : "memory");
      #pragma unroll
      for (int c = 0; c < 16; ++c) { f += r[c] == fv; s += r[c] == sv; x += r[c] != fv && r[c] != sv; }
      if (ORD) {  // the last (smaller) MMA's columns, loaded after the first load has returned
        asm volatile("tcgen05.ld.sync.aligned.32x32b.x16.b32 {%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15}, [%16];\n\t"
                     "tcgen05.wait::ld.sync.aligned;"
                     : "=r"(r[0]), "=r"(r[1]), "=r"(r[2]), "=r"(r[3]), "=r"(r[4]), "=r"(r[5]), "=r"(r[6]), "=r"(r[7]),
                       "=r"(r[8]), "=r"(r[9]), "=r"(r[10]), "=r"(r[11]), "=r"(r[12]), "=r"(r[13]), "=r"(r[14]), "=r"(r[15])
                     : "r"(taddr + LCOL + (64u << 16)) : "memory");
        #pragma unroll
        for (int c = 0; c < 16; ++c) s2 += r[c] != fv;
      }
    }
    lng += w;
    asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
    asm volatile("barrier.cluster.arrive.release; barrier.cluster.wait.acquire;" ::: "memory");
    asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
    if (!STORE && me == 0 && warp == 2) {
      const unsigned ts = __reduce_add_sync(0xffffffffu, s), tf = __reduce_add_sync(0xffffffffu, f), tx = __reduce_add_sync(0xffffffffu, x);
      const unsigned ts2 = __reduce_add_sync(0xffffffffu, s2);
      if (lane == 0) {
        fresh += tf; stale += ts; other += tx; trials++; stalet += ts > 0;
        const long long gap = (long long)(tobs - tiss[par]);
        gsum += gap; gmin = gap < gmin ? gap : gmin; gmax = gap > (long long)gmax ? (unsigned long long)gap : gmax;
        const int b = gap < 0 ? 0 : (gap / BINW + 1 < NBINS - 1 ? (int)(gap / BINW + 1) : NBINS - 1);
        bt[b]++; bs[b] += ts > 0;
        lastst += ts2 > 0; inv += ts > 0 && ts2 == 0;  // k_first_order: the last MMA complete, the earlier target not
        if (LOCALB) {
          const long long gb = (long long)(tobs - tbs[par]);
          gbn++; gbsum += gb; gbmin = gb < gbmin ? gb : gbmin; gbmax = gb > (long long)gbmax ? (unsigned long long)gb : gbmax;
        }
      }
    }
  }
  if (lng) atomicAdd(o + 5, lng);
  if (FLOOD == 1 && fl_sink == 0x9e3779b9u) atomicAdd(o + 5, 1ull);  // keeps the flood's loads live
  if (!STORE && me == 0 && warp == 2 && lane == 0) {
    o[0] = fresh; o[1] = stale; o[2] = other; o[3] = trials; o[4] = stalet; o[9] = (unsigned long long)gsum; o[10] = (unsigned long long)gmin; o[11] = gmax;
    for (int b = 0; b < NBINS; ++b) { o[16 + b] = bt[b]; o[16 + NBINS + b] = bs[b]; }
    o[7] = lastst; o[8] = inv; o[276] = gbn; o[277] = (unsigned long long)gbsum; o[278] = (unsigned long long)gbmin; o[279] = gbmax;
  }
  if (STORE && me == 1 && warp == 0 && lane == 0) { o[7] = sw; o[8] = ssw; }
  asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
  __syncthreads();
  asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
  if (me == 0 && warp == 0) asm volatile("tcgen05.dealloc.cta_group::1.sync.aligned.b32 %0, 512;" :: "r"(taddr) : "memory");
  asm volatile("barrier.cluster.arrive.release.aligned; barrier.cluster.wait.acquire.aligned;" ::: "memory");
}

typedef void (*Kern)(int, unsigned*, unsigned*, unsigned long long*);
struct Row { const char* name; Kern k; };
static std::vector<Row> table() {
  return {{ROWNAMES[QDIRECT], probe<QDIRECT>}, {ROWNAMES[KDIRECT], probe<KDIRECT>}, {ROWNAMES[KDIRECTD], probe<KDIRECTD>},
          {ROWNAMES[QRELAY], probe<QRELAY>}, {ROWNAMES[KRELAY], probe<KRELAY>}, {ROWNAMES[QFIRST], probe<QFIRST>},
          {ROWNAMES[KFIRST], probe<KFIRST>}, {ROWNAMES[QPEER], probe<QPEER>}, {ROWNAMES[KPEER], probe<KPEER>},
          {ROWNAMES[QOTHERW1], probe<QOTHERW1>}, {ROWNAMES[QOTHERW4], probe<QOTHERW4>}, {ROWNAMES[QOTHERLANE], probe<QOTHERLANE>},
          {ROWNAMES[KOTHERW1], probe<KOTHERW1>}, {ROWNAMES[QOTHERNF], probe<QOTHERNF>}, {ROWNAMES[TEMPTY], probe<TEMPTY>},
          {ROWNAMES[NSTORE], probe<NSTORE>}, {ROWNAMES[CSTORE], probe<CSTORE>},
          {ROWNAMES[QOTHERXSM], probe<QOTHERXSM>}, {ROWNAMES[KOTHERXSM], probe<KOTHERXSM>}, {ROWNAMES[KFIRSTORD], probe<KFIRSTORD>},
          {ROWNAMES[QFIRSTORD], probe<QFIRSTORD>}, {ROWNAMES[KFIRSTORD2], probe<KFIRSTORD2>}, {ROWNAMES[QFIRSTORD2], probe<QFIRSTORD2>},
          {ROWNAMES[NSTOREAF], probe<NSTOREAF>}, {ROWNAMES[SSTOREAF], probe<SSTOREAF>}, {ROWNAMES[LACQAF], probe<LACQAF>}, {ROWNAMES[LRLXAF], probe<LRLXAF>},
          {ROWNAMES[LBRLX], probe<LBRLX>}, {ROWNAMES[LBRLXAF], probe<LBRLXAF>}, {ROWNAMES[LBACQAF], probe<LBACQAF>}};
}

#define CK(x) do { cudaError_t e_ = (x); if (e_) { printf("CUDA error %s at %s:%d\n", cudaGetErrorString(e_), __FILE__, __LINE__); return 1; } } while (0)

int main(int argc, char** argv) {
  // usage: test [iters] [launches] [row-prefix ...]
  const int iters = argc > 1 ? atoi(argv[1]) : 20000;
  const int launches = argc > 2 ? atoi(argv[2]) : 2;
  std::vector<std::string> want;
  for (int a = 3; a < argc; a++) want.push_back(argv[a]);
  cudaDeviceProp pr; CK(cudaGetDeviceProperties(&pr, 0));
  int drv = 0; cudaDriverGetVersion(&drv);
  printf("device=%s sm_count=%d cc=%d.%d driver=%d iters=%d launches=%d dyn=%u npads=%d flood=%d\n", pr.name, pr.multiProcessorCount, pr.major, pr.minor, drv, iters, launches, DYN_BYTES, NPADS, FLOOD);
  const int maxcta = 160;  // at least one CTA per SM of the B300 (148)
  unsigned *payload, *flood; unsigned long long* out;
  const size_t payBytes = (size_t)(maxcta / 2) * (size_t)iters * 8u * 32u * 4u;
  CK(cudaMalloc(&payload, payBytes));
  CK(cudaMalloc(&flood, (size_t)maxcta * 4u * 32u * 256u * 4u));
  CK(cudaMalloc(&out, (size_t)maxcta * OUTW * 8));
  std::vector<unsigned long long> h((size_t)maxcta * OUTW);
  for (const Row& row : table()) {
    bool on = want.empty();
    for (const auto& w : want) on |= std::string(row.name).compare(0, w.size(), w) == 0;
    if (!on) continue;
    CK(cudaFuncSetAttribute(row.k, cudaFuncAttributeMaxDynamicSharedMemorySize, (int)DYN_BYTES));
    cudaLaunchConfig_t q = {}; q.gridDim = dim3(2, 1, 1); q.blockDim = dim3(256, 1, 1); q.dynamicSmemBytes = DYN_BYTES;
    int ncl = 0; CK(cudaOccupancyMaxActiveClusters(&ncl, (void*)row.k, &q));
    if (ncl <= 0 || ncl * 2 > maxcta) { printf("%s: cluster capacity %d\n", row.name, ncl); return 1; }
    unsigned long long fresh = 0, stale = 0, other = 0, trials = 0, stalet = 0, lng = 0, sw = 0, ssw = 0, gmax = 0, same_sm = 0, bt[NBINS] = {}, bs[NBINS] = {};
    unsigned long long lastst = 0, inv = 0, gbn = 0, gbmax = 0, sp1 = 0, sp4 = 0, ncta0 = 0; long long gbsum = 0, gbmin = 0x7fffffffffffffffll;
    long long gsum = 0, gmin = 0x7fffffffffffffffll;
    unsigned long long lbw = 0, lbn = 0, lbo = 0, lbx = 0;  // lb rows: loads, loads returning V's t + 1, returning 0, other
    for (int l = 0; l < launches; l++) {
      CK(cudaMemset(payload, 0, payBytes));
      CK(cudaMemset(out, 0, h.size() * 8));
      cudaLaunchConfig_t cfg = q; cfg.gridDim = dim3(2 * ncl, 1, 1);
      CK(cudaLaunchKernelEx(&cfg, row.k, iters, payload, flood, out));
      cudaError_t e = cudaDeviceSynchronize();
      if (e) { printf("%s: CUDA error %s\n", row.name, cudaGetErrorString(e)); return 1; }
      CK(cudaMemcpy(h.data(), out, h.size() * 8, cudaMemcpyDeviceToHost));
      if (std::string(row.name).compare(0, 3, "lb_") == 0) {  // A stored its 8 loaded values in word 16 of each line
        const size_t n = (size_t)ncl * (size_t)iters * 256u;
        std::vector<unsigned> pay(n);
        CK(cudaMemcpy(pay.data(), payload, n * 4, cudaMemcpyDeviceToHost));
        for (size_t c = 0; c < (size_t)ncl; c++)
          for (size_t t = 0; t < (size_t)iters; t++)
            for (int j = 0; j < 8; j++) {
              const unsigned v = pay[(c * iters + t) * 256u + 32u * j + 16u];
              lbw++; lbn += v == (unsigned)t + 1u; lbo += v == 0u; lbx += v != 0u && v != (unsigned)t + 1u;
            }
      }
      for (int c = 0; c < ncl; c++) {
        const unsigned long long* r0 = &h[(size_t)OUTW * (2 * c)];
        const unsigned long long* r1 = &h[(size_t)OUTW * (2 * c + 1)];
        fresh += r0[0]; stale += r0[1]; other += r0[2]; trials += r0[3]; stalet += r0[4]; lng += r0[5] + r1[5];
        sw += r1[7]; ssw += r1[8]; gsum += (long long)r0[9];
        if (r0[3]) { gmin = (long long)r0[10] < gmin ? (long long)r0[10] : gmin; gmax = r0[11] > gmax ? r0[11] : gmax; }
        for (int b = 0; b < NBINS; b++) { bt[b] += r0[16 + b]; bs[b] += r0[16 + NBINS + b]; }
        same_sm += r0[6] == r1[6];
        lastst += r0[7]; inv += r0[8]; gbn += r0[276]; gbsum += (long long)r0[277];
        if (r0[276]) { gbmin = (long long)r0[278] < gbmin ? (long long)r0[278] : gbmin; gbmax = r0[279] > gbmax ? r0[279] : gbmax; }
        ncta0++; sp1 += r0[13] % 4 == r0[12] % 4; sp4 += r0[15] % 4 == r0[12] % 4;
      }
    }
    printf("ROW %-12s clusters %d launches %d trials %llu cells %llu fresh %llu stale %llu other %llu stale_trials %llu long %llu same_sm %llu",
           row.name, ncl, launches, trials, trials * 512ull, fresh, stale, other, stalet, lng, same_sm);
    if (sw) printf(" store_words %llu store_stale %llu", sw, ssw);
    if (lbw) printf(" lb_loads %llu lb_new %llu lb_old %llu lb_other %llu", lbw, lbn, lbo, lbx);
    printf(" rank0_ctas %llu warp1_same_subpartition %llu warp4_same_subpartition %llu", ncta0, sp1, sp4);
    if (std::string(row.name).find("first_order") != std::string::npos) printf(" last_stale_trials %llu inversions %llu", lastst, inv);
    if (gbn) printf(" gapB_mean %.0f gapB_min %lld gapB_max %llu", (double)gbsum / gbn, gbmin, gbmax);
    if (trials) {
      printf(" gap_mean %.0f gap_min %lld gap_max %llu\n  bins(lo:trials/stale)", (double)gsum / trials, gmin, gmax);
      for (int b = 0; b < NBINS; b++) if (bt[b]) printf(" %d:%llu/%llu", b == 0 ? -1 : (b - 1) * BINW, bt[b], bs[b]);
    }
    printf("\n");
    fflush(stdout);
  }
  return 0;
}
