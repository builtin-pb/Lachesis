// tmem-release, consumer side (ours, T1522): does a Tensor Memory operation stay after an acquire load of a
// flag when tcgen05.fence::after_thread_sync is left out (S:41264-41265; S:41311-41312)?
//
// test.cu (T1508) asked about the producer's before-fence; here the producer keeps PTX's pattern and the consumer's
// after-fence is in question. Warps 0 (producer) and 4 (consumer) of one CTA share Tensor Memory lanes 0-31
// (S:41652-41665). Per trial t:
//   both:     tcgen05.fence::before_thread_sync; bar.sync 1, 64; tcgen05.fence::after_thread_sync   (rendezvous)
//   producer: spin d in [0, D0); t0; its access of the cell (16 columns); its wait (wait::st or wait::ld);
//             tcgen05.fence::before_thread_sync; td; the flag's release (value base + t + 1); t1
//   consumer: the row's wait for the flag (SH); [fence.acquire.cta (SY rfence)]; [tcgen05.fence::after_thread_sync
//             (CP F)]; tc; its operation (OP); the operation's completion; the check
// OP (the consumer's operation; the producer does the other access of the cell):
//   ld   consumer tcgen05.ld.x16; producer tcgen05.st.x16 of vnew. Wrong: the consumer read vold.
//   st   consumer tcgen05.st.x16 of vnew; producer tcgen05.ld.x16. Wrong: the producer read vnew.
//   mma  consumer (lane 0) tcgen05.mma kind::f16 M128 N16 K16, D = the cell (columns 0-15, lanes 0-127), accumulating,
//        A and B all 1.0 in shared memory, so D += 16; committed to an mbarrier, waited for (bounded), then
//        tcgen05.fence::after_thread_sync and tcgen05.ld of lanes 0-31. The producer stores P = 64 (t + 1) as f32 into
//        lanes 0-31. Right: P + 16. Wrong: 64 t + 32 (the MMA read the previous trial's cell) or P (the MMA read and
//        wrote before the producer's store, which overwrote it).
// SY (flag; producer's release / consumer's load):
//   cta      st.release.cta.shared      / ld.acquire.cta.shared
//   cluster  st.release.cluster.shared  / ld.acquire.cluster.shared
//   gpu      st.release.gpu.global      / ld.acquire.gpu.global
//   rfence   st.release.cta.shared      / ld.relaxed.cta.shared, then fence.acquire.cta after the wait
//   relaxed  st.release.cta.shared      / ld.relaxed.cta.shared, no fence at all (nothing in PTX orders the operation)
// SH (the consumer's wait; every path reaches the operation, timed-out or unseen trials are counted, not judged):
//   L  bounded loop (#pragma unroll 1), at most 2^16 loads
//   U  the same loop unrolled 4 times
//   O  once-tested: spin e in [0, E0), one load, and only if it missed, the bounded loop (the first test peeled)
//   N  no branch: spin e in [0, E0), one load, the operation; a trial counts only if that load saw the flag
//   P  lane 0 alone runs L's loop, then __syncwarp() (bar.warp.sync), then the warp's operation
//   PN lane 0 alone does N's one load (predicated, no branch), then the warp's operation; judged by lane 0's value
// CP (position; Q and F are the question and PTX's pattern, E and R calibrations):
//   Q  no after-fence (the question)        F  after-fence before the operation (PTX's pattern)
//   E  the operation before the wait        R  producer: release, spin dr, then its access (flag before the access);
//                                              consumer with the after-fence
// Pending probe: gap = tc - td on the SM's clock, binned per counted trial and per wrong trial (test.cu's edges).
// Levers: geometry (1 CTA/SM, or 2), flood (every warp but 0 and 4: 1 loads Tensor Memory columns 160-191 of its own
// lanes; 2 loads and stores shared memory with 32-way bank conflicts), D0, E0, dr.
// Nothing hangs on purpose: every wait is bounded and counted, and the host stops a launch after 20 s.
#define TMEM_HELPERS_ONLY
#include "test.cu"

enum { OP_LD = 0, OP_ST = 1, OP_MMA = 2, NOPS = 3 };
enum { SY_CTA = 0, SY_CLUSTER = 1, SY_GPU = 2, SY_RFENCE = 3, SY_RELAXED = 4, NSY = 5 };
enum { SH_L = 0, SH_U = 1, SH_O = 2, SH_N = 3, SH_P = 4, SH_PN = 5, NSH = 6 };
enum { CP_Q = 0, CP_F = 1, CP_E = 2, CP_R = 3, NCP = 4 };
enum { K_TRIALS, K_SEEN, K_WRONG, K_LOST, K_GARBAGE, K_UWRONG, K_POLLS, K_FLOODIT, K_RESIDENT, K_MMATMO, K_SINK,
       K_DT1, K_DTD, K_BIN, K_WBIN = K_BIN + NBIN, K_N = K_WBIN + NBIN };
static const char* OP_NAME[NOPS] = {"ld", "st", "mma"};
static const char* SY_NAME[NSY] = {"cta", "cluster", "gpu", "rfence", "relaxed"};
static const char* SH_NAME[NSH] = {"L", "U", "O", "N", "P", "PN"};
static const char* CP_NAME[NCP] = {"Q", "F", "E", "R"};
// Per-trial check bits: 1 wrong (old value), 2 garbage, 4 wrong (MMA's write lost).
#define CREC (48 * 1024)

struct CParams {
  unsigned long long* cnt;
  unsigned* gflag;
  unsigned* smcount;
  int trials;
  int flood;
  unsigned d0, e0, dr, base;
};

template <int SY> DEV uint32_t flagld(uint32_t fs, uint64_t fg) {
  uint32_t v;
  if constexpr (SY == SY_GPU)
    asm volatile("ld.acquire.gpu.global.u32 %0, [%1];" : "=r"(v) : "l"(fg) : "memory");
  else if constexpr (SY == SY_CLUSTER)
    asm volatile("ld.acquire.cluster.shared::cta.u32 %0, [%1];" : "=r"(v) : "r"(fs) : "memory");
  else if constexpr (SY == SY_CTA)
    asm volatile("ld.acquire.cta.shared::cta.u32 %0, [%1];" : "=r"(v) : "r"(fs) : "memory");
  else
    asm volatile("ld.relaxed.cta.shared::cta.u32 %0, [%1];" : "=r"(v) : "r"(fs) : "memory");
  return v;
}
template <int SY> __host__ __device__ constexpr int rel_of() { return SY == SY_GPU ? REL_GPU : SY == SY_CLUSTER ? REL_CLUSTER : REL_CTA; }

// The consumer's wait (SH); returns the last value loaded.
// P and PN: only lane 0 loads; the other lanes return 0 and the trial is judged by lane 0's value.
template <int SY, int SH>
DEV uint32_t await(uint32_t fs, uint64_t fg, uint32_t fv, uint32_t e, uint32_t& polls, int lane) {
  uint32_t v = 0;
  int n = 0;
  if constexpr (SH == SH_L) {
#pragma unroll 1
    for (n = 0; n < POLL_MAX;) {
      v = flagld<SY>(fs, fg);
      n++;
      if (v == fv) break;
    }
  } else if constexpr (SH == SH_U) {
#pragma unroll 4
    for (n = 0; n < POLL_MAX;) {
      v = flagld<SY>(fs, fg);
      n++;
      if (v == fv) break;
    }
  } else if constexpr (SH == SH_O) {
    spin(e);
    v = flagld<SY>(fs, fg);
    n = 1;
    if (v != fv) {
#pragma unroll 1
      for (; n < POLL_MAX;) {
        v = flagld<SY>(fs, fg);
        n++;
        if (v == fv) break;
      }
    }
  } else if constexpr (SH == SH_N) {
    spin(e);
    v = flagld<SY>(fs, fg);
    n = 1;
  } else if constexpr (SH == SH_P) {
    if (lane == 0) {
#pragma unroll 1
      for (n = 0; n < POLL_MAX;) {
        v = flagld<SY>(fs, fg);
        n++;
        if (v == fv) break;
      }
    }
    __syncwarp();
  } else {
    spin(e);
    if (lane == 0) {
      v = flagld<SY>(fs, fg);
      n = 1;
    }
  }
  polls += (uint32_t)n;
  return v;
}

DEV uint32_t f32b(uint32_t x) { return __float_as_uint((float)x); }

template <int OP, int SY, int SH, int CP>
__global__ void __launch_bounds__(256, 1) kc(CParams p) {
  extern __shared__ __align__(1024) uint8_t dsm[];
  __shared__ uint32_t s_taddr;
  __shared__ __align__(8) unsigned long long s_mbar;
  __shared__ __align__(128) uint32_t s_flag[32];
  __shared__ __align__(128) uint32_t s_done[32];
  uint32_t* rec_td = (uint32_t*)(dsm + CREC);  // producer: td per trial
  uint32_t* rec_tc = rec_td + TMAX;            // consumer: tc per trial
  uint32_t* rec_w = rec_tc + TMAX;             // the side that checks: check bits
  uint32_t* rec_s = rec_w + TMAX;              // consumer: 1 if its (last) load saw the flag
  const int tid = threadIdx.x, w = tid >> 5, lane = tid & 31;
  const uint32_t fs = (uint32_t)__cvta_generic_to_shared(&s_flag[0]);
  const uint32_t mb = (uint32_t)__cvta_generic_to_shared(&s_mbar);
  unsigned* gf = p.gflag + blockIdx.x * 64;
  const uint64_t fg = (uint64_t)__cvta_generic_to_global(gf);
  uint32_t smid;
  asm volatile("mov.u32 %0, %%smid;" : "=r"(smid));
  // MMA operands: A (16 KiB) and B (from 16 KiB) all f16 1.0.
  if constexpr (OP == OP_MMA)
    for (int i = tid; i < 48 * 1024 / 4; i += 256) ((uint32_t*)dsm)[i] = 0x3C003C00u;
  if (tid == 0) {
    s_flag[0] = 0;
    s_done[0] = 0;
    *(volatile unsigned*)gf = 0;
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" ::"r"(mb) : "memory");
    unsigned r = atomicAdd(&p.smcount[smid], 1u) + 1u;
    atomicMax(&p.cnt[K_RESIDENT], (unsigned long long)r);
  }
  if (w == 0) {
    asm volatile("tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [%0], %1;" ::"r"(
                     (uint32_t)__cvta_generic_to_shared(&s_taddr)), "r"(256u)
                 : "memory");
    asm volatile("tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;" ::: "memory");
  }
  asm volatile("fence.proxy.async.shared::cta;" ::: "memory");  // the MMA reads A and B through the async proxy
  before();
  __syncthreads();
  after();
  const uint32_t ta = s_taddr;
  const uint32_t cell = ta + COL_CELL;
  // Initial cell: lanes 0-31 by the side that writes them in the trials (MMA: 16.0, as if trial -1 left P + 16 = 16);
  // MMA rows: lanes 32-127 zero (warps 1-3).
  if constexpr (OP == OP_MMA) {
    if (w == 0 || (w >= 1 && w <= 3)) {
      st16(ta + ((uint32_t)(w * 32) << 16) + COL_CELL, w == 0 ? f32b(16u) : 0u);
      wait_st();
    }
  } else if ((OP == OP_LD && w == 0) || (OP == OP_ST && w == 4)) {
    st16(cell, 1u);
    wait_st();
  }
  before();
  __syncthreads();
  after();
  const int T = p.trials;
  uint32_t polls = 0, floodit = 0, mmatmo = 0, dt1 = 0, dtd = 0, sink = 0;

  if (w == 0 || w == 4) {
    for (int t = 0; t < T; t++) {
      const uint32_t fv = p.base + (uint32_t)t + 1u;
      const uint32_t vold = 2u * (uint32_t)t + 1u, vnew = 2u * (uint32_t)t + 3u;
      before();
      bar1();
      after();
      if (w == 0) {
        // Producer: PTX's pattern (access; wait; before-fence; release), or R's release first.
        const uint32_t d = p.d0 ? (mix((uint32_t)t * 0x9E3779B1u ^ blockIdx.x * 0x85EBCA77u ^ p.base) & (p.d0 - 1u)) : 0u;
        spin(d);
        const uint32_t t0 = clk();
        if constexpr (CP == CP_R) {
          release<rel_of<SY>()>(fs, fg, fv);
          spin(p.dr);
        }
        uint32_t wb = 0;
        if constexpr (OP == OP_ST) {
          uint32_t r[16];
          ld16(cell, r);
          wait_ld();
          before();
          const uint32_t td = clk();
          if constexpr (CP != CP_R) release<rel_of<SY>()>(fs, fg, fv);
          dt1 += clk() - t0;
#pragma unroll
          for (int j = 0; j < 16; j++) {
            if (r[j] == vnew) wb |= 1u;
            else if (r[j] != vold) wb |= 2u;
          }
          wb = __reduce_or_sync(0xffffffffu, wb);
          if (lane == 0) { rec_td[t] = td; rec_w[t] = wb; }
          dtd += td - t0;
        } else {
          st16(cell, OP == OP_MMA ? f32b(64u * ((uint32_t)t + 1u)) : vnew);
          wait_st();
          before();
          const uint32_t td = clk();
          if constexpr (CP != CP_R) release<rel_of<SY>()>(fs, fg, fv);
          dt1 += clk() - t0;
          if (lane == 0) rec_td[t] = td;
          dtd += td - t0;
        }
      } else {
        // Consumer.
        const uint32_t e = p.e0 ? (mix((uint32_t)t * 0x7FEB352Du ^ blockIdx.x * 0x846CA68Bu ^ p.base) & (p.e0 - 1u)) : 0u;
        uint32_t v, tc, wb = 0;
        uint32_t r[16];
        // MMA operands: K-major, 128-byte swizzle (test.cu's encoding); idesc: f32 D, f16 A and B, M = 128, N = 16.
        const uint32_t sa = (uint32_t)__cvta_generic_to_shared(dsm);
        const uint64_t ad = (uint64_t)((sa >> 4) & 16383u) | 0x4000404000010000ull;
        const uint64_t bd = (uint64_t)(((sa + 16384u) >> 4) & 16383u) | 0x4000404000010000ull;
        if constexpr (CP == CP_E) {
          tc = clk();
          if constexpr (OP == OP_LD) ld16(cell, r);
          if constexpr (OP == OP_ST) st16(cell, vnew);
          if constexpr (OP == OP_MMA) if (lane == 0) mma(cell, ad, bd, 0x08040010u, 1u);
          v = await<SY, SH>(fs, fg, fv, e, polls, lane);
          if constexpr (SY == SY_RFENCE) asm volatile("fence.acquire.cta;" ::: "memory");
        } else {
          v = await<SY, SH>(fs, fg, fv, e, polls, lane);
          if constexpr (SY == SY_RFENCE) asm volatile("fence.acquire.cta;" ::: "memory");
          if constexpr (CP == CP_F || CP == CP_R) after();
          tc = clk();
          if constexpr (OP == OP_LD) ld16(cell, r);
          if constexpr (OP == OP_ST) st16(cell, vnew);
          if constexpr (OP == OP_MMA) if (lane == 0) mma(cell, ad, bd, 0x08040010u, 1u);
        }
        if constexpr (OP == OP_MMA) {
          if (lane == 0)
            asm volatile("tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [%0];" ::"r"(mb)
                         : "memory");
          __syncwarp();
          uint32_t ok = 0;
          for (int i = 0; i < (1 << 20) && !ok; i++)
            asm volatile("{\n\t.reg .pred q;\n\tmbarrier.try_wait.parity.shared::cta.b64 q, [%1], %2;\n\t"
                         "selp.u32 %0, 1, 0, q;\n\t}"
                         : "=r"(ok) : "r"(mb), "r"((uint32_t)t & 1u) : "memory");
          if (!ok) mmatmo++;
          after();
          ld16(cell, r);
          wait_ld();
          const uint32_t right = f32b(64u * ((uint32_t)t + 1u) + 16u), old = f32b(64u * (uint32_t)t + 32u),
                         lost = f32b(64u * ((uint32_t)t + 1u));
#pragma unroll
          for (int j = 0; j < 16; j++) {
            if (r[j] == old) wb |= 1u;
            else if (r[j] == lost) wb |= 4u;
            else if (r[j] != right) wb |= 2u;
          }
        } else if constexpr (OP == OP_LD) {
          wait_ld();
#pragma unroll
          for (int j = 0; j < 16; j++) {
            if (r[j] == vold) wb |= 1u;
            else if (r[j] != vnew) wb |= 2u;
          }
        } else {
          wait_st();
        }
        wb = __reduce_or_sync(0xffffffffu, wb);
        uint32_t seen;
        if constexpr (SH == SH_P || SH == SH_PN) seen = __shfl_sync(0xffffffffu, v, 0) == fv ? 1u : 0u;
        else seen = __all_sync(0xffffffffu, v == fv) ? 1u : 0u;
        if (lane == 0) {
          rec_tc[t] = tc;
          rec_s[t] = seen;
          if constexpr (OP != OP_ST) rec_w[t] = wb;
        }
      }
    }
    if (w == 0) *(volatile uint32_t*)&s_done[0] = 1u;
  } else if (p.flood == 1) {
    // Tensor Memory flood: x32 loads of columns 160-191 of the warp's own lanes.
    const uint32_t fa = ta + ((uint32_t)((w & 3) * 32) << 16) + COL_FLOOD;
    unsigned it = 0;
    while (it < FLOOD_CAP) {
      if (*(volatile uint32_t*)&s_done[0]) break;
      uint32_t a[32];
      ld32(fa, a);
      wait_ld();
#pragma unroll
      for (int j = 0; j < 32; j++) sink += a[j];
      it++;
    }
    if (lane == 0) floodit += it;
  } else if (p.flood == 2) {
    // Shared-memory flood: 32-way bank-conflicted loads and stores of a 4 KiB scratch region (44-48 KiB, past the MMA
    // operands A at 0-16 KiB and B at 16-18 KiB), so the consumer's flag load waits behind them.
    volatile uint32_t* sc = (volatile uint32_t*)(dsm + CREC - 4096) + (w & 1);
    unsigned it = 0;
    while (it < FLOOD_CAP) {
      if (*(volatile uint32_t*)&s_done[0]) break;
#pragma unroll
      for (int j = 0; j < 8; j++) sink += sc[lane * 32];
      sc[lane * 32 + 2] = it;
      it++;
    }
    if (lane == 0) floodit += it;
  }
  before();
  __syncthreads();
  after();
  if (w == 0) asm volatile("tcgen05.dealloc.cta_group::1.sync.aligned.b32 %0, %1;" ::"r"(ta), "r"(256u) : "memory");
  // Judge each trial: counted if the consumer's load saw the flag; wrong if the checking side saw bit 1 or 4.
  if (w == 0) {
    uint32_t bins[NBIN], wbins[NBIN], seen = 0, wrong = 0, lost = 0, garb = 0, uwrong = 0;
#pragma unroll
    for (int b = 0; b < NBIN; b++) bins[b] = wbins[b] = 0;
    for (int t = lane; t < T; t += 32) {
      const uint32_t wb = rec_w[t], wr = (wb & 5u) ? 1u : 0u;
      if (!rec_s[t]) { uwrong += wr; continue; }
      seen++;
      wrong += wr;
      lost += (wb & 4u) ? 1u : 0u;
      garb += (wb & 2u) ? 1u : 0u;
      const int b = bin_of((int)(rec_tc[t] - rec_td[t]));
#pragma unroll
      for (int i = 0; i < NBIN; i++)
        if (i == b) { bins[i]++; wbins[i] += wr; }
    }
    typedef unsigned long long u64;
#pragma unroll
    for (int b = 0; b < NBIN; b++) {
      if (bins[b]) atomicAdd(&p.cnt[K_BIN + b], (u64)bins[b]);
      if (wbins[b]) atomicAdd(&p.cnt[K_WBIN + b], (u64)wbins[b]);
    }
    if (seen) atomicAdd(&p.cnt[K_SEEN], (u64)seen);
    if (wrong) atomicAdd(&p.cnt[K_WRONG], (u64)wrong);
    if (lost) atomicAdd(&p.cnt[K_LOST], (u64)lost);
    if (garb) atomicAdd(&p.cnt[K_GARBAGE], (u64)garb);
    if (uwrong) atomicAdd(&p.cnt[K_UWRONG], (u64)uwrong);
    if (lane == 0) {
      atomicAdd(&p.cnt[K_TRIALS], (u64)T);
      atomicAdd(&p.cnt[K_DT1], (u64)dt1);
      atomicAdd(&p.cnt[K_DTD], (u64)dtd);
    }
  }
  typedef unsigned long long u64;
  if (polls && lane == 0) atomicAdd(&p.cnt[K_POLLS], (u64)polls);
  if (floodit) atomicAdd(&p.cnt[K_FLOODIT], (u64)floodit);
  if (mmatmo && lane == 0) atomicAdd(&p.cnt[K_MMATMO], (u64)mmatmo);
  if (sink == 0xdeadbeefu) atomicAdd(&p.cnt[K_SINK], 1ull);
  if (tid == 0) atomicSub(&p.smcount[smid], 1u);
}

typedef void (*CFn)(CParams);
static CFn ctab[NOPS][NSY][NSH][NCP];
// Q and F in every shape; E and R with the loop L for every flag, and R in every shape with cta and relaxed.
template <int OP, int SY, int SH> static void cfill3() {
  ctab[OP][SY][SH][CP_Q] = kc<OP, SY, SH, CP_Q>;
  ctab[OP][SY][SH][CP_F] = kc<OP, SY, SH, CP_F>;
  if constexpr (SH == SH_L) ctab[OP][SY][SH][CP_E] = kc<OP, SY, SH, CP_E>;
  if constexpr (SH == SH_L || SY == SY_CTA || SY == SY_RELAXED) ctab[OP][SY][SH][CP_R] = kc<OP, SY, SH, CP_R>;
}
template <int OP, int SY> static void cfill2() {
  cfill3<OP, SY, SH_L>(); cfill3<OP, SY, SH_U>(); cfill3<OP, SY, SH_O>(); cfill3<OP, SY, SH_N>();
  cfill3<OP, SY, SH_P>(); cfill3<OP, SY, SH_PN>();
}
template <int OP> static void cfill1() {
  cfill2<OP, SY_CTA>(); cfill2<OP, SY_CLUSTER>(); cfill2<OP, SY_GPU>(); cfill2<OP, SY_RFENCE>(); cfill2<OP, SY_RELAXED>();
}

#define CK(x)                                                                                    \
  do {                                                                                           \
    cudaError_t e_ = (x);                                                                        \
    if (e_ != cudaSuccess) {                                                                     \
      printf("CUDA error %s at line %d\n", cudaGetErrorString(e_), __LINE__);                    \
      fflush(stdout);                                                                            \
      _exit(1);                                                                                  \
    }                                                                                            \
  } while (0)

static int cfind(const char* s, const char* const* names, int n) {
  for (int i = 0; i < n; i++)
    if (!strcmp(s, names[i])) return i;
  return -1;
}

// One row per line of the file named by argv[1]:  op sh sy cp geom flood d0 e0 dr launches trials
// e.g. "ld N cta Q 1 0 256 512 0 16 2048".
int main(int argc, char** argv) {
  cfill1<OP_LD>(); cfill1<OP_ST>(); cfill1<OP_MMA>();
  int dev = 0, nsm = 0, drv = 0;
  CK(cudaGetDevice(&dev));
  CK(cudaDeviceGetAttribute(&nsm, cudaDevAttrMultiProcessorCount, dev));
  CK(cudaDriverGetVersion(&drv));
  cudaDeviceProp prop;
  CK(cudaGetDeviceProperties(&prop, dev));
  printf("device %s sm=%d.%d nsm=%d driver_api=%d\n", prop.name, prop.major, prop.minor, nsm, drv);
  unsigned long long* cnt;
  unsigned *gflag, *smcount;
  CK(cudaMalloc(&cnt, K_N * sizeof(unsigned long long)));
  CK(cudaMalloc(&gflag, (size_t)2 * nsm * 64 * sizeof(unsigned)));
  CK(cudaMalloc(&smcount, 1024 * sizeof(unsigned)));
  CK(cudaMemset(gflag, 0, (size_t)2 * nsm * 64 * sizeof(unsigned)));
  char line[512];
  unsigned launch_no = 0;
  FILE* in = argc > 1 ? fopen(argv[1], "r") : stdin;
  if (!in) { printf("cannot open the row file\n"); return 2; }
  while (fgets(line, sizeof line, in)) {
    char op_s[8], sh_s[8], sy_s[16], cp_s[8];
    int geom, flood, launches, trials;
    unsigned d0, e0, dr;
    if (line[0] == '#' || line[0] == '\n') continue;
    if (sscanf(line, "%7s %7s %15s %7s %d %d %u %u %u %d %d", op_s, sh_s, sy_s, cp_s, &geom, &flood, &d0, &e0, &dr,
               &launches, &trials) != 11) {
      printf("bad row: %s", line);
      continue;
    }
    int op = cfind(op_s, OP_NAME, NOPS), sh = cfind(sh_s, SH_NAME, NSH), sy = cfind(sy_s, SY_NAME, NSY),
        cp = cfind(cp_s, CP_NAME, NCP);
    if (op < 0 || sh < 0 || sy < 0 || cp < 0 || (geom != 1 && geom != 2) || (d0 & (d0 - 1)) || (e0 & (e0 - 1)) ||
        trials < 1 || trials > TMAX || !ctab[op][sy][sh][cp]) {
      printf("unsupported row: %s", line);
      continue;
    }
    CFn f = ctab[op][sy][sh][cp];
    const int grid = geom == 1 ? nsm : 2 * nsm;
    // 1 CTA/SM: 120 KiB dynamic; 2 CTAs/SM: 80 KiB (MMA operands 48 KiB, then four 8 KiB per-trial records).
    const int smem = geom == 1 ? 120 * 1024 : 80 * 1024;
    CK(cudaFuncSetAttribute((const void*)f, cudaFuncAttributeMaxDynamicSharedMemorySize, smem));
    unsigned long long tot[K_N] = {0};
    double ms_total = 0;
    for (int l = 0; l < launches; l++) {
      CK(cudaMemset(cnt, 0, K_N * sizeof(unsigned long long)));
      CK(cudaMemset(smcount, 0, 1024 * sizeof(unsigned)));
      CParams p{cnt, gflag, smcount, trials, flood, d0, e0, dr, (++launch_no) << 20};
      cudaEvent_t ev0, ev1;
      CK(cudaEventCreate(&ev0));
      CK(cudaEventCreate(&ev1));
      CK(cudaEventRecord(ev0));
      f<<<grid, 256, smem>>>(p);
      CK(cudaGetLastError());
      CK(cudaEventRecord(ev1));
      auto t0 = std::chrono::steady_clock::now();
      for (;;) {
        cudaError_t q = cudaEventQuery(ev1);
        if (q == cudaSuccess) break;
        if (q != cudaErrorNotReady) CK(q);
        if (std::chrono::steady_clock::now() - t0 > std::chrono::seconds(20)) {
          printf("WATCHDOG: launch exceeded 20 s: %s", line);
          fflush(stdout);
          _exit(124);
        }
        usleep(200);
      }
      float ms = 0;
      CK(cudaEventElapsedTime(&ms, ev0, ev1));
      ms_total += ms;
      CK(cudaEventDestroy(ev0));
      CK(cudaEventDestroy(ev1));
      unsigned long long h[K_N];
      CK(cudaMemcpy(h, cnt, sizeof h, cudaMemcpyDeviceToHost));
      for (int i = 0; i < K_N; i++)
        if (i == K_RESIDENT) tot[i] = h[i] > tot[i] ? h[i] : tot[i];
        else tot[i] += h[i];
    }
    const double tr = tot[K_TRIALS] ? (double)tot[K_TRIALS] : 1.0;
    printf("row op=%s sh=%s sy=%s cp=%s geom=%d flood=%d d0=%u e0=%u dr=%u launches=%d | trials=%llu seen=%llu "
           "wrong=%llu lost=%llu garbage=%llu uwrong=%llu polls=%llu floodit=%llu resident_max=%llu mmatmo=%llu "
           "rel_issue=%.1f done=%.1f ms=%.1f | gap_bins=",
           OP_NAME[op], SH_NAME[sh], SY_NAME[sy], CP_NAME[cp], geom, flood, d0, e0, dr, launches, tot[K_TRIALS],
           tot[K_SEEN], tot[K_WRONG], tot[K_LOST], tot[K_GARBAGE], tot[K_UWRONG], tot[K_POLLS], tot[K_FLOODIT],
           tot[K_RESIDENT], tot[K_MMATMO], tot[K_DT1] / tr, tot[K_DTD] / tr, ms_total);
    for (int b = 0; b < NBIN; b++) printf("%s%llu", b ? "," : "", tot[K_BIN + b]);
    printf(" wrong_bins=");
    for (int b = 0; b < NBIN; b++) printf("%s%llu", b ? "," : "", tot[K_WBIN + b]);
    printf("\n");
    fflush(stdout);
  }
  printf("done\n");
  return 0;
}
