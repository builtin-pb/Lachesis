// T1650: after a CTA-0 thread's wait saw phase k of a barrier complete, a phase completed by one local arrive and one
// remote arrive in the production form (mapa, then mbarrier.arrive.shared::cluster.b64 _ at default .release.cta), can
// the same thread's later queries answer from an older state (phase k incomplete)?
// One cluster of two CTAs per SM pair (one CTA per SM, forced by dynamic shared memory), persistent: N phases a launch.
//   F  (CTA 0, count 2): the measured full barrier.  E0 (CTA 0) and E1 (CTA 1), count 1: the empty handshake, at .cluster.
//   CTA 0 warp 0 lane 0 (L): wait E0 (acquire.cluster), random delay, clock stamp ta, local arrive on F
//                            (mbarrier.arrive.shared::cta.b64 _), then one relaxed query of F's phase (false: the remote
//                            arrival was still to land, so it completed the phase), and records (k, answer, ta).
//   CTA 1 warp 0 lane 0 (R): wait E1 (acquire.cluster), random delay, remote arrive on F as the row says.
//   CTA 0 warp 1 lane 0 (O): random delay, clock stamp t0, CUTLASS's wait loop on F (try_wait.parity with 0x989680,
//                            polls counted), then four back-to-back test_wait.parity probes in one asm (next, same,
//                            next, same parity), predicates materialized after the last; then releases E0 and E1
//                            (.release.cluster), the release's address data-dependent on the four answers.
//   other warps: flood (lever): local arrives and queries on private barriers, remote arrives on the peer's private
//                barriers, optionally DSMEM stores into the peer; never F, E0, E1.
// Rows interleaved per phase (k mod 4):
//   Q question: remote arrive default (.release.cta), O's loop and probes default (.acquire.cta).
//   S scope control: remote arrive .release.cluster, O's loop and probes .acquire.cluster (PTX grants coherence).
//   C calibration: as Q, but O releases E0/E1 right after its loop, waits a random delay, then probes: phase k+1 may
//     complete before or between the probes, so a probe may legitimately read it (the probes read fresh states).
//   X as Q, the phase after C: its arrivers had a head start during C's delay and probes, so its observer rarely waits
//     before the completion (few windows); counted apart so that Q's windows are those of a normal phase.
// Per probe i, c_i = 1 iff it answers "phase k complete, k+1 not" (next parity false, same parity true). In Q, S and X
// nothing can complete phase k+1 before the probes are answered (the arrivers wait for E, released only after the
// answers), so any c_i = 0 is a regression. In C, c_i = 0 is phase k+1 complete (the calibration), and a c_j = 1 after a
// c_i = 0 (i < j) would be a regression from k+1 back to k.
// Counters per row: phases; anyc0 (phases with a c_i = 0); c0probes; next_true (next-parity probes answering true);
// bwd (phases with c_i = 0 then c_j = 1); fwd (c_i = 1 then c_j = 0: phase k+1 completing between two probes);
// polls>1 (the loop's try_wait answered false at least once); joined (phases with L's record); remote_last (L's query
// after its own arrive false); win_t (t0 < ta: O was polling before L's arrive issued, so the completion landed while
// it polled); win_t&remote_last; meter_stale (L's record not of the phase: a harness fault); maxpolls.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <chrono>
#include <cuda_runtime.h>

enum { RQ = 0, RS = 1, RC = 2, RX = 3, NROWS = 4 };
// per-row counters
enum { PH, ANYC0, NC0, NEXTT, BWD, FWD, POLL2, JOIN, RLAST, WIN, WINRL, METER, NCNT };
static const char* cname[NCNT] = {"phases", "anyc0", "c0probes", "next_true", "bwd", "fwd", "polls>1", "joined",
                                  "remote_last", "win_t", "win_t&remote_last", "meter_stale"};
__device__ unsigned long long g_cnt[NROWS][NCNT];
__device__ unsigned g_maxp[NROWS];
__device__ unsigned g_sm[1024];

#define DYN (160 * 1024)  // dynamic shared bytes: forces one CTA per SM; DSMEM store target
#define HINT 0x989680

__device__ __forceinline__ unsigned hsh(unsigned a, unsigned b, unsigned c) {
  unsigned x = a * 0x9E3779B1u ^ (b + 0x7F4A7C15u) * 0x85EBCA6Bu ^ (c + 0x165667B1u) * 0xC2B2AE35u;
  x ^= x >> 15; x *= 0x2C1B3C6Du; x ^= x >> 12; x *= 0x297A2D39u; x ^= x >> 15;
  return x;
}
// log-spread delay: exponent e uniform in 0..emax, delay uniform in [0, 2^e)
__device__ __forceinline__ unsigned logd(unsigned h, unsigned emax) {
  unsigned e = (h >> 24) % (emax + 1u);
  return (h & 0xFFFFFFu) & ((1u << e) - 1u);
}
__device__ __forceinline__ void spin(unsigned cyc) {
  long long t0 = clock64();
  while (clock64() - t0 < (long long)cyc) {}
}
__device__ __forceinline__ unsigned mapa(unsigned a, unsigned rank) {
  unsigned r;
  asm volatile("mapa.shared::cluster.u32 %0, %1, %2;" : "=r"(r) : "r"(a), "r"(rank));
  return r;
}
// CUTLASS ClusterBarrier::wait, with a poll counter
template <int ROW> __device__ __forceinline__ unsigned waitF(unsigned f, unsigned par) {
  unsigned polls = 0;
  if constexpr (ROW == RS) {
    asm volatile("{\n\t.reg .pred P1;\n\tLAB_WAIT:\n\t"
                 "mbarrier.try_wait.parity.acquire.cluster.shared::cta.b64 P1, [%1], %2, %3;\n\t"
                 "add.u32 %0, %0, 1;\n\t@P1 bra DONE;\n\tbra LAB_WAIT;\n\tDONE:\n\t}"
                 : "+&r"(polls) : "r"(f), "r"(par), "r"(HINT) : "memory");
  } else {
    asm volatile("{\n\t.reg .pred P1;\n\tLAB_WAIT:\n\t"
                 "mbarrier.try_wait.parity.shared::cta.b64 P1, [%1], %2, %3;\n\t"
                 "add.u32 %0, %0, 1;\n\t@P1 bra DONE;\n\tbra LAB_WAIT;\n\tDONE:\n\t}"
                 : "+&r"(polls) : "r"(f), "r"(par), "r"(HINT) : "memory");
  }
  return polls;
}
#define PROBES(SEM)                                                                                        \
  asm volatile("{\n\t.reg .pred p0, p1, p2, p3;\n\t"                                                       \
               "mbarrier.test_wait.parity" SEM ".shared::cta.b64 p0, [%4], %6;\n\t"                         \
               "mbarrier.test_wait.parity" SEM ".shared::cta.b64 p1, [%4], %5;\n\t"                         \
               "mbarrier.test_wait.parity" SEM ".shared::cta.b64 p2, [%4], %6;\n\t"                         \
               "mbarrier.test_wait.parity" SEM ".shared::cta.b64 p3, [%4], %5;\n\t"                         \
               "selp.u32 %0, 1, 0, p0;\n\tselp.u32 %1, 1, 0, p1;\n\tselp.u32 %2, 1, 0, p2;\n\t"            \
               "selp.u32 %3, 1, 0, p3;\n\t}"                                                               \
               : "=r"(a0), "=r"(a1), "=r"(a2), "=r"(a3) : "r"(f), "r"(par), "r"(par ^ 1u) : "memory")
__device__ __forceinline__ void waitE(unsigned e, unsigned par) {
  asm volatile("{\n\t.reg .pred P1;\n\tLAB_WAIT:\n\t"
               "mbarrier.try_wait.parity.acquire.cluster.shared::cta.b64 P1, [%0], %1, %2;\n\t"
               "@P1 bra DONE;\n\tbra LAB_WAIT;\n\tDONE:\n\t}" :: "r"(e), "r"(par), "r"(HINT) : "memory");
}
__device__ __forceinline__ void releaseE(unsigned e0, unsigned e1loc) {
  asm volatile("mbarrier.arrive.release.cluster.shared::cta.b64 _, [%0];" :: "r"(e0) : "memory");
  asm volatile("{\n\t.reg .b32 remAddr32;\n\tmapa.shared::cluster.u32 remAddr32, %0, 1;\n\t"
               "mbarrier.arrive.release.cluster.shared::cluster.b64 _, [remAddr32];\n\t}" :: "r"(e1loc) : "memory");
}

struct Obs {
  unsigned c[NROWS][NCNT];
  unsigned maxp[NROWS];
  long long t0prev;
};

template <int ROW>
__device__ __forceinline__ void observe(Obs& o, unsigned k, unsigned seed, unsigned cl, unsigned f, unsigned e0,
                                        unsigned e1loc, volatile unsigned* mk, volatile long long* mt, unsigned eo,
                                        unsigned ec) {
  const unsigned par = k & 1u;
  spin(logd(hsh(seed, cl, 4 * k + 0), eo));
  const long long t0 = clock64();
  const unsigned zrt = (unsigned)((unsigned long long)t0 >> 63);  // a runtime zero
  const unsigned polls = waitF<ROW>(f, par);
  unsigned a0, a1, a2, a3;
  if constexpr (ROW == RC) {
    releaseE(e0, e1loc);
    spin(logd(hsh(seed, cl, 4 * k + 3), ec));
    PROBES("");
  } else {
    if constexpr (ROW == RS) PROBES(".acquire.cluster"); else PROBES("");
    const unsigned dep = ((a0 | a1 | a2 | a3) & zrt) << 3;  // the release waits for all four answers
    releaseE(e0 + dep, e1loc + dep);
  }
  // c_i = 1: phase k complete and k+1 not (next-parity probes a0, a2 false; same-parity probes a1, a3 true)
  const unsigned c0 = a0 ^ 1u, c1 = a1, c2 = a2 ^ 1u, c3 = a3;
  const unsigned all = c0 & c1 & c2 & c3;
  unsigned* c = o.c[ROW];
  c[PH] += 1;
  c[ANYC0] += all ^ 1u;
  c[NC0] += 4u - (c0 + c1 + c2 + c3);
  c[NEXTT] += a0 + a2;
  c[BWD] += ((c0 ^ 1u) & (c1 | c2 | c3)) | ((c1 ^ 1u) & (c2 | c3)) | ((c2 ^ 1u) & c3);
  c[FWD] += (c0 & ((c1 & c2 & c3) ^ 1u)) | (c1 & ((c2 & c3) ^ 1u)) | (c2 & (c3 ^ 1u));
  c[POLL2] += polls > 1u;
  o.maxp[ROW] = max(o.maxp[ROW], polls);
  // join L's record of phase k-1 (written before L's phase-k arrive, which this thread's wait observed)
  constexpr int PR = (ROW + NROWS - 1) % NROWS;
  const unsigned j = k > 0u;
  const unsigned rk = mk[(k - 1u) & 63u];
  const long long ta = mt[(k - 1u) & 63u];
  const unsigned q = rk & 1u, w = o.t0prev < ta;
  unsigned* p = o.c[PR];
  p[JOIN] += j;
  p[METER] += j & ((rk >> 1) != k - 1u);
  p[RLAST] += j & (q ^ 1u);
  p[WIN] += j & w;
  p[WINRL] += j & w & (q ^ 1u);
  o.t0prev = t0;
}

template <int ROW> __device__ __forceinline__ void arriveRemote(unsigned floc) {
  if constexpr (ROW == RS) {
    asm volatile("{\n\t.reg .b32 remAddr32;\n\tmapa.shared::cluster.u32 remAddr32, %0, 0;\n\t"
                 "mbarrier.arrive.release.cluster.shared::cluster.b64 _, [remAddr32];\n\t}" :: "r"(floc) : "memory");
  } else {
    asm volatile("{\n\t.reg .b32 remAddr32;\n\tmapa.shared::cluster.u32 remAddr32, %0, 0;\n\t"
                 "mbarrier.arrive.shared::cluster.b64 _, [remAddr32];\n\t}" :: "r"(floc) : "memory");
  }
}

__global__ void __cluster_dims__(2, 1, 1) __launch_bounds__(256, 1)
    kern(unsigned nph, unsigned seed, unsigned flood, unsigned ea, unsigned eo, unsigned ec, volatile unsigned* prog) {
  extern __shared__ __align__(1024) unsigned dsm[];
  __shared__ __align__(8) unsigned long long F, E, privL[256], privR[256];
  __shared__ volatile unsigned mk[64];
  __shared__ volatile long long mt[64];
  __shared__ volatile unsigned done;
  const unsigned tid = threadIdx.x, warp = tid >> 5, lane = tid & 31;
  unsigned rank;
  asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(rank));
  const unsigned cl = blockIdx.x >> 1;
  const unsigned f = (unsigned)__cvta_generic_to_shared(&F);
  const unsigned e = (unsigned)__cvta_generic_to_shared(&E);
  const unsigned pl = (unsigned)__cvta_generic_to_shared(&privL[tid]);
  const unsigned pr = (unsigned)__cvta_generic_to_shared(&privR[tid]);
  const unsigned buf = (unsigned)__cvta_generic_to_shared(&dsm[tid]);
  if (tid == 0) {
    if (rank == 0) asm volatile("mbarrier.init.shared::cta.b64 [%0], 2;" :: "r"(f) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(e) : "memory");  // E0 in CTA 0, E1 in CTA 1
    done = 0;
    unsigned sm;
    asm volatile("mov.u32 %0, %%smid;" : "=r"(sm));
    g_sm[blockIdx.x] = sm;
  }
  if (tid < 64) { mk[tid] = 0xFFFFFFFFu; mt[tid] = 0; }
  asm volatile("mbarrier.init.shared::cta.b64 [%0], 1048575;" :: "r"(pl) : "memory");
  asm volatile("mbarrier.init.shared::cta.b64 [%0], 1048575;" :: "r"(pr) : "memory");
  asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  asm volatile("barrier.cluster.arrive.release.aligned;\n\tbarrier.cluster.wait.acquire.aligned;" ::: "memory");

  unsigned sink = 0;
  if (rank == 0 && warp == 0) {
    if (lane == 0) {  // L
#pragma unroll 1
      for (unsigned k = 0; k < nph; ++k) {
        const unsigned par = k & 1u;
        waitE(e, par ^ 1u);
        spin(logd(hsh(seed, cl, 4 * k + 1), ea));
        const long long ta = clock64();
        asm volatile("mbarrier.arrive.shared::cta.b64 _, [%0];" :: "r"(f) : "memory");
        unsigned q;
        asm volatile("{\n\t.reg .pred q;\n\tmbarrier.test_wait.parity.relaxed.cta.shared::cta.b64 q, [%1], %2;\n\t"
                     "selp.u32 %0, 1, 0, q;\n\t}" : "=r"(q) : "r"(f), "r"(par) : "memory");
        mk[k & 63u] = (k << 1) | q;
        mt[k & 63u] = ta;
        if ((k & 4095u) == 0) prog[3 * cl + 0] = k;
      }
      prog[3 * cl + 0] = nph;
    }
  } else if (rank == 0 && warp == 1) {
    if (lane == 0) {  // O
      Obs o = {};
#pragma unroll 1
      for (unsigned k = 0; k < nph; k += 4) {
        observe<RQ>(o, k, seed, cl, f, e, e, mk, mt, eo, ec);
        observe<RS>(o, k + 1, seed, cl, f, e, e, mk, mt, eo, ec);
        observe<RC>(o, k + 2, seed, cl, f, e, e, mk, mt, eo, ec);
        observe<RX>(o, k + 3, seed, cl, f, e, e, mk, mt, eo, ec);
        if ((k & 4095u) == 0) prog[3 * cl + 1] = k;
      }
      prog[3 * cl + 1] = nph;
      done = 1;
      for (int r = 0; r < NROWS; ++r) {
        for (int i = 0; i < NCNT; ++i) atomicAdd(&g_cnt[r][i], (unsigned long long)o.c[r][i]);
        atomicMax(&g_maxp[r], o.maxp[r]);
      }
    }
  } else if (rank == 1 && warp == 0) {
    if (lane == 0) {  // R
#pragma unroll 1
      for (unsigned k = 0; k < nph; k += 4) {  // k even: phase k waits E's parity 1, k + 1 parity 0, ...
        waitE(e, 1u); spin(logd(hsh(seed, cl, 4 * k + 2), ea)); arriveRemote<RQ>(f);
        waitE(e, 0u); spin(logd(hsh(seed, cl, 4 * (k + 1) + 2), ea)); arriveRemote<RS>(f);
        waitE(e, 1u); spin(logd(hsh(seed, cl, 4 * (k + 2) + 2), ea)); arriveRemote<RC>(f);
        waitE(e, 0u); spin(logd(hsh(seed, cl, 4 * (k + 3) + 2), ea)); arriveRemote<RX>(f);
        if ((k & 4095u) == 0) prog[3 * cl + 2] = k;
      }
      prog[3 * cl + 2] = nph;
      done = 1;
    }
  } else if (flood) {
    const unsigned peer = rank ^ 1u;
    const unsigned rpr = mapa(pr, peer), rbuf = mapa(buf, peer);
    unsigned it = 0;
    while (!done) {
      asm volatile("mbarrier.arrive.shared::cta.b64 _, [%0];" :: "r"(pl) : "memory");
      unsigned z;
      asm volatile("{\n\t.reg .pred q;\n\tmbarrier.test_wait.parity.shared::cta.b64 q, [%1], %2;\n\t"
                   "selp.u32 %0, 1, 0, q;\n\t}" : "=r"(z) : "r"(pl), "r"(it & 1u) : "memory");
      sink += z;
      asm volatile("mbarrier.arrive.shared::cluster.b64 _, [%0];" :: "r"(rpr) : "memory");
      if (flood & 2u)
        asm volatile("st.shared::cluster.u32 [%0], %1;" :: "r"(rbuf + ((it & 127u) << 10)), "r"(it) : "memory");
      ++it;
    }
  }
  __syncwarp();
  asm volatile("barrier.cluster.arrive.release.aligned;\n\tbarrier.cluster.wait.acquire.aligned;" ::: "memory");
  if (sink == 0xFFFFFFFFu) dsm[tid] = sink;
}

int main(int argc, char** argv) {
  const unsigned nph = (argc > 1 ? (unsigned)strtoul(argv[1], 0, 0) : 60000u) / 4u * 4u;
  const int launches = argc > 2 ? atoi(argv[2]) : 4;
  const unsigned flood = argc > 3 ? (unsigned)strtoul(argv[3], 0, 0) : 1u;
  const unsigned ea = argc > 4 ? (unsigned)strtoul(argv[4], 0, 0) : 12u;
  const unsigned eo = argc > 5 ? (unsigned)strtoul(argv[5], 0, 0) : 12u;
  const unsigned ec = argc > 6 ? (unsigned)strtoul(argv[6], 0, 0) : 13u;
  const int deadline = argc > 7 ? atoi(argv[7]) : 120;
  int sms = 0;
  cudaDeviceGetAttribute(&sms, cudaDevAttrMultiProcessorCount, 0);
  const int ctas = sms / 2 * 2, ncl = ctas / 2;
  if (cudaFuncSetAttribute(kern, cudaFuncAttributeMaxDynamicSharedMemorySize, DYN) != cudaSuccess) {
    printf("CUDA_ERROR set smem\n"); return 1;
  }
  cudaLaunchConfig_t cfg = {};
  cfg.gridDim = dim3(ctas); cfg.blockDim = dim3(256); cfg.dynamicSmemBytes = DYN;
  int maxcl = 0;
  cudaOccupancyMaxActiveClusters(&maxcl, kern, &cfg);
  unsigned* hprog; unsigned* dprog;
  cudaHostAlloc((void**)&hprog, 3 * ncl * sizeof(unsigned), cudaHostAllocMapped);
  cudaHostGetDevicePointer((void**)&dprog, hprog, 0);
  printf("SMs %d, CTAs %d (clusters of 2: %d; max active clusters %d), phases per cluster per launch %u (rows Q,S,C,X "
         "interleaved), launches %d, flood %u, delay exponents: arrivers %u observer %u calibration %u\n",
         sms, ctas, ncl, maxcl, nph, launches, flood, ea, eo, ec);
  fflush(stdout);
  const char* rn[NROWS] = {"Q default remote arrive (.release.cta), .acquire.cta wait+probes",
                           "S .release.cluster remote arrive, .acquire.cluster wait+probes",
                           "C as Q, E released before probes (calibration)",
                           "X as Q, the phase after C (few windows)"};
  unsigned long long T[NROWS][NCNT] = {};
  unsigned TM[NROWS] = {};
  for (int L = 0; L < launches; ++L) {
    unsigned long long z[NROWS][NCNT] = {}; unsigned zm[NROWS] = {};
    cudaMemcpyToSymbol(g_cnt, z, sizeof z); cudaMemcpyToSymbol(g_maxp, zm, sizeof zm);
    for (int i = 0; i < 3 * ncl; ++i) hprog[i] = 0xFFFFFFFFu;
    auto t0 = std::chrono::steady_clock::now();
    kern<<<ctas, 256, DYN>>>(nph, 0x5150u + 7919u * (unsigned)L + 104729u * flood, flood, ea, eo, ec, dprog);
    cudaError_t e = cudaGetLastError();
    if (e != cudaSuccess) { printf("CUDA_ERROR launch %s\n", cudaGetErrorString(e)); return 1; }
    cudaEvent_t ev; cudaEventCreate(&ev); cudaEventRecord(ev);
    for (;;) {
      e = cudaEventQuery(ev);
      if (e == cudaSuccess) break;
      if (e != cudaErrorNotReady) { printf("CUDA_ERROR %s\n", cudaGetErrorString(e)); return 1; }
      if (std::chrono::steady_clock::now() - t0 > std::chrono::seconds(deadline)) {
        printf("TIMEOUT launch %d after %d s: partial run, not a zero; stuck clusters (L, O, R phase):\n", L, deadline);
        for (int c = 0; c < ncl; ++c)
          if (hprog[3 * c] != nph || hprog[3 * c + 1] != nph || hprog[3 * c + 2] != nph)
            printf("  cluster %d: %u %u %u\n", c, hprog[3 * c], hprog[3 * c + 1], hprog[3 * c + 2]);
        fflush(stdout);
        std::_Exit(3);
      }
    }
    const double ms = std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - t0).count();
    unsigned long long a[NROWS][NCNT]; unsigned am[NROWS];
    cudaMemcpyFromSymbol(a, g_cnt, sizeof a); cudaMemcpyFromSymbol(am, g_maxp, sizeof am);
    if (L == 0) {
      unsigned sm[1024];
      cudaMemcpyFromSymbol(sm, g_sm, sizeof(unsigned) * ctas);
      int diff = 0, tpc = 0;
      for (int c = 0; c < ncl; ++c) { diff += sm[2 * c] != sm[2 * c + 1]; tpc += sm[2 * c] / 2 == sm[2 * c + 1] / 2; }
      printf("clusters with CTAs on different SMs %d of %d, on one SM pair (2i, 2i+1) %d; cluster 0 SMs %u %u\n", diff,
             ncl, tpc, sm[0], sm[1]);
    }
    for (int r = 0; r < NROWS; ++r) {
      printf("launch %d %.0f ms %-66s", L, ms, rn[r]);
      for (int i = 0; i < NCNT; ++i) printf(" %s %llu", cname[i], a[r][i]);
      printf(" maxpolls %u\n", am[r]);
      for (int i = 0; i < NCNT; ++i) T[r][i] += a[r][i];
      TM[r] = TM[r] > am[r] ? TM[r] : am[r];
    }
    fflush(stdout);
  }
  for (int r = 0; r < NROWS; ++r) {
    printf("TOTAL %-66s", rn[r]);
    for (int i = 0; i < NCNT; ++i) printf(" %s %llu", cname[i], T[r][i]);
    printf(" maxpolls %u\n", TM[r]);
  }
  return 0;
}
