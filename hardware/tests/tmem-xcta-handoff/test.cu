// ours (T1540): does the Tensor Memory allocator's hand-off between two CTAs of one SM order the old owner's
// accesses before the new owner's, and does a CTA's grant ever come before the previous holder's
// tcgen05.relinquish_alloc_permit? (D-TW's looser half for dealloc and relinquish_alloc_permit.)
// Every CTA is one warp (lane quarter 0) and takes all 512 columns, so grants on an SM are serialized: the CTAs granted
// on one SM form a chain, each the successor of the one granted before it (host: sorted by the grant's %clock64, one
// counter per SM). Every CTA:
//   1. alloc 512 (blocks until the predecessor's dealloc), stamps g, issues a load of G[smid] (vg: the predecessor's
//      global payload), and, in every row but rq_q, relinquishes the permit at once, so the next CTA is admitted to the
//      SM and blocks in its own alloc (a tight hand-off: its grant follows this CTA's dealloc);
//   2. as successor: stores b (its own tag) to columns 0-31 and 224-255 (tcgen05.st x32), wait::st, loads both back
//      (n1: words != b), wait::ld, spins SPIN cycles, loads again (n2), wait::ld; a word != b is a predecessor's late
//      write landing after this CTA's own store (fire);
//   3. as predecessor, by row:
//      st_q     tcgen05.st of a to columns 32-255 then 0-31 (eight x32), wait::st, stamp t1, dealloc.  Question.
//      st_nw    the same with wait::st after the dealloc (the stores pending at the free: twin).
//      mma_q    lane 0 issues NMMA tcgen05.mma kind::f16 M128 N256 K16 (operands f16 1.0, so D = 16k after k) into
//               columns 0-255, tcgen05.commit to an mbarrier; the warp waits on it, tcgen05.fence::after_thread_sync,
//               stamp t1, dealloc.  Question.
//      mma_nw   the same with the mbarrier wait after the dealloc (the MMAs pending at the free: twin).
//      gl_q     st_q's body, then lane 0 stores its tag to G[smid] (st.relaxed.gpu; the value depends on CHAIN dependent
//               loads that miss in L2), stamp t1, dealloc.  Question: the successor's vg is the predecessor's tag.
//      gl_late  the same with the G store after the dealloc (twin).
//      gl_late0 gl_late without the dependent misses: the G store issued right after the dealloc (the tight twin).
//      rq_q     no early relinquish; st_q's body, stamp t1, dealloc, G store (CHAIN misses), stamp t2,
//               relinquish.  Question: the successor's grant after the predecessor's t2 and its vg the tag.
//      st_q_m   the successor checks through an MMA instead of its own tcgen05.st: lane 0 issues one tcgen05.mma (D =
//               16.0 everywhere, no accumulate) into columns 0-255, commits, the warp waits, fence::after_thread_sync, and
//               reads 0-31 and 224-255 (a word != 16.0 is a fire). The predecessor stores a backlog of 28 x32 stores
//               (columns 32-223 and 256-511, twice) and then a to 224-255 and 0-31, wait::st, dealloc.  Question.
//      st_nw_m  the same with wait::st after the dealloc (twin: do pending stores land after the successor's MMA?).
//      rq_early relinquish at once (as every other row), then rq_q's body without the late relinquish (twin: the
//               successor, already admitted, is granted at the dealloc, before t2, and reads G before the store).
// Build: nvcc -O3 -gencode arch=compute_103a,code=sm_103a test.cu (code=compute_103a for the driver's JIT).
// Run:   ./test <launches> [row ...]
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <vector>
#include <cuda_runtime.h>

#ifndef NMMA
#define NMMA 128
#endif
#ifndef MMAU
#define MMAU 1  // unroll of the predecessor's MMA issue loop
#endif
constexpr int kMmaU = MMAU;
#ifndef SPIN
#define SPIN 1500
#endif
#ifndef PERSM
#define PERSM 24  // CTAs per SM per launch
#endif
#define DYN 65536
#define O_SLOT 0
#define O_MBAR 128
#define O_MA 16384  // 16 KiB A operand, then 32 KiB B operand
#define O_MB 32768
#define REC 9       // smid, g, t1, t2, n1 | n2 << 32, first bad word, vg, base, s0 (the CTA's first clock)
#define COLDW (1u << 26)  // 256 MiB of zeros for the dependent misses

enum Row { ST_Q, ST_NW, MMA_Q, MMA_NW, GL_Q, GL_LATE, GL_LATE0, RQ_Q, RQ_EARLY, ST_Q_M, ST_NW_M, NROW };
static const char* kRow[NROW] = {"st_q", "st_nw", "mma_q", "mma_nw", "gl_q", "gl_late", "gl_late0", "rq_q", "rq_early",
                                 "st_q_m", "st_nw_m"};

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
__device__ __forceinline__ void talloc(uint32_t slot) {
  asm volatile("tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [%0], 512;" ::"r"(slot) : "memory");
}
__device__ __forceinline__ void tfree(uint32_t t) {
  asm volatile("tcgen05.dealloc.cta_group::1.sync.aligned.b32 %0, 512;" ::"r"(t) : "memory");
}
__device__ __forceinline__ void relinquish() {
  asm volatile("tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;" ::: "memory");
}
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
__device__ __forceinline__ void st32(uint32_t t, uint32_t v) {
  asm volatile(
      "tcgen05.st.sync.aligned.32x32b.x32.b32 [%0], {%1, %1, %1, %1, %1, %1, %1, %1, %1, %1, %1, %1, %1, %1, %1, %1, "
      "%1, %1, %1, %1, %1, %1, %1, %1, %1, %1, %1, %1, %1, %1, %1, %1};" ::"r"(t),
      "r"(v)
      : "memory");
}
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
// Words of o that differ from b; the first such word goes to *bad.
__device__ __forceinline__ uint32_t nbad(const V32& o, uint32_t b, uint32_t* bad) {
  uint32_t n = 0;
#pragma unroll
  for (int i = 0; i < 32; ++i)
    if (o.r[i] != b) {
      ++n;
      if (*bad == 0) *bad = o.r[i];
    }
  return n;
}
// CHAIN dependent loads of cold words (zeros), each address from the last value: the result is 0 but known only after
// CHAIN misses.
template <int CHAIN> __device__ __forceinline__ uint32_t chase(const uint32_t* cold, uint32_t seed) {
  uint32_t v = 0, i = seed;
#pragma unroll
  for (int k = 0; k < CHAIN; ++k) {
    uint32_t w;
    asm volatile("ld.global.cg.u32 %0, [%1];" : "=r"(w) : "l"(cold + ((i + v) & (COLDW - 1))) : "memory");
    v = w;
    i = i * 2654435761u + 0x9e3779b9u;
  }
  return v;
}
__device__ __forceinline__ void stg(uint32_t* p, uint32_t v) {
  asm volatile("st.relaxed.gpu.global.u32 [%0], %1;" ::"l"(p), "r"(v) : "memory");
}
__device__ __forceinline__ uint32_t ldg(const uint32_t* p) {
  uint32_t v;
  asm volatile("ld.relaxed.gpu.global.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory");
  return v;
}

template <int ROW>
__global__ void __launch_bounds__(32) chain(uint32_t epoch, unsigned long long* rec, uint32_t* G, const uint32_t* cold) {
  extern __shared__ __align__(1024) uint8_t smem[];
  constexpr bool MM = ROW == MMA_Q || ROW == MMA_NW;
  constexpr bool SM_ = ROW == ST_Q_M || ROW == ST_NW_M;  // the successor checks through an MMA
  const unsigned long long s0 = clk();
  const uint32_t base = (uint32_t)__cvta_generic_to_shared(smem);
  const unsigned lane = threadIdx.x;
  uint32_t sm;
  asm volatile("mov.u32 %0, %%smid;" : "=r"(sm));
  const uint32_t tag = ((epoch & 0xfffu) << 20) | (blockIdx.x & 0xfffffu);
  const uint32_t a = 0xA0000000u | (tag & 0x0fffffffu), b = 0xB0000000u | (tag & 0x0fffffffu);
  if (lane == 0) {
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" ::"r"(base + O_MBAR) : "memory");
    asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  }
  if (MM || SM_) {
    for (uint32_t o = O_MA + 16 * lane; o < O_MB + 32768; o += 16 * 32)
      asm volatile("st.shared.v4.u32 [%0], {%1, %1, %1, %1};" ::"r"(base + o), "r"(0x3c003c00u) : "memory");
    asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
  }
  __syncwarp();
  // 1. Grant.
  talloc(base + O_SLOT);
  const unsigned long long g = clk();
  const uint32_t ta = __shfl_sync(0xffffffffu, lane == 0 ? lds(base + O_SLOT) : 0u, 0);
  const uint32_t vg = ldg(G + sm);
  if (ROW != RQ_Q) relinquish();
  // 2. Successor's check.
  uint32_t want = b;
  if (SM_) {
    want = 0x41800000u;  // 16.0f: one MMA of K 16 over f16 ones
    if (lane == 0) {
      mma(ta, base + O_MA, base + O_MB, false);
      commit(smem + O_MBAR);
    }
    __syncwarp();
    mbwait(base + O_MBAR, 0);
    asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
  } else {
    st32(ta, b);
    st32(ta + 224, b);
    wst();
  }
  uint32_t bad = 0, n1 = 0, n2 = 0;
  V32 k;
  ld32(ta, k);
  n1 += nbad(k, want, &bad);
  ld32(ta + 224, k);
  n1 += nbad(k, want, &bad);
  wld();
  spin(SPIN);
  ld32(ta, k);
  n2 += nbad(k, want, &bad);
  ld32(ta + 224, k);
  n2 += nbad(k, want, &bad);
  wld();
  // 3. Predecessor's body.
  unsigned long long t1 = 0, t2 = 0;
  if (MM) {
    if (lane == 0) {
#pragma unroll kMmaU
      for (int i = 0; i < NMMA; ++i) mma(ta, base + O_MA, base + O_MB, i != 0);
      commit(smem + O_MBAR);
    }
    __syncwarp();
    if (ROW == MMA_Q) {
      mbwait(base + O_MBAR, 0);
      asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
    }
  } else if (SM_) {
#pragma unroll
    for (int r = 0; r < 2; ++r) {
#pragma unroll
      for (int c = 32; c < 512; c += 32)
        if (c != 224) st32(ta + c, a);
    }
    st32(ta + 224, a);
    st32(ta, a);
    if (ROW == ST_Q_M) wst();
  } else {
#pragma unroll
    for (int c = 32; c < 256; c += 32) st32(ta + c, a);
    st32(ta, a);
    if (ROW != ST_NW) wst();
  }
  if (ROW == GL_Q && lane == 0) stg(G + sm, chase<2>(cold, tag * 977u) + tag + 1);
  __syncwarp();
  t1 = clk();
  tfree(ta);
  if (ROW == ST_NW || ROW == ST_NW_M) wst();
  if (ROW == MMA_NW) {
    mbwait(base + O_MBAR, 0);
    asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
  }
  if (ROW == GL_LATE && lane == 0) stg(G + sm, chase<2>(cold, tag * 977u) + tag + 1);
  if (ROW == GL_LATE0 && lane == 0) stg(G + sm, tag + 1);
  if ((ROW == RQ_Q || ROW == RQ_EARLY) && lane == 0) stg(G + sm, chase<4>(cold, tag * 977u) + tag + 1);
  __syncwarp();
  t2 = clk();
  if (ROW == RQ_Q) relinquish();
  if (lane == 0) {
    unsigned long long* r = rec + (size_t)blockIdx.x * REC;
    r[0] = sm;
    r[1] = g;
    r[2] = t1;
    r[3] = t2;
    r[4] = (unsigned long long)n1 | ((unsigned long long)n2 << 32);
    r[5] = bad;
    r[6] = vg;
    r[7] = ta;
    r[8] = s0;
  }
}

static void q(std::vector<long long>& v, const char* name) {
  if (v.empty()) {
    printf("  %s: none\n", name);
    return;
  }
  std::sort(v.begin(), v.end());
  auto at = [&](double p) { return v[(size_t)(p * (v.size() - 1))]; };
  printf("  %s: n %zu min %lld p1 %lld p10 %lld p50 %lld p90 %lld max %lld\n", name, v.size(), v.front(), at(0.01),
         at(0.1), at(0.5), at(0.9), v.back());
}

template <int ROW> static void run(int launches, int sms, unsigned long long* drec, uint32_t* dG, uint32_t* dcold) {
  auto k = chain<ROW>;
  CK(cudaFuncSetAttribute(k, cudaFuncAttributeMaxDynamicSharedMemorySize, DYN));
  const int n = sms * PERSM;
  std::vector<unsigned long long> h((size_t)n * REC);
  long long fire1 = 0, fire2 = 0, words = 0, succ = 0, gstale = 0, gfresh = 0, early = 0, ctas = 0, odd_base = 0,
            started_before_t2 = 0;
  unsigned long long firstbad = 0;
  std::vector<long long> lag1, lag2;
  static uint32_t epoch = 1;
  for (int L = 0; L < launches; ++L) {
    CK(cudaMemset(dG, 0xff, 4 * 1024));
    CK(cudaMemset(drec, 0, sizeof(unsigned long long) * n * REC));
    k<<<n, 32, DYN>>>(epoch++, drec, dG, dcold);
    CK(cudaGetLastError());
    CK(cudaDeviceSynchronize());
    CK(cudaMemcpy(h.data(), drec, h.size() * 8, cudaMemcpyDeviceToHost));
    std::map<unsigned, std::vector<int>> bysm;
    for (int i = 0; i < n; ++i) bysm[(unsigned)h[(size_t)i * REC]].push_back(i);
    for (auto& [sm, v] : bysm) {
      std::sort(v.begin(), v.end(), [&](int x, int y) { return h[(size_t)x * REC + 1] < h[(size_t)y * REC + 1]; });
      for (size_t j = 0; j < v.size(); ++j) {
        const unsigned long long* r = &h[(size_t)v[j] * REC];
        ++ctas;
        if (r[7] != 0) ++odd_base;
        const unsigned n1 = (unsigned)(r[4] & 0xffffffffu), n2 = (unsigned)(r[4] >> 32);
        if (j == 0) continue;  // no predecessor in this launch
        const unsigned long long* p = &h[(size_t)v[j - 1] * REC];
        ++succ;
        words += 128;
        if (n1) ++fire1;
        if (n2) ++fire2;
        if ((n1 || n2) && !firstbad) firstbad = r[5];
        lag1.push_back((long long)(r[1] - p[2]));
        lag2.push_back((long long)(r[1] - p[3]));
        if (r[1] < p[3]) ++early;
        if (r[8] < p[3]) ++started_before_t2;
        if (ROW == GL_Q || ROW == GL_LATE || ROW == GL_LATE0 || ROW == RQ_Q || ROW == RQ_EARLY) {
          const uint32_t ptag = ((uint32_t)((epoch - 1) & 0xfffu) << 20) | (uint32_t)(v[j - 1] & 0xfffff);
          if ((uint32_t)r[6] == ptag + 1) ++gfresh;
          else ++gstale;
        }
      }
    }
  }
  printf("row %s launches %d ctas %lld successors %lld  tmem_fire_first %lld tmem_fire_after_spin %lld (of %lld "
         "successors, 64 words each read twice) first_bad 0x%llx nonzero_base %lld\n",
         kRow[ROW], launches, ctas, succ, fire1, fire2, succ, firstbad, odd_base);
  if (ROW == GL_Q || ROW == GL_LATE || ROW == GL_LATE0 || ROW == RQ_Q || ROW == RQ_EARLY)
    printf("  global: fresh %lld stale %lld\n", gfresh, gstale);
  printf("  grant before predecessor's t2: %lld; started (first clock) before predecessor's t2: %lld\n", early,
         started_before_t2);
  q(lag1, "grant - predecessor t1 (pre-dealloc stamp), cycles");
  q(lag2, "grant - predecessor t2, cycles");
  fflush(stdout);
}

int main(int argc, char** argv) {
  const int launches = argc > 1 ? atoi(argv[1]) : 20;
  int dev = 0, sms = 0;
  CK(cudaGetDevice(&dev));
  CK(cudaDeviceGetAttribute(&sms, cudaDevAttrMultiProcessorCount, dev));
  cudaDeviceProp pr;
  CK(cudaGetDeviceProperties(&pr, dev));
  printf("device %s sms %d PERSM %d NMMA %d MMAU %d SPIN %d\n", pr.name, sms, PERSM, NMMA, MMAU, SPIN);
  unsigned long long* drec;
  uint32_t *dG, *dcold;
  CK(cudaMalloc(&drec, sizeof(unsigned long long) * sms * PERSM * REC));
  CK(cudaMalloc(&dG, 4 * 1024));
  CK(cudaMalloc(&dcold, 4ull * COLDW));
  CK(cudaMemset(dcold, 0, 4ull * COLDW));
  bool all = argc <= 2;
  auto want = [&](const char* r) {
    if (all) return true;
    for (int i = 2; i < argc; ++i)
      if (!strcmp(argv[i], r)) return true;
    return false;
  };
  if (want("st_q")) run<ST_Q>(launches, sms, drec, dG, dcold);
  if (want("st_nw")) run<ST_NW>(launches, sms, drec, dG, dcold);
  if (want("mma_q")) run<MMA_Q>(launches, sms, drec, dG, dcold);
  if (want("mma_nw")) run<MMA_NW>(launches, sms, drec, dG, dcold);
  if (want("gl_q")) run<GL_Q>(launches, sms, drec, dG, dcold);
  if (want("gl_late")) run<GL_LATE>(launches, sms, drec, dG, dcold);
  if (want("gl_late0")) run<GL_LATE0>(launches, sms, drec, dG, dcold);
  if (want("rq_q")) run<RQ_Q>(launches, sms, drec, dG, dcold);
  if (want("rq_early")) run<RQ_EARLY>(launches, sms, drec, dG, dcold);
  if (want("st_q_m")) run<ST_Q_M>(launches, sms, drec, dG, dcold);
  if (want("st_nw_m")) run<ST_NW_M>(launches, sms, drec, dG, dcold);
  printf("done\n");
  return 0;
}
