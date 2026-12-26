// ours (T1543): does `bar.warp.sync` carry another lane's earlier store into one lane's later `.cta` release, read
// by another warp of the same CTA (D-BW at CTA scope)? T979 and T981 read 0 stale, but their relaxed arrive compiled
// alike and read 0 too; T1097's two-site shape separated a relaxed flag at GPU scope only. Here T1097's shape at CTA
// scope, with the consumer warp in another SM sub-partition (warp CW = 1) or the same one (CW = 4):
//   Producer warp 0, per trial: lanes 1-31 (writers), in their own branch, sleep LATE cycles, issue 64 backlog writes
//   and their payload write, then `bar.warp.sync 0xffffffff` at their own line; lane 0 (the leader) meets them at its own
//   line, spins GAP cycles and publishes the trial's tag: FLAG sf (st.{release,relaxed}.cta.shared flag), gf
//   (st.{release,relaxed}.cta.global flag) or mb (mbarrier.arrive.{release,relaxed}.cta, count 1).
//   Consumer warp CW: waits for the tag (ld.acquire.cta poll, or mbarrier.try_wait.parity, acquire .cta), then lane j
//   (1-31) loads writer j's payload with a weak load; stale: the previous trial's tag.
//   PAYLOAD g: weak st.global, the backlog and payload each in its own 1-KiB region (a lane's 65 lines; nothing measured whether they miss);
//   s: weak st.shared (backlog in its own words); a: cp.async.ca.shared.global of 4 bytes (backlog and payload), then
//   cp.async.wait_all in the writer's branch.
// Rows: q (release) and its relaxed twin x (the relaxed flag or arrive in place of the release; what the departure needs
// a run to separate). Calibrations: pre (the leader publishes before the meet: every write may be late), solo
// (singleton masks: no meet), nowait (payload a, no cp.async.wait_all). GAP rows: the relaxed twin with the flag spun
// GAP cycles after the meet.
// Build: nvcc -O3 -gencode arch=compute_103a,code=sm_103a test.cu (code=compute_103a for the driver's JIT).
// Run:   ./test <launches> [row-substring]
#include <cuda_runtime.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>

#define CK(x)                                                                                          \
  do {                                                                                                 \
    cudaError_t e_ = (x);                                                                              \
    if (e_ != cudaSuccess) {                                                                           \
      printf("CUDA error %s at line %d\n", cudaGetErrorString(e_), __LINE__);                          \
      exit(1);                                                                                         \
    }                                                                                                  \
  } while (0)

#ifndef TRIALS
#define TRIALS 128
#endif
#define QUEUE 64
#define LANEB ((QUEUE + 1) * 1024)  // a writer's global region: 65 lines 1 KiB apart
enum Pl { PG, PS, PA };
enum Fl { SF, GF, MB };
enum Cal { NONE, PRE, SOLO, NOWAIT };

__device__ __forceinline__ unsigned long long clk() {
  unsigned long long c;
  asm volatile("mov.u64 %0, %%clock64;" : "=l"(c));
  return c;
}

template <int FL, int REL>
__device__ __forceinline__ void publish(uint32_t sflag, uint64_t gflag, uint32_t mbar, uint32_t tag) {
  if (FL == SF && REL) asm volatile("st.release.cta.shared.u32 [%0], %1;" ::"r"(sflag), "r"(tag) : "memory");
  if (FL == SF && !REL) asm volatile("st.relaxed.cta.shared.u32 [%0], %1;" ::"r"(sflag), "r"(tag) : "memory");
  if (FL == GF && REL) asm volatile("st.release.cta.global.u32 [%0], %1;" ::"l"(gflag), "r"(tag) : "memory");
  if (FL == GF && !REL) asm volatile("st.relaxed.cta.global.u32 [%0], %1;" ::"l"(gflag), "r"(tag) : "memory");
  if (FL == MB && REL) asm volatile("mbarrier.arrive.release.cta.shared::cta.b64 _, [%0];" ::"r"(mbar) : "memory");
  if (FL == MB && !REL) asm volatile("mbarrier.arrive.relaxed.cta.shared::cta.b64 _, [%0];" ::"r"(mbar) : "memory");
}

// smem: [0, 8) mbarrier, [8, 12) flag, [128, 256) payload words, [256, 256 + 64*32*4) backlog words
template <int PL, int FL, int REL, int CAL, int CW>
__global__ void bw(unsigned* g, unsigned* gflags, const unsigned* tagsrc, uint32_t seed, unsigned gap, unsigned late,
                   unsigned long long* cnt) {
  __shared__ __align__(128) unsigned sm[64 + 64 * 32 + 64];
  const uint32_t tid = threadIdx.x, lane = tid & 31, warp = tid >> 5;
  const uint32_t sbase = (uint32_t)__cvta_generic_to_shared(sm);
  const uint32_t mbar = sbase, sflag = sbase + 8, spay = sbase + 128, sback = sbase + 256;
  const uint64_t gflag = __cvta_generic_to_global(gflags + blockIdx.x * 32);
  const uint64_t reg = __cvta_generic_to_global(g + (size_t)(blockIdx.x * 32 + lane) * (LANEB / 4));
  const uint64_t src = __cvta_generic_to_global(tagsrc);
  if (tid == 0) {
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" ::"r"(mbar) : "memory");
    sm[2] = seed * TRIALS;  // the flag: the previous launch's last tag
  }
  if (tid < 32) sm[32 + tid] = seed * TRIALS;
  __syncthreads();
  if (warp != 0 && warp != CW) return;
  unsigned long long checked = 0, stale = 0, other = 0;
  for (uint32_t t = 0; t < TRIALS; ++t) {
    const uint32_t tag = seed * TRIALS + t + 1;
    asm volatile("bar.sync 1, 64;" ::: "memory");
    if (warp == 0) {
      if (lane == 0) {
        if (CAL == PRE) publish<FL, REL>(sflag, gflag, mbar, tag);
        asm volatile("bar.warp.sync %0;" ::"r"(CAL == SOLO ? 1u : 0xffffffffu) : "memory");
        const unsigned long long s = clk();
        while (clk() - s < gap) {
        }
        if (CAL != PRE) publish<FL, REL>(sflag, gflag, mbar, tag);
      } else {
        const unsigned long long s = clk();
        while (clk() - s < late) asm volatile("nanosleep.u32 32;");
        if (PL == PG) {
#pragma unroll 1
          for (int i = 0; i < QUEUE; ++i)
            asm volatile("st.global.u32 [%0], %1;" ::"l"(reg + i * 1024), "r"(tag) : "memory");
          asm volatile("st.global.u32 [%0], %1;" ::"l"(reg + QUEUE * 1024), "r"(tag) : "memory");
        } else if (PL == PS) {
#pragma unroll 1
          for (int i = 0; i < QUEUE; ++i)
            asm volatile("st.shared.u32 [%0], %1;" ::"r"(sback + (i * 32 + lane) * 4), "r"(tag) : "memory");
          asm volatile("st.shared.u32 [%0], %1;" ::"r"(spay + lane * 4), "r"(tag) : "memory");
        } else {
#pragma unroll 1
          for (int i = 0; i < QUEUE; ++i)
            asm volatile("cp.async.ca.shared.global [%0], [%1], 4;" ::"r"(sback + (i * 32 + lane) * 4),
                         "l"(src + 4 * t) : "memory");
          asm volatile("cp.async.ca.shared.global [%0], [%1], 4;" ::"r"(spay + lane * 4), "l"(src + 4 * t) : "memory");
          if (CAL != NOWAIT) asm volatile("cp.async.wait_all;" ::: "memory");
        }
        asm volatile("bar.warp.sync %0;" ::"r"(CAL == SOLO ? 1u << lane : 0xffffffffu) : "memory");
      }
    } else {
      if (FL == MB) {
        uint32_t ok = 0;
        do {
          asm volatile(
              "{\n.reg .pred p;\nmbarrier.try_wait.parity.acquire.cta.shared::cta.b64 p, [%1], %2;\nselp.u32 %0, 1, 0, p;\n}"
              : "=r"(ok)
              : "r"(mbar), "r"(t & 1)
              : "memory");
        } while (!ok);
      } else {
        uint32_t f = 0;
        do {
          if (FL == SF) asm volatile("ld.acquire.cta.shared.u32 %0, [%1];" : "=r"(f) : "r"(sflag) : "memory");
          else asm volatile("ld.acquire.cta.global.u32 %0, [%1];" : "=r"(f) : "l"(gflag) : "memory");
        } while (f != tag);
      }
      if (lane != 0) {
        uint32_t v;
        if (PL == PG) {
          asm volatile("ld.global.u32 %0, [%1];" : "=r"(v) : "l"(reg + QUEUE * 1024) : "memory");
        } else {
          asm volatile("ld.shared.u32 %0, [%1];" : "=r"(v) : "r"(spay + lane * 4) : "memory");
        }
        ++checked;
        if (v != tag) {
          if (v < tag) ++stale;
          else ++other;
        }
      }
    }
  }
  if (PL == PA) asm volatile("cp.async.wait_all;" ::: "memory");  // no copy outlives its CTA
  if (warp == CW) {
    atomicAdd(cnt + 0, checked);
    atomicAdd(cnt + 1, stale);
    atomicAdd(cnt + 2, other);
  }
}

typedef void (*K)(unsigned*, unsigned*, const unsigned*, uint32_t, unsigned, unsigned, unsigned long long*);
struct Row {
  std::string name;
  K k;
  int cw;
  unsigned gap;
};
static std::vector<Row> rows;
static const char* kPl[3] = {"g", "s", "a"};
static const char* kFl[3] = {"sf", "gf", "mb"};
template <int PL, int FL, int REL, int CAL, int CW> static void add(unsigned gap = 0) {
  const char* cal[4] = {"", "_pre", "_solo", "_nowait"};
  std::string n = std::string(CAL ? "cal" : REL ? "q" : "x") + "_" + kPl[PL] + "_" + kFl[FL] + cal[CAL] +
                  (CW == 4 ? "_same" : "") + (gap ? "_gap" + std::to_string(gap) : "");
  rows.push_back({n, bw<PL, FL, REL, CAL, CW>, CW, gap});
}

int main(int argc, char** argv) {
  const int launches = argc > 1 ? atoi(argv[1]) : 50;
  const char* filt = argc > 2 ? argv[2] : nullptr;
  int dev = 0, sms = 0;
  CK(cudaGetDevice(&dev));
  CK(cudaDeviceGetAttribute(&sms, cudaDevAttrMultiProcessorCount, dev));
  cudaDeviceProp prop;
  CK(cudaGetDeviceProperties(&prop, dev));
  const int grid = 2 * sms;
  const unsigned late = 1000;
  unsigned *g, *gflags, *tagsrc;
  unsigned long long* cnt;
  CK(cudaMalloc(&g, (size_t)grid * 32 * LANEB));
  CK(cudaMalloc(&gflags, (size_t)grid * 32 * 4));
  CK(cudaMalloc(&tagsrc, TRIALS * 4));
  CK(cudaMalloc(&cnt, 3 * sizeof(unsigned long long)));
  printf("device %s sms %d grid %d trials %d queue %d late %u\n", prop.name, sms, grid, TRIALS, QUEUE, late);
  // global payload
  add<PG, SF, 1, NONE, 1>(); add<PG, SF, 0, NONE, 1>();
  add<PG, GF, 1, NONE, 1>(); add<PG, GF, 0, NONE, 1>();
  add<PG, MB, 1, NONE, 1>(); add<PG, MB, 0, NONE, 1>();
  add<PG, MB, 1, NONE, 4>(); add<PG, MB, 0, NONE, 4>();
  add<PG, SF, 1, NONE, 4>(); add<PG, SF, 0, NONE, 4>();
  add<PG, SF, 1, PRE, 1>(); add<PG, MB, 1, PRE, 1>(); add<PG, GF, 1, PRE, 1>();
  add<PG, SF, 1, SOLO, 1>(); add<PG, MB, 1, SOLO, 1>();
  for (unsigned gp : {64u, 256u, 1024u}) { add<PG, SF, 0, NONE, 1>(gp); add<PG, MB, 0, NONE, 1>(gp); }
  // shared payload
  add<PS, SF, 1, NONE, 1>(); add<PS, SF, 0, NONE, 1>();
  add<PS, MB, 1, NONE, 1>(); add<PS, MB, 0, NONE, 1>();
  add<PS, SF, 1, PRE, 1>(); add<PS, MB, 1, PRE, 1>();
  // cp.async payload
  add<PA, SF, 1, NONE, 1>(); add<PA, SF, 0, NONE, 1>();
  add<PA, MB, 1, NONE, 1>(); add<PA, MB, 0, NONE, 1>();
  add<PA, SF, 1, PRE, 1>(); add<PA, MB, 1, NOWAIT, 1>(); add<PA, SF, 1, NOWAIT, 1>();
  std::vector<unsigned> h(TRIALS);
  for (auto& r : rows) {
    if (filt && r.name.find(filt) == std::string::npos) continue;
    CK(cudaMemset(g, 0, (size_t)grid * 32 * LANEB));
    CK(cudaMemset(gflags, 0, (size_t)grid * 32 * 4));
    CK(cudaMemset(cnt, 0, 3 * sizeof(unsigned long long)));
    for (int l = 0; l < launches; ++l) {
      const uint32_t seed = (uint32_t)l;  // tags rise across launches; memory holds the last launch's
      for (int t = 0; t < TRIALS; ++t) h[t] = seed * TRIALS + t + 1;
      CK(cudaMemcpy(tagsrc, h.data(), TRIALS * 4, cudaMemcpyHostToDevice));
      r.k<<<grid, 32 * (r.cw + 1)>>>(g, gflags, tagsrc, seed, r.gap, late, cnt);
      CK(cudaGetLastError());
    }
    CK(cudaDeviceSynchronize());
    unsigned long long c[3];
    CK(cudaMemcpy(c, cnt, sizeof c, cudaMemcpyDeviceToHost));
    printf("row %-24s launches %d checked %llu stale %llu other %llu\n", r.name.c_str(), launches, c[0], c[1], c[2]);
    fflush(stdout);
  }
  return 0;
}
