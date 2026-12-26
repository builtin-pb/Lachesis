// T1882: what tcgen05.ld.red orders, beside a plain tcgen05.ld. From tmem-ld-waw: one CTA per SM, 160 threads; warp 0 measures; the
// peer, which writes the cells in the handoffs, is warp 1 where it writes by an MMA (so that the MMA comes from another
// sub-partition) and warp 4 where it writes by tcgen05.st (the only other warp whose stores reach lanes 0-31); the rest only meet
// the CTA barriers. The load is .32x32b.x32, the reduction .max.f32. Columns: the cells 0-31, a queue 128-223, its MMAs 256-511.
// Values: LO(t, lane, j) is negative and HI its positive, all distinct in a trial; the largest LO moves over the columns with t.
// A question whose wrong answer is a value v gives v the larger numbers, so one wrong column shows in the reduction.
// Usage: orders [LAUNCHES [ROW]]; the rows are at the end.
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <thread>
#include <unistd.h>
#include <cuda_runtime.h>
#include "regs.h"
#define DEV __device__ __forceinline__
#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { printf("CUDA error line %d: %s\n", __LINE__, cudaGetErrorString(e_)); exit(2); } } while (0)
#define TRIALS 1024
#define SMEM (48 * 1024)
#define LD "tcgen05.ld.sync.aligned.32x32b.x32.b32 {" RL32 "}, [%33];\n\tmov.b32 %32, 0;"
#define LDRED "tcgen05.ld.red.sync.aligned.32x32b.x32.max.f32 {" RL32 "}, %32, [%33];"
#define ST32 "tcgen05.st.sync.aligned.32x32b.x32.b32 [%33], {" RS32 "};"

// The question. LD_ST: ld; st (no wait::ld between). ST_LD: st; ld (no wait::st). MMA_LD: the peer issues an MMA over the
// cells and sets a flag; ld on seeing it (no commit). OWN_MMA_LD: the same with warp 0's own MMA, no flag.
// HAND: the peer's MMA, commit, wait loop, ld, the value used, wait::ld, arrive; the peer's next write. HAND_NOWAIT: no wait::ld.
// HAND_NOUSE: neither the wait nor the use. LATE: the arrive comes DELAY cycles before the ld.
enum Q { LD_ST, ST_LD, MMA_LD, OWN_MMA_LD, HAND, HAND_NOWAIT, HAND_NOUSE, LATE };
enum { C_LOADS, C_REDOLD, C_REDNEW, C_REDBAD, C_WOLD, C_WNEW, C_WBAD, C_NOTFOLD, C_DET, C_TMO, C_N };
struct P { unsigned long long* cnt; int queue, mmaWrites, delay; };

DEV void wait_st() { asm volatile("tcgen05.wait::st.sync.aligned;" ::: "memory"); }
DEV void wait_ld() { asm volatile("tcgen05.wait::ld.sync.aligned;" ::: "memory"); }
DEV void before() { asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory"); }
DEV void after() { asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory"); }
DEV void rendezvous() { before(); asm volatile("bar.sync 1, 64;" ::: "memory"); after(); }
DEV void st32(uint32_t a, const uint32_t* r) {
  asm volatile("tcgen05.st.sync.aligned.32x32b.x32.b32 [%32], {" RL32 "};" :: RI32(0), "r"(a) : "memory");
}
DEV void ld32(uint32_t a, uint32_t* r) {
  asm volatile("tcgen05.ld.sync.aligned.32x32b.x32.b32 {" RL32 "}, [%32];" : RO32(0) : "r"(a) : "memory");
}
template <bool RED> DEV void load(uint32_t a, uint32_t* r, uint32_t& red) {
  if constexpr (RED) asm volatile(LDRED : RO32(0), "=&r"(red) : "r"(a) : "memory");
  else asm volatile(LD : RO32(0), "=&r"(red) : "r"(a) : "memory");
}
DEV void mma(uint32_t d, uint64_t ad, uint64_t bd, uint32_t idesc, uint32_t acc) {
  asm volatile("{\n\t.reg .pred p;\n\tsetp.ne.b32 p, %4, 0;\n\ttcgen05.mma.cta_group::1.kind::f16 [%0], %1, %2, %3, p;\n\t}"
               :: "r"(d), "l"(ad), "l"(bd), "r"(idesc), "r"(acc) : "memory");
}
DEV void commit(uint32_t mb) { asm volatile("tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [%0];" :: "r"(mb) : "memory"); }
DEV void arrive(uint32_t mb) { asm volatile("mbarrier.arrive.relaxed.cluster.shared::cluster.b64 _, [%0];" :: "r"(mb) : "memory"); }
DEV uint32_t wait_loop(uint32_t mb, uint32_t phase) {   // returns 1 if it gave up
  uint32_t done = 0, n = 0;
  while (!done && ++n < (1u << 24))
    asm volatile("{\n\t.reg .pred p;\n\tmbarrier.try_wait.parity.relaxed.cluster.shared::cta.b64 p, [%1], %2;\n\tselp.u32 %0, 1, 0, p;\n\t}"
                 : "=r"(done) : "r"(mb), "r"(phase) : "memory");
  return !done;
}
DEV uint32_t fmaxb(uint32_t x, uint32_t y) { uint32_t d; asm("max.f32 %0, %1, %2;" : "=r"(d) : "r"(x), "r"(y)); return d; }
DEV uint32_t lo(uint32_t t, uint32_t lane, uint32_t j) { return 0xC0000000u | (t & 1023u) << 10 | lane << 5 | ((j + t) & 31u); }

template <int Q, bool RED>
__global__ void __launch_bounds__(160, 1) k(P p) {
  extern __shared__ __align__(1024) uint8_t dsm[];
  __shared__ uint32_t s_ta;
  __shared__ __align__(8) unsigned long long s_full, s_empty, s_over;
  __shared__ __align__(128) uint32_t s_use[32];
  __shared__ __align__(128) uint32_t s_flag;
  __shared__ __align__(128) uint32_t s_zero;
  const uint32_t tid = threadIdx.x, w = tid >> 5, lane = tid & 31;
  const uint32_t full = (uint32_t)__cvta_generic_to_shared(&s_full), empty = (uint32_t)__cvta_generic_to_shared(&s_empty);
  const uint32_t over = (uint32_t)__cvta_generic_to_shared(&s_over), use = (uint32_t)__cvta_generic_to_shared(&s_use[lane]);
  const uint32_t flag = (uint32_t)__cvta_generic_to_shared(&s_flag);
  const uint32_t sa = (uint32_t)__cvta_generic_to_shared(dsm);
  const uint64_t ad = (uint64_t)((sa >> 4) & 16383u) | 0x4000404000010000ull;             // zero operands, T1508's descriptors
  const uint64_t bd = (uint64_t)(((sa + 16384u) >> 4) & 16383u) | 0x4000404000010000ull;
  constexpr uint32_t N32 = 0x08080010u, N256 = 0x08400010u;                               // M 128, N 32 or 256
  for (uint32_t i = tid; i < SMEM / 4; i += 160) ((uint32_t*)dsm)[i] = 0;
  if (tid == 0) {
    s_flag = 0; s_zero = 0;
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;\n\tmbarrier.init.shared::cta.b64 [%1], 32;\n\tmbarrier.init.shared::cta.b64 [%2], 1;"
                 :: "r"(full), "r"(empty), "r"(over) : "memory");
  }
  asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
  if (w == 0) {
    asm volatile("tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [%0], 512;" :: "r"((uint32_t)__cvta_generic_to_shared(&s_ta)) : "memory");
    asm volatile("tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;" ::: "memory");
  }
  before(); __syncthreads(); after();
  const uint32_t ta = s_ta, cell = ta, qcol = ta + 128;
  constexpr bool hand = Q >= HAND, mmaLd = Q == MMA_LD || Q == OWN_MMA_LD;
  constexpr bool loStays = Q != ST_LD;                                                    // the cells hold LO before the question
  unsigned long long c[C_N] = {};
  uint32_t sink = 0;
  if (w == 0) {
#pragma unroll 1
    for (uint32_t t = 0; t < TRIALS; t++) {
      uint32_t L[32], H[32], r[32], q[32], red;
#pragma unroll
      for (int j = 0; j < 32; j++) { L[j] = lo(t, lane, j); H[j] = L[j] & 0x7fffffffu; q[j] = 0; }
      st32(cell, loStays ? L : H); st32(qcol, L); wait_st();
      rendezvous();
      if (hand) c[C_TMO] += wait_loop(full, t & 1), after();
      if (p.queue) {                                                                      // work ahead of the question
        if (!hand && Q != MMA_LD && lane == 0) for (int m = 0; m < 4; m++) mma(ta + 256, ad, bd, N256, 1u);
        __syncwarp();
        for (int i = 0; i < 16; i++) st32(qcol + 32, L);
      }
      ld32(qcol, q);                                                                      // a load queued just before the question
      if constexpr (Q == OWN_MMA_LD) { if (lane == 0) { mma(cell, ad, bd, N32, 0u); commit(over); } __syncwarp(); }
      if constexpr (Q == MMA_LD) {
        uint32_t v; do { asm volatile("ld.volatile.shared::cta.u32 %0, [%1];" : "=r"(v) : "r"(flag) : "memory"); } while (v != t + 1);
        __syncwarp();
      }
      if constexpr (Q == LD_ST) {
        if constexpr (RED) asm volatile(LDRED "\n\t" ST32 : RO32(0), "=&r"(red) : "r"(cell), RIS(H) : "memory");
        else asm volatile(LD "\n\t" ST32 : RO32(0), "=&r"(red) : "r"(cell), RIS(H) : "memory");
      } else if constexpr (Q == ST_LD) {
        if constexpr (RED) asm volatile(ST32 "\n\t" LDRED : RO32(0), "=&r"(red) : "r"(cell), RIS(L) : "memory");
        else asm volatile(ST32 "\n\t" LD : RO32(0), "=&r"(red) : "r"(cell), RIS(L) : "memory");
      } else if constexpr (Q == LATE) {
        before(); arrive(empty);
        const uint32_t t0 = (uint32_t)clock(); while ((uint32_t)clock() - t0 < (uint32_t)p.delay) {}
        __syncwarp();
        load<RED>(cell, r, red);
      } else {
        load<RED>(cell, r, red);
        if constexpr (Q == HAND || Q == HAND_NOWAIT)                                      // the reduction (plain: register 0) used
          asm volatile("st.volatile.shared::cta.u32 [%0], %1;" :: "r"(use), "r"(RED ? red : r[0]) : "memory");
        if constexpr (Q == HAND) wait_ld();
        if constexpr (hand) { before(); arrive(empty); }
      }
      wait_ld(); wait_st();
      if constexpr (mmaLd) c[C_TMO] += wait_loop(over, t & 1), after();
      // Every loaded register is judged with a word read here: else ptxas uses, and so awaits, it within the question.
      uint32_t sum = 0, zero;
      asm volatile("ld.volatile.shared::cta.u32 %0, [%1];" : "=r"(zero) : "r"((uint32_t)__cvta_generic_to_shared(&s_zero)) : "memory");
      red ^= zero;
#pragma unroll
      for (int j = 0; j < 32; j++) { r[j] ^= zero; q[j] ^= zero; }
      uint32_t f = r[0];
#pragma unroll
      for (int j = 0; j < 32; j++) {
        const bool isLo = r[j] == L[j], isHi = r[j] == (Q == LD_ST || Q == ST_LD || !p.mmaWrites ? H[j] : 0u);
        c[loStays ? C_WOLD : C_WNEW] += isLo; c[loStays ? C_WNEW : C_WOLD] += isHi; c[C_WBAD] += !isLo && !isHi;
        if (j) f = fmaxb(f, r[j]);
        sum |= q[j] ^ L[j];
      }
      sink |= sum;                                                                        // the queued load read its columns
      c[C_LOADS]++;
      if (RED) {
        const bool isLo = red == (0xC0000000u | (t & 1023u) << 10 | lane << 5), isHi = !(red >> 31);
        c[loStays ? C_REDOLD : C_REDNEW] += isLo; c[loStays ? C_REDNEW : C_REDOLD] += isHi; c[C_REDBAD] += !isLo && !isHi;
        c[C_NOTFOLD] += red != f;
      }
      rendezvous();
      ld32(cell, q); wait_ld();                                                           // the later write did land
      bool ok = true;
#pragma unroll
      for (int j = 0; j < 32; j++) ok &= q[j] == (Q == ST_LD ? L[j] : Q == LD_ST || !p.mmaWrites ? H[j] : 0u);
      c[C_DET] += ok;
    }
    c[C_TMO] += sink != 0;
  } else if (w == (p.mmaWrites ? 1 : 4)) {
#pragma unroll 1
    for (uint32_t t = 0; t < TRIALS; t++) {
      uint32_t H[32];
#pragma unroll
      for (int j = 0; j < 32; j++) H[j] = lo(t, lane, j) & 0x7fffffffu;
      rendezvous();
      if constexpr (Q == MMA_LD) {
        if (lane == 0) {
          if (p.queue) for (int m = 0; m < 4; m++) mma(ta + 256, ad, bd, N256, 1u);
          mma(cell, ad, bd, N32, 0u); commit(over);
          asm volatile("st.volatile.shared::cta.u32 [%0], %1;" :: "r"(flag), "r"(t + 1) : "memory");
        }
        __syncwarp();
      }
      if constexpr (hand) {
        if (lane == 0) { mma(cell, ad, bd, N32, 1u); commit(full); }                      // D = the cells + 0
        __syncwarp();
        c[C_TMO] += wait_loop(empty, t & 1); after();
        if (p.mmaWrites) {
          if (lane == 0) { mma(cell, ad, bd, N32, 0u); commit(over); }                    // the next MMA: D = 0
          __syncwarp();
          c[C_TMO] += wait_loop(over, t & 1); after();
        } else { st32(cell, H); wait_st(); }
      }
      rendezvous();
    }
  }
  if (w == 0 && p.queue && !hand) {   // the queue's MMAs end before the dealloc
    __shared__ __align__(8) unsigned long long s_drain;
    const uint32_t d = (uint32_t)__cvta_generic_to_shared(&s_drain);
    if (lane == 0) { asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(d) : "memory"); commit(d); }
    __syncwarp();
    c[C_TMO] += wait_loop(d, 0);
  }
  before(); __syncthreads(); after();
  if (w == 0) asm volatile("tcgen05.dealloc.cta_group::1.sync.aligned.b32 %0, 512;" :: "r"(ta) : "memory");
  for (int i = 0; i < C_N; i++) if (c[i]) atomicAdd(&p.cnt[i], c[i]);
}

struct Row { const char* name; void (*k)(P); int queue, mmaWrites, delay; };
#define BOTH(nm, Q, ...) Row{nm " ld", k<Q, false>, __VA_ARGS__}, Row{nm " ld.red", k<Q, true>, __VA_ARGS__}
static const Row rows[] = {
  BOTH("a: ld, st", LD_ST, 0, 0, 0), BOTH("a: ld, st, behind a queue", LD_ST, 1, 0, 0),
  BOTH("b: st, ld", ST_LD, 0, 0, 0), BOTH("b: st, ld, behind a queue", ST_LD, 1, 0, 0),
  BOTH("b: own MMA, ld", OWN_MMA_LD, 0, 1, 0), BOTH("b: own MMA, ld, behind a queue", OWN_MMA_LD, 1, 1, 0),
  BOTH("b calibration: peer's MMA, ld", MMA_LD, 0, 1, 0), BOTH("b calibration: peer's MMA, ld, behind a queue", MMA_LD, 1, 1, 0),
  BOTH("c: value used, wait::ld, MMA", HAND, 0, 1, 0), BOTH("c: value used, wait::ld, MMA, behind a queue", HAND, 1, 1, 0),
  BOTH("c: value used, wait::ld, st", HAND, 0, 0, 0), BOTH("c: value used, wait::ld, st, behind a queue", HAND, 1, 0, 0),
  BOTH("c: value used, no wait, MMA", HAND_NOWAIT, 0, 1, 0), BOTH("c: value used, no wait, MMA, behind a queue", HAND_NOWAIT, 1, 1, 0),
  BOTH("c: value used, no wait, st, behind a queue", HAND_NOWAIT, 1, 0, 0),
  BOTH("c: no use, no wait, MMA", HAND_NOUSE, 0, 1, 0), BOTH("c: no use, no wait, MMA, behind a queue", HAND_NOUSE, 1, 1, 0),
  BOTH("c: no use, no wait, st, behind a queue", HAND_NOUSE, 1, 0, 0),
  BOTH("c calibration: arrive, ld at once, MMA", LATE, 0, 1, 0), BOTH("c calibration: arrive, 256 cycles, ld, MMA", LATE, 0, 1, 256),
  BOTH("c calibration: arrive, 1024 cycles, ld, MMA", LATE, 0, 1, 1024), BOTH("c calibration: arrive, 128 cycles, ld, st", LATE, 0, 0, 128),
  BOTH("c calibration: arrive, 1024 cycles, ld, st", LATE, 0, 0, 1024),
};

int main(int argc, char** argv) {
  const int launches = argc > 1 ? atoi(argv[1]) : 4;
  cudaDeviceProp pr; CK(cudaGetDeviceProperties(&pr, 0)); int d; cudaDriverGetVersion(&d);
  printf("device %s cc %d.%d SMs %d driver API %d; %d launches of %d CTAs, %d trials, 32 lanes a row\n", pr.name, pr.major, pr.minor, pr.multiProcessorCount, d, launches, pr.multiProcessorCount, TRIALS);
  printf("%-52s %10s | reduction: %10s %10s %6s %8s | words: %11s %11s %6s | %10s %5s\n", "row", "loads", "old", "new", "other", "!=fold", "old", "new", "other", "write seen", "stuck");
  unsigned long long* cnt; CK(cudaMalloc(&cnt, C_N * 8));
  for (const Row& r : rows) {
    if (argc > 2 && !strstr(r.name, argv[2])) continue;
    CK(cudaFuncSetAttribute(r.k, cudaFuncAttributeMaxDynamicSharedMemorySize, SMEM)); CK(cudaMemset(cnt, 0, C_N * 8));
    for (int l = 0; l < launches; l++) {
      cudaEvent_t e; CK(cudaEventCreate(&e));
      r.k<<<pr.multiProcessorCount, 160, SMEM>>>(P{cnt, r.queue, r.mmaWrites, r.delay});
      CK(cudaGetLastError()); CK(cudaEventRecord(e));
      const auto t0 = std::chrono::steady_clock::now();
      for (cudaError_t q; (q = cudaEventQuery(e)) != cudaSuccess;) {
        if (q != cudaErrorNotReady) { printf("%s ERROR %s\n", r.name, cudaGetErrorString(q)); fflush(stdout); _exit(2); }
        if (std::chrono::steady_clock::now() - t0 > std::chrono::seconds(20)) { printf("%s HANG\n", r.name); fflush(stdout); _exit(3); }
        std::this_thread::sleep_for(std::chrono::microseconds(200));
      }
      CK(cudaEventDestroy(e));
    }
    unsigned long long h[C_N]; CK(cudaMemcpy(h, cnt, sizeof h, cudaMemcpyDeviceToHost));
    printf("%-52s %10llu |            %10llu %10llu %6llu %8llu |        %11llu %11llu %6llu | %10llu %5llu\n", r.name, h[C_LOADS], h[C_REDOLD], h[C_REDNEW], h[C_REDBAD],
           h[C_NOTFOLD], h[C_WOLD], h[C_WNEW], h[C_WBAD], h[C_DET], h[C_TMO]);
    fflush(stdout);
  }
  return 0;
}
