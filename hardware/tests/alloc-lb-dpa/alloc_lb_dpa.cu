// alloc_lb_dpa (T1710). Does the paired tcgen05 allocation order the even CTA's instructions
// before its alloc before the odd CTA's instructions after its own (D-PA), or only the grant
// (Exec.Joins)? Load buffering across the allocation: the even CTA's lane 0 loads a cold global
// word X (a fresh line each trial) and keeps the value pending through its paired alloc; the odd
// CTA's lane 0 stores X = 1 after its own alloc. Under D-PA the load is before the store, so it
// never reads 1; under Joins (and the model at base) it may.
//
// One cluster of 2 CTAs (rank 0 even, rank 1 odd), warp 0 of each running the trial; optional
// flood clusters stream global loads to lengthen DRAM latency. Each trial, after barrier.cluster:
//   REAL (mode 0): even: ld.relaxed.gpu X -> r; tcgen05.alloc.cta_group::2; use r after the alloc
//                  (through the allocated base read back, so ptxas cannot wait on r before it).
//                  odd:  tcgen05.alloc.cta_group::2; st.relaxed.gpu X = 1 (its value through the
//                  base read back, so it cannot be hoisted above the alloc). Both dealloc.
//   CAL  (mode 1): no allocation. even: ld X -> r, the same use; odd: spin S cycles, st X = 1.
//                  The only synchronization is the pre-barrier, so the race is open; S places the
//                  odd's store at REAL's measured store time (delay-matched control).
// With Q > 0 (a compile-time count: 0, 16, 32 or 64) the even warp first queues Q warp-wide loads of
// cold lines (32 per instruction, in a 2 GiB ring), so X's request leaves the SM behind them while the
// alloc goes on; their values stay in registers until after the alloc, as r does.
// With page mode on (argument 6), each trial's X is in a fresh 2 MiB page the odd lane has just read
// another line of, so the even's load may wait for a translation its peer's store does not.
// Recorded: reads of 1 (load buffering) and 0; the odd's store-issue clock offset from its
// post-barrier start; the even's load-return offset (its first use, after the alloc in REAL).
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <cuda_runtime.h>

#define NCOLS 32
#define NBUCKET 16              // histogram of offsets, 256-cycle buckets

__device__ __forceinline__ unsigned saddr(const void* p){ return (unsigned)__cvta_generic_to_shared(p); }
__device__ __forceinline__ unsigned crank(){ unsigned r; asm volatile("mov.u32 %0, %%cluster_ctarank;":"=r"(r)); return r; }
__device__ __forceinline__ unsigned clusterid(){ unsigned r; asm volatile("mov.u32 %0, %%clusterid.x;":"=r"(r)); return r; }
__device__ __forceinline__ unsigned smid(){ unsigned r; asm volatile("mov.u32 %0, %%smid;":"=r"(r)); return r; }
__device__ __forceinline__ void clu_sync(){ asm volatile("barrier.cluster.arrive.release.aligned;\n\tbarrier.cluster.wait.acquire.aligned;":::"memory"); }
__device__ __forceinline__ unsigned long long clk(){ unsigned long long t; asm volatile("mov.u64 %0, %%clock64;":"=l"(t)::"memory"); return t; }
__device__ __forceinline__ void spin(unsigned n){ unsigned long long s = clk(); while ((unsigned)(clk()-s) < n) { asm volatile("":::"memory"); } }
__device__ __forceinline__ unsigned bucket(unsigned long long d){ unsigned b = (unsigned)(d >> 8); return b < NBUCKET ? b : NBUCKET-1; }

struct Out { unsigned long long lb, zero, other, smE, smO; unsigned long long st_sum, st_min, st_max, ld_sum, ld_min, ld_max;
             unsigned long long st_h[NBUCKET], ld_h[NBUCKET], lb_ld_h[NBUCKET]; };

template <int Q> __global__ void __cluster_dims__(2,1,1) __launch_bounds__(128)
kernel(int mode, unsigned spin_cyc, unsigned trials, unsigned* X, const uint4* flood, unsigned long long flood_n,
       volatile unsigned* done, Out* o, const unsigned* ring, unsigned long long stride){
  __shared__ uint32_t tbase;
  const unsigned tid = threadIdx.x, rank = crank(), warp = tid >> 5;
  if (clusterid() != 0){                       // flood: stream global loads until the test is done
    uint4 acc = make_uint4(0,0,0,0);
    unsigned long long i = ((unsigned long long)blockIdx.x * blockDim.x + tid) * 4ull, step = (unsigned long long)gridDim.x * blockDim.x * 4ull;
    while (!*done){
      for (int k = 0; k < 64; ++k){
        #pragma unroll
        for (int u = 0; u < 4; ++u){ uint4 v; const uint4* p = flood + ((i + u) & (flood_n - 1));   // flood_n a power of two
          asm volatile("ld.global.cg.v4.u32 {%0,%1,%2,%3}, [%4];" : "=r"(v.x),"=r"(v.y),"=r"(v.z),"=r"(v.w) : "l"(p));
          acc.x ^= v.x; acc.y += v.y; }
        i += step;
      }
    }
    if (acc.x == 0x12345678u && acc.y == 0x9abcdefu) o->other += 1;   // keeps the loads
    return;
  }
  if (tid == 0) tbase = 0;                     // CAL reads it as 0; published to warp 0 by the first barrier
  if (warp != 0) { for (unsigned t = 0; t < trials; ++t){ clu_sync(); clu_sync(); } return; }
  const unsigned long long Xg = (unsigned long long)__cvta_generic_to_global(X);
  unsigned long long lb = 0, zero = 0, other = 0, ssum = 0, smin = ~0ull, smax = 0, lsum = 0, lmin = ~0ull, lmax = 0;
  unsigned long long sth[NBUCKET], ldh[NBUCKET], lbh[NBUCKET];
  for (int b = 0; b < NBUCKET; ++b){ sth[b] = 0; ldh[b] = 0; lbh[b] = 0; }
  unsigned warm = 0;
  for (unsigned t = 0; t < trials; ++t){
    const unsigned long long xa = Xg + (unsigned long long)t * stride;
    if (stride >= (1u << 20) && rank == 1 && tid == 0){   // page mode: the odd reads another line of X's page
      unsigned w; asm volatile("ld.relaxed.gpu.global.u32 %0, [%1];" : "=r"(w) : "l"(xa + 65536) : "memory"); warm += w + 1; }
    clu_sync();                                  // rendezvous: before the load and the store
    const unsigned long long t0 = clk();
    unsigned r = 0, sink = 0;
    if (rank == 0){                              // even
      unsigned w[Q > 0 ? Q : 1];
      const unsigned long long rb = (unsigned long long)__cvta_generic_to_global(ring) + (((unsigned long long)t * Q * 32ull * 128ull) & ((2ull << 30) - 1));
      #pragma unroll
      for (int k = 0; k < Q; ++k)
        asm volatile("ld.relaxed.gpu.global.u32 %0, [%1];" : "=r"(w[k]) : "l"(rb + ((unsigned long long)(k * 32 + tid) << 7)) : "memory");
      if (tid == 0) asm volatile("ld.relaxed.gpu.global.u32 %0, [%1];" : "=r"(r) : "l"(xa) : "memory");
      if (mode == 0) asm volatile("tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [%0], %1;" :: "r"(saddr(&tbase)), "n"(NCOLS) : "memory");
      unsigned tb; asm volatile("ld.volatile.shared::cta.u32 %0, [%1];" : "=r"(tb) : "r"(saddr(&tbase)) : "memory");
      #pragma unroll
      for (int k = 0; k < Q; ++k) sink ^= w[k] & tb;   // the backlog's values, used after the alloc
      if (Q > 0) sink = __reduce_or_sync(0xffffffffu, sink);
      if (tid == 0){
        const unsigned v = r + (tb >> 31) + (sink >> 31);   // tb < 2^31: v == r, a use the compiler cannot hoist
        const unsigned long long d = clk() - t0;
        if (v == 1) { ++lb; ++lbh[bucket(d)]; } else if (v == 0) ++zero; else ++other;
        lsum += d; lmin = d < lmin ? d : lmin; lmax = d > lmax ? d : lmax; ++ldh[bucket(d)];
      }
    } else {                                     // odd
      if (mode == 0) asm volatile("tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [%0], %1;" :: "r"(saddr(&tbase)), "n"(NCOLS) : "memory");
      else if (tid == 0) spin(spin_cyc);
      unsigned tb; asm volatile("ld.volatile.shared::cta.u32 %0, [%1];" : "=r"(tb) : "r"(saddr(&tbase)) : "memory");
      if (tid == 0){
        const unsigned long long d = clk() - t0;
        asm volatile("st.relaxed.gpu.global.u32 [%0], %1;" :: "l"(xa), "r"(1u + (tb >> 31)) : "memory");
        ssum += d; smin = d < smin ? d : smin; smax = d > smax ? d : smax; ++sth[bucket(d)];
      }
    }
    __syncwarp();
    if (mode == 0){ unsigned tb; asm volatile("ld.volatile.shared::cta.u32 %0, [%1];" : "=r"(tb) : "r"(saddr(&tbase)) : "memory");
      asm volatile("tcgen05.dealloc.cta_group::2.sync.aligned.b32 %0, %1;" :: "r"(tb), "n"(NCOLS) : "memory"); }
    clu_sync();                                  // close the trial
  }
  if (mode == 0) asm volatile("tcgen05.relinquish_alloc_permit.cta_group::2.sync.aligned;" ::: "memory");
  if (tid == 0){
    if (rank == 0){ o->lb = lb; o->zero = zero; o->other += other; o->ld_sum = lsum; o->ld_min = lmin; o->ld_max = lmax; o->smE = smid();
      for (int b = 0; b < NBUCKET; ++b){ o->ld_h[b] = ldh[b]; o->lb_ld_h[b] = lbh[b]; } }
    else { o->other += (warm == 0x7fffffffu); o->st_sum = ssum; o->st_min = smin; o->st_max = smax; o->smO = smid(); for (int b = 0; b < NBUCKET; ++b) o->st_h[b] = sth[b]; }
  }
  if (tid == 0 && rank == 0) { __threadfence(); *done = 1; }   // stops the flood
}

__global__ void evict(uint4* p, unsigned long long n){ for (unsigned long long i = blockIdx.x * blockDim.x + threadIdx.x; i < n; i += (unsigned long long)gridDim.x * blockDim.x) p[i] = make_uint4(i, i, i, i); }

int main(int argc, char** argv){
  const int mode = argc > 1 ? atoi(argv[1]) : 0;
  const unsigned spin_cyc = argc > 2 ? (unsigned)strtoul(argv[2], 0, 0) : 0;
  const unsigned trials = argc > 3 ? (unsigned)strtoul(argv[3], 0, 0) : 100000u;
  const unsigned nflood = argc > 4 ? (unsigned)strtoul(argv[4], 0, 0) : 0;      // flood clusters
  const unsigned q = argc > 5 ? (unsigned)strtoul(argv[5], 0, 0) : 0;           // backlog instructions
  const unsigned pages = argc > 6 ? (unsigned)strtoul(argv[6], 0, 0) : 0;       // page mode
  const unsigned long long stride = pages ? (2ull << 20) : 4096ull;              // bytes between trials' words
  unsigned* X; unsigned* ring; uint4* fl; uint4* ev; unsigned* done; Out* o;
  const unsigned long long xbytes = (unsigned long long)trials * stride, fbytes = 4ull << 30, ebytes = 1ull << 30;
  if (cudaMalloc(&X, xbytes) || cudaMalloc(&fl, fbytes) || cudaMalloc(&ev, ebytes) || cudaMalloc(&ring, 2ull << 30) || cudaMallocManaged(&done, 4) || cudaMallocManaged(&o, sizeof(Out))) { printf("alloc failed\nVERDICT FAULT\n"); return 1; }
  cudaMemset(X, 0, xbytes); cudaMemset(fl, 1, fbytes); cudaMemset(ring, 0, 2ull << 30); memset(o, 0, sizeof(Out)); *done = 0;
  evict<<<1024, 256>>>(ev, ebytes / 16);       // push X's lines out of L2: each trial's load is cold
  cudaDeviceSynchronize();
  cudaDeviceProp pr; cudaGetDeviceProperties(&pr, 0);
  const dim3 g(2 * (1 + nflood)), b(128);
  if (q == 0) kernel<0><<<g, b>>>(mode, spin_cyc, trials, X, fl, fbytes / 16, done, o, ring, stride);
  else if (q == 16) kernel<16><<<g, b>>>(mode, spin_cyc, trials, X, fl, fbytes / 16, done, o, ring, stride);
  else if (q == 32) kernel<32><<<g, b>>>(mode, spin_cyc, trials, X, fl, fbytes / 16, done, o, ring, stride);
  else if (q == 64) kernel<64><<<g, b>>>(mode, spin_cyc, trials, X, fl, fbytes / 16, done, o, ring, stride);
  else { printf("backlog %u not built (0, 16, 32, 64)\nVERDICT FAULT\n", q); return 1; }
  cudaError_t e = cudaGetLastError(); if (e == cudaSuccess) e = cudaDeviceSynchronize();
  if (e != cudaSuccess){ printf("mode %d spin %u flood %u: CUDA error: %s\nVERDICT FAULT\n", mode, spin_cyc, nflood, cudaGetErrorString(e)); return 1; }
  const unsigned long long n = o->lb + o->zero + o->other;
  printf("device %s cc %d.%d even SM %llu odd SM %llu\n", pr.name, pr.major, pr.minor, o->smE, o->smO);
  printf("mode %d (%s) spin %u flood %u backlog %u pages %u: trials %llu  read1 %llu (%.4f%%)  read0 %llu  other %llu | odd store dclk mean %.0f min %llu max %llu | even use dclk mean %.0f min %llu max %llu\n",
         mode, mode == 0 ? "REAL paired alloc" : "CAL no alloc", spin_cyc, nflood, q, pages, n, o->lb, n ? 100.0 * o->lb / n : 0.0, o->zero, o->other,
         n ? (double)o->st_sum / n : 0.0, o->st_min, o->st_max, n ? (double)o->ld_sum / n : 0.0, o->ld_min, o->ld_max);
  printf("hist256 store:"); for (int b = 0; b < NBUCKET; ++b) printf(" %llu", o->st_h[b]); printf("\n");
  printf("hist256 use:  "); for (int b = 0; b < NBUCKET; ++b) printf(" %llu", o->ld_h[b]); printf("\n");
  printf("hist256 use|read1:"); for (int b = 0; b < NBUCKET; ++b) printf(" %llu", o->lb_ld_h[b]); printf("\n");
  printf("VERDICT mode %d spin %u flood %u backlog %u pages %u %s\n", mode, spin_cyc, nflood, q, pages, o->lb ? "READ1-SEEN" : "no-read1");
  return 0;
}
