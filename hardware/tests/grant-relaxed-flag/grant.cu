// A late, contended Tensor Memory grant handed to another warp by a relaxed flag (T1751). Two CTAs share an SM:
//   H (the holder, first on the SM): warp 0 allocates all 512 columns as 16 grants of 32 and gives up its allocation
//     permit, so the second CTA starts. Co-resident CTAs' warp ranks meet different lane quarters (tcgen05.md), so H's
//     warp on B's quarter (%warpid % 4) takes over: it marks each grant with h, then for each trial waits for A's request,
//     spins 0-2047 cycles, reads the marker (pre), stores h again, wait::st, stamps %clock64 and deallocates the grant.
//   T (the tester): warp 0 (A) requests H's next grant, then runs, blocked until H's free,
//       tcgen05.alloc 32; [tcgen05.fence::before_thread_sync;] st.relaxed.cta flag, 1
//     and warp 4 (B, the same Tensor Memory lanes) runs
//       L: ld.relaxed.cta flag; bra L while 0; tcgen05.fence::after_thread_sync; tcgen05.st b; (stamp) wait::st;
//       tcgen05.ld; wait::ld; compare; 4000 cycles later loads again.
// B stores to the column H frees next, checked against A's granted address afterwards. B's store taking effect before
// the grant shows as: pre == b (H saw it), lost == h read back by B (H's store came after it), or B's stamp before H's.
// ROW: q the litmus program; n without the before-fence; q31 the flag stored by lane 31, not lane 0;
//      early (control) A stores the flag before its alloc; nowait<D> (control) B does not wait for the flag but spins D
//      cycles from A's request. SPACE: the flag in global or shared memory.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <cuda_runtime.h>
#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { \
  printf("CUDA error %s line %d\n", cudaGetErrorString(e_), __LINE__); exit(1); } } while (0)
constexpr unsigned THREADS = 256, P = 16, MB = 64, REC = 8;  // MB words per SM's mailbox, REC words per trial
enum Row { Q, N, Q31, EARLY, NOWAIT };

__device__ __forceinline__ unsigned gld(const unsigned* p) { return *(const volatile unsigned*)p; }
__device__ __forceinline__ void gst(unsigned* p, unsigned v) { *(volatile unsigned*)p = v; }
__device__ __forceinline__ void spin(unsigned d) { const long long s = clock64(); while (clock64() - s < d) { } }
__device__ __forceinline__ void st1(unsigned t, unsigned v) {
  asm volatile("tcgen05.st.sync.aligned.32x32b.x1.b32 [%0], {%1};\n\ttcgen05.wait::st.sync.aligned;" ::"r"(t), "r"(v)
               : "memory");
}
__device__ __forceinline__ unsigned ld1(unsigned t) {
  unsigned v;
  asm volatile("tcgen05.ld.sync.aligned.32x32b.x1.b32 {%0}, [%1];\n\ttcgen05.wait::ld.sync.aligned;" : "=r"(v) : "r"(t)
               : "memory");
  return v;
}
__device__ __forceinline__ void talloc(unsigned slot) {
  asm volatile("tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [%0], 32;" ::"r"(slot) : "memory");
}
__device__ __forceinline__ void tfree(unsigned t) {
  asm volatile("tcgen05.dealloc.cta_group::1.sync.aligned.b32 %0, 32;" ::"r"(t) : "memory");
}
#define ALLOC "tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [%0], 32;\n\t"
#define BEFORE "tcgen05.fence::before_thread_sync;\n\t"
#define STF(SP) "{\n\t.reg .pred p;\n\tsetp.ne.u32 p, %2, 0;\n\t@p st.relaxed.cta." SP ".u32 [%1], 1;\n\t}\n\t"
#define GRANT(C, FL)                                                                                                \
  do { if constexpr (ROW == N) asm volatile(ALLOC STF(FL) ::"r"(slot), C(flag), "r"(pub) : "memory");               \
       else if constexpr (ROW == EARLY) asm volatile(STF(FL) ALLOC BEFORE ::"r"(slot), C(flag), "r"(pub) : "memory"); \
       else asm volatile(ALLOC BEFORE STF(FL) ::"r"(slot), C(flag), "r"(pub) : "memory"); } while (0)
#define TAKE(C, FL)                                                                                                 \
  asm volatile("{\n\t.reg .pred p;\n\t.reg .b32 v;\nL%=:\n\tld.relaxed.cta." FL ".u32 v, [%1];\n\t"                 \
               "setp.eq.u32 p, v, 0;\n\t@p bra L%=;\n\ttcgen05.fence::after_thread_sync;\n\t"                       \
               "tcgen05.st.sync.aligned.32x32b.x1.b32 [%2], {%3};\n\tmov.u64 %0, %%clock64;\n\t"                    \
               "tcgen05.wait::st.sync.aligned;\n\t}" : "=l"(c) : C(flag), "r"(t), "r"(v) : "memory")

// mail: 0 CTAs on this SM, 1 grants marked, 2 requests so far, 3 B's quarter + 1, 16.. H's 16 addresses.
template <int ROW, int SHARED>
__global__ void __launch_bounds__(THREADS, 2)
grant(unsigned* mail0, unsigned* started, unsigned* flags, unsigned* rec0, unsigned epoch, unsigned nowait) {
  __shared__ unsigned role_s, slot[P], go[P], done[P], sflag[P];
  const unsigned tid = threadIdx.x, warp = tid >> 5, lane = tid & 31;
  unsigned sm, wid;
  asm volatile("mov.u32 %0, %%smid;\n\tmov.u32 %1, %%warpid;" : "=r"(sm), "=r"(wid));
  unsigned* mail = mail0 + sm * MB;
  if (tid < P) slot[tid] = go[tid] = done[tid] = sflag[tid] = 0;
  if (tid == 0) { role_s = atomicAdd(mail, 1u); atomicAdd(started, 1u); }
  __syncthreads();
  if (role_s > 1) return;  // never: every CTA is resident before any exits
  const unsigned hv = 0xA0000000u | lane << 23 | (epoch & 0x1fff) << 10, bv = hv ^ 0x10000000u;
  if (role_s == 0) {
    if (warp == 0) {
#pragma unroll 1
      for (unsigned k = 0; k < P; ++k) talloc((unsigned)__cvta_generic_to_shared(slot + k));
      asm volatile("tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;" ::: "memory");
    }
    __syncthreads();
    if (warp > 3) return;
    unsigned quarter;
    while ((quarter = gld(mail + 3)) == 0) { }
    if (wid % 4 != quarter - 1) return;
    unsigned a[P];
#pragma unroll 1
    for (unsigned k = 0; k < P; ++k) {
      a[k] = *(volatile unsigned*)&slot[k];
      st1(a[k], hv | k);
      if (lane == 0) gst(mail + 16 + k, a[k]);
    }
    if (lane == 0) { __threadfence(); gst(mail + 1, 1); }
#pragma unroll 1
    for (unsigned k = 0; k < P; ++k) {
      const unsigned j = (k * 5 + epoch) % P;  // which grant goes: another order each launch
      while (gld(mail + 2) < k + 1) { }
      spin(((epoch * 2654435761u) ^ (k * 40503u + sm * 9176u)) & 2047u);
      const unsigned pre = ld1(a[j]);
      st1(a[j], hv | j);
      const unsigned c = (unsigned)clock64();
      tfree(a[j]);
      const unsigned seen = __popc(__ballot_sync(~0u, pre == (bv | k))), oth =
          __popc(__ballot_sync(~0u, pre != (bv | k) && pre != (hv | j)));
      if (lane == 0) { unsigned* r = rec0 + (sm * P + k) * REC; r[0] = seen; r[1] = oth; r[2] = c; }
    }
    return;
  }
  if (warp == 0) {  // A
    while (gld(mail + 1) != 2) { }
#pragma unroll 1
    for (unsigned k = 0; k < P; ++k) {
      const unsigned pub = lane == (ROW == Q31 ? 31u : 0u), sl = (unsigned)__cvta_generic_to_shared(slot + k);
      if (lane == 0) { *(volatile unsigned*)&go[k] = 1; gst(mail + 2, k + 1); }
      __syncwarp();
      {
        const unsigned slot = sl;
        if constexpr (SHARED) { const unsigned flag = (unsigned)__cvta_generic_to_shared(sflag + k); GRANT("r", "shared"); }
        else { unsigned* flag = (unsigned*)__cvta_generic_to_global(flags + (sm * P + k) * 32); GRANT("l", "global"); }
      }
      while (*(volatile unsigned*)&done[k] == 0) { }
    }
#pragma unroll 1
    for (unsigned k = 0; k < P; ++k) tfree(*(volatile unsigned*)&slot[k]);
  } else if (warp == 4) {  // B
    while (gld(started) != gridDim.x) { }
    if (lane == 0) gst(mail + 3, wid % 4 + 1);
    while (gld(mail + 1) == 0) { }
    unsigned shared = 0;  // the grants whose markers B reads, held by H: B and H share these cells
#pragma unroll 1
    for (unsigned k = 0; k < P; ++k) shared += ld1(gld(mail + 16 + k)) == (hv | k);
    const unsigned meet = __ballot_sync(~0u, shared == P) == ~0u;
    if (lane == 0) gst(mail + 1, 2);  // A may start
#pragma unroll 1
    for (unsigned k = 0; k < P; ++k) {
      const unsigned j = (k * 5 + epoch) % P, t = gld(mail + 16 + j), v = bv | k;
      unsigned long long c;
      while (*(volatile unsigned*)&go[k] == 0) { }
      if constexpr (ROW == NOWAIT) {
        spin(nowait);
        asm volatile("tcgen05.fence::after_thread_sync;\n\ttcgen05.st.sync.aligned.32x32b.x1.b32 [%1], {%2};\n\t"
                     "mov.u64 %0, %%clock64;\n\ttcgen05.wait::st.sync.aligned;" : "=l"(c) : "r"(t), "r"(v) : "memory");
      } else if constexpr (SHARED) {
        const unsigned flag = (unsigned)__cvta_generic_to_shared(sflag + k); TAKE("r", "shared");
      } else {
        unsigned* flag = (unsigned*)__cvta_generic_to_global(flags + (sm * P + k) * 32); TAKE("l", "global");
      }
      const unsigned r1 = ld1(t);
      spin(4000);
      const unsigned r2 = ld1(t);
      const unsigned l1 = __popc(__ballot_sync(~0u, r1 == (hv | j))), l2 = __popc(__ballot_sync(~0u, r2 == (hv | j)));
      const unsigned o = __popc(__ballot_sync(~0u, (r1 != v && r1 != (hv | j)) || (r2 != v && r2 != (hv | j))));
      if (lane == 0) {
        unsigned* r = rec0 + (sm * P + k) * REC;
        r[3] = l1; r[4] = l2; r[5] = o; r[6] = (unsigned)c; r[7] = (t + 1) << 1 | meet;
        *(volatile unsigned*)&done[k] = 1;
      }
      __syncwarp();
    }
  }
  __syncthreads();
  if (tid < P) flags[(sm * P + tid) * 32 + 1] = slot[tid] + 1;  // A's granted addresses
}

static int nsm;
static unsigned epoch = 0;
struct Bufs { unsigned *mail, *started, *flags, *rec; };
template <int ROW, int SHARED> void row(const Bufs& b, const char* name, int launches, unsigned nowait = 0) {
  constexpr unsigned S = 1024;
  std::vector<unsigned> r(S * P * REC), f(S * P * 32);
  unsigned long long T = 0, seen = 0, lost = 0, lost2 = 0, oth = 0, clk = 0, any = 0, addr = 0, apart = 0;
  std::vector<int> lag;
  for (int l = 0; l < launches; ++l) {
    CK(cudaMemset(b.mail, 0, S * MB * 4)); CK(cudaMemset(b.started, 0, 4));
    CK(cudaMemset(b.flags, 0, S * P * 128)); CK(cudaMemset(b.rec, 0, S * P * REC * 4));
    grant<ROW, SHARED><<<2 * nsm, THREADS>>>(b.mail, b.started, b.flags, b.rec, epoch++, nowait);
    CK(cudaGetLastError());
    CK(cudaMemcpy(r.data(), b.rec, r.size() * 4, cudaMemcpyDeviceToHost));
    CK(cudaMemcpy(f.data(), b.flags, f.size() * 4, cudaMemcpyDeviceToHost));
    for (unsigned i = 0; i < S * P; ++i) {
      const unsigned* q = &r[i * REC];
      if (!q[7]) continue;
      ++T;
      const int d = (int)(q[6] - q[2]);
      const bool e = d < 0;
      seen += q[0] != 0; lost += q[3] != 0; lost2 += q[4] != 0; oth += q[1] || q[5]; clk += e;
      any += q[0] || q[3] || q[4] || e;
      addr += f[i * 32 + 1] != q[7] >> 1;
      apart += !(q[7] & 1);
      lag.push_back(d);
    }
  }
  std::sort(lag.begin(), lag.end());
  auto pc = [&](double x) { return lag.empty() ? 0 : lag[(size_t)(x * (lag.size() - 1))]; };
  printf("ROW %-12s flag=%s trials=%llu EARLY=%llu (holder_saw_b=%llu lost=%llu lost_later=%llu clock_before_free=%llu) "
         "other=%llu addr_mismatch=%llu cells_apart=%llu lag_from_free min/p1/p50/p99/max=%d/%d/%d/%d/%d\n", name,
         SHARED ? "shared" : "global", T, any, seen, lost, lost2, clk, oth, addr, apart, pc(0), pc(.01), pc(.5), pc(.99), pc(1));
  fflush(stdout);
}
int main(int argc, char** argv) {
  const int n = argc > 1 ? atoi(argv[1]) : 50, q = argc > 2 ? atoi(argv[2]) : 60;  // launches a row; the question's factor
  cudaDeviceProp p; CK(cudaGetDeviceProperties(&p, 0)); nsm = p.multiProcessorCount;
  int drv; CK(cudaDriverGetVersion(&drv));
  printf("%s SMs=%d driver_api=%d\n", p.name, nsm, drv);
  Bufs b; CK(cudaMalloc(&b.mail, 1024 * MB * 4)); CK(cudaMalloc(&b.started, 4)); CK(cudaMalloc(&b.flags, 1024 * P * 128));
  CK(cudaMalloc(&b.rec, 1024 * P * REC * 4));
  row<EARLY, 0>(b, "early", n); row<EARLY, 1>(b, "early", n);
  row<Q, 0>(b, "q", n * q); row<Q, 1>(b, "q", n * q);
  row<N, 0>(b, "n", n * q); row<N, 1>(b, "n", n * q);
  row<Q31, 0>(b, "q31", n * q); row<Q31, 1>(b, "q31", n * q);
  for (unsigned d : {0u, 1000u, 2000u, 3000u, 4000u, 6000u}) {
    char s[32]; snprintf(s, sizeof s, "nowait%u", d); row<NOWAIT, 1>(b, s, n, d);
  }
  row<EARLY, 0>(b, "early", n); row<EARLY, 1>(b, "early", n);
  printf("DONE\n");
}
