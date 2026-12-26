// read-cross (ours, row 4's third item): does `cp.async.bulk.wait_group.read 1` in the issuing warp, then
// `bar.sync 1, 128`, order the older bulk group's source reads of a shared staging buffer before a sibling warp's
// generic overwrite of it, with no proxy fence? This is c70-blackwell-gemm's epilogue (K:c70-blackwell-gemm:3120-3163,
// :3261): the warps write a staging buffer, `fence.proxy.async.shared::cta`, `bar.sync 1, 128`; warp 0 issues
// `elect.sync`-guarded `cp.async.bulk.tensor.3d.global.shared::cta.bulk_group` stores of that buffer, `commit_group`,
// `cp.async.bulk.wait_group.read 1`; `bar.sync 1, 128`; the next iteration writes the other buffer, the source of the
// group the wait covered. PTX: S:23095-23100 (`.read`: wait until the groups' reads of their source locations have
// completed); the model takes the wait as a proxy fence for the waiter (`Cross`), carried to the sibling by the barrier.
//
// One CTA per SM, 128 threads (4 warps); 16 KiB buffers of four 4 KiB boxes. Per iteration i (TR per launch) warps 1-3
// write V(i) into every word of the iteration's buffer, tail first, with st.shared.u32; every thread then runs c70's
// fence.proxy.async.shared::cta and bar.sync 1, 128; warp 0 issues FLOOD rounds of the buffer's four boxes to scratch
// (queued ahead, they slow the measured reads) and the four measured boxes to out[cta][i]; then, by MODE:
//   0 c70  c70's double buffering: the buffer is i & 1; commit_group; `cp.async.bulk.wait_group.read 1`, which covers
//          group i-1, the source of iteration i+1's writes;
//   1 q    one buffer S; commit_group (group A_i); four boxes of a second buffer T to scratch; commit_group (B_i);
//          `cp.async.bulk.wait_group.read 1`, which covers A_i, the source of iteration i+1's writes;
//   2 cal  as q without the first commit (A_i and B_i one group), a clock spin of D cycles, then `.read 1`, which
//          covers nothing pending: iteration i+1's writes race A_i's reads (same shape, one commit fewer; T912's mode 0);
//   3 ref  as q with `cp.async.bulk.wait_group.read 0`;
// then all four warps bar.sync 1, 128. Warp 0 times each wait (clock64 from the last commit to the wait's exit, spin
// included); the check kernel bins trials by it (64-cycle bins). After the loop warp 0 waits `cp.async.bulk.wait_group 0`. A check kernel then reads
// out[cta][i]: every word should be V(i); a word equal to V(k), k > i, is a sibling's later overwrite read by the copy
// (fresh: in c70 or q, the order broken); anything else is other.
// Build: nvcc -O3 -gencode arch=compute_103a,code=sm_103a test.cu -o test (sm_90a for the H200), linked with cudart.
#include <cuda.h>
#include <cuda_runtime.h>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <vector>

constexpr int THREADS = 128, WORDS = 4096, BYTES = WORDS * 4, BOXES = 4, BOXW = 1024, TR = 32, NB = 64, BIN = 64;
constexpr int FLOOD = 8;
#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { std::printf("CUDA error %s at %d: %s\n", #x, __LINE__, cudaGetErrorString(e_)); std::exit(1); } } while (0)

__host__ __device__ inline uint32_t V(int i) { return 0xA5000000u | (uint32_t)(i + 1); }
__device__ __forceinline__ long long clk() { long long c; asm volatile("mov.u64 %0, %%clock64;" : "=l"(c)); return c; }

__device__ __forceinline__ void tstore(const CUtensorMap* m, int z, unsigned src) {
  asm volatile("{ .reg .pred ki_p; elect.sync _|ki_p, -1; @ki_p cp.async.bulk.tensor.3d.global.shared::cta.bulk_group [%0, {%1, %2, %3}], [%4]; }"
               :: "l"((uint64_t)m), "r"(0), "r"(0), "r"(z), "r"(src) : "memory");
}

template <int MODE>
__global__ void __launch_bounds__(THREADS) probe(const __grid_constant__ CUtensorMap mout, const __grid_constant__ CUtensorMap mscr,
                                                 int D, long long* lag) {
  extern __shared__ __align__(1024) unsigned char mem[];
  const unsigned base = (unsigned)__cvta_generic_to_shared(mem);
  const int t = threadIdx.x, warp = t >> 5;
  for (int i = 0; i < TR; ++i) {
    const unsigned buf = base + (MODE == 0 ? (unsigned)(i & 1) * BYTES : 0u);
    if (warp != 0)
      for (int j = WORDS - 1 - (t - 32); j >= 0; j -= THREADS - 32)
        asm volatile("st.shared.u32 [%0], %1;" :: "r"(buf + 4u * j), "r"(V(i)) : "memory");
    asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
    asm volatile("bar.sync 1, 128;" ::: "memory");
    if (warp == 0) {
      for (int f = 0; f < FLOOD; ++f)
        for (int k = 0; k < BOXES; ++k) tstore(&mscr, (blockIdx.x * (FLOOD + 1) + f) * BOXES + k, buf + k * BOXW * 4);
      for (int k = 0; k < BOXES; ++k) tstore(&mout, (blockIdx.x * TR + i) * BOXES + k, buf + k * BOXW * 4);
      if constexpr (MODE != 2) asm volatile("cp.async.bulk.commit_group;" ::: "memory");
      if constexpr (MODE != 0) {
        for (int k = 0; k < BOXES; ++k) tstore(&mscr, (blockIdx.x * (FLOOD + 1) + FLOOD) * BOXES + k, base + BYTES + k * BOXW * 4);
        asm volatile("cp.async.bulk.commit_group;" ::: "memory");
      }
      const long long s = clk();
      if constexpr (MODE == 2) while (clk() - s < D) { }
      if constexpr (MODE == 3) asm volatile("cp.async.bulk.wait_group.read 0;" ::: "memory");
      else asm volatile("cp.async.bulk.wait_group.read 1;" ::: "memory");
      const long long e = clk() - s;
      if ((t & 31) == 0) lag[blockIdx.x * TR + i] = e;
    }
    asm volatile("bar.sync 1, 128;" ::: "memory");
  }
  if (warp == 0) asm volatile("cp.async.bulk.wait_group 0;" ::: "memory");
}

// One block per (cta, iteration): counts words that are V(i) (old), V(k) for k > i (fresh) or anything else (other),
// and, in the trial's wait-length bin (the issuer's clock from its last commit to the wait's exit, spin included), the
// trial and whether any word was fresh.
__global__ void check(const uint32_t* out, const long long* lag, unsigned long long* c) {
  const int trial = blockIdx.x, i = trial % TR;
  const uint32_t* w = out + (size_t)trial * WORDS;
  unsigned long long o = 0, f = 0, x = 0;
  for (int j = threadIdx.x; j < WORDS; j += blockDim.x) {
    const uint32_t v = w[j];
    if (v == V(i)) ++o; else if ((v >> 24) == 0xA5u && (int)(v & 0xFFFFFFu) > i + 1 && (int)(v & 0xFFFFFFu) <= TR) ++f; else ++x;
  }
  o = __reduce_add_sync(0xffffffffu, (unsigned)o); f = __reduce_add_sync(0xffffffffu, (unsigned)f); x = __reduce_add_sync(0xffffffffu, (unsigned)x);
  if ((threadIdx.x & 31) == 0) { atomicAdd(c + 0, o); atomicAdd(c + 1, f); atomicAdd(c + 2, x); }
  const int any = __syncthreads_or(f != 0);
  if (threadIdx.x == 0) {
    const long long b = lag[trial] / BIN;
    const int bin = b < NB - 1 ? (int)b : NB - 1;
    atomicAdd(c + 3, (unsigned long long)any); atomicAdd(c + 4 + bin, 1ull); atomicAdd(c + 4 + NB + bin, (unsigned long long)any);
  }
}

typedef CUresult (*Encode)(CUtensorMap*, CUtensorMapDataType, cuuint32_t, void*, const cuuint64_t*, const cuuint64_t*,
                           const cuuint32_t*, const cuuint32_t*, CUtensorMapInterleave, CUtensorMapSwizzle,
                           CUtensorMapL2promotion, CUtensorMapFloatOOBfill);

static CUtensorMap mk(Encode enc, void* p, cuuint64_t z) {
  CUtensorMap m; std::memset(&m, 0, sizeof m);
  const cuuint64_t dims[3] = { 32, 32, z }, strides[2] = { 128, 4096 };
  const cuuint32_t box[3] = { 32, 32, 1 }, es[3] = { 1, 1, 1 };
  const CUresult rc = enc(&m, CU_TENSOR_MAP_DATA_TYPE_UINT32, 3, p, dims, strides, box, es, CU_TENSOR_MAP_INTERLEAVE_NONE,
                          CU_TENSOR_MAP_SWIZZLE_NONE, CU_TENSOR_MAP_L2_PROMOTION_NONE, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE);
  if (rc != CUDA_SUCCESS) { std::printf("ENCODE_ERROR %d\n", (int)rc); std::exit(1); }
  return m;
}

template <int MODE>
static void row(const char* name, int L, int D, int nctas, Encode enc, uint32_t* out, uint32_t* scr, long long* lag, unsigned long long* cnt) {
  const CUtensorMap mo = mk(enc, out, (cuuint64_t)nctas * TR * BOXES), ms = mk(enc, scr, (cuuint64_t)nctas * (FLOOD + 1) * BOXES);
  CK(cudaFuncSetAttribute(probe<MODE>, cudaFuncAttributeMaxDynamicSharedMemorySize, 2 * BYTES));
  constexpr int NC = 4 + 2 * NB;
  CK(cudaMemset(cnt, 0, NC * 8));
  for (int l = 0; l < L; ++l) {
    CK(cudaMemset(out, 0, (size_t)nctas * TR * BYTES));
    probe<MODE><<<nctas, THREADS, 2 * BYTES>>>(mo, ms, D, lag);
    CK(cudaGetLastError());
    check<<<nctas * TR, 256>>>(out, lag, cnt);
    CK(cudaGetLastError());
  }
  CK(cudaDeviceSynchronize());
  unsigned long long c[NC];
  CK(cudaMemcpy(c, cnt, sizeof c, cudaMemcpyDeviceToHost));
  std::printf("%s D=%d launches=%d trials=%llu words=%llu old=%llu fresh=%llu other=%llu trials_fresh=%llu\n", name, D, L,
              (unsigned long long)L * nctas * TR, (unsigned long long)L * nctas * TR * WORDS, c[0], c[1], c[2], c[3]);
  std::printf("%s D=%d wait_bins(bin=%d cycles, trials/trials_fresh):", name, D, BIN);
  for (int b = 0; b < NB; ++b) if (c[4 + b]) std::printf(" %d:%llu/%llu", b, c[4 + b], c[4 + NB + b]);
  std::printf("\n"); std::fflush(stdout);
}

int main(int argc, char** argv) {
  const int L = argc > 1 ? std::atoi(argv[1]) : 16;
  const char* only = argc > 2 ? argv[2] : nullptr;
  cudaDeviceProp p; CK(cudaGetDeviceProperties(&p, 0));
  if (p.major < 9) { std::printf("SKIP: needs sm_90 or later\n"); return 0; }
  int drv = 0; CK(cudaDriverGetVersion(&drv));
  void* fn = nullptr; cudaDriverEntryPointQueryResult q;
  CK(cudaGetDriverEntryPointByVersion("cuTensorMapEncodeTiled", &fn, 12000, cudaEnableDefault, &q));
  if (!fn) { std::printf("NO tensor-map encoder\n"); return 1; }
  const Encode enc = (Encode)fn;
  const int nctas = p.multiProcessorCount;
  uint32_t *out, *scr; long long* lag; unsigned long long* cnt;
  CK(cudaMalloc(&out, (size_t)nctas * TR * BYTES)); CK(cudaMalloc(&scr, (size_t)nctas * (FLOOD + 1) * BYTES));
  CK(cudaMalloc(&lag, (size_t)nctas * TR * 8)); CK(cudaMalloc(&cnt, (4 + 2 * NB) * 8));
  std::printf("read-cross: device %s SMs %d driver %d runtime %d ctas %d threads %d iterations %d flood %d x 16 KiB\n", p.name,
              p.multiProcessorCount, drv, CUDART_VERSION, nctas, THREADS, TR, FLOOD);
  auto want = [&](const char* n) { return !only || !std::strcmp(only, "all") || !std::strcmp(only, n); };
  for (int D : { 0, 256, 512 }) if (want("cal")) row<2>("cal", L, D, nctas, enc, out, scr, lag, cnt);
  if (want("q")) row<1>("q", L, 0, nctas, enc, out, scr, lag, cnt);
  if (want("c70")) row<0>("c70", L, 0, nctas, enc, out, scr, lag, cnt);
  if (want("ref")) row<3>("ref", L, 0, nctas, enc, out, scr, lag, cnt);
  for (int D : { 768, 1024, 1536 }) if (want("cal")) row<2>("cal", L, D, nctas, enc, out, scr, lag, cnt);
  std::printf("done\n");
  return 0;
}
