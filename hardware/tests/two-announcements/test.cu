// T1770: may a phase end in the middle of a bulk copy while an arrival is still pending?
//
// One CTA, one mbarrier used phase after phase, three warps (lane 0 of each acts):
//   A  announces E bytes with its arrival, and brings E bytes;
//   B  waits until A has announced, brings N bytes, the first F in a copy of their own, and announces them only later;
//   W  polls the phase; once it reads it complete, it checks every byte of both copies.
// B's bytes land while its own arrival is pending (count 2; FlashInfer's Mega MoE, `full`):
//   LateOwnAfter  A brings its bytes only after B's announcement, so the tx-count stands at +E when B's N bytes land,
//                 and for N > E passes zero from above. B announces once they have landed.
//   Late, Race    A brings its bytes at once, so they may land first and leave the count at zero. Late announces after
//                 B's bytes have landed, Race after 0 to 4,095 cycles, while they land.
// Calibrations (count 1):
//   Control     LateOwnAfter's updates, but B's announcement is an expect_tx without an arrival, so nothing is pending
//               when its bytes land (T1318's shape). A phase that ends early shows here.
//   Landed      A announces N, B brings N. After the same delay the phase must be complete: the bytes have
//               landed by the time Late announces.
// "early" is a complete phase that B reads just before it announces, or W before B has set out to.
#include <cuda_runtime.h>
#include <cstdio>
#include <cstdlib>

using U64 = unsigned long long;
enum Shape { Late, LateOwnAfter, Race, Control, Landed };
const char* const names[] = {"late", "late-own-after", "race", "control", "landed"};
constexpr int Trials = 256, Launches = 16, MaxBytes = 32768;
constexpr unsigned Delay = 20000;
constexpr U64 Limit = 1ull << 27;
struct Counts { U64 trials, early_b, early_w, short_phases, missing_words, stuck; };

#define CHECK(call) do { cudaError_t e = (call); if (e != cudaSuccess) { \
  std::printf("CUDA_ERROR line=%d %s\n", __LINE__, cudaGetErrorString(e)); std::exit(1); } } while (0)

__device__ unsigned sh(const void* p) { return static_cast<unsigned>(__cvta_generic_to_shared(p)); }
__device__ void spin(unsigned cycles) { U64 t = clock64(); while (clock64() - t < cycles) {} }
__device__ void announce(unsigned bar, unsigned bytes) {
  asm volatile("mbarrier.arrive.expect_tx.release.cta.shared::cta.b64 _, [%0], %1;" :: "r"(bar), "r"(bytes) : "memory");
}
__device__ void expect(unsigned bar, unsigned bytes) {
  asm volatile("mbarrier.expect_tx.relaxed.cta.shared::cta.b64 [%0], %1;" :: "r"(bar), "r"(bytes) : "memory");
}
__device__ void arrive(unsigned bar) {
  asm volatile("mbarrier.arrive.release.cta.shared::cta.b64 _, [%0];" :: "r"(bar) : "memory");
}
__device__ bool complete(unsigned bar, unsigned parity) {
  unsigned r;
  asm volatile("{ .reg .pred p; mbarrier.test_wait.parity.acquire.cta.shared::cta.b64 p, [%1], %2; selp.u32 %0, 1, 0, p; }"
               : "=r"(r) : "r"(bar), "r"(parity) : "memory");
  return r;
}
__device__ bool wait(unsigned bar, unsigned parity) {
  for (U64 t = clock64(); clock64() - t < Limit;) if (complete(bar, parity)) return true;
  return false;
}
__device__ void bring(unsigned dst, U64 src, unsigned bytes, unsigned bar) {
  asm volatile("cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [%0], [%1], %2, [%3];"
               :: "r"(dst), "l"(src), "r"(bytes), "r"(bar) : "memory");
}
__device__ void set(unsigned* p, unsigned v) {
  asm volatile("st.release.cta.shared.u32 [%0], %1;" :: "r"(sh(p)), "r"(v) : "memory");
}
__device__ unsigned get(const unsigned* p) {
  unsigned v;
  asm volatile("ld.acquire.cta.shared.u32 %0, [%1];" : "=r"(v) : "r"(sh(p)) : "memory");
  return v;
}

template <int S, unsigned E, unsigned N, unsigned F>
__global__ void test(const unsigned* source, Counts* out, unsigned salt) {
  extern __shared__ __align__(128) unsigned tile[];  // A's bytes, then B's
  __shared__ __align__(8) U64 barrier;
  __shared__ unsigned announced, late, stop;           // the trial (from 1) in which A has announced; B sets out to
  const unsigned bar = sh(&barrier), lane = threadIdx.x % 32, warp = threadIdx.x / 32;
  const U64 src = static_cast<U64>(__cvta_generic_to_global(source + (blockIdx.x % 256) * (2 * MaxBytes / 4)));
  constexpr unsigned count = S == Late || S == LateOwnAfter || S == Race ? 2 : 1;
  constexpr unsigned brings_a = S == Landed ? 0 : E, words = (brings_a + N) / 4;
  if (threadIdx.x == 0) {
    asm volatile("mbarrier.init.shared::cta.b64 [%0], %1;" :: "r"(bar), "r"(count) : "memory");
    announced = late = stop = 0;
  }
  __syncthreads();
  Counts c = {};
  unsigned phase = 0;
  #pragma unroll 1
  for (unsigned trial = 1; trial <= Trials; ++trial) {
    for (unsigned i = threadIdx.x; i < words; i += blockDim.x) tile[i] = ~0u;
    __syncthreads();
    asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
    if (warp == 0 && lane == 0) {
      announce(bar, S == Landed ? N : E);
      set(&announced, trial);
      if (S == Late || S == Race) bring(sh(tile), src, E, bar);
      if (S == LateOwnAfter || S == Control) {  // A's bytes only after B's announcement: they must not end the phase first
        while (get(&late) != trial) {}
        spin(2000);
        bring(sh(tile), src, E, bar);
      }
    }
    if (warp == 1 && lane == 0) {
      while (get(&announced) != trial) {}
      bring(sh(tile) + brings_a, src + brings_a, F, bar);
      if (F < N) bring(sh(tile) + brings_a + F, src + brings_a + F, N - F, bar);
      spin(S == Race ? ((blockIdx.x * 2654435761u + trial * 40503u + salt * 9176u) >> 7) % 4096 : Delay);
      if (complete(bar, phase & 1)) ++c.early_b;
      set(&late, trial);
      if (count == 2) announce(bar, N);
      if (S == Control) expect(bar, N);
    }
    if (warp == 2) {
      if (lane == 0) {
        const bool done = wait(bar, phase & 1);
        if (!done) { ++c.stuck; set(&stop, 1); }
        else if (S != Landed && get(&late) != trial) ++c.early_w;
      }
      __syncwarp();
      unsigned wrong = 0;
      for (unsigned i = lane; i < words; i += 32) wrong += tile[i] != source[(blockIdx.x % 256) * (2 * MaxBytes / 4) + i];
      c.missing_words += wrong;
      if (__ballot_sync(~0u, wrong != 0) && lane == 0) ++c.short_phases;
      if (lane == 0) ++c.trials;
    }
    __syncthreads();
    ++phase;
    if (stop) break;
    if (S == Control) {  // the next phase, empty: it ends once every byte is counted, whichever phase counted it
      if (threadIdx.x == 0) {
        arrive(bar);
        if (!wait(bar, phase & 1)) { ++c.stuck; stop = 1; }
      }
      __syncthreads();
      ++phase;
      if (stop) break;
    }
  }
  const U64* v = reinterpret_cast<const U64*>(&c);
  for (int i = 0; i < 6; ++i) if (v[i]) atomicAdd(reinterpret_cast<U64*>(out) + i, v[i]);
}

template <int S, unsigned E, unsigned N, unsigned F>
void row(const unsigned* source, Counts* device, int blocks) {
  static_assert(E % 16 == 0 && N % 16 == 0 && F % 16 == 0 && F <= N && E + N <= 2 * MaxBytes);
  auto kernel = test<S, E, N, F>;
  CHECK(cudaFuncSetAttribute(kernel, cudaFuncAttributeMaxDynamicSharedMemorySize, static_cast<int>(E + N)));
  CHECK(cudaMemset(device, 0, sizeof(Counts)));
  for (int l = 0; l < Launches; ++l) kernel<<<blocks, 96, E + N>>>(source, device, l);
  CHECK(cudaGetLastError());
  CHECK(cudaDeviceSynchronize());
  Counts c;
  CHECK(cudaMemcpy(&c, device, sizeof c, cudaMemcpyDeviceToHost));
  std::printf("%-14s E=%-5u N=%-5u F=%-5u trials=%llu early_b=%llu early_w=%llu short_phases=%llu missing_words=%llu stuck=%llu\n",
              names[S], E, N, F, c.trials, c.early_b, c.early_w, c.short_phases, c.missing_words, c.stuck);
}

template <unsigned E, unsigned N, unsigned F>
void size(const unsigned* source, Counts* device, int blocks) {
  row<Landed, E, N, F>(source, device, blocks);
  row<Control, E, N, F>(source, device, blocks);
  row<LateOwnAfter, E, N, F>(source, device, blocks);
  row<Late, E, N, F>(source, device, blocks);
  row<Race, E, N, F>(source, device, blocks);
}

int main() {
  std::setvbuf(stdout, nullptr, _IONBF, 0);
  cudaDeviceProp p;
  CHECK(cudaGetDeviceProperties(&p, 0));
  const int blocks = p.multiProcessorCount;
  std::printf("device=%s blocks=%d trials_per_cta=%d launches=%d delay=%u\n", p.name, blocks, Trials, Launches, Delay);
  unsigned* source;
  Counts* device;
  const size_t n = size_t(256) * (2 * MaxBytes / 4);
  CHECK(cudaMalloc(&source, 4 * n));
  CHECK(cudaMalloc(&device, sizeof(Counts)));
  unsigned* host = static_cast<unsigned*>(std::malloc(4 * n));
  for (size_t i = 0; i < n; ++i) host[i] = static_cast<unsigned>(i * 2654435761u) & 0x7fffffffu;
  CHECK(cudaMemcpy(source, host, 4 * n, cudaMemcpyHostToDevice));
  for (int round = 0; round < 2; ++round) {
    std::printf("round %d\n", round);
    // Mega MoE's: rows announced, then the weights' scales and the weights
    size<16384, 16896, 512>(source, device, blocks);
    // E on the 32-byte grid
    size<32, 64, 64>(source, device, blocks);
    size<128, 256, 256>(source, device, blocks);
    size<2048, 4096, 4096>(source, device, blocks);
    size<4096, 4096, 4096>(source, device, blocks);  // the count reaches zero exactly, and stays
    size<8704, 15360, 15360>(source, device, blocks);
    size<16384, 32768, 32768>(source, device, blocks);
    // E off it
    size<16, 32, 32>(source, device, blocks);
    size<48, 256, 256>(source, device, blocks);
    size<2064, 4096, 4096>(source, device, blocks);
    size<4112, 8208, 8208>(source, device, blocks);
    size<4112, 8224, 4112>(source, device, blocks);
  }
  return 0;
}
