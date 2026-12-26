// After a griddepcontrol.wait that some thread skips, does ld.global.nc still read the prerequisite's store?
// ptxas may issue the load before the wait. From T065 (pdl-nc-after-wait): one prerequisite CTA lets its dependents
// start, waits until every dependent CTA has said so (at most 1 ms), writes epoch e into one 128-byte line per
// dependent CTA, and exits. Each dependent CTA (32 threads) says that it runs, waits as its mode has it, and one
// thread reads the CTA's line. No thread reads the line before.
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <cuda_runtime.h>

#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { printf("%s at %d\n", cudaGetErrorString(e_), __LINE__); return 1; } } while (0)
#define WAIT asm volatile("griddepcontrol.wait;" ::: "memory")

struct Stats { unsigned long long reads, old, other, late; };

__device__ __forceinline__ uint64_t now() { uint64_t t; asm volatile("mov.u64 %0, %%globaltimer;" : "=l"(t)); return t; }
__device__ __forceinline__ uint32_t nc(const uint32_t* p) { uint32_t v; asm volatile("ld.global.nc.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory"); return v; }
__device__ __forceinline__ uint32_t weak(const uint32_t* p) { uint32_t v; asm volatile("ld.global.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory"); return v; }
__device__ __forceinline__ uint32_t rlx(const uint32_t* p) { uint32_t v; asm volatile("ld.relaxed.gpu.global.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory"); return v; }

__global__ void prerequisite(uint32_t* x, uint32_t* ready, int R, uint32_t e, Stats* st) {
  asm volatile("griddepcontrol.launch_dependents;" ::: "memory");
  if (threadIdx.x != 0) return;
  const uint64_t t0 = now();
  while (rlx(ready) < e * (uint32_t)R)
    if (now() - t0 > 1000000ull) { atomicAdd(&st->late, 1ull); break; }
  for (int i = 0; i < R; i++) asm volatile("st.global.u32 [%0], %1;" ::"l"(x + i * 32), "r"(e) : "memory");
}

// For `chain_nc`: a launch that ends before the dependent starts writes the lines, and the launch between, still running
// when the dependent reads, writes nothing.
__global__ void writer(uint32_t* x, int R, uint32_t e) {
  if (threadIdx.x == 0) for (int i = 0; i < R; i++) asm volatile("st.global.u32 [%0], %1;" ::"l"(x + i * 32), "r"(e) : "memory");
}
__global__ void between(uint32_t* ready, int R, uint32_t e, Stats* st) {
  asm volatile("griddepcontrol.launch_dependents;" ::: "memory");
  if (threadIdx.x != 0) return;
  const uint64_t t0 = now();
  while (rlx(ready) < e * (uint32_t)R)
    if (now() - t0 > 1000000ull) { atomicAdd(&st->late, 1ull); break; }
}

__device__ __forceinline__ void tally(Stats* st, uint32_t v, uint32_t e) {
  atomicAdd(&st->reads, 1ull);
  if (v == e - 1) atomicAdd(&st->old, 1ull); else if (v != e) atomicAdd(&st->other, 1ull);
}
#define HEAD const uint32_t* mine = x + blockIdx.x * 32; if (threadIdx.x == 0) atomicAdd(ready, 1u)
// Every thread uses its read, or ptxas moves the load into the branch that does.
#define KEEP out[blockIdx.x * 32 + threadIdx.x] = v
#define ARGS uint32_t* x, uint32_t* ready, uint32_t e, Stats* st, int n, uint32_t* out

// Every thread waits first of all, as in the three vLLM kernels that wait. The prerequisite waits its 1 ms in vain.
__global__ void wait_first_nc(ARGS) { WAIT; HEAD; uint32_t v = nc(mine); KEEP; if (threadIdx.x == 0) tally(st, v, e); }
// Every thread waits, after thread 0 has said so for all.
__global__ void all_wait_nc(ARGS) { HEAD; WAIT; uint32_t v = nc(mine); KEEP; if (threadIdx.x == 0) tally(st, v, e); }
__global__ void all_wait_weak(ARGS) { HEAD; WAIT; uint32_t v = weak(mine); KEEP; if (threadIdx.x == 0) tally(st, v, e); }
// Thread 0 alone waits, and its own read counts.
__global__ void one_waits_nc(ARGS) { HEAD; if (threadIdx.x == 0) WAIT; uint32_t v = nc(mine); KEEP; if (threadIdx.x == 0) tally(st, v, e); }
__global__ void one_waits_weak(ARGS) { HEAD; if (threadIdx.x == 0) WAIT; uint32_t v = weak(mine); KEEP; if (threadIdx.x == 0) tally(st, v, e); }
// Every thread waits, behind a test that holds of each (n = 32), which ptxas cannot know.
__global__ void all_wait_tested_nc(ARGS) { HEAD; if ((int)threadIdx.x < n) WAIT; uint32_t v = nc(mine); KEEP; if (threadIdx.x == 0) tally(st, v, e); }
__global__ void all_wait_tested_weak(ARGS) { HEAD; if ((int)threadIdx.x < n) WAIT; uint32_t v = weak(mine); KEEP; if (threadIdx.x == 0) tally(st, v, e); }
// Thread 0 waits, bar.sync, thread 31 reads.
__global__ void barrier_nc(ARGS) { HEAD; if (threadIdx.x == 0) WAIT; __syncthreads(); uint32_t v = nc(mine); KEEP; if (threadIdx.x == 31) tally(st, v, e); }
__global__ void barrier_weak(ARGS) { HEAD; if (threadIdx.x == 0) WAIT; __syncthreads(); uint32_t v = weak(mine); KEEP; if (threadIdx.x == 31) tally(st, v, e); }
// No wait: how often the read comes before the store.
__global__ void no_wait_nc(ARGS) { HEAD; uint32_t v = nc(mine); KEEP; if (threadIdx.x == 0) tally(st, v, e); }

typedef void (*Kernel)(ARGS);

int main(int argc, char** argv) {
  const int T = argc > 1 ? atoi(argv[1]) : 4000;
  cudaDeviceProp p; CK(cudaGetDeviceProperties(&p, 0));
  const int R = p.multiProcessorCount - 1;
  uint32_t *x, *ready, *out; Stats* st;
  CK(cudaMalloc(&x, (size_t)R * 128)); CK(cudaMalloc(&ready, 4)); CK(cudaMalloc(&out, (size_t)R * 128)); CK(cudaMalloc(&st, sizeof(Stats)));
  cudaStream_t s; CK(cudaStreamCreateWithFlags(&s, cudaStreamNonBlocking));
  const struct { const char* name; Kernel k; } rows[] = {{"wait_first_nc", wait_first_nc}, {"all_wait_nc", all_wait_nc}, {"all_wait_weak", all_wait_weak},
    {"one_waits_nc", one_waits_nc},
    {"one_waits_weak", one_waits_weak}, {"all_wait_tested_nc", all_wait_tested_nc}, {"all_wait_tested_weak", all_wait_tested_weak},
    {"barrier_nc", barrier_nc}, {"barrier_weak", barrier_weak}, {"no_wait_nc", no_wait_nc},
    {"chain_nc", no_wait_nc}};
  printf("%s, %d dependent CTAs, %d launch pairs a row\n%-22s %10s %10s %6s %6s\n", p.name, R, T, "row", "reads", "old", "other", "late");
  for (auto& r : rows) {
    CK(cudaMemset(x, 0, (size_t)R * 128)); CK(cudaMemset(ready, 0, 4)); CK(cudaMemset(st, 0, sizeof(Stats)));
    CK(cudaDeviceSynchronize());
    for (int e = 1; e <= T; e++) {
      if (strcmp(r.name, "chain_nc")) prerequisite<<<1, 32, 0, s>>>(x, ready, R, (uint32_t)e, st);
      else { writer<<<1, 32, 0, s>>>(x, R, (uint32_t)e); between<<<1, 32, 0, s>>>(ready, R, (uint32_t)e, st); }
      cudaLaunchConfig_t c; memset(&c, 0, sizeof c);
      c.gridDim = dim3(R); c.blockDim = dim3(32); c.stream = s;
      cudaLaunchAttribute a[1]; a[0].id = cudaLaunchAttributeProgrammaticStreamSerialization; a[0].val.programmaticStreamSerializationAllowed = 1;
      c.attrs = a; c.numAttrs = 1;
      CK(cudaLaunchKernelEx(&c, r.k, x, ready, (uint32_t)e, st, 32, out));
      if (e % 64 == 0) CK(cudaStreamSynchronize(s));
    }
    CK(cudaStreamSynchronize(s));
    Stats h; CK(cudaMemcpy(&h, st, sizeof h, cudaMemcpyDeviceToHost));
    printf("%-22s %10llu %10llu %6llu %6llu\n", r.name, h.reads, h.old, h.other, h.late);
  }
  return 0;
}
