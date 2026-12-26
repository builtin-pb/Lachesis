// Which code around a griddepcontrol.wait lets ptxas issue the ld.global.nc after it before it? Compiled, not run (T1870).
#include <cstdint>
#include <cuda_runtime.h>
typedef uint32_t u32;
#define WAIT asm volatile("griddepcontrol.wait;" ::: "memory")
#define ARGS u32 *x, u32 *flag, u32 *ready, u32 *out, u32 e, int m
#define LINE const u32* mine = x + blockIdx.x * 32
#define KEEP out[blockIdx.x * 32 + threadIdx.x] = v

__device__ __forceinline__ u32 nc(const u32* p) { u32 v; asm volatile("ld.global.nc.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory"); return v; }
__device__ __forceinline__ u32 weak(const u32* p) { u32 v; asm volatile("ld.global.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory"); return v; }
__device__ __forceinline__ u32 rlx(const u32* p) { u32 v; asm volatile("ld.relaxed.gpu.global.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory"); return v; }

__global__ void wait_first(ARGS) { WAIT; LINE; u32 v = nc(mine); KEEP; }
__global__ void atomic(ARGS) { LINE; atomicAdd(ready, 1u); WAIT; u32 v = nc(mine); KEEP; }
__global__ void branch(ARGS) { LINE; if (threadIdx.x == 0) atomicAdd(ready, 1u); WAIT; u32 v = nc(mine); KEEP; }
__global__ void branch_then_choice(ARGS) { LINE; if (threadIdx.x == 0) atomicAdd(ready, 1u); WAIT; u32 v = m == 1 ? weak(mine) : nc(mine); KEEP; }
__global__ void branch_then_test(ARGS) { LINE; if (threadIdx.x == 0) atomicAdd(ready, 1u); WAIT; if (m == 1) { u32 v = nc(mine); KEEP; } }
__global__ void loop(ARGS) { LINE; while (rlx(flag) != e) {} WAIT; u32 v = nc(mine); KEEP; }
__global__ void primed(ARGS) { LINE; out[threadIdx.x] = nc(mine); atomicAdd(ready, 1u); WAIT; u32 v = nc(mine); KEEP; }

// T579's dependent (its counters left out). Mode 0 loads the line before the wait and after; 1 the second time by ld.global; 2 only
// after; 4 waits for the prerequisite's flag before the wait; 5 both times by ld.global.
__device__ __forceinline__ void dependent(ARGS) {
  if (threadIdx.x) return;
  LINE;
  out[blockIdx.x] = m == 2 ? 0u : m == 5 ? weak(mine) : nc(mine);
  atomicAdd(ready, 1u);
  if (m == 3 || m == 4) while (rlx(flag) != e) {}
  if (m != 3) WAIT;
  const u32 v = m == 1 || m == 5 ? weak(mine) : nc(mine);
  atomicAdd(out + 4096, u32(v != e));
}
__global__ void t579(ARGS) { dependent(x, flag, ready, out, e, m); }
__global__ void t579_mode0(ARGS) { dependent(x, flag, ready, out, e, 0); }
__global__ void t579_mode2(ARGS) { dependent(x, flag, ready, out, e, 2); }
__global__ void t579_mode4(ARGS) { dependent(x, flag, ready, out, e, 4); }
