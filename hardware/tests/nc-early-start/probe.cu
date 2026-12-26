// Does a launch started early behind M read by ld.global.nc what W, ended before it, stored, where M had the old line in the L1?
// Round e: M, one CTA per SM, loads word 1 of its SM's line by .nc. W then stores e into word 0 of every line and ends. R, one
// CTA per SM, may start while M still runs, and loads word 0 by .nc at once. M ends once every CTA of R has loaded, or after 5 ms.
// How the host lets R start early behind M but after W:
//   chain  one stream, W, M, R, each allowed to start early behind the one before; M triggers R only after its own
//          griddepcontrol.wait, which W's end lets go
//   await  M and R in one stream, R allowed to start early, and between them an awaited event, W's end in another stream
//   event  M alone in a stream; W and R in another, and between them an awaited event, M's programmatic one
//   graph  W and M without predecessors; R after W by an ordinary edge and after M by a programmatic one
// LOOK: M loads word 0 by .nc too, once W's flag says that it has stored while W still runs, and again after its wait.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cuda_runtime.h>

#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { printf("%s at %d\n", cudaGetErrorString(e_), __LINE__); return 1; } } while (0)
typedef uint32_t u32; typedef unsigned long long ull;
#if CUDART_VERSION < 13000
#define cudaGraphAddNode cudaGraphAddNode_v2
#endif
enum { SMS = 256 };
enum Host { CHAIN, AWAIT, EVENT, GRAPH };
struct Stats { ull reads, old, other, primed, heldOld, afterOld, lateW, lateM, lateLook; };
struct Args { u32 *x, *ready, *looked, *done, *flag, *held; Stats* st; u32 R; int look; };

__device__ __forceinline__ uint64_t now() { uint64_t t; asm volatile("mov.u64 %0, %%globaltimer;" : "=l"(t)); return t; }
__device__ __forceinline__ u32 sm() { u32 v; asm volatile("mov.u32 %0, %%smid;" : "=r"(v)); return v % SMS; }
__device__ __forceinline__ u32 nc(const u32* p) { u32 v; asm volatile("ld.global.nc.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory"); return v; }
__device__ __forceinline__ u32 rlx(const u32* p) { u32 v; asm volatile("ld.relaxed.gpu.global.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory"); return v; }
__device__ __forceinline__ bool until(const u32* p, u32 v) { const uint64_t t = now(); while (rlx(p) < v) if (now() - t > 5000000ull) return false; return true; }
#define TRIGGER asm volatile("griddepcontrol.launch_dependents;" ::: "memory")

__global__ void w(Args a, u32 e) {
  TRIGGER;
  if (threadIdx.x) return;
  if (!until(a.ready, e * a.R)) atomicAdd(&a.st->lateW, 1ull);
#pragma unroll 1
  for (int i = 0; i < SMS; i++) asm volatile("st.global.u32 [%0], %1;" ::"l"(a.x + i * 32), "r"(e) : "memory");
  if (a.look) {
    asm volatile("fence.acq_rel.gpu; st.relaxed.gpu.global.u32 [%0], %1;" ::"l"(a.flag), "r"(e) : "memory");
    if (!until(a.looked, e * a.R)) atomicAdd(&a.st->lateLook, 1ull);
  }
}

__global__ void m(Args a, u32 e) {
  if (threadIdx.x) return;
  const u32* line = a.x + sm() * 32;
  const u32 beside = nc(line + 1);                      // never written: 0
  if (beside == 0) a.held[sm()] = e;
  atomicAdd(a.ready, 1u + beside);
  if (a.look) {
    until(a.flag, e);
    if (nc(line) == e - 1) atomicAdd(&a.st->heldOld, 1ull);
    atomicAdd(a.looked, 1u);
  }
  asm volatile("griddepcontrol.wait;" ::: "memory");
  if (a.look && nc(line) == e - 1) atomicAdd(&a.st->afterOld, 1ull);
  TRIGGER;
  if (!until(a.done, e * a.R)) atomicAdd(&a.st->lateM, 1ull);
}

__global__ void r(Args a, u32 e) {
  if (threadIdx.x) return;
  const u32 s = sm(), v = nc(a.x + s * 32);
  atomicAdd(&a.st->reads, 1ull);
  if (v == e - 1) atomicAdd(&a.st->old, 1ull); else if (v != e) atomicAdd(&a.st->other, 1ull);
  if (rlx(a.held + s) == e) atomicAdd(&a.st->primed, 1ull);
  atomicAdd(a.done, 1u + (v == ~0u));
}

typedef void (*Kernel)(Args, u32);
cudaError_t launch(Kernel k, int n, cudaStream_t s, bool early, cudaEvent_t event, Args a, u32 e) {
  cudaLaunchConfig_t c; memset(&c, 0, sizeof c); c.gridDim = dim3(n); c.blockDim = dim3(32); c.stream = s;
  cudaLaunchAttribute t[2]; memset(t, 0, sizeof t); c.attrs = t;
  if (early) { t[c.numAttrs].id = cudaLaunchAttributeProgrammaticStreamSerialization; t[c.numAttrs++].val.programmaticStreamSerializationAllowed = 1; }
  if (event) { t[c.numAttrs].id = cudaLaunchAttributeProgrammaticEvent; t[c.numAttrs++].val.programmaticEvent.event = event; }
  return cudaLaunchKernelEx(&c, k, a, e);
}
cudaError_t node(cudaGraphNode_t* n, cudaGraph_t g, Kernel k, int grid, void** args, const cudaGraphNode_t* on, const cudaGraphEdgeData* by, int count) {
  cudaGraphNodeParams p = {}; p.type = cudaGraphNodeTypeKernel;
  p.kernel.func = (void*)k; p.kernel.gridDim = dim3(grid); p.kernel.blockDim = dim3(32); p.kernel.kernelParams = args;
  return cudaGraphAddNode(n, g, on, by, count, &p);
}

int main(int argc, char** argv) {
  const int T = argc > 1 ? atoi(argv[1]) : 1000;
  cudaDeviceProp p; CK(cudaGetDeviceProperties(&p, 0));
  const int R = p.multiProcessorCount - 1;
  Args a; memset(&a, 0, sizeof a); a.R = R; u32* c;
  CK(cudaMalloc(&a.x, SMS * 128)); CK(cudaMalloc(&c, 4 * 128)); CK(cudaMalloc(&a.held, SMS * 4)); CK(cudaMalloc(&a.st, sizeof(Stats)));
  a.ready = c; a.looked = c + 32; a.done = c + 64; a.flag = c + 96;
  cudaStream_t s, s2; CK(cudaStreamCreateWithFlags(&s, cudaStreamNonBlocking)); CK(cudaStreamCreateWithFlags(&s2, cudaStreamNonBlocking));
  cudaEvent_t ev; CK(cudaEventCreateWithFlags(&ev, cudaEventDisableTiming));
  const char* names[] = {"chain", "await", "event", "graph"};
  printf("%s, %d CTAs, %d rounds a row\n%-11s %7s %7s %6s %7s | %7s %7s | late %6s %6s %6s\n", p.name, R, T, "row", "reads", "old", "other", "on M's", "M held", "after", "W", "M", "look");
  for (int host = CHAIN; host <= GRAPH; host++) for (a.look = 0; a.look < 2; a.look++) {
    CK(cudaMemset(a.x, 0, SMS * 128)); CK(cudaMemset(c, 0, 4 * 128)); CK(cudaMemset(a.held, 0, SMS * 4)); CK(cudaMemset(a.st, 0, sizeof(Stats)));
    CK(cudaDeviceSynchronize());
    for (u32 e = 1; e <= (u32)T; e++) {
      if (host == CHAIN) { CK(launch(w, 1, s, false, 0, a, e)); CK(launch(m, R, s, true, 0, a, e)); CK(launch(r, R, s, true, 0, a, e)); }
      if (host == AWAIT) {
        CK(launch(m, R, s, false, 0, a, e)); CK(launch(w, 1, s2, false, 0, a, e)); CK(cudaEventRecord(ev, s2));
        CK(cudaStreamWaitEvent(s, ev, 0)); CK(launch(r, R, s, true, 0, a, e));
      }
      if (host == EVENT) {
        CK(launch(m, R, s, false, ev, a, e)); CK(launch(w, 1, s2, false, 0, a, e));
        CK(cudaStreamWaitEvent(s2, ev, 0)); CK(launch(r, R, s2, false, 0, a, e));
      }
      if (host == GRAPH) {
        cudaGraph_t g; cudaGraphExec_t exec; cudaGraphNode_t on[2], nr; cudaGraphEdgeData by[2]; memset(by, 0, sizeof by); void* args[] = {&a, &e};
        by[1].from_port = cudaGraphKernelNodePortProgrammatic; by[1].type = cudaGraphDependencyTypeProgrammatic;
        CK(cudaGraphCreate(&g, 0)); CK(node(&on[0], g, w, 1, args, 0, 0, 0)); CK(node(&on[1], g, m, R, args, 0, 0, 0)); CK(node(&nr, g, r, R, args, on, by, 2));
        CK(cudaGraphInstantiate(&exec, g, 0)); CK(cudaGraphLaunch(exec, s)); CK(cudaStreamSynchronize(s)); CK(cudaGraphExecDestroy(exec)); CK(cudaGraphDestroy(g));
      }
      if (host != CHAIN || e % 64 == 0) CK(cudaDeviceSynchronize());
    }
    CK(cudaDeviceSynchronize());
    Stats h; CK(cudaMemcpy(&h, a.st, sizeof h, cudaMemcpyDeviceToHost));
    printf("%s%-*s %7llu %7llu %6llu %7llu | %7llu %7llu | late %6llu %6llu %6llu\n", names[host], (int)(11 - strlen(names[host])), a.look ? "_look" : "", h.reads, h.old, h.other, h.primed, h.heldOld, h.afterOld, h.lateW, h.lateM, h.lateLook);
  }
  return 0;
}
