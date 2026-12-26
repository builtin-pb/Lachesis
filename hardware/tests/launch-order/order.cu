// What does a launch started early read before its griddepcontrol.wait, by where the launch before put a fence and who called launch_dependents first?
#include <cstdint>
#define LINE(d, b, t) ((d) + 32 * (uint64_t((b) % gridDim.x) * 128 + (t)))
#define TRIGGER asm volatile("griddepcontrol.launch_dependents;" ::: "memory")
#define FENCE(s) asm volatile("fence.release." s ";" ::: "memory")
// met, a word a line of 64: [0] writer blocks that primed; [64] the counter; [128] writer blocks that ended; [192] middle blocks that ran; [256] writer blocks whose late threads have begun to work
static __device__ void work(uint32_t* data, uint32_t* met, uint32_t round, uint32_t adds) {
  for (uint32_t i = 0; i < adds; ++i) asm volatile("red.relaxed.gpu.global.add.u32 [%0], 1;" ::"l"(met + 64) : "memory");
  asm volatile("st.global.u32 [%0], %1;" ::"l"(LINE(data, blockIdx.x, threadIdx.x)), "r"(round) : "memory"); }
static __device__ void spin(uint32_t n) { uint32_t c = clock(); while (uint32_t(clock()) - c < n) {} }
// who works: threads from `from` on. MODE: see order.cpp's rows
template <int MODE> static __device__ void writer(uint32_t* data, uint32_t* met, uint32_t round, uint32_t adds) {
  uint32_t t = threadIdx.x, b = blockIdx.x, s = 0;
  for (int k = 0; k < 8; ++k) s += *LINE(data, b + k, t); if (s == 0xffffffffu) met[1] = s;  // old lines into the L1
  __syncthreads(); if (t == 0) { atomicAdd(met, 1u); while (*(volatile uint32_t*)met < round * gridDim.x) {} } __syncthreads();
  if (MODE == 0) { work(data, met, round, adds); TRIGGER; }
  if (MODE == 1) { work(data, met, round, adds); FENCE("gpu"); TRIGGER; }
  if (MODE == 2) { work(data, met, round, adds); FENCE("sys"); TRIGGER; }
  if (MODE == 3) { work(data, met, round, adds); FENCE("cta"); TRIGGER; }
  if (MODE == 4) { FENCE("gpu"); work(data, met, round, adds); TRIGGER; }
  if (MODE == 5) { work(data, met, round, adds); TRIGGER; FENCE("gpu"); }
  if (MODE == 6) { if (t < 32) TRIGGER; else { spin(4000); work(data, met, round, adds); FENCE("gpu"); TRIGGER; } }   // warp 0 calls first, having done nothing
  if (MODE == 7) { if (t == 0) TRIGGER; else { spin(4000); work(data, met, round, adds); FENCE("gpu"); TRIGGER; } }    // one thread does
  if (MODE == 8) { if (t >= 32) work(data, met, round, adds); __syncthreads(); if (t == 0) { FENCE("gpu"); TRIGGER; } } // the others' work, heard at a barrier; one thread fences and calls
  if (MODE == 9) { if (t >= 32) work(data, met, round, adds); __syncthreads(); if (t == 0) TRIGGER; }
  if (MODE == 10) { if (t >= 32) work(data, met, round, adds); __syncthreads(); spin(((t / 32 * 7 + b) % 4) * 1500); FENCE("gpu"); TRIGGER; } // every thread fences and calls, warps in any order
  if (MODE == 11) { if (t >= 32) work(data, met, round, adds); __syncthreads(); spin(((t / 32 * 7 + b) % 4) * 1500); TRIGGER; }
  spin(60000); __syncthreads(); if (t == 0) asm volatile("red.relaxed.gpu.global.add.u32 [%0], 1;" ::"l"(met + 128) : "memory"); }
#define W(M) extern "C" __global__ void writer##M(uint32_t* data, uint32_t* met, uint32_t round, uint32_t adds) { writer<M>(data, met, round, adds); }
W(0) W(1) W(2) W(3) W(4) W(5) W(6) W(7) W(8) W(9) W(10) W(11)
static __device__ uint32_t relaxed(uint32_t* p) { uint32_t v; asm volatile("ld.relaxed.gpu.global.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory"); return v; }
// out: threads; those that began before the writer ended; of these, lines old, threads that read the counter short
static __device__ void tell(uint64_t* out, bool early, uint32_t bad, bool few) {
  atomicAdd((unsigned long long*)out, 1ull); if (!early) return;
  atomicAdd((unsigned long long*)out + 1, 1ull); if (bad) atomicAdd((unsigned long long*)out + 2, (unsigned long long)bad); if (few) atomicAdd((unsigned long long*)out + 3, 1ull); }
// T2054: the launch that calls holds its line in the L1 at another address, stores it, fences, calls, polls the dependent's flag (met[320]) and loads the line at that address; HOW 1: acquire poll; 0: relaxed; 2: no call and no poll before the load (the control)
template <int HOW> static __device__ void back(uint32_t* data, uint32_t* alias, uint32_t* met, uint32_t round, uint64_t* out) {
  uint32_t t = threadIdx.x, b = blockIdx.x, v, f = 0; asm volatile("ld.global.u32 %0, [%1];" : "=r"(v) : "l"(LINE(alias, b, t)) : "memory"); if (v == 0xffffffffu) met[1] = v;
  __syncthreads(); if (t == 0) { atomicAdd(met, 1u); while (*(volatile uint32_t*)met < round * gridDim.x) {} } __syncthreads();
  asm volatile("ld.global.u32 %0, [%1];" : "=r"(v) : "l"(LINE(alias, b, t)) : "memory"); if (v == 0xffffffffu) met[1] = v;
  asm volatile("st.global.u32 [%0], %1;" ::"l"(LINE(data, b, t)), "r"(round) : "memory"); FENCE("gpu"); __syncthreads(); if (HOW == 2) f = round; else TRIGGER;
  uint32_t c = clock(); while (f != round && uint32_t(clock()) - c < 400000) { if (HOW == 1) asm volatile("ld.acquire.gpu.global.u32 %0, [%1];" : "=r"(f) : "l"(met + 320) : "memory"); else asm volatile("ld.relaxed.gpu.global.u32 %0, [%1];" : "=r"(f) : "l"(met + 320) : "memory"); }
  asm volatile("ld.global.u32 %0, [%1];" : "=r"(v) : "l"(LINE(alias, b, t)) : "memory"); tell(out, f == round, v != round, false); if (HOW == 2) TRIGGER; }
extern "C" __global__ void back0(uint32_t* data, uint32_t* alias, uint32_t* met, uint32_t round, uint64_t* out) { back<0>(data, alias, met, round, out); }
extern "C" __global__ void back1(uint32_t* data, uint32_t* alias, uint32_t* met, uint32_t round, uint64_t* out) { back<1>(data, alias, met, round, out); }
extern "C" __global__ void back2(uint32_t* data, uint32_t* alias, uint32_t* met, uint32_t round, uint64_t* out) { back<2>(data, alias, met, round, out); }
extern "C" __global__ void flag(uint32_t* met, uint32_t round) { if (threadIdx.x == 0 && blockIdx.x == 0) asm volatile("st.release.gpu.global.u32 [%0], %1;" ::"l"(met + 320), "r"(round) : "memory"); }
// a launch between that lets the next start at once and hears nothing
extern "C" __global__ void middle(uint32_t* met) { TRIGGER; if (threadIdx.x == 0) asm volatile("red.relaxed.gpu.global.add.u32 [%0], 1;" ::"l"(met + 192) : "memory"); }
template <int HOW> static __device__ void reader(uint32_t* data, uint32_t* alias, uint32_t* met, uint32_t* metAlias, uint32_t round, uint32_t sum, uint32_t from, uint64_t* out) {
  uint32_t t = threadIdx.x, bad = 0, few; uint32_t w = t < from ? t + from : t; bool early;
  if (HOW == 0) { few = met[64] != sum; for (int k = 0; k < 8; ++k) bad += *LINE(data, blockIdx.x + k, w) != round; }
  if (HOW == 1) { few = __ldg(met + 64) != sum; for (int k = 0; k < 8; ++k) bad += __ldg(LINE(data, blockIdx.x + k, w)) != round; }
  if (HOW == 2) { few = metAlias[64] != sum; for (int k = 0; k < 8; ++k) bad += *LINE(alias, blockIdx.x + k, w) != round; }
  if (HOW == 3) { static __shared__ __align__(128) uint32_t sh[1088]; uint64_t* bar = (uint64_t*)(sh + 1024); // bulk copies: thread i of 32 loads 8 lines and the counter's
    if (t < 32) { uint32_t* o = sh + 32 * t;
      asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" ::"r"((uint32_t)__cvta_generic_to_shared(bar + t)) : "memory");
      asm volatile("fence.proxy.async.shared::cta;" ::: "memory"); uint64_t st;  // the mbarrier's own fence, before nothing of the launch before
      asm volatile("mbarrier.arrive.expect_tx.shared::cta.b64 %0, [%1], 128;" : "=l"(st) : "r"((uint32_t)__cvta_generic_to_shared(bar + t)) : "memory");
      for (int k = 0; k < 8; ++k) asm volatile("cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [%0], [%1], 16, [%2];" ::"r"((uint32_t)__cvta_generic_to_shared(o + 4 * k)), "l"(k < 7 ? LINE(data, blockIdx.x + k, from + t) : met + 64), "r"((uint32_t)__cvta_generic_to_shared(bar + t)) : "memory");
      uint32_t ok = 0; while (!ok) asm volatile("{ .reg .pred p; mbarrier.try_wait.parity.shared::cta.b64 p, [%1], 0; selp.b32 %0, 1, 0, p; }" : "=r"(ok) : "r"((uint32_t)__cvta_generic_to_shared(bar + t)) : "memory");
      for (int k = 0; k < 7; ++k) bad += o[4 * k] != round; few = o[28] != sum; } else few = false; }
  early = relaxed(met + 128) < round * gridDim.x;
  if (HOW != 3 || t < 32) tell(out, early, bad, few);  // before the wait, or ptxas puts some .nc loads behind it
  asm volatile("griddepcontrol.wait;" ::: "memory"); }
#define R(H) extern "C" __global__ void reader##H(uint32_t* data, uint32_t* alias, uint32_t* met, uint32_t* metAlias, uint32_t round, uint32_t sum, uint32_t from, uint64_t* out) { reader<H>(data, alias, met, metAlias, round, sum, from, out); }
R(0) R(1) R(2) R(3)
