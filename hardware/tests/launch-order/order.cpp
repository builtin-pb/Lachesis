// order CUBIN ROUNDS [ROW]: rows of T2050 to T2054 in turn, round by round (order.cu). Launches of one stream: writer, maybe a middle one started early, reader started early; the next writer starts after all.
#include <cuda.h>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <unistd.h>
#include <vector>
#define C(x) do { CUresult r_ = (x); if (r_) { const char* s_; cuGetErrorString(r_, &s_); fprintf(stderr, "%s:%d %s: %s\n", __FILE__, __LINE__, #x, s_); _exit(1); } } while (0)
struct Row { const char* name; int mode, how; uint32_t from; bool mid; uint32_t round = 0; CUdeviceptr data, alias, met, metAlias, out; };
int main(int, char** v) {
  C(cuInit(0)); CUdevice d; C(cuDeviceGet(&d, 0)); CUcontext c; C(cuDevicePrimaryCtxRetain(&c, d)); C(cuCtxSetCurrent(c)); CUmodule m; C(cuModuleLoad(&m, v[1]));
  CUfunction w[12], r[4], mid; for (int i = 0; i < 12; ++i) C(cuModuleGetFunction(&w[i], m, ("writer" + std::to_string(i)).c_str())); for (int i = 0; i < 4; ++i) C(cuModuleGetFunction(&r[i], m, ("reader" + std::to_string(i)).c_str())); C(cuModuleGetFunction(&mid, m, "middle"));
  CUfunction back[3], flag; C(cuModuleGetFunction(&back[0], m, "back0")); C(cuModuleGetFunction(&back[1], m, "back1")); C(cuModuleGetFunction(&back[2], m, "back2")); C(cuModuleGetFunction(&flag, m, "flag"));
  int sm; C(cuDeviceGetAttribute(&sm, CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT, d)); CUstream s; C(cuStreamCreate(&s, 0));
  std::vector<Row> rows = {
    {"T2050 all work, no fence, call", 0, 0, 0, false}, {"T2050 all work, fence.release.gpu, call", 1, 0, 0, false},
    {"T2050 warp 0 calls at once; the others work, fence .gpu, call", 6, 0, 32, false}, {"T2050 thread 0 calls at once; the others work, fence .gpu, call", 7, 0, 1, false},
    {"T2050 warps 1-3 work; barrier; thread 0 calls", 9, 0, 32, false}, {"T2050 warps 1-3 work; barrier; thread 0 fences .gpu, calls", 8, 0, 32, false},
    {"T2050 warps 1-3 work; barrier; every thread calls, warps apart", 11, 0, 32, false}, {"T2050 warps 1-3 work; barrier; every thread fences .gpu, calls, warps apart", 10, 0, 32, false},
    {"T2051 fence.release.sys", 2, 0, 0, false}, {"T2051 fence.release.cta", 3, 0, 0, false}, {"T2051 the fence before the work", 4, 0, 0, false}, {"T2051 the fence after the call", 5, 0, 0, false},
    {"T2052 no fence, a launch between that calls at once", 0, 0, 0, true}, {"T2052 fence .gpu, a launch between that calls at once", 1, 0, 0, true},
    {"T2053 no fence, ld.global.nc", 0, 1, 0, false}, {"T2053 fence .gpu, ld.global.nc", 1, 1, 0, false},
    {"T2053 no fence, at another address", 0, 2, 0, false}, {"T2053 fence .gpu, at another address", 1, 2, 0, false},
    {"T2053 no fence, bulk copies", 0, 3, 0, false}, {"T2053 fence .gpu, bulk copies", 1, 3, 0, false},
    {"T2054 the caller loads at another address behind its fence alone", 102, 0, 0, false}, {"T2054 the caller loads at another address behind a relaxed poll", 100, 0, 0, false}, {"T2054 the caller loads at another address behind an acquire poll", 101, 0, 0, false}};
  if (v[3]) rows = {rows[atoi(v[3])]};  // one row alone
  // data and met at two addresses: one physical allocation mapped twice
  size_t g; CUmemAllocationProp p{}; p.type = CU_MEM_ALLOCATION_TYPE_PINNED; p.location.type = CU_MEM_LOCATION_TYPE_DEVICE; p.location.id = d; C(cuMemGetAllocationGranularity(&g, &p, CU_MEM_ALLOC_GRANULARITY_MINIMUM));
  size_t n = size_t(sm) * 128 * 128, one = (n + 4096 + g - 1) / g * g; CUmemGenericAllocationHandle h; C(cuMemCreate(&h, one * rows.size(), &p, 0)); CUdeviceptr a[2]; CUmemAccessDesc ad{}; ad.location = p.location; ad.flags = CU_MEM_ACCESS_FLAGS_PROT_READWRITE;
  for (auto& x : a) { C(cuMemAddressReserve(&x, one * rows.size(), 0, 0, 0)); C(cuMemMap(x, one * rows.size(), 0, h, 0)); C(cuMemSetAccess(x, one * rows.size(), &ad, 1)); }
  C(cuMemsetD8(a[0], 0, one * rows.size())); size_t i0 = 0; for (auto& x : rows) { x.data = a[0] + one * i0; x.alias = a[1] + one * i0; x.met = x.data + n; x.metAlias = x.alias + n; ++i0; C(cuMemAlloc(&x.out, 32)); C(cuMemsetD8(x.out, 0, 32)); }
  auto go = [&](CUfunction f, bool early, void** arg) { CUlaunchAttribute at{}; at.id = CU_LAUNCH_ATTRIBUTE_PROGRAMMATIC_STREAM_SERIALIZATION; at.value.programmaticStreamSerializationAllowed = 1; CUlaunchConfig l{}; l.gridDimX = sm; l.gridDimY = l.gridDimZ = l.blockDimY = l.blockDimZ = 1; l.blockDimX = 128; l.hStream = s; l.attrs = &at; l.numAttrs = early; C(cuLaunchKernelEx(&l, f, arg, nullptr)); };
  uint32_t adds = 1024; const int N = atoi(v[2]);
  for (int i = 0; i < N; ++i) { for (auto& x : rows) { ++x.round; if (x.mode >= 100) { void* ba[] = {&x.data, &x.alias, &x.met, &x.round, &x.out}; go(back[x.mode - 100], false, ba); void* fa[] = {&x.met, &x.round}; go(flag, true, fa); continue; }
      uint32_t sum = x.round * adds * sm * (128 - x.from); void* wa[] = {&x.data, &x.met, &x.round, &adds}; go(w[x.mode], false, wa); void* ma[] = {&x.met}; if (x.mid) go(mid, true, ma);
      void* ra[] = {&x.data, &x.alias, &x.met, &x.metAlias, &x.round, &sum, &x.from, &x.out}; go(r[x.how], true, ra); } if (i % 4 == 3) C(cuStreamSynchronize(s)); }
  C(cuStreamSynchronize(s)); for (auto& x : rows) { uint64_t o[4]; C(cuMemcpyDtoH(o, x.out, 32)); printf("%-78s threads %10lu  while the writer ran %10lu  lines old %11lu  counter short %10lu\n", x.name, (unsigned long)o[0], (unsigned long)o[1], (unsigned long)o[2], (unsigned long)o[3]); } fflush(stdout); _exit(0); }
