// ours: launch a litmus file's printed PTX (entry "litmus") REPS times, one launch at a time, zeroing the named
// globals before each launch, and count each distinct tuple of their final values. usage:
//   run CUBIN GRID BLOCK CLUSTER REPS SYM[:BYTES] ...   (prints "TUPLE v1 v2 ... : count", "HELD" or "FAULT")
#include <cuda.h>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <string>
#include <thread>
#include <vector>
#define CK(x) do { CUresult r_ = (x); if (r_ != CUDA_SUCCESS) { const char *s_; cuGetErrorString(r_, &s_); \
  std::printf("FAULT %s: %s\n", #x, s_); std::fflush(stdout); std::_Exit(2); } } while (0)
int main(int argc, char **argv) {
  if (argc < 7) { std::printf("usage: run CUBIN GRID BLOCK CLUSTER REPS SYM[:BYTES]...\n"); return 2; }
  unsigned grid = atoi(argv[2]), block = atoi(argv[3]), cl = atoi(argv[4]); long reps = atol(argv[5]);
  CK(cuInit(0)); CUdevice dev; CK(cuDeviceGet(&dev, 0));
  char name[128]; CK(cuDeviceGetName(name, sizeof name, dev)); int drv = 0; CK(cuDriverGetVersion(&drv));
  CUcontext ctx; CK(cuDevicePrimaryCtxRetain(&ctx, dev)); CK(cuCtxSetCurrent(ctx));
  CUmodule mod; CK(cuModuleLoad(&mod, argv[1])); CUfunction fn; CK(cuModuleGetFunction(&fn, mod, "litmus"));
  std::vector<CUdeviceptr> ptr; std::vector<size_t> len; std::vector<std::string> nm;
  for (int i = 6; i < argc; i++) { std::string s = argv[i]; size_t c = s.find(':'); size_t b = 4;
    if (c != std::string::npos) { b = atoi(s.c_str() + c + 1); s = s.substr(0, c); }
    CUdeviceptr p; size_t n; CK(cuModuleGetGlobal(&p, &n, mod, s.c_str())); ptr.push_back(p); len.push_back(b < n ? b : n); nm.push_back(s); }
  CUstream st; CK(cuStreamCreate(&st, CU_STREAM_NON_BLOCKING));
  CUlaunchAttribute at[1]; at[0].id = CU_LAUNCH_ATTRIBUTE_CLUSTER_DIMENSION;
  at[0].value.clusterDim.x = cl; at[0].value.clusterDim.y = 1; at[0].value.clusterDim.z = 1;
  CUlaunchConfig cfg = {}; cfg.gridDimX = grid; cfg.gridDimY = 1; cfg.gridDimZ = 1;
  cfg.blockDimX = block; cfg.blockDimY = 1; cfg.blockDimZ = 1; cfg.hStream = st; cfg.attrs = at; cfg.numAttrs = cl > 1 ? 1 : 0;
  std::map<std::string, long> count;
  for (long r = 0; r < reps; r++) {
    for (size_t i = 0; i < ptr.size(); i++) CK(cuMemsetD8Async(ptr[i], 0, len[i], st));
    CK(cuLaunchKernelEx(&cfg, fn, nullptr, nullptr));
    auto t0 = std::chrono::steady_clock::now();
    for (;;) { CUresult q = cuStreamQuery(st); if (q == CUDA_SUCCESS) break;
      if (q != CUDA_ERROR_NOT_READY) { const char *s; cuGetErrorString(q, &s); std::printf("FAULT launch %ld: %s\n", r, s); return 1; }
      if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() > 10) { std::printf("HELD launch %ld: not complete after 10 s\n", r); std::fflush(stdout); std::_Exit(3); }
      std::this_thread::yield(); }
    std::string key;
    for (size_t i = 0; i < ptr.size(); i++) { std::vector<unsigned char> h(len[i]); CK(cuMemcpyDtoH(h.data(), ptr[i], len[i]));
      char buf[64]; unsigned long long v = 0; std::memcpy(&v, h.data(), len[i] < 8 ? len[i] : 8); std::snprintf(buf, sizeof buf, " %s=0x%llx", nm[i].c_str(), v); key += buf; }
    count[key]++;
  }
  std::printf("%s (%s, driver %d): %ld launches, grid %u block %u cluster %u\n", argv[1], name, drv, reps, grid, block, cl);
  for (auto &kv : count) std::printf("TUPLE%s : %ld\n", kv.first.c_str(), kv.second);
  return 0;
}
