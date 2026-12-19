// Link a PTX file with the device driver's JIT (as the runtime does for a compute_103a-only binary) and write the
// cubin, so that its SASS can be audited. Usage: jitdump in.ptx out.cubin
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
#include <cuda.h>
#define CU(x) do { CUresult r_ = (x); if (r_ != CUDA_SUCCESS) { const char* s_; cuGetErrorString(r_, &s_); \
  fprintf(stderr, "%s: %s\n", #x, s_); return 1; } } while (0)
int main(int argc, char** argv) {
  if (argc != 3) { fprintf(stderr, "usage: jitdump in.ptx out.cubin\n"); return 2; }
  std::ifstream f(argv[1]); std::stringstream ss; ss << f.rdbuf(); std::string ptx = ss.str();
  CU(cuInit(0)); CUdevice d; CU(cuDeviceGet(&d, 0)); CUcontext c; CU(cuDevicePrimaryCtxRetain(&c, d));
  CU(cuCtxSetCurrent(c));
  int drv = 0; CU(cuDriverGetVersion(&drv)); printf("driver_api %d\n", drv);
  CUlinkState l; CU(cuLinkCreate(0, nullptr, nullptr, &l));
  CU(cuLinkAddData(l, CU_JIT_INPUT_PTX, (void*)ptx.c_str(), ptx.size() + 1, "test.ptx", 0, nullptr, nullptr));
  void* img; size_t n; CU(cuLinkComplete(l, &img, &n));
  std::ofstream o(argv[2], std::ios::binary); o.write((const char*)img, n);
  printf("wrote %zu bytes\n", n);
  CU(cuLinkDestroy(l));
  return 0;
}
