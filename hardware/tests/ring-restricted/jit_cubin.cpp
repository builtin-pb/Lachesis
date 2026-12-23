// The driver JIT's machine code for a PTX file: jit_cubin IN.ptx OUT.cubin (then cuobjdump -sass). Needs a GPU.
#include <cstdio>
#include <fstream>
#include <iterator>
#include <string>
#include <cuda.h>
#define CK(x) do { CUresult e_ = (x); if (e_ != CUDA_SUCCESS) { printf("CUDA error %d line %d\n%s\n", e_, __LINE__, log); return 1; } } while (0)
int main(int, char** argv) {
  char log[8192] = "";
  std::ifstream in(argv[1]);
  std::string ptx((std::istreambuf_iterator<char>(in)), std::istreambuf_iterator<char>());
  CUdevice d; CUcontext c; CUlinkState link; void* image; size_t size;
  CK(cuInit(0)); CK(cuDeviceGet(&d, 0));
  CK(cuDevicePrimaryCtxRetain(&c, d)); CK(cuCtxSetCurrent(c));
  CUjit_option opt[] = {CU_JIT_ERROR_LOG_BUFFER, CU_JIT_ERROR_LOG_BUFFER_SIZE_BYTES};
  void* val[] = {log, (void*)sizeof log};
  CK(cuLinkCreate(2, opt, val, &link));
  CK(cuLinkAddData(link, CU_JIT_INPUT_PTX, (void*)ptx.c_str(), ptx.size() + 1, "p", 0, nullptr, nullptr));
  CK(cuLinkComplete(link, &image, &size));
  std::ofstream(argv[2], std::ios::binary).write((const char*)image, size);
}
