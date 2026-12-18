#include <hip/hip_runtime.h>

extern "C" __global__ void fill(unsigned value, unsigned *out) {
    out[threadIdx.x] = value;
}
