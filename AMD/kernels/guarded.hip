#include <hip/hip_runtime.h>

extern "C" __global__ void guarded(unsigned value, unsigned *out) {
    if ((blockIdx.x | threadIdx.x) == 0)
        *out = value;
}
