// FlashInfer's TopKTopPSamplingFromProbKernel (include/flashinfer/sampling.cuh), instantiated as its launcher
// TopKTopPSamplingFromProb does for float probabilities and int32 tokens: 1024 threads, VEC_SIZE 4 (a vocabulary that is a
// multiple of 4), deterministic (the Python API's default). Compile it by the command in ../index.json.
#include "flashinfer/sampling.cuh"
namespace flashinfer { namespace sampling {
template __global__ void TopKTopPSamplingFromProbKernel<1024, BLOCK_SCAN_WARP_SCANS, BLOCK_REDUCE_WARP_REDUCTIONS, 4, true, float, int32_t>(
    float*, int32_t*, float*, int32_t*, bool*, int32_t*, int32_t, float, uint32_t, uint64_t*, uint64_t, uint64_t*, uint64_t, uint32_t, uint32_t);
} }
