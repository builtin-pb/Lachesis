// The two kernels that SGLang 6d3b39e41e launches for a bf16 sum over eight GPUs with a multicast address (python/sglang/kernels/jit/csrc/distributed/custom_all_reduce.cuh),
// by the template arguments of its host code (:509-556): the copy into and out of the workspace, and the two-shot pull.
// SGLang's loader writes such a unit for each data type, with its export lines in place of these two (python/sglang/kernels/jit/utils/compile/spec.py, _wrapper_source).
#include <tvm/ffi/container/tensor.h>
#include <tvm/ffi/dtype.h>
#include <tvm/ffi/error.h>
#include <tvm/ffi/extra/c_env_api.h>
#include <tvm/ffi/function.h>
#include "distributed/custom_all_reduce.cuh"
namespace sglang {
template __global__ void all_reduce_2shot_pull_kernel<MultiCastImpl<device::AlignedVector<packed_t<bf16_t>, 4>, 8, false>, bf16_t, 8, true>(const __grid_constant__ AllReducePullParams<8>);
template __global__ void memcpy_kernel<device::kMaxVecBytes>(void* __restrict__, const void*, uint32_t);
}  // namespace sglang
