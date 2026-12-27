// What csrc/trtllm_mnnvl_allreduce.cu launches for 75 to 2,048 rows of DeepSeek-V3 on eight ranks: the push, then the norm, one block a row.
#include <flashinfer/comm/trtllm_mnnvl_allreduce.cuh>

namespace ns = flashinfer::trtllm_mnnvl_allreduce;
template __global__ void ns::twoshotAllreduceKernel<8, __nv_bfloat16, false, float4>(ns::AllReduceKernelParams<__nv_bfloat16>);
template __global__ void ns::rmsNormLamport<__nv_bfloat16, ns::QuantType::kNone, false, 1, float4>(ns::AllReduceKernelParams<__nv_bfloat16>);
