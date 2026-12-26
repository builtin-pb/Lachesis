// FlashInfer v0.7.6.post1 (f0f9df2bc4, vLLM's pin).
// routingIndicesOffsetsKernel (include/flashinfer/trtllm/fused_moe/RoutingKernel.cuh:719-994), included with `E-bound-store.patch` applied and with the
// headers trtllm_fused_moe_routing_llama4.cu includes, and instantiated as that file's LAUNCH_ROUTING_LLAMA4 does for bf16
// router logits and bf16 expert weights: KernelParams<__nv_bfloat16, __nv_bfloat16, 128 /* always 128 for llama4 */, 1>.
#include "flashinfer/exception.h"
#include "flashinfer/trtllm/fused_moe/RoutingCustomPolicy.cuh"
#include "flashinfer/trtllm/fused_moe/RoutingKernel.cuh"
namespace moe::dev::routing {
using Llama4Params = routingLlama4::KernelParams<__nv_bfloat16, __nv_bfloat16, 128, 1>;
template __global__ void routingIndicesOffsetsKernel<Llama4Params>(Llama4Params);
}  // namespace moe::dev::routing
