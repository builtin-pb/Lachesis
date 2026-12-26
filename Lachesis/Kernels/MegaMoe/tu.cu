#include <deep_gemm/impls/sm100_fp8_fp4_mega_moe_inference.cuh>

using namespace deep_gemm;

static void __instantiate_kernel() {
    auto ptr = reinterpret_cast<void*>(&sm100_fp8_fp4_mega_moe_inference_impl<
        17280, 2048, 2048, 16, 0, 1, 240, 128, 128, 40, 256, 128, 21120, 168960, 5, 2048, 2, 128, 128, 256, 148, 1, cute::numeric_limits<float>::infinity(), false, 0x1.0000000000000p+0f, 0x0.0p+0f, false, true, false, cutlass::float_e4m3_t, nv_bfloat16
    >);
};
