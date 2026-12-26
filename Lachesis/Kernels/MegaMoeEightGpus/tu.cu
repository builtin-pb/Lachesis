#include <deep_gemm/impls/sm100_fp8_fp4_mega_moe_inference.cuh>

using namespace deep_gemm;

static void __instantiate_kernel() {
    auto ptr = reinterpret_cast<void*>(&sm100_fp8_fp4_mega_moe_inference_impl<
        17280, 7168, 3072, 384, 1, 6, 192, 128, 128, 32, 256, 128, 122880, 983040, 6, 7168, 1, 128, 128, 256, 148, 8, 0x1.4000000000000p+3f, false, 0x1.0000000000000p+0f, 0x0.0p+0f, false, true, false, cutlass::detail::float_e2m1_unpacksmem_t, nv_bfloat16
    >);
};
