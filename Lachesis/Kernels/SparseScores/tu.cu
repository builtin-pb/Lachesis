#include <deep_gemm/impls/sm100_mqa_logits.cuh>

using namespace deep_gemm;

static_assert(sizeof(layout::MQALogitsSharedStorage<
    64, 128, 2, 384, 128, 3, 3, 3, cutlass::float_e4m3_t, nv_bfloat16
>) == 203776, "Incorrect MQA logits shared-memory size");

static void __instantiate_kernel() {
    auto ptr = reinterpret_cast<void*>(&sm100_mqa_logits<
        64, 128,
        false,
        2, 384, 128,
        3, 3, 3,
        148,
        128, 384,
        cutlass::float_e4m3_t, cutlass::bfloat16_t, nv_bfloat16
    >);
};
