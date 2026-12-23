# FlashInfer v0.7.6.post1's `mm_fp4(backend="cute-dsl")` for M > 32 on Blackwell, compiled without a GPU: the steps of
# CuteDSLFp4GemmRunner.forward (flashinfer/gemm/gemm_base.py) for one shape, by FlashInfer's own kernel class and compile
# function. The proved kernel is the default shape's. Run it, on FlashInfer's source with ../edits/fi-mm-fp4-cutedsl.patch
# applied, by the command in ../index.json; the PTX lands in CUTE_DSL_DUMP_DIR.
import argparse, ast, sys, types

ap = argparse.ArgumentParser()
ap.add_argument("flashinfer", help="a checkout of flashinfer-ai/flashinfer at the index's commit, patched")
ap.add_argument("--m", type=int, default=8192)
ap.add_argument("--n", type=int, default=10240)
ap.add_argument("--k", type=int, default=8192)
ap.add_argument("--sm-count", type=int, default=148)  # a B300's
a = ap.parse_args()
assert a.m > 32, "fewer rows take FlashInfer's split-K kernel"

import torch

# The modules below, without running the packages' __init__.py, which load CUDA libraries.
for name in ["flashinfer", "flashinfer.gemm", "flashinfer.gemm.kernels"]:
    sys.modules[name] = types.ModuleType(name)
    sys.modules[name].__path__ = [f"{a.flashinfer}/{name.replace('.', '/')}"]
utils = types.ModuleType("flashinfer.utils")  # the two functions of flashinfer/utils.py they use
utils.torch = torch
path = f"{a.flashinfer}/flashinfer/utils.py"
used = [f for f in ast.parse(open(path).read()).body
        if isinstance(f, ast.FunctionDef) and f.name in ("next_positive_power_of_2", "get_device_index")]
exec(compile(ast.Module(body=used, type_ignores=[]), path, "exec"), utils.__dict__)
sys.modules["flashinfer.utils"] = utils

import cutlass
from flashinfer.gemm.gemm_mm_fp4_cute_dsl import _make_blockscaled_gemm_compile_fn, mm_fp4_l2_policy, per_token_alpha_mode
from flashinfer.gemm.kernels.dense_blockscaled_gemm_sm100 import Sm100BlockScaledPersistentDenseGemmKernel
from flashinfer.gemm.kernels.utils import _select_sm100_mm_fp4_cute_dsl_tactic

tactic = _select_sm100_mm_fp4_cute_dsl_tactic(a.m, a.n, a.k, a.sm_count, 16)
tiler, cluster, swap, prefetch, kind, inst_k = tactic
m, n = (a.n, a.m) if swap else (a.m, a.n)
alpha = per_token_alpha_mode(False, swap)  # vLLM passes one alpha
l2 = mm_fp4_l2_policy(a.m, tiler, swap, kind)
print("tactic", tactic, "L2 policy", l2)
kernel = Sm100BlockScaledPersistentDenseGemmKernel(
    16, tiler, cluster, prefetch, True, alpha, mma_inst_tile_k=inst_k or 4, a_l2_evict_first=l2 == "a_ef",
    b_l2_evict_first=l2 == "b_ef", a_l2_evict_last=l2 == "ab_el", b_l2_evict_last=l2 == "ab_el")
_make_blockscaled_gemm_compile_fn(
    kernel, ab_cutlass_dtype=cutlass.Uint8, sf_dtype=cutlass.Float8E4M3FN, c_cutlass_dtype=cutlass.BFloat16,
    ab_assumed_align=32, swap_ab=swap, sf_m=(m + 127) // 128, sf_n=(n + 127) // 128, sf_k=(a.k // 16 + 3) // 4,
    batch_size=1, max_active_clusters=a.sm_count // (cluster[0] * cluster[1]), per_token_alpha=alpha)()
