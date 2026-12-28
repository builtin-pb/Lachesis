# The call

FlashInfer's product of two matrices of 4-bit numbers (NVFP4, v0.7.6.post1, f0f9df2bc4, Apache-2.0) is **this kernel** as vLLM (082951b789) calls it on a B300 for a linear layer (`mm_fp4` with `backend="cute-dsl"`). Its text is edited, by six edits of its source (`edits.patch`) and one of the compiled text, so that it is safe in our model; the edits also add each order that we found PTX's own rules to ask for and the shipped text to lack, but for two that the model grants itself (What the model orders, below); the kernel as FlashInfer ships it is not proved. By our own timings the edits cost 1.2 to 2.3 % on calls of 6 to 9 µs and 0.2 to 0.3 % at the recorded launch (Time, below). The claim is of one launch, whose inputs are written before it begins.

**What is proved.** Every launch that `Contract` (below) admits is safe, with no race, failed step, leak, endless loop or hang, and some run of it comes to its end (`Claim.lean`). Every complete run leaves each number of the output as the kernel's own sum, scaled, and writes nothing else in global memory. Where the inputs are written before the launch begins, alpha is finite, no scale is a NaN and the terms leave room (|alpha| S at most 2¹²⁰, S the size of the terms), the number lies within a stated error of the exact product (`Results.lean`).

**The early start: in vLLM's ordinary call the inputs are not written yet.** There the product may start before the kernel that writes A has ended: vLLM's quantizer lets it go before it writes anything, and FlashInfer asks for the early start by default (kernel 600). We prove that the product waits for that kernel before its first read of the inputs (`waits_for_inputs`, `Wait.lean`). We do not prove the two kernels together: the error bound is for a launch whose inputs are already written (`Settled`). Taken alone, the launch is safe and comes to an end whether or not its inputs were written, so long as they have room (`inputs`); that says nothing of a quantizer still writing them.

The recorded launch is one layer's fused QKV projection in a prefill step of 8,192 tokens with Llama 3.3 70B in NVFP4 (`RedHatAI/Llama-3.3-70B-Instruct-NVFP4`): 8,192 rows, 8,192 inputs and 10,240 outputs a row (vLLM `model_executor/kernels/linear/__init__.py:637-640`, `nvfp4/flashinfer.py:125-133, 156-165`).

**Which calls take this text.** FlashInfer compiles the kernel on the machine, for the tile, the cluster and the way of loading that it picks by M, N, K and the number of processors. This text is that of a tile of 256 by 256 on two blocks, four multiplies of 64 terms a stage, no prefetch, operands not swapped. The sizes of the matrices are not in it: it is the same file for the recorded launch and for the two others in `Launches.lean`.

- *Untuned*, on 148 processors, FlashInfer's rule (`gemm/kernels/utils.py`) picks it at every number of rows that we tried from 1,025 to 32,768, for seven layers of Llama 8B and 70B. From 513 to 1,024 rows both models' QKV projections get a tile of 256 by 192, another text, although `Contract` admits those sizes; the other five layers get this one.
- *Tuned*, which is vLLM's default at warm-up (`config/vllm.py:361`), the machine's own timings pick, and may pick another tile or cluster even at 8,192 rows.
- *512 rows or fewer*, so ordinary decode steps and short prompts, are left out.

**SGLang** (6d3b39e41e) has no call of this kernel that we found. Its diffusion code calls `mm_fp4`, by default with FlashInfer's TensorRT-LLM backend, another kernel (`python/sglang/multimodal_gen/runtime/platforms/cuda.py:670-700`). The FlashInfer it pins, 0.7.7, has this kernel's two source files byte for byte.

**What the bound amounts to.** `allowed` (`Bound.lean`) is absolute. Its first part is the rounding of the result to bf16, at most 0.4 % of the exact entry; its second, for the running sum, grows with K and with the size S of the terms, not of their sum. These are the parts of the bound, not errors seen, relative to the exact entry, for 40 pairs of random Gaussian rows quantized to NVFP4 (computed on a CPU; no model's weights):

| K | bound for the rounding to bf16 | for the running sum, median | for the running sum, worst of 40 |
|---|---:|---:|---:|
| 8,192 | 0.4 % | 0.16 % | 2.3 % |
| 28,672 | 0.4 % | 0.8 % | 49 % |

The worst are entries whose terms nearly cancel. It rests on how the tensor cores round, which PTX does not say: our model has it as measured on B300s (D15, `Model/Numerics.lean`). It is a bound on the product of the 4-bit matrices as given; the error of quantizing them is not in it.

**The three launches in `Launches.lean`** have the sizes of real calls (8,192 x 10,240 x 8,192; 2,048 x 57,344 x 8,192; 3,000 x 8,192 x 28,672, the last with a tile partly empty) and hold zeros alone. They show that the premises can hold together, not the bound at work.

Files: line numbers are before the patch. In FlashInfer's `flashinfer/`, "kernel" is `gemm/kernels/dense_blockscaled_gemm_sm100.py`, "common" `dense_blockscaled_gemm_sm100_common.py` beside it, "base" `gemm/gemm_base.py`; "scheduler" is CUTLASS DSL's `utils/static_persistent_tile_scheduler.py`. A bare number is a line of `kernel.ptx`.

`S:` is a line of PTX's text (`reference/ptx-isa-9.4.txt`), and a name such as D-LO a place where our model differs from PTX or chooses a reading (`Lachesis/SURFACE.md`).

# The contract

`KLaunch.Admits` supplies the launch limits, the target and directives, arguments in range, disjoint allocations off the reserved windows, and well-formed, aligned tensor maps in the parameters.

| Field | Host evidence and scope |
| --- | --- |
| arch, block, cluster, dyn | B300 is the selected device. Kernel 244–254 and 593–600 launch 192 threads in each block and two blocks per cluster for this tactic. Kernel 519–566 lays out 1,024 bytes for barriers, the pointer and alignment, four output buffers of 8,192, and five input stages of 16,384 + 16,384 + 2,048 + 4,096 bytes, or 228,352 in all. |
| sizes | M above 512, where FlashInfer picks this text (Which calls take this text, above). The compiled dimensions are signed 32-bit sizes. Base 9288–9291 asks for N divisible by 8. Kernel 1888–1899 and utils 93–109 require 16-byte rows, so K is divisible by 32. vLLM `model_executor/layers/quantization/utils/nvfp4_utils.py:68–101` pads N and K. A positive N gives the scheduler a divisor. K is the nonempty input width in `_custom_ops.py:1543–1544` and `nvfp4/base.py:67`. |
| fits | Each of the two packed inputs and the bf16 output fits the device. The 275,040 MiB limit is from T1471, `gpu.txt:7`. |
| grid | Kernel 1702–1737 and scheduler 348–365 give the lesser of the tile count and the resident cluster count queried by `gemm/gemm_mm_fp4_cute_dsl.py:104–105` and `cute_dsl/utils.py:229–259`; where that query fails, as it can in vLLM's engine process, the number of SMs stands in for it. The sample uses 74 on 148 SMs. The contract allows any positive count within launch limits. |
| words | Kernel 569–593 and 608–626 pass the MMA settings and scheduler. Parameter 0 starts cleared, with neither operand negated and no accumulation. Parameters 12 and 13 count blocks along M and N. Scheduler 171–245 supplies the divisors by tile counts, multipliers and two shifts of parameters 14 and 15. The layout of flattened words is inferred from the PTX loads at 47–69. |
| maps | Common 145–242 and 446–461, base 10249–10250 and vLLM `nvfp4_utils.py:43–53` give the two packed operands, two swizzled scale arrays and the row-major output in parameters 2, 4, 6, 8, 10. The exact descriptor fields are our reading of CuTe's layouts. Parameter 11 gives M and N, parameter 3 gives K. |
| aligned | `gemm/gemm_mm_fp4_cute_dsl.py:258–292` and base 10338 assume 32-byte packed inputs and a 4-byte alpha. The scale arrays start at fresh allocations (vLLM `_custom_ops.py:56–58,80`, `nvfp4_utils.py:46–53`), taken to be at least 16-byte aligned. |
| inputs, Settled | Inputs have storage at launch. For the numerical result they also have values. The quantizer supplies A and its scales, and loading the layer supplies B, its scales and alpha (vLLM `nvfp4/base.py:59–67`, `compressed_tensors_w4a4_nvfp4.py:133`). Padding in complete scale chunks is also written (`csrc/quantization/fp4/nvfp4_quant_kernels.cu:69–103`, `activation_nvfp4_quant_fusion_kernels.cu:113–117`, `nvfp4_utils.py:43–53`). Left out: the optional fused attention path that leaves tail rows unwritten (`config/vllm.py:214,370`). In the ordinary call the values are not there yet when the launch begins (The early start, above). |
| room, apart | Base 11067–11073 allocates the output afresh. vLLM passes no output (`utils/flashinfer.py:1086–1097`) and retains the input tensors. No initial output value is assumed. |

# The text

CuTe DSL's output of FlashInfer's source with `edits.patch`, for `sm_103a`, the target of the GPU that it finds (`cutlass/base_dsl/env_manager.py:433-436`), with `CUTE_DSL_COMPILER_OPT=nvvm-options=-fma=0`, which writes the rounding on the 16 packed products (D-UNF, S:11662-11667). FlashInfer's kernel for `sm_103` it turns off itself, so a B300 runs the class named `Sm100` (`gemm/gemm_base.py:9829-9835, 10308-10344`).

Compiled again without a GPU, by CuTe DSL 4.8.1 and by 4.8.0, the version that vLLM and SGLang pin, the source gives one file, and that is `kernel.ptx` but for blank lines and one edit made in the text: the thirteen guarded branches out of waiting loops lose `.uni` (one lane's wait may succeed where another's has not, S:26346-26347, D-UNI). The recorded text for `sm_100a` differs in its target line alone. Neither that edit nor the flag changes an instruction of the machine code (ptxas 13.4.59, `sm_103a`).

**The edits.** The first and the third answer only to our model of PTX's text, but for the loads without a wait in the third; the second to an order that PTX leaves open; the others to PTX's own.

- `E-no-peek` takes out the single queries that could skip a waiting loop. In our model only the loop acquires (D-Q1).
- `E-relay`: each block loads its own operands, both halves of the weight's scales among them, and counts them on its own barrier. In the second block a warp that is idle as shipped waits for each stage and tells the first block's barrier (745, 755, 760), so the first block's wait (566) speaks for the stage in both before it multiplies for both. Each loader waits for its own stage's last landing (279), beside the wait for the multiplies' commit (269), before it fills the stage anew. As shipped the commit alone does so. PTX says that it reports the tensor instructions (S:26983-26998, 45127-45135), not whether it speaks also for the copies that these had read, whose own signals report them alone (S:7240-7244); our model says not (D-CR).
- `E-tc-fence` orders the tensor instructions behind waits and before signals (573, 902, 934, 1050, 1058, 1061, 1079; D-ORD), and waits for the last loads from Tensor Memory before it is freed (1048, S:41400-41405).
- `E-lane-frees` counts all 256 lanes of a pair that store the result. As shipped one lane's wait speaks for all, though it covers its own loads alone (S:41201-41204, 41255-41265, 41400-41405); now each lane reports (938) before the next tile takes the same columns.
- `E-cluster-scope`: the barrier that hands the accumulators back and the one for the freeing reach the other block, whose threads block scope does not order (S:7102-7104). The full release fence that this asks for once a launch stands behind the allocation (809), in a warp that is idle there, and the arrive before the freeing (1067) is relaxed.
- `E-read-refill`: the wait for the bulk store's reads (1010) asks for one store more than a free buffer needs, so that the next strip's proxy fence (1000) stands behind it before the buffer is written again; the implicit one at completion need not have come yet (S:20837-20843, 23095-23100).

**Why the order holds**, where the text departs from the shortest way of writing it. The waits for the accumulators (895) and for their return (546, 792) are relaxed: what follows them is an after-fence and tensor instructions, PTX's own pattern (S:41343-41395), or, after the last, the warp's exit. The loader's five last waits (374 to 446) are relaxed, with one full acquire fence behind the fifth (453, S:7180-7190).

**What the model orders and PTX's letter does not**, as shipped. The 32 lanes of a warp all store the same bytes of the result, by PTX's letter a race (1008; S:7116-7119) and in our model none (D-SAME). And a multiply that the first block issues reads the second block's stage, which that block's copies filled and fill anew, where PTX's rule asks for one block (S:7349-7351): the model counts such work as done in the block whose memory it reaches (D-PLACE). Two more orders are our reading: a commit's signal hands on the products that it reports (D-CR), and a barrier's setting up comes before the signal of a copy issued behind it (D-INIT). DETAILS.md names the other departures that the claim rests on.

**Time.** This kernel's own time, not a served model's, on a B300 with nothing else running, against the library's build: the mean of 2 processes, with the least and the greatest.

| Load | As shipped, µs | With the edits |
|---|---:|---:|
| 513 × 4096 × 2048 | 6.0 | +1.6 % (+1.5 to +1.6) |
| 1025 × 2048 × 2048 | 6.1 | +1.5 % (+1.2 to +1.7) |
| 1024 × 5120 × 2048 | 9.1 | +1.9 % (+1.5 to +2.3) |
| 8192 × 10240 × 8192 | 200.2 | +0.2 % (+0.2 to +0.3) |

The calls of 1,025 × 2,048 × 2,048 and 513 × 4,096 × 2,048 are the smallest for which FlashInfer's own rule, without vLLM's tuner, chose this text, among those we tried. We did not time other sizes with this text.

