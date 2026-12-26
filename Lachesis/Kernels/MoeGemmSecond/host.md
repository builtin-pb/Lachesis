# The call

DeepGEMM's masked grouped FP8 product (462baad06a, `sm100_fp8_fp4_gemm_1d1d` for 32 groups, N 7168, K 2048) is **this kernel** as vLLM (082951b789) calls it for the second weight of DeepSeek-V3's experts on eight B300s. Its text is edited, in six places (`edits.patch`, below), so that it is safe in our model, which orders a few things that PTX's letter does not (What the model orders, below); the host is edited in one (`activation.patch`), so that the padded rows' results are determined. The claim is of one launch, whose inputs are written before it begins.

The step is `Kernels/MoeGemm/`'s: vLLM serves DeepSeek-V3 in FP8 on eight B300s, 32 experts a rank, tokens sent by DeepEP's low-latency kernels, with `--moe-backend deep_gemm`. Each expert is two products with an activation between them. `Kernels/MoeGemm/` is the first; this kernel is the second, launched as often: `fp8_m_grouped_gemm_nt_masked((a2q, a2q_scale), (w2, self.w2_scale), output, expert_num_tokens, expected_m)`. DeepGEMM compiles it for 32 groups, N 7168, K 2048, and gives it the same layout, since grouped products take one fixed layout and 56 tiles along N are even too.

Files: `V` = vLLM's `fused_moe/experts/batched_deep_gemm_moe.py`, `K` = `fused_moe/modular_kernel.py`, `Q` = `csrc/quantization/activation_kernels.cu`, `E` = DeepEP a56d6156's `csrc/legacy/buffer.hpp`; of DeepGEMM 462baad06a's `csrc/`: `A` = `apis/gemm.hpp`, `I` = `jit_kernels/impls/sm100_fp8_fp4_gemm_1d1d.hpp`, `R` = `runtime_utils.hpp` beside it, `C` = `jit_kernels/heuristics/sm100.hpp`.

`S:` is a line of PTX's text (`reference/ptx-isa-9.4.txt`), and a name such as D-LO a place where our model differs from PTX or chooses a reading (`Lachesis/SURFACE.md`).

| Clause of `Contract` | The call | Host line |
|---|---|---|
| `grid`, `block`, `cluster` | 148 blocks, one an SM; 256 threads; pairs | I:308-310; C:35-47, 265-271 |
| `arch` | a B300, for which DeepGEMM compiles to `sm_103f` | DeepJIT 6e4bba8, `cuda/device.hpp:68-79`, `options.hpp:52` |
| `dyn` | 213,820 = 8 stages of 25,600 bytes, two store buffers of 4,096, 828 for barriers and a word | C:216-262; I:307 |
| `room` | the first product's M: ranks x the most tokens a rank may have in a step, here 8 x 256 = 2,048. DeepEP asserts that 4 divides it, DeepGEMM that 4 divides the scales' stride, which is M | V:219-222; E:1516, 1526; `utils/layout.hpp:129` |
| `room`, the bound | the host multiplies M by 32 in an `int` | R, `make_tma_a_desc`, `make_tma_cd_desc` |
| `maps` | five maps, packed rows; boxes and swizzles from the layout | I:281-300; C:166-192; R, `make_tma_2d_desc`; the scales' strides V:48-68 |
| `counts` | the same 32 counts as the first product's | V:431, 473; E:1521; A:313-325 |
| `fits`, count <= M | DeepEP packs what arrived into M rows | E:1516 |
| `fits`, the last tile | ours, not the host's: see below | |
| `buffers` | the tokens and their scales: allocated by the activation step; the weights and theirs: made at loading; the output: the start of the experts' workspace | V:222-230; K:1395-1401; R, `make_tma_2d_desc` |
| `apart` | the inputs are tensors of their own, none of them in the workspace | as above |
| `weights` | loaded before the first request | `DeepGemmExperts.prepare_fp8_weights` |
| `tokens` | the activation writes each expert's rows up to its count; behind them zeros (`activation.patch`) | V:222; Q:611 |
| `tokenScales` | the host zeroes them itself, then the activation writes those of the counted rows | V:225-231 |

**What ran before.** On the same stream, nearest first: the activation (`persistent_masked_m_silu_mul_quant`), which writes this kernel's tokens and scales; the first product, which wrote what the activation read. That lay in the workspace where this kernel's output now goes. vLLM asks DeepGEMM to let its kernels start early (`vllm/utils/deep_gemm.py:294-321`); whether this one ever does we have not shown: the activation gives no sign of its own that it may (Q:669-684), and PTX promises no early start even then (S:28635-28647). The kernel waits (`griddepcontrol.wait`, `kernel.ptx:314`) before its first access to the arrays. That is not part of the claim: the contract takes the inputs as written before the launch begins.

**What the arrays held before.** The output: the first product's results, which nobody needs any more; for the contract, anything. The tokens: any bits.

**`fits`, the last tile: launches that the contract leaves out.** As in `Kernels/MoeGemm/`: where M is no multiple of 128, the last tile of an expert whose tokens reach into the partial tile at its room's end runs into the next expert's rows, and if that expert has tokens too, two blocks write them. DeepGEMM pull request #492 (Blackwell) and issue #514 (the same on Hopper), both open. No host line rules it out. The clause also leaves out the harmless overruns; which these are, `Kernels/MoeGemm/host.md` says: an expert without tokens behind it does not make every one so. With vLLM's default, and on eight ranks with any multiple of 16 tokens a rank, it always holds.

**Left out too:** scales with a gap between rows, which DeepGEMM takes and vLLM does not give (`Kernels/MoeGemm/host.md`).

**Not in the contract.** N, K and the epilogue's parameters: the kernel has the sizes compiled in and reads none of them.

# The text

nvcc 13.3's output for `sm_103f` by DeepGEMM's options, on its source with `edits.patch`, which is `Kernels/MoeGemm/`'s, byte for byte: `Kernels/MoeGemm/host.md` says what its edits are and why the loading lane's arrives (here `kernel.ptx:469`, 530, 599, 667) keep their default scope. The options are DeepJIT's (`options.hpp:53-59`) and DeepGEMM's (`csrc/runtime/jit.hpp:36-39`). The first product's host edit, to DeepEP, does not concern this kernel's inputs; its own is `activation.patch`: the activation's output begins as zeros, 134 MB for each layer and step at M 2,048. The shipped host is not wrong there: the kernel reads whole tiles, and the rows behind an expert's count end in results that nobody reads. PTX gives a byte in global memory that nobody wrote an unknown value (S:6873-6876), and our model lets each read find another (D-LO); neither calls the read a fault. What the edit buys is that those rows end as determined numbers; it changes no token's result.

**What the model orders and PTX's letter does not**, as shipped. A pair's second block waits at `.cta` scope for the commit that the first block's warp made for both (the wait 2199, the commit 1513). PTX asks each side's scope to take in the other's thread (S:7102-7104); the model counts a signal as given in the block whose barrier it reaches. A multiply reads a stage that another block's copy filled, and a stage is filled anew by another block than the one whose multiplies read it, where PTX's rule asks for one block (S:7349-7351): the model counts such work as done in the block whose memory it reaches (D-PLACE). Three more orders are our reading: a commit's signal hands on the products that it reports (D-CR); a barrier's setting up comes before the signal of a copy issued behind it (D-INIT); and one lane's release behind `bar.warp.sync` speaks for its whole warp (D-BW). DETAILS.md names the other departures that the claim rests on. (A bare number is a line of `kernel.ptx`.)

**Whose build.** The user's text is compiled on the user's machine, by the nvcc that DeepGEMM finds there when the kernel is first called: 13.2 in vLLM's image, the user's own toolkit where vLLM is installed from a wheel (read from the sources, `vllm/utils/deep_gemm.py:130-190`, `docker/Dockerfile:784-807`). The proof is of 13.3.73's text of the edited source; 13.2.78's text of that same source differs from it, names aside, by 179 instructions taken out and 160 put in, and this claim is not of that text, nor of any text of the shipped source.

**Time.** What the edits cost is not known: to be measured on this text.

# What differs from `Kernels/MoeGemm/`

| | `Kernels/MoeGemm/` | here |
|---|---|---|
| N, K (compiled in) | 4,096, 7,168 | 7,168, 2,048 |
| Tiles along N; pairs | 32; 16 | 56; 28 |
| Order of an expert's tiles: groups of columns | 16, 16 | 16, 16, 16, 8 |
| Steps of 128 numbers a tile | 56 | 16 |
| Turns of the eight stages a tile | 7: the parity flips from tile to tile | 2: every tile begins at stage 0 with parity 0 |
| Loads of scales a tile (at stages 0 and 4) | 14 | 4 |
| Rows of scales an expert, in each scale matrix | 14 | 4 |
| Tokens, a row | 7,168 bytes | 2,048 bytes |
| Weights | 32 x 4,096 rows of 7,168 bytes | 32 x 7,168 rows of 2,048 bytes |
| Weights' scales, a row | 4,096 words | 7,168 words |
| Output, a row | 4,096 bf16 | 7,168 bf16 |
| Who wrote the tokens | DeepEP's receive | the activation |
| Where the output lies | the workspace | the workspace again, over the first product's |
| Lines of the text (as shipped, for `sm_103f`) | 2,902 (2,690) | 3,247 (3,035) |
| Loading lane, loop | 347-692; ends at 7,552 | 347-690; ends at 2,432 |
| Multiplying warp, loop | 872-1,532; ends at 56, the last commits after 52 | 870-1,530; ends at 16, the last commits after 12 |
| Transposing warp | 1,533-1,750: a loop over four steps, stage and parity computed: 4 waits, 2 transpositions, 4 arrives | 1,531-2,102: no loop within a tile: 16 waits with fixed stages and parities, 8 transpositions, 16 arrives |
| Epilogue | 1,751-2,870 | 2,103-3,221: the same, but for the scheduler's multiplications |

**The same in both:** grid, block, cluster, dynamic shared memory and its layout, eight stages, two store buffers, two accumulators of 128 columns, 512 columns of Tensor Memory, all barriers and their counts, the 16 multiplies with their instruction descriptors and descriptor halves, the two copies of scales to columns 256 and 260, the epilogue's loads and stores, the end. With registers and labels blotted out and the constants above aside, the texts differ in the transposing warp and in the scheduler's multiplications (a shift by 5 there, a product with 56 here).
