# The call

DeepGEMM's masked grouped FP8 product (462baad06a, `sm100_fp8_fp4_gemm_1d1d` for 32 groups, N 7168, K 2048) is **this kernel** as vLLM (082951b789) calls it for the second weight of DeepSeek-V3's experts on eight B300s. The device source has the changes in `edits.patch`. The host is unchanged. The claim concerns one launch. The host supplies counts, weights, weight scales and the tokens and scales of the counted rows.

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
| `tokens` | the activation writes each expert’s rows up to its count | V:222, Q:611 |
| `tokenScales` | the activation supplies a scale for each counted row | V:225–231 |

**What ran before.** On the same stream, nearest first: the activation (`persistent_masked_m_silu_mul_quant`), which writes this kernel's tokens and scales; the first product, which wrote what the activation read. That lay in the workspace where this kernel's output now goes. vLLM asks DeepGEMM to let its kernels start early (`vllm/utils/deep_gemm.py:294-321`); whether this one ever does we have not shown: the activation gives no sign of its own that it may (Q:669-684), and PTX promises no early start even then (S:28635-28647). The kernel waits (`griddepcontrol.wait`, `kernel.ptx:315`) before its first access to the arrays. That is not part of the claim: the contract takes the required inputs as written before the launch begins.

**What the arrays held before.** The output: the first product's results, which nobody needs any more; for the contract, anything. The tokens: any bits.

**`fits`, the last tile: launches that the contract leaves out.** As in `Kernels/MoeGemm/`: where M is no multiple of 128, the last tile of an expert whose tokens reach into the partial tile at its room's end runs into the next expert's rows, and if that expert has tokens too, two blocks write them. DeepGEMM pull request #492 (Blackwell) and issue #514 (the same on Hopper), both open. No host line rules it out. The clause also leaves out the harmless overruns; which these are, `Kernels/MoeGemm/host.md` says: an expert without tokens behind it does not make every one so. With vLLM's default, and on eight ranks with any multiple of 16 tokens a rank, it always holds.

**Left out too:** scales with a gap between rows, which DeepGEMM takes and vLLM does not give (`Kernels/MoeGemm/host.md`).

**Not in the contract.** N, K and the epilogue's parameters: the kernel has the sizes compiled in and reads none of them.

# The text

The text is nvcc 13.3.73’s `sm_103f` output for the pinned source with `edits.patch` applied, by DeepJIT's options. We keep the shared declaration and the entire entry, omitting twelve unused global declarations. The user’s machine compiles DeepGEMM locally with the nvcc found at first use (vLLM `utils/deep_gemm.py:130–190`, `docker/Dockerfile:784–807`). A different compiler, including 13.2 in the image, can produce a different text. Only this entry is claimed.

The patch is byte-for-byte the first product’s. See `Kernels/MoeGemm/host.md` for its changes: the six that order something, with the local FULL and peer relay, the full acquires, the two sets of last waits, and the CTA barrier before the relaxed cluster meeting; and the counts read once.

**Padding.** The last tile reads and writes rows past the count. The backing allocations cover whole tiles. An unwritten global byte may supply arbitrary bits at each read (S:6873–6876, D-LO). The numbers in these rows control no address or decision. Only counted rows have a product and accuracy guarantee. All writes, even on an incomplete run, must stay in the output tiles.

**No restricted acquire (D-RACQ).** As in `Kernels/MoeGemm/`, this text rests on no such fence. With the same full fences and the counts left in global memory the text took 2.4, 3.7 and 2.7 % more than shipped; `Kernels/MoeGemm/host.md` says why.

**Time.** This kernel's own time, not a served model's, on a B300, against the library's build: the mean of 2 to 3 processes, with the least and the greatest.

| Load | As shipped, µs | With the edits |
|---|---:|---:|
| 70 tokens | 87.1 | +0.5 % (+0.4 to +0.6) |
| 2,048 tokens, a sample of real routing | 89.2 | +1.2 % (+1.1 to +1.2) |
| 2,048 tokens, spread evenly | 89.3 | +0.7 % (+0.4 to +0.9) |
| 16,384 tokens | 239 | −0.6 % (−0.6 to −0.6) |

The counted rows of the output were the shipped kernel's byte for byte.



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
| Lines of the text | 3,236 | 3,233 |
| Loader, last EMPTY wait and last loop branch | 591, 855 | 590, 853 |
| Multiplying warp, first local FULL wait and TFULL commit | 1017, 1572 | 1015, 1570 |
| Transposer, four steps repeated | fourteen times | four times |
| Relay, first wait and last mapped arrival | 1923, 2024 | 1921, 2022 |
| Epilogue, TFULL wait and final group read wait | 2174, 3199 | 2171, 3196 |
| Last full-CTA barrier and paired free | 3202, 3217 | 3199, 3214 |

Both use the same shared layout, barrier counts, eight stages, two store buffers and two accumulator slots. Each allocates 512 columns of Tensor Memory.
