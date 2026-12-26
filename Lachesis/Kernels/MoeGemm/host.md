# The call

DeepGEMM's masked grouped FP8 product (462baad06a, `sm100_fp8_fp4_gemm_1d1d` for 32 groups, N 4096, K 7168) is **this kernel** as vLLM (082951b789) calls it for the first weight of DeepSeek-V3's experts on eight B300s. Its text is edited, in six places (`edits.patch`, below), so that it is safe in our model, which orders a few things that PTX's letter does not (What the model orders, below); the host is edited in one (`dispatch.patch`), so that the padded rows' results are determined. The claim is of one launch, whose inputs are written before it begins.

vLLM serves DeepSeek-V3, stored in FP8, on eight B300s, each rank with its own requests and 32 of a layer's 256 experts (`--data-parallel-size 8 --enable-expert-parallel --all2all-backend deepep_low_latency --moe-backend deep_gemm`; the last names this library where vLLM's own choice may fall on another). In each such layer DeepEP sends every token to its eight experts, and DeepGEMM's masked grouped product multiplies what each expert got by its first weight. That product is this kernel's.

Files: `V` = vLLM's `fused_moe/experts/batched_deep_gemm_moe.py`, `P` = `fused_moe/prepare_finalize/deepep_ll.py`, `U` = `fused_moe/all2all_utils.py`, `E` = DeepEP a56d6156's `csrc/legacy/buffer.hpp` (vLLM's pin); of DeepGEMM 462baad06a's `csrc/`: `A` = `apis/gemm.hpp`, `I` = `jit_kernels/impls/sm100_fp8_fp4_gemm_1d1d.hpp`, `R` = `runtime_utils.hpp` beside it, `C` = `jit_kernels/heuristics/sm100.hpp`.

`S:` is a line of PTX's text (`reference/ptx-isa-9.4.txt`), and a name such as D-LO a place where our model differs from PTX or chooses a reading (`Lachesis/SURFACE.md`).

| Clause of `Contract` | The call | Host line |
|---|---|---|
| `grid`, `block`, `cluster` | 148 blocks, one an SM, whatever the work; 256 threads; pairs, since N is an even number of tiles | I:308-310; C:35-47, 265-271 |
| `arch` | a B300, for which DeepGEMM compiles the text to `sm_103f` | the entry's launch; DeepJIT 6e4bba8, `cuda/device.hpp:68-79`, `options.hpp:52` |
| `dyn` | 213,820 = 8 stages of 25,600 bytes, two store buffers of 4,096, 828 for barriers and a word | C:216-262; I:307 |
| `room` | M = ranks x the most tokens a rank may have in a step: here 8 x 256, so 2,048; the user may set another number. DeepEP asserts that 4 divides it | E:1516, 1526; U:264-301; `engine/arg_utils.py:3282-3284`; `scheduler.py:42` |
| `room`, the bound | the host multiplies M by 32 in an `int` | R, `make_tma_a_desc`, `make_tma_cd_desc` |
| `maps` | five maps, packed rows; boxes and swizzles from the layout | I:281-300; C:166-192; R, `make_tma_2d_desc` |
| `counts` | DeepEP's 32-bit count for each expert | E:1521, 1551; V:431, 457; A:313-325 |
| `fits`, count <= M | DeepEP packs what arrived into M rows | E:1516 |
| `fits`, the last tile | see below | |
| `buffers` | tokens and scales: DeepEP's; weights and their scales: made at loading; the output: the first part of vLLM's workspace. The host asks for 16-byte alignment | E:1516, 1536; V:381, 445; R, `make_tma_2d_desc` |
| `apart` | separate tensors | as above |
| `weights` | loaded before the first request | `DeepGemmExperts.prepare_fp8_weights` |
| `tokens`, `tokenScales` | the rows that arrived, and zeros behind them (`dispatch.patch`) | E:1516, 1536; P:169-173 |

**What ran before.** The receiving half of DeepEP's dispatch, on the same stream: it writes the tokens, their scales and the counts. If vLLM lets this kernel start early, it still waits (`griddepcontrol.wait`) before it reads any of them. Nothing else is waited for.

**What the arrays held before.** The output: anything. The tokens are quantized activations: any bits.

**`fits`, the last tile: launches that the contract leaves out.** The kernel stores whole tiles of 128 rows. Where M is no multiple of 128, an expert with more tokens than the greatest multiple of 128 below M has its last tile run into the next expert's rows. If the next expert has tokens too, two blocks write those rows, and its results may be wrong. With 100 tokens a rank, M is 800, and it takes more than 768 tokens for one expert; with fewer than 16 a rank, M is below 128, and every expert that got a token runs over. This is known: DeepGEMM pull request #492 (Blackwell, open) would refuse such an M in the host, issue #514 (Hopper, open) shows wrong results. No host line rules it out today, so this clause is ours, not the host's. It also leaves out the harmless overruns: those that end within the room of an expert without tokens (counts 800, 0 at M 800), whose rows nobody reads, and past the end of the tensors after the last expert. **An empty neighbour does not make every overrun harmless:** with M below 128 a tile runs over several rooms, so with M 32 and counts 1, 0, 1 the first expert's tile, rows 0 to 127, covers the third expert's token. With vLLM's default, and on eight ranks with any multiple of 16 tokens a rank, it always holds.

**Left out too:** scales with a gap between rows. DeepGEMM takes them where the stride is larger than the compact one (`utils/layout.hpp:119-129`, its tests' `add_sf_k_padding`); the contract has the compact stride, which is what vLLM gives.

**Not in the contract.** N, K and the epilogue's parameters: the kernel has the sizes compiled in and reads none of them.

# The text

nvcc 13.3's output of the kernel for `sm_103f`, on DeepGEMM's source with `edits.patch`, the module's other declarations kept. As shipped it is not safe in our model. The first five are those of its sibling `deepgemm-fp8-gemm-1d1d`, carried to the swapped epilogue:

- `E-release-cluster`: the two cluster barriers that hand on Tensor Memory's address, and Tensor Memory for its release, now release.
- `E-cluster-scope`: arrives on the other block's barriers, and the waits for them, at cluster scope.
- `E-peer-load`, in its short form: a full release fence on the multiplying warp before it gives a stage back. (The cheaper form, a relay in the second block, makes the text 40 % longer.)
- `E-drain`: the second block waits for the last returns of its eight stages before it ends.
- `E-tmem-rows`: a warp's Tensor Memory address names its own rows.
- `E-px-read`: a proxy fence after a store's `.read` wait, before the buffer is written again, and one before scales are loaded over scales that the products read.
- `E-written`, in the host (`dispatch.patch`): DeepEP's two receive buffers begin as zeros. The shipped host is not wrong here: the kernel reads whole tiles, so also rows that no token filled, but the next step reads only the rows that an expert's count names. PTX gives a byte in global memory that nobody wrote an unknown value (S:6873-6876), and our model lets each read find another (D-LO); neither calls the read a fault. What the edit buys is that the padded rows end as determined numbers, zeros where weights and scales are finite, as `Result` says; it changes no token's result. It is dear for that: 470 MB of zeros for each layer and step at M 2,048.

**An arrive left as shipped.** The second block's loading lane still arrives on the first block's barrier at the default scope, `.cta` (`kernel.ptx:471`, 532, 601, 669). That is right, because this arrive has only to be counted: it hands on no memory of its own thread. The copies that the lane started report their own completion on the same barrier, at cluster scope; the scales are handed on by the transposing warp's arrive, which has cluster scope; and a step of a barrier is atomic, and seen by the wait that it completes, at any scope, which is all that the first block's lifetime needs. The checker finds the small program with two rounds of it clean.

**What the model orders and PTX's letter does not**, as shipped. A pair's second block waits at `.cta` scope for the commit that the first block's warp made for both (the wait 1848, the commit 1515). PTX asks each side's scope to take in the other's thread (S:7102-7104); the model counts a signal as given in the block whose barrier it reaches. A multiply reads a stage that another block's copy filled, and a stage is filled anew by another block than the one whose multiplies read it, where PTX's rule asks for one block (S:7349-7351): the model counts such work as done in the block whose memory it reaches (D-PLACE). Three more orders are our reading: a commit's signal hands on the products that it reports (D-CR); a barrier's setting up comes before the signal of a copy issued behind it (D-INIT); and one lane's release behind `bar.warp.sync` speaks for its whole warp (D-BW). DETAILS.md names the other departures that the claim rests on. (A bare number is a line of `kernel.ptx`.)

**Whose build.** The user's text is compiled on the user's machine, by the nvcc that DeepGEMM finds there when the kernel is first called: 13.2 in vLLM's image, the user's own toolkit where vLLM is installed from a wheel (read from the sources, `vllm/utils/deep_gemm.py:130-190`, `docker/Dockerfile:784-807`). The proof is of 13.3.73's text of the edited source; 13.2.78's text of that same source differs from it, names aside, by 179 instructions taken out and 161 put in, and this claim is not of that text, nor of any text of the shipped source.

**Time.** What the edits cost is not known: to be measured on this text.
