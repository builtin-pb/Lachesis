# The call

DeepGEMM's scoring kernel for sparse attention (`fp8_fp4_mqa_logits`, 462baad06a, MIT) is **this kernel** as vLLM (082951b789) calls it on a B300 in a prefill step of DeepSeek-V3.2. Its text is edited, in six places (`edits.patch`, below), so that it is safe in our model, which orders a few things that PTX's letter does not (What the model orders, below). The claim is of one launch, whose inputs are written before it begins; it says that the launch is safe and comes to its end, **and does not yet say what scores it leaves**.

DeepSeek-V3.2 attends sparsely: before each attention layer an indexer scores, for every token of a step, the tokens of its request up to itself, and the layer attends to the 2,048 best. In a prefill step vLLM lets DeepGEMM (the fork it pins) compute the scores, a launch for each chunk of requests. The recorded launch (`Real.lean`) is a prompt of 16,384 tokens in one step, a full one for vLLM's server on this GPU, on the first of eight GPUs that share the heads: 2,048 rows, 16,384 keys.

Files: of vLLM, `I` = `vllm/model_executor/layers/sparse_attn_indexer.py`, `M` = `vllm/v1/attention/backends/mla/indexer.py`, `W` = `vllm/utils/deep_gemm.py`, `Q` = `vllm/v1/attention/ops/shardq.py`; of DeepGEMM, `A` = `csrc/apis/attention.hpp`, `J` = `csrc/jit_kernels/impls/sm100_mqa_logits.hpp`, `R` = `csrc/jit_kernels/impls/runtime_utils.hpp`; `D` = DeepJIT 6e4bba88's `include/deep_jit/backend/cuda/`.

`S:` is a line of PTX's text (`reference/ptx-isa-9.4.txt`), and a name such as D-LO a place where our model differs from PTX or chooses a reading (`Lachesis/SURFACE.md`).

| Clause of `Contract` | The call | Host line |
|---|---|---|
| `arch` | a B300, for which DeepJIT compiles to `sm_103f` | D `device.hpp:67-79` |
| `grid`, `block`, `cluster` | a block for each processor of the GPU, 148, whatever the sizes; 128 and 384 threads; no cluster asked for | J:125-126, 228, 291-297; D `device.hpp:45`, `options.hpp:199-210` |
| `dyn` | 203,776 bytes | J:179-206 |
| `rows` | the chunk's rows: those of one GPU, or of a budget of 512 MiB; 64 times their number is an `int` | I:945, 994-1000; M:922-932, 1450-1524; J:242 |
| `keys` | the tokens of the chunk's requests, an `int` | I:915, 929-943; M:2018-2067 |
| `line` | the longest request of the chunk, rounded up to 384 and then to 512 | A:117-124; M:2142 |
| `spans` | a row's keys run from its request's first to the token itself (under vLLM's sharded context cache, to the last of these that this GPU holds, perhaps none) | M:496-533, 2096-2123 |
| `maps` | five maps; boxes, strides and swizzles as given; the scales of the keys in one line, whose length is rounded up to 4 and whose stride is 0 | J:209-213, 242-257; R:123-164 |
| `aligned` | 16 bytes, which the host asserts; the others are tensors of `int`s and of bf16 | R:132-133; A:106-114, 125 |
| `buffers` | all contiguous (the host asserts it but of the weights, a tensor that vLLM makes so); the keys and their scales in a workspace whose parts start and end at multiples of 256 bytes, so that the scales reach to a multiple of 16 | A:29-48, 95-114; W:739; `vllm/v1/worker/workspace.py:31-34` |
| `written`, `scored` | the queries and weights by the kernels before; the scales of the queries, all 1, when their buffer was made; the spans by vLLM's own kernel; the keys gathered from the cache. The host counts a request's tokens from above where the step before is still running; keys behind the last real one may be unwritten, and no row is scored against them | I:905-925, 1018-1033; W:709-739; M:1614-1620, 2107-2123 |
| `apart` | a new tensor, made for this call while the inputs are held; it may hold anything | A:125 |

The driver's function that packs a map takes all five for 1, 3, 889, 2,048 and 2^25 - 1 rows, and for 1, 5, 989, 16,384 and 2^31 - 384 keys, the stride of 0 among them.

**Which texts the host picks from.** For this model and GPU the sizes play no part: every number of rows and of keys takes this text. Another comes of an option of vLLM's, scores in f32 (`indexer_logits_dtype`). A schedule table, for which DeepGEMM has a text of its own, vLLM does not pass (W:781-789). Decoding takes another kernel. vLLM's own kernel that scores and picks at once serves models of 32 heads; this one has 64 (`vllm/model_executor/kernels/attention/dsa/fused_mqa_topk.py:16-17, 84`).

**SGLang** (6d3b39e41e) does not launch this text: its own fork of DeepGEMM takes the keys' scales as floats and a schedule table (`python/sglang/srt/layers/attention/dsa/utils.py:666-682`), and both that path to bf16 scores and a kernel of its own for prompts from 16,384 tokens on are options, off by default.

**What ran before.** The cast of the weights to bf16, on the same stream, by PyTorch, which starts behind everything that this launch reads (W:739). vLLM lets DeepGEMM's kernels start early (W:294-321); this one waits (`griddepcontrol.wait`) before it touches global memory. That the wait shows it what the launch before wrote is no part of the claim, which speaks of one launch.

**What the host does not establish.** The model takes all blocks as running at once (D-FAIR); there are as many as processors.

**Left out.** More than 2^31 - 384 keys, with which the kernel would reckon past an `int`; no step comes near (vLLM's workspace holds 6.6 million at the model's length). A B200, whose text differs in the target alone, and a GPU, or a part of one, with another number of processors.

**The one parameter that the kernel never reads**, and `Contract` does not name: the address of the schedule table (null).

# The recorded launch

A server's step holds 16,384 tokens on this GPU (`vllm/engine/arg_utils.py:3087-3092`), here all of one prompt. With eight GPUs sharing the heads, each scores its own tokens with all of them (`sparse_mla_shard_q`, on by default from 1,024 tokens on, `vllm/config/attention.py:159, 192`): the prompt is cut into 16 pieces, and the first GPU has the first and the last (Q:75-103). So rows 0 to 1,023 are the tokens 0 to 1,023 and rows 1,024 to 2,047 the tokens 15,360 to 16,383, each scored against the tokens up to itself. A line holds 16,896 scores. The whole output, 69 MB, is within the budget, so it is one launch.

`sample` in `Contract.lean` is a small one: two requests, 297 rows, 1,129 keys. A step of such short requests alone attends densely and scores nothing (I:595-611, 829-834); beside decodes it is scored.

# The text

nvcc 13.2's output of DeepGEMM's own template with this launch's numbers (`tu.cu`), by DeepJIT's options, for `sm_103f`, with `edits.patch`. The user's text is compiled on the user's machine, from the shipped source, by the nvcc that DeepJIT finds there when the kernel is first called: 13.2 in vLLM's image (`docker/Dockerfile:782-787`, `docker/versions.json:4-5`), the user's own toolkit where vLLM is installed from a wheel (`vllm/utils/deep_gemm.py:130-190`). As in our other claims, comments and what the kernel does not name are cut. Every float operation is marked with its rounding as shipped.

**The edits.** As shipped the kernel is not safe in the model. The first four answer to PTX's own text, the fifth to an order that PTX leaves open, the last only to our model.

- `E-one-setmaxnreg`: the four special warps give back registers at one instruction. As shipped each does so at its own, where all warps of a warpgroup must execute the same (S:46453-46457).
- `E-tmem-rows`: a warp loads Tensor Memory at an address that names its own 32 rows. As shipped every warp names row 0, which only the first of a warpgroup may reach (S:41647-41675).
- `E-own-copies`: the thread that issues the multiplies also issues the copies of their scale factors into Tensor Memory. As shipped another warp does, and tells the multiplying one without waiting until they are done; PTX orders instructions of two warps only by such a wait (S:41197, S:41343-41346), those of one thread by itself (S:41173, S:41183). The `tcgen05` fences that stood around the copies in the other warp go with them. Where a pair of rows has no keys to load, the copies are left out.
- `E-px-read`: a proxy fence before a stage of the keys' scales is filled anew. The tensor cores read the last scales there through the asynchronous proxy, and the next are rearranged in the same place by plain stores, with no `fence.proxy.async` between as shipped (S:41415-41421).
- `E-reacquire`: before a stage of keys or of their scales is filled anew, the filling thread waits also at the barrier on which the stage's last keys landed and the warp that rearranges the scales arrived. As shipped it waits only for the multiplies' signal. PTX says of that signal which operations it reports (S:45127-45135), not whether it speaks also for what these came after; our model says not (D-CR), so in it the new filling races with what was there before.
- `E-bound-store`: a score is stored only where its place is within its row's line, whatever the two span arrays say. The spans are loaded from memory, and our model does not exclude that a store supplies the very number from which its address came (D-NTA).

**What the model orders and PTX's letter does not**, as shipped. `bar.warp.sync` orders a warp's lanes with each other (S:26861-26863); that the one lane which then arrives speaks for the scales that all 32 rearranged (`kernel.ptx:910`, 925; 1009, 1024) is our reading (D-BW). The block is not paired, so nothing here rests on what one block does for another. Two more orders are our reading: a commit's signal hands on the products that it reports (D-CR), and a barrier's setting up comes before the signal of a copy issued behind it (D-INIT). DETAILS.md names the other departures that the claim rests on.

**Time.** This kernel's own time, not a served model's, on a B300 with nothing else running, against the library's build: the mean of 3 to 5 processes, with the least and the greatest.

| Load | As shipped, µs | With the edits |
|---|---:|---:|
| 1000 rows, 3000 keys, longest prompt 1000 | 8.8 | −0.6 % (−0.7 to −0.6) |
| 2048 rows, 16384 keys, longest prompt 16384 | 127.6 | +0.6 % (+0.5 to +0.7) |
| 819 rows, 163840 keys, longest prompt 163840 | 943.0 | +1.1 % (+1.1 to +1.2) |

In those runs the output was the shipped kernel's byte for byte, unwritten places included.

