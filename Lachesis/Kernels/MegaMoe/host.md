# The call

DeepGEMM's Mega MoE (462baad06a, `sm100_fp8_fp4_mega_moe_inference`, tiles of 240, one GPU) is **this kernel** as vLLM (082951b789) calls it on a B300 for a mixture-of-experts layer of ZAYA1-8B. Its text is edited (`edits.patch`, below), so that it is safe in our model, which orders a few things that PTX's letter does not (What the model orders, below). The claim is of one launch, whose inputs are written before it begins.

vLLM runs a mixture-of-experts layer of ZAYA1-8B by DeepGEMM's Mega MoE when it is started with `--moe-backend deep_gemm_mega_moe`, which is not its default there: hidden size 2048, inner size 2048, 16 experts, one to a token, all on one GPU. One launch does the layer. This is **that launch**, with the buffer that the default budget of 16,384 rows a step gets, for the numbers of rows that take tiles of 240.

Files: `V` = vLLM's `vllm/models/zaya/nvidia/megamoe.py`, `W` = its `router.py` beside it, `P` = `vllm/model_executor/layers/fused_moe/prepare_megamoe.py`, `F` = `deep_gemm_mega_moe.py` beside it, `G` = `vllm/utils/deep_gemm.py`; of DeepGEMM 462baad06a: `I` = `csrc/jit_kernels/impls/sm100_fp8_fp4_mega_moe_inference.hpp`, `Q` = `csrc/jit_kernels/heuristics/mega_moe_inference.hpp`, `A` = `csrc/apis/mega_moe_inference.hpp`, `Y` = `deep_gemm/include/deep_gemm/layout/mega_moe_inference.cuh`, `S` = `deep_gemm/mega_moe/symmetric_buffer.py`, `R` = `csrc/jit_kernels/impls/runtime_utils.hpp`; `J` = DeepJIT 6e4bba88's `include/deep_jit/backend/cuda/`.

`S:` is a line of PTX's text (`reference/ptx-isa-9.4.txt`), and a name such as D-LO a place where our model differs from PTX or chooses a reading (`Lachesis/SURFACE.md`).

| Clause of `Contract` | The call | Host line |
|---|---|---|
| `arch` | a B300, for which DeepJIT compiles to `sm_103f` | J `device.hpp:68-79`, `options.hpp:41-112` |
| `grid`, `block`, `cluster` | 148 blocks, one a processor, whatever the rows; 512 threads; pairs | I:244-247 |
| `dyn` | 205,940 bytes for tiles of 240 | Q:97-195 |
| `rows_` | 16,384 rows, a whole step (`vllm/engine/arg_utils.py:3087-3092`, on a GPU of 160 GB or more). The host picks the tile by the rows an expert should get and one deviation more; for one launch in tiles of 240 these four ranges come out. The buffer has room for 17,280 | Q:97-114; V:37 |
| `tensors` | the buffer, laid out by the host; one output row of 2,048 bf16 numbers for each row; the matrices, FP8 with a scale to each 32 numbers | Y:75-118, 141-167, 403-452; V:73-74, 76-77, 99-104 |
| `aligned` | 16 bytes, which the host asserts | R, `make_tma_2d_desc`; A:365 |
| `written`, the buffer | zeroed when it is made, then written by the launches | S:36-47 |
| `written`, the matrices | loaded before the first request | F:649-682 |
| `clear` | **a premise of ours**: no tensor lies at 2^42 to 2^42 + 2^31. Drivers' own addresses lie near 2^47 | none |
| `words` | what the launches before left. That a launch of this text leaves them so is proved in `Results.lean`; that the other texts of the buffer do is taken from the host's running of them | S:36-47; `comm/barrier.cuh` |
| `experts` | below 16, or -1 for a padding row | W; P:113-128 |
| `output`, `buffer` | the output's address; the ranks' buffers as offsets from this one's, all 0 for one rank | I:114-178 |
| `statistics`, `normalization` | neither asked for | F:1335-1342 |
| `maps` | nine maps, and the same nine for the shared expert that the model lacks; 28 for an expert's last tile | I:65-178; Y:22-26 |
| `maps`, by `C.halves` | vLLM may move each half of a matrix to its half of the device's memory | F:649-682 |

**What ran before.** The layer's router and whatever the step runs before it, on one stream. vLLM lets this launch start early (`G:313-326`); it waits (`griddepcontrol.wait`) before it touches global memory, and there sees what they wrote (W:156-159).

**What the host does not establish.** Three premises. `clear` is above. That the two halves of a moved matrix adjoin holds where the driver's allocation granularity divides 32 MiB, as 2 MiB does; no line checks it (`csrc/apis/locality_domain.hpp:174-191`). And the blocks all run at once, which the model takes of every launch (D-FAIR); the host asks for no cooperative launch.

**Left out.** Other budgets of rows a step, by vLLM's option, its speculative methods or its throughput mode: the buffer's room is a number in the text, so 6,000 rows under a budget of 8,192, though in tiles of 240, run another; a B200, or a B300 with another number of processors; the four texts for other numbers of rows, on which the buffer's state may rest.

# The text

nvcc 13.3's output of DeepGEMM's own template with this launch's numbers (`tu.cu`), by DeepJIT's options, for `sm_103f`, with `edits.patch`; comments and what the kernel does not name are cut. vLLM launches the shipped kernel. On a B300 both gave the same output, bit for bit. The edits add orders and scopes that PTX asks for, one that it leaves open (a place is loaded again only after its last copy has landed: PTX does not say whether the products' signal speaks for that copy, S:7240-7244, 45127-45135, and our model says not, D-CR), and values that the source leaves unset. The text also differs in what is run:

- a pair of blocks serves the task queue of its number's parity, where the shipped one asks a table of the device's halves by `%smid`;
- each block of a pair copies its own half of the operands and signals itself alone; the second block tells the first that they are there, and gives their places back to its own loaders;
- numbers read from memory are held inside the tables that they index: a row's expert, its place in the expert's list, an expert's number of rows, a place in the pool, the row that a product belongs to;
- a tile's product covers its rows, rounded up to 16, as shipped; where that ends inside what the last warps store at a time, the first rows and the first copy of the scales are loaded once more, in place of what nothing wrote; and eight rows are loaded at a time, not sixteen;
- waits have no limit of 300 seconds and no trap.

**Time.** This kernel's own time, not a served model's, on a B300 with nothing else running, against the library's build: the mean of 5 processes, with the least and the greatest.

| Load | As shipped, µs | With the edits |
|---|---:|---:|
| 3072 rows | 75.5 | +1.2 % (+1.0 to +1.4) |
| 16384 rows | 195.5 | +0.9 % (+0.8 to +1.0) |
| 17280 rows | 201.2 | +0.7 % (+0.6 to +0.9) |

**What the model orders and PTX's letter does not**, as shipped but for the equal scales. A pair's second block waits at `.cta` scope for the tasks that the first block's scheduler sends by `st.async` to both (`kernel.ptx:1639`, 2032, 2516, 3052, 3649) and for the commit that the first made for both (3678). PTX asks each side's scope to take in the other's thread (S:7102-7104); the model counts a signal as given in the block whose barrier it reaches. That such a signal hands on the task it follows is our reading too: PTX gives it no meaning in its memory model (S:18602-18607; D-CR). A multiply reads a stage that another block's copy filled, and a stage is filled anew by another block than the one whose multiplies read it, where PTX's rule asks for one block (S:7349-7351): the model counts such work as done in the block whose memory it reaches (D-PLACE). Where a product needs only its first 128 rows' scales, our edit has the second copy of them repeat the first (2632 and 2638, 2769 and 2775); nothing orders the two, by PTX's letter a race (S:7116-7119), in our model none (D-SAME). Three more orders are our reading: a commit's signal hands on the products that it reports (D-CR); a barrier's setting up comes before the signal of a copy issued behind it (D-INIT); and one lane's release behind `bar.warp.sync` speaks for its whole warp, as the count of a tile's stored rows does (686, 704; D-BW). DETAILS.md names the other departures that the claim rests on.

**Whose build.** The user's text is compiled on the user's machine, by the nvcc that DeepGEMM finds there when the kernel is first called: 13.2 in vLLM's image, the user's own toolkit where vLLM is installed from a wheel (read from the sources, `vllm/utils/deep_gemm.py:130-190`, `docker/Dockerfile:784-807`). The proof is of 13.3.73's text of the edited source; 13.2.78's text of that same source differs from it, names aside, by 355 instructions taken out and 324 put in, and this claim is not of that text, nor of any text of the shipped source.
