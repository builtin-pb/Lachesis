# The call

DeepGEMM's Mega MoE (462baad06a, `sm100_fp8_fp4_mega_moe_inference`, tiles of 192, eight GPUs) is **this kernel** as vLLM (082951b789) calls it on eight B300s for a mixture-of-experts layer of DeepSeek-V4-Pro. Its text is edited (`edits.patch`, below), so that it is safe in our model, which orders a few things that PTX's letter does not (What the model orders, below). The claim is of any number of calls, one after another, each of eight launches of this kernel and the eight that write its inputs, whose own numbers are written before they begin.

vLLM serves DeepSeek-V4-Pro on eight B300s of one node by its recipe's default (`single_node_tep`: one scheduler, tokens and experts split over eight processes, a GPU each). DeepGEMM's Mega MoE then does every mixture-of-experts layer: 384 experts, 48 to a rank, six to a token, hidden size 7168, inner size 3072, FP4 matrices, FP8 tokens, and one FP8 expert that every token visits. One call is eight launches, one a rank, at once. This is **that call, with the buffer that a full step gets**, for the numbers of rows that take tiles of 192, and any number, at least one, of such calls one after another.

Files: of vLLM, `R` = `recipes/models/deepseek-ai/DeepSeek-V4-Pro.yaml`, `F` = `vllm/model_executor/layers/fused_moe/deep_gemm_mega_moe.py`, `P` = `prepare_megamoe.py` beside it, `M` = `vllm/models/deepseek_v4/nvidia/model.py`, `G` = `vllm/utils/deep_gemm.py`; of DeepGEMM 462baad06a, `I` = `csrc/jit_kernels/impls/sm100_fp8_fp4_mega_moe_inference.hpp`, `Q` = `csrc/jit_kernels/heuristics/mega_moe_inference.hpp`, `A` = `csrc/apis/mega_moe_inference.hpp`, `Y` = `deep_gemm/include/deep_gemm/layout/mega_moe_inference.cuh`, `B` = `deep_gemm/mega_moe/symmetric_buffer.py`, `U` = `csrc/jit_kernels/impls/runtime_utils.hpp`; `J` = DeepJIT 6e4bba88's `include/deep_jit/backend/cuda/`; `T` = torch 2.14's `CUDASymmetricMemory*`. `S:` with a number is a line of PTX's text, `D-` a rule of our model that goes beyond it.

`S:` is a line of PTX's text (`reference/ptx-isa-9.4.txt`), and a name such as D-LO a place where our model differs from PTX or chooses a reading (`Lachesis/SURFACE.md`).

| Clause | The call | Host line |
|---|---|---|
| `calls`, `launches` | the same calls on every rank, in one order: one scheduler sends each step to all workers | `vllm/v1/executor/multiproc_executor.py:429-438` |
| `rows` | at most 16,384 tokens a step on a GPU of 160 GB or more, with speculation too; every rank gets an eighth, rounded up, so at most 2,048. The host picks the tile by the rows that an expert should get: these two ranges take 192 | `vllm/engine/arg_utils.py:3087-3092`; `vllm/config/vllm.py:2690-2693`; `vllm/models/common/ops/sequence_parallel.py:94-102`; Q:97-114 |
| `arch`, `grid`, `block`, `cluster`, `dyn` | a B300, for which DeepJIT compiles to `sm_103f`; a block a processor; 512 threads; pairs; 229,764 bytes | J `device.hpp:68-79`; I:243-248; Q:130-195 |
| `device`, `order` | a rank's launches are on one stream. vLLM lets the kernel start before the launch before it has ended; the kernel waits (`griddepcontrol.wait`) before it touches global memory. Nothing in the host orders one rank's launches with another's, but collectives (below) | G:313-326; J `kernel.hpp:153-157` (the early start), `169-171` (torch's current stream) |
| `tensors`, `memories` | the eight buffers, laid out by the host; an output row of 7,168 bf16 numbers for each row; the rank's 48 experts' matrices and the shared expert's, with a scale to each 32 numbers | Y:75-118, 403-452; F:1328-1342 |
| `buffers`, `mapped`, `peers` | torch lets the driver choose where a process maps its own buffer and each peer's, so a buffer may lie at eight different addresses. It keeps 128 bytes of alignment. The kernel gets its own address and what to add to it | T `Utils.cpp:329-330`, `Types.hpp:41`; B:41-42; `deep_gemm/include/deep_gemm/layout/sym_buffer.cuh:20-25` |
| `clear` | a premise of ours, not a line of the host's: no buffer in the last 2^33 bytes below 2^40. A driver's own addresses lie near 2^47. The front end begins the generic addresses of shared memory at 2^40; the text stores results by generic addresses that it reckons from a slice's number, loaded from shared memory, and in the model a load holds back no store that takes its address from it (D-NTA). So for a buffer just below 2^40 a stray store could hit a task's slot and justify itself (the checker finds such a run of a small program) | |
| `aligned` | 16 bytes, which the host asserts | U:132-133, 219-222; A:363-365 |
| `written` | the matrices are loaded before the first request | F:700-744 |
| `buffers`, the words | zeroed when made, before all ranks meet; then as the calls before leave them. That a call of this text leaves them so is stated in `Results.lean`; that calls of the other texts do is taken from the host's running of them | B:43-45; F:1166-1173; `comm/barrier.cuh` |
| `sources`, `writers` | the launch before each kernel writes the rows' numbers, scales, experts and weights into the rank's buffer | P:143-164, 240-281, 623-662; F:1313-1326 |
| `experts` | below 384, or -1 six times for a padding row. A row may name one expert twice: the gate writes expert 0 where scores are not finite, and hash layers read a table whose repeats nobody checks (a number out of range traps) | P:113-128; `deep_gemm/include/deep_gemm/impls/sm100_bf16_mega_gate.cuh:348, 405-408`; M:295-307 |
| `output`, `statistics`, `normalization`, `count` | the output's address; none asked for; the rows | F:1333-1342; I:251-274 |
| `maps` | eighteen, and eleven for an expert's last tile for each of four tensors; the parameter's last three places a tensor are zero | I:65-178 |

We ran DeepGEMM's own host files on the CPU, with torch and the driver replaced by functions that print: template arguments, buffer offsets, dynamic shared memory, maps and ranges of rows are the contract's.

**The writer.** On the host it is a Triton kernel (`_prepare_megamoe_inputs_kernel`), which stores the call's rows (`tl.store`) and touches no other byte of any buffer; that these are ordinary stores is our reading, since we have not seen Triton's output, but the kernel hears of them only by that launch's end, whatever they are. `writer.ptx` stands for it: an ordinary store to every byte of that part of the buffer, of numbers that the contract leaves open. The rows that the call does not have are written too, where the host leaves old numbers. For our kernel that is no gain: both are numbers about which the contract says nothing, and a peer that read them at the wrong moment would race with the stand-in where it would not with the host's.

**Why a list of calls.** In serving, each layer gathers and scatters over the same eight ranks (M:816-821), so a rank begins its next call when all others have ended the last. When vLLM starts, it runs the layer again and again to warm it up, with nothing between (`vllm/model_executor/warmup/deep_gemm_warmup.py:577-601`): there one rank may write its next rows, and start its next kernel, while another still ends the last call. The contract has no order between ranks and so covers both orders.

**What the host does not establish.** The FP4 matrices must lie at multiples of 32 bytes for their maps to be ones that PTX defines (S:21987-21988; the model asks it of every host, `KLaunch.Admits`); torch hands out blocks of 512 and more, but no line checks it. The model takes all blocks of a launch as running at once, the kernel's 148 and the stand-in's 78,098 (D-FAIR: a launch fits its GPU); the host asks for no cooperative launch (J `options.hpp:206`). And `.sys` covers all eight processes: PTX speaks of "the current program" (S:7038-7040) and names no process; that it covers all eight is our reading.

**Left out.**
- A smaller limit on a step's tokens, which makes a smaller buffer: 8,192 gives each rank 1,024 rows, with tiles of 192 too, and room for 9,600 rows, not 17,280 (F:409-413).
- The other five texts of this configuration, for other numbers of rows, among them the small steps that only decode; and a call of this text that begins on one rank while another still ends a call of one of those (the warm-up again). Calls of other texts that all ranks have ended are covered (`before`).
- Eight schedulers instead of one (`single_node_dep`), which the recipe's guide recommends for B300s (R:940) against its own default (R:172). There each rank has its own number of rows, 8,304 or more at most (R:465, 483), and the tile follows their mean; other texts run, and places of the ring are used again.
- `--performance-mode throughput`, which doubles the step: other texts.
- Tensors that two calls share. A layer's matrices are the same memory at every step, and at every call of the warm-up, and a later output may get the memory of an earlier one that nobody needs any more; here each call has its own. No launch writes a matrix, and a rank's launches follow one another, so we see no danger in it.

# The text

nvcc 13.3's output of DeepGEMM's own template with this call's numbers (`tu.cu`), by DeepJIT's options, for `sm_103f`, with `edits.patch`; comments and what the kernel does not name are cut. The shipped text has 6,966 lines, this one 7,306. On eight B300s it gave the shipped one's outputs, byte for byte; three of them were shared with other people's jobs, and there it took 6 % longer at 1024 rows a GPU, timed once. The same edited source built for two ranks gave the shipped one's outputs, byte for byte.

**Time.** This kernel's own time, not a served model's, on two B300s with nothing else running, against the library's build: the mean of 5 processes, with the least and the greatest.

| Load | As shipped, µs | With the edits |
|---|---:|---:|
| 1024 rows a GPU | 535 | +2.5 % (+2.3 to +2.5) |
| 2048 rows a GPU | 976 | +1.5 % (+1.5 to +1.5) |

**For the peers**, by PTX's text, but that a word read at another address orders at all is our reading (D-VA, below):
- *The announcement.* A rank's add to an expert's total also tells the peer that the rank's rows are written: `red.release.sys` for the relaxed add, behind a `fence.proxy.alias`, since the peer reads them at another address (S:7051-7053, 7353-7354).
- *The pull.* A `fence.proxy.async.global` once a dispatch warp has read the totals, before its first bulk copy of a peer's row (S:7343-7354).
- *The results and the ranks' barrier.* A `fence.proxy.alias` before a rank says that its products are stored, and after it has heard that all have cleared.

**Inside a GPU**, by PTX's text, but for the return of a place in *Relay*, an order that PTX leaves open:
- *Scope.* Arrives into the pair's other block, and the waits for them, are at cluster scope; at `.cta` they synchronize nothing (S:7099-7108).
- *Relay.* Each block's copies complete on its own barrier; the second block's idle warp tells the first that they are there, and gives their places back to its own loaders; the first block's hand-back follows a release. As shipped only the multiplies' signal gives a place back; PTX does not say whether it speaks also for the copies that these had read (S:7240-7244, 45127-45135), and our model says not (D-CR).
- *Task slots.* The loading and multiplying warps also hand a task's slot back; the scheduler overwrote slots that they might still read.
- *Weights.* The loading warp, which has waited for a tile, arrives at the barrier on which the last warps wait: they read the rows' weights and origins, and had waited for nobody that knew them written.
- *Join.* The loading, multiplying and scheduling warps meet the last ones before the blocks' barrier, so that their reads of the words come before the clearing.
- *Tail.* The loading warp waits for the last returns before it ends, so that no arrive lands in a block that has exited.
- *Combine.* A `fence.proxy.async.shared::cta` before the copies that overwrite shared memory, and a `bar.warp.sync` between the lanes' reads and the next copy.
- *Registers.* One `setmaxnreg` for a warpgroup, not four (S:46453-46457).
- *Queue.* A pair serves the queue of its number's parity, where the shipped one asks a table of the device's halves by `%smid`, whose numbers may have gaps and change (S:46918-46926); a queue that nobody serves would hold up the rest.
- *Lanes.* Each warp names its own 32 lanes of Tensor Memory in its addresses, as we read PTX's table (S:41652-41675).
- *Scales.* Where a product needs only the first 128 rows' scales, the second copy repeats the first, since nothing orders an unread copy with the next one to its place. The two equal copies may meet: by PTX's letter a race, in our model none (D-SAME).

By our model alone:
- *Last rows.* Where a tile's product ends inside what the last warps load at a time, they load the tile's first rows again in place of rows that nothing wrote (D-LO: reading Tensor Memory that nothing wrote is an error).
- *Bounds.* Numbers read from memory are held inside the tables that they index: a row's expert, its place in the expert's list, the length of a list, a place in the pool, and the rank, row and copy that a product belongs to (D-NTA: the model does not count that a store waits for the load that gave its address).
- *Clear.* The block's counts are zeroed by ordinary stores, not `st.bulk`, which the front end does not read.
- *Loops.* A lane without a rank, or without an expert to wait for, does not enter the wait's loop; the front end reads a wait only so.
- *No limits.* Waits have no limit of 600 billion cycles (300 seconds at 2 GHz) and no trap, which PTX allows (S:46405) and we call unsafe. One trap is left, for Tensor Memory that does not start at column 0; the block takes all 512 columns, so it always does.

**What the model orders and PTX's letter does not**, as shipped but for the experts' totals and the equal scales. A pair's second block waits at `.cta` scope for the tasks that the first block's scheduler sends by `st.async` to both (`kernel.ptx:1434`, 1985, 2555, 3104, 4262) and for the commit that the first made for both (4291). PTX asks each side's scope to take in the other's thread (S:7102-7104); the model counts a signal as given in the block whose barrier it reaches. That such a signal hands on the task it follows is our reading too: PTX gives it no meaning in its memory model (S:18602-18607; D-CR). A multiply reads a stage that another block's copy filled, and a stage is filled anew by another block than the one whose multiplies read it, where PTX's rule asks for one block (S:7349-7351): the model counts such work as done in the block whose memory it reaches (D-PLACE). A word that one rank writes and another reads at its own address for it carries an order between them at `.sys` scope, where PTX takes two addresses for two proxies (S:7049-7061, 7106; D-VA); for the experts' totals the release is our edit (*The announcement*, above). And two equal copies of scales may meet, by our edit (*Scales*, above; D-SAME). Three more orders are our reading: a commit's signal hands on the products that it reports (D-CR); a barrier's setting up comes before the signal of a copy issued behind it (D-INIT); and one lane's release behind `bar.warp.sync` speaks for its whole warp, as the count of a tile's stored rows does (893, 912; D-BW). DETAILS.md names the other departures that the claim rests on.

**Whose build.** The user's text is compiled on the user's machine, by the nvcc that DeepGEMM finds there when the kernel is first called: 13.2 in vLLM's image, the user's own toolkit where vLLM is installed from a wheel (read from the sources, `vllm/utils/deep_gemm.py:130-190`, `docker/Dockerfile:784-807`). The proof is of 13.3.73's text of the edited source; 13.2.78's text of that same source differs from it, names aside, by 484 instructions taken out and 366 put in, and this claim is not of that text, nor of any text of the shipped source.

**Against the claim for one GPU** (`Kernels/MegaMoe/`, ZAYA1-8B; the same kernel for other sizes) the first three are new, and these are gone. Five waits have their shipped tests again, since the front end now reads any test of the word read. Two first values of indices, and one of the origins, are unset as shipped: in this compile no path reads such a register. The orders for a place of the ring that is used again are gone: a call brings a rank at most 98,304 rows, which with the last tiles' padding take at most 107,328 of 122,880 places. And all 512 columns of Tensor Memory need no asking for: this tile's 396 already round up to them.
