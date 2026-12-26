# The call

CUTLASS's FP8 matrix product (v4.7.1) is **this kernel** as vLLM (082951b789) calls it on a B300 for a linear layer (`cutlass_scaled_mm`). Its text is edited, in eight places (`edits.patch`, below), so that it is safe in our model, which orders a few things that PTX's letter does not (What the model orders, below). The claim is of one launch, whose inputs are written before it begins.

vLLM multiplies the tokens of a step by the layer's weight so when the model is stored in FP8 (e4m3) with a scale for each token, or for each output of the layer, or both. (With one scale for all tokens and one for the whole weight vLLM prefers FlashInfer's kernel, and comes here only where FlashInfer is missing or turned off, `vllm/model_executor/kernels/linear/__init__.py:497-500`, `fp8/flashinfer.py:53-68`.) On a B300 this kernel does it for a bf16 result, no bias and more than 256 tokens. The example has the sizes of a prefill step of 2,048 tokens with Llama-3.1-70B (`RedHatAI/Meta-Llama-3.1-70B-Instruct-FP8-dynamic`), at the layer that makes queries, keys and values; its numbers are synthetic, all tokens and weights 1 and all scales alike, not what the quantizer makes.

Files: of vLLM, `O` = `vllm/_custom_ops.py`, `E` = `csrc/quantization/w8a8/cutlass/scaled_mm_entry.cu`, `D` = `c3x/scaled_mm_sm100_fp8_dispatch.cuh` beside it, `L` = `c3x/cutlass_gemm_caller.cuh`, `S` = `csrc/cutlass_extensions/epilogue/scaled_mm_epilogues_c3x.hpp`; of CUTLASS's `include/cutlass/`, `A` = `gemm/device/gemm_universal_adapter.h`, `G` = `gemm/kernel/sm100_gemm_tma_warpspecialized.hpp`, `T` = `gemm/kernel/sm100_tile_scheduler.hpp`, `P` = `gemm/kernel/tile_scheduler_params.h`, `C` = `gemm/collective/sm100_mma_warpspecialized.hpp`, `X` = `epilogue/collective/sm100_epilogue_tma_warpspecialized.hpp`.

`S:` is a line of PTX's text (`reference/ptx-isa-9.4.txt`), and a name such as D-LO a place where our model differs from PTX or chooses a reading (`Lachesis/SURFACE.md`).

| Clause of `Contract` | The call | Host line |
|---|---|---|
| `arch` | a B300; the host takes this way for compute capability 10.0 to 11.x, so a B200 runs the same text | E:254-258 |
| `block`, `cluster`, `dyn` | 256 threads: four roles of a warp and an epilogue of 128 threads; two by two blocks, with no other shape to fall back on; 230,400 bytes | G:137-146, 399-401; D:106; A:374-419, 502-520 |
| `rows` | M > 256 picks this kernel; M is a 32-bit `int` | D:210, 291-293 |
| `columns`, `depth` | the layer pads the weight's sides to multiples of 16 (`vllm/model_executor/kernels/linear/fp8/cutlass.py:82-110, 129-132`), and the op sends any other weight to another kernel; K > 0, or its `a.view(-1, K)` fails | O:821-829; E:233-234 |
| `room` | each array lies in the GPU's memory: 275,040 MiB on our B300s. Without it a K just below 2^31 would overflow the kernel's `K + 127`; no such array exists | `nvidia-smi` |
| `grid` | two blocks for 256 rows, one for 128 columns, rounded up to whole clusters; turned by the scheduler's rule. The number of processors plays no part | T:593-609, 214-252; P:337-343, 1868-1897; G:263-268 |
| `halves`, `swizzle`, `order` | the scheduler's fields | P:1909-1925, 1898-1904; `fast_math.h:363-376`; T:99 |
| `maps` | six maps of packed arrays; boxes and swizzles from the layouts | D:214-235; C:352-418; X:270-318 |
| `each` | whether a tensor of scales has more than one: then it has one for each token, `(M, 1)`, or one for each output, `(1, N)`. The op checks their number alone, not their shape, and its description, which speaks of numpy's broadcasting, promises more | S:66-73, 140-148 |
| `aligned` | 16 bytes, which vLLM asserts; the scales are tensors of floats | E:202-216 |
| `written` | the tokens and their scales by the kernel before; the weight and its scales when the model was loaded. All are contiguous, and as many scales as rows or columns, or one | E:205-208; `c3x/scaled_mm_helper.hpp:22-25` |
| `output`, `apart` | a new tensor, made for this call while the inputs are held; it may hold anything | O:831-832 |

We ran this host code on the CPU (CUTLASS's `to_underlying_arguments` and `get_grid_shape`, with the driver's function that packs a map replaced by one that prints its arguments) for eight sizes, the example's among them, from M 257, N 16, K 16 on and to both sides of the limit of 65,535: grid, fields, offsets and maps are the contract's.

**What ran before.** The kernel that quantizes the tokens, on the same stream (`csrc/quantization/w8a8/fp8/common.cu:511`). This launch does not start early: `L:61` asks for no `launch_with_pdl`.

**What the host does not establish.** The model takes all blocks of a launch as running at once (D-FAIR); here 1,280 blocks share 148 processors. No cluster waits for another, so nothing hangs on it.

**Up to what size the host itself is right.** The contract asks only that each array fit the GPU's memory and the grid its 65,535 blocks along y. The host's own arithmetic ends sooner: CUTLASS's check of the alignment multiplies two sizes as `int`s (`cutlass/detail/layout.hpp:406`, from C:435-437 and X:342-350), so it overflows from M N, M K or N K = 2^31 on, though three such arrays can fit; and vLLM cuts M to 32 bits without a check (D:210, 269), so of 2^32 + 257 rows it would launch 257. So below 2^31 for each of the three products the claim is of the call; beyond, it is of the launch as the contract describes it, whatever the host would make of it. We have seen no failure there, and did not look for one.

**Left out.** A result in fp16, a bias, vLLM's mode of batch invariance (`c3x/scaled_mm_sm100_fp8.cu:24-26`) and 256 rows or fewer: other texts. A B200, which runs this one.

**Fields that the kernel never reads**, and `Contract` does not name: the mode, the batch of one, the other shape of cluster, the types at run time, the numbers of squares, the swizzle's logarithm, and what the host knows of the GPU (zeros).

# The text

nvcc 13.2's output (CUDA 13.2.1, which builds vLLM's released wheels and images but the nightly ones for Rubin) of vLLM's own configuration of the kernel (`tu.cu`), on CUTLASS's source with `edits.patch`; comments and what the kernel does not name are cut. The target is `sm_100f`: from CUDA 13.0 on vLLM's CMake compiles this file once for the whole family, by `-gencode arch=compute_100f,code=sm_100f` (`CMakeLists.txt:626-629, 773-780`), also on a B300 itself, whose 10.3 it takes for 10.0f (`cmake/cuda_archs.cmake`); the B300 (10.3) is of that family and runs this build, and ptxas 13.2 takes the text for `sm_103a` as well.

`-fmad=false` is ours. It writes the rounding `.rn` on the kernel's 256 products, and changes nothing else in the text and not a byte of the machine code (ptxas 13.2); the form of our claims asks for it (D-UNF).

**The edits.** As shipped the kernel is not safe in the model. The first three answer to PTX's own text, the other five only to our model of it.

- `E-cluster-scope`: where a block waits for another's arrive and goes on with what that block has left, both are at cluster scope, by PTX's patterns with relaxed arrives and fences: the slot of an answer handed back to the asking block, the sums' stage handed back to the pair's first block, and the hand-shake before Tensor Memory is freed. As shipped they have scope `.cta`, and synchronize nothing (S:7099-7108). The last waits before a warp ends, of the asking warp and the loading warp, stay `.cta`: nothing follows them, and they only keep the block there until the others' arrives have landed, which is a matter of time and not of scope (`InLifetime`).
- `E-peer-load`: the two blocks of a pair load each other's operands, and the multiplying warp releases the copies before it gives a stage back. As shipped a stage's return carries the multiplies that read it, not the copies that filled it, so the next copy races with the last (S:7240-7244, 7116-7119); checked again today on a small program.
- `E-publish-init`: a fence after the last barrier's `mbarrier.init`, before other blocks may arrive on it (S:27046-27048); the shipped code has one after each barrier but the last.
- `E-tc-fence`: three `tcgen05.fence`s between Tensor Memory's instructions and other synchronization, as in PTX's patterns (S:41343-41395). PTX's order can be read to do without them; the model asks for each (D-ORD).
- `E-align1024`: `smem` is declared at 1,024 bytes, where the driver puts it anyway. A tile copy faults on a B300 where its shared side is not at a multiple of 128, and declared at 16 nothing promises that (D-TF).
- `E-clc-issue`: the asking lane releases its earlier requests before each new one, and an answer that says no sets the three coordinates to 0. PTX forbids a request after a failed answer was seen (S:30378-30379), and the model counts as one also an earlier request that the reader of the answer has not heard of. It calls any use of a register that nothing wrote an error; the shipped code reckons with the coordinates of a failed answer, then throws the result away.
- `E-no-peek`: no wait is skipped because a single query answered yes (D-Q1).
- `E-pickup-release`: the second block's last arrive before the free is a release, the first block's wait for it an acquire: so the first block outlives the second's look at the allocation's address in its shared memory.

Two parts are as shipped: the asking lane is the one that `elect.sync` names, since it names the same one each time (S:28688-28689); and the arrive by which the first block arms another's answer keeps its scope `.cta` (`kernel.ptx`, `mbarrier.arrive.expect_tx.shared::cluster`), since it has only to be counted: it hands on nothing of its thread's, and a barrier's steps are atomic whatever their scopes (S:29496-29499; D-C1). The checker finds a small program with two rounds of it clean, and a race in its twin without the fence behind the hand-back.

**What the model orders and PTX's letter does not**, as shipped. Blocks wait at `.cta` scope for what another block set going: for the answer to a request that one block of the cluster made for all (759, 1085, 1202, 1601); a pair's first block for the copies that others made into its stage (1266); a pair's second block for the commit that the first made for both (1933). PTX asks each side's scope to take in the other's thread (S:7102-7104); the model counts a signal as given in the block whose barrier it reaches. A multiply reads a stage that another block's copy filled, and a stage is filled anew by another block than the one whose multiplies read it, where PTX's rule asks for one block (S:7349-7351): the model counts such work as done in the block whose memory it reaches (D-PLACE). The 32 lanes of a warp store the same bytes of the result (2033), by PTX's letter a race (S:7116-7119), in our model none (D-SAME). The answer to a request is read behind the wait for it with no proxy fence, as in PTX's own example (S:30441-30449; D-CLCF). Two more orders are our reading: a commit's signal hands on the products that it reports (D-CR), and a barrier's setting up comes before the signal of a copy issued behind it (D-INIT). DETAILS.md names the other departures that the claim rests on. (A bare number is a line of `kernel.ptx`.)

**Three registers that nothing writes** stand in the text, each as half of a `mov.b64` (`{%r221, %r220}` and two like it): nvcc 13.2 leaves them where a value is not used. All three are behind `swizzle` = 0, in the code for another order of the squares, which no launch of the contract enters.

**Time: to be measured on this text.** These eight edits cost 2.5 to 8.7 % on a B300, nearly all of it `E-peer-load`, 3.3 % at the example's sizes, with the same output bit for bit; but that was another build: `sm_103a` by nvcc 13.3, and the scheduler's patch in an older form, which lets lane 0 ask.
