# The call

CUTLASS's FP8 matrix product (57e3cfb47a, 4.2.0) is **this kernel** as SGLang (6d3b39e41e) calls it on a B300 for a linear layer (`fp8_scaled_mm`). Its text is edited, in nine places (`edits.patch`) so that it is safe in our model, which orders a few things that PTX's letter does not (What the model orders, below), and in one number of SGLang's to make it faster (`stage.patch`; both below). The claim is of one launch, whose inputs are written before it begins.

SGLang multiplies the tokens of a step by the layer's weight so when the model is stored in FP8 (e4m3) with a scale for each output of the layer. On a B300 this kernel does it for a bf16 result, no bias, a scale for each token, `(M, 1)`, and for each output, `(1, N)`, and more than 256 tokens. (Told to, or tuned for the size, SGLang takes a Triton kernel instead: Q:3445-3447, 3577.) The example, `Real.lean`'s `real`, has the sizes of a prefill step of 4,096 tokens, its numbers synthetic, all 1, with Llama-3.1-70B (`RedHatAI/Meta-Llama-3.1-70B-Instruct-FP8-dynamic`), at the layer that makes queries, keys and values.

Files: of SGLang, `Q` = `python/sglang/srt/layers/quantization/fp8_utils.py`, `F` = `python/sglang/kernels/aot/csrc/gemm/fp8_gemm_kernel.cu`; of CUTLASS's `include/cutlass/`, `A` = `gemm/device/gemm_universal_adapter.h`, `G` = `gemm/kernel/sm100_gemm_tma_warpspecialized.hpp`, `T` = `gemm/kernel/sm100_tile_scheduler.hpp`, `P` = `gemm/kernel/tile_scheduler_params.h`, `C` = `gemm/collective/sm100_mma_warpspecialized.hpp`, `X` = `epilogue/collective/sm100_epilogue_tma_warpspecialized.hpp`.

`S:` is a line of PTX's text (`reference/ptx-isa-9.4.txt`), and a name such as D-LO a place where our model differs from PTX or chooses a reading (`Lachesis/SURFACE.md`).

| Clause of `Contract` | The call | Host line |
|---|---|---|
| `arch` | a B300; the host takes this way for every compute capability from 10.0 to 11.x, so a B200 runs the same text | F:1191-1193 |
| `block`, `cluster`, `dyn` | 256 threads: four roles of a warp and an epilogue of 128 threads; two by two blocks, with no other shape to fall back on; 214,016 bytes | G:144-146, 399-402; F:676; A:373-402 |
| `rows` | M > 256 picks this kernel; M is a 32-bit `int`. (Within 255 of 2^31 the host's own rounding up overflows and no launch comes of it; the contract does not trouble to say so) | F:604, 787-789, 816 |
| `columns`, `depth` | the op refuses a K that 16 does not divide, and a result whose rows are no multiple of 16 bytes, so 8 divides N; the layers send it only weights with both sides multiples of 16 (Q:3445), the vision-language-action model's any (`multimodal_gen/runtime/vla/pi05_int8.py:160-167`); K > 0, or `input.view(-1, K)` fails (Q:3426), and a layer has outputs | F:1140-1143, 1181 |
| `room` | each array lies in the GPU's memory: 275,040 MiB on our B300s. Without it a K just below 2^31 would overflow the kernel's `K + 127`; no such array exists | `nvidia-smi` |
| `grid` | two blocks for 256 rows, one for 128 columns, rounded up to whole clusters; turned by the scheduler's rule. The number of processors plays no part | T:589-604, 219-248; P:329-341, 1903-1919; G:266-270 |
| `halves`, `swizzle`, `order` | the scheduler's fields | P:1903-1927, 1933-1948; `fast_math.h:367-376` |
| `maps` | five maps of packed arrays; boxes and swizzles from the layouts | F:608-619; C:350-411; X:266-313 |
| `aligned` | PyTorch's allocator gives every tensor a start at a multiple of 512 bytes; the scales are tensors of floats, never empty, so never at 0 | F:1149-1172 |
| `written` | the tokens and their scales by the kernel before; the weight and its scales when the model was loaded. As many scales as rows, or columns, contiguous | Q:3496-3501, 3519; F:1149-1172 |
| `output`, `apart` | a new tensor, made for this call while the inputs are held; it may hold anything | F:1180 |

We ran this host code on the CPU (CUTLASS's `to_underlying_arguments` and `get_grid_shape`, with the driver's function that packs a map replaced by one that prints its arguments) for 17 sizes, the example's among them, from N 8 and K 16 on and to both sides of the limits of 65,535: grid, fields, offsets, maps and `dyn` are the contract's.

**A map that is none.** SGLang gives no array to add, and CUTLASS then leaves that array's map, 128 bytes of the parameter from 1,408 on, as zeros; the kernel prefetches it all the same (`kernel.ptx:53`; X:307, 428). That is allowed: a prefetch asks only for a place in the parameter, not for a map there. The contract promises no map there.

**What ran before.** The kernel that quantizes the tokens, on the same stream (in the example `per_token_quant_fp8_warp_kernel`, Q:3496); none, if they come quantized (Q:3429-3436). This launch does not start early: `F:663` asks for no `launch_with_pdl`, whose default is false (A:576).

**What the host does not establish.** The kernel takes every matrix as packed, with no gap between rows (F:611-613), and the scales as in the GPU's memory. The op checks neither (F:1132-1172): the first columns of a wider matrix, or scales on the CPU, pass, and are outside this contract. In the example all are packed and on the GPU. The model takes all blocks of a launch as running at once (D-FAIR); in the example 2,560 blocks share 148 processors. No cluster waits for another.

**Up to what size the host itself is right.** The contract asks only that each array fit the GPU's memory and the grid its 65,535 blocks along y. The host's own arithmetic ends sooner: CUTLASS's check of the alignment multiplies two sizes as `int`s (`cutlass/detail/layout.hpp`, `check_alignment`, which `can_implement` asks, F:661), so it overflows from M N, M K or N K = 2^31 on, though three such arrays can fit; and SGLang cuts M to 32 bits without a check (F:604, 788), so of 2^32 + 257 rows it would launch 257. So below 2^31 for each of the three products the claim is of the call; beyond, it is of the launch as the contract describes it, whatever the host would make of it. We have seen no failure there, and did not look for one.

**Left out.** A result in fp16, a bias, one scale for all tokens (F:829-831) and 256 rows or fewer: other texts. A B200, which runs this one.

**Bytes of the parameter that `Contract` does not name.** The kernel never reads the mode, the batch of one, the other shape of cluster, the types at run time, the numbers of squares, and what the host knows of the GPU (zeros). The swizzle's multiplier and shift (bytes 1,960 to 1,967) it reads only for a swizzled order. Bytes 1,288 and 1,304, what a scale would be if its array were missing, it does read; the second stands in for the scale of a column past the last one, and of every column where a block's rows all lie past the last; what is reckoned with it is not stored.

# The text

nvcc 13.4.1's output (CUDA 13.4 builds SGLang's released wheels) of SGLang's own configuration of the kernel (`tu.cu`), on CUTLASS's source with `edits.patch` and with `stage.patch` on SGLang's line; comments and what the kernel does not name are cut. The target is `sm_100f`: from CUDA 12.9 on SGLang's CMake compiles this file once for the whole family (`python/sglang/kernels/aot/CMakeLists.txt:193-198`); the B300 (10.3) is of that family and runs this build. The library for these GPUs is built without fast math (`:314-316`).

`-fmad=false` is ours. It writes the rounding `.rn` on the kernel's 256 products; the form of our claims asks for it (D-UNF).

**The edits.** `E-stage-128`, `stage.patch`, is SGLang's own number: `CTAShapeDefault = Shape<_256, _128, _128>` where it has 64 last (F:675), so a stage holds 128 numbers of each row and column, as in vLLM's use of the same kernel. It is no correction, and the output was the same where we compared them; it makes the kernel faster (below).

As shipped the kernel is not safe in the model. The first, the third and the fourth answer to PTX's own text, the second to an order that PTX leaves open, the other five only to our model of it. (Names such as D-ORD are the model's departures from PTX, each explained in `Lachesis/SURFACE.md`.)

- `E-cluster-scope`: where a block waits for another's arrive and goes on with what that block has left, both are at cluster scope, by PTX's patterns with relaxed arrives and fences: the slot of an answer handed back to the asking block, the sums' stage handed back to the pair's first block, and the hand-shake before Tensor Memory is freed, there with two `tcgen05.fence`s. The arrive that lets the asking warp ask again is relaxed too, being CUTLASS's one function for them all. As shipped they have scope `.cta`, and synchronize nothing (S:7099-7108). The last waits of the asking warp stay `.cta`: nothing follows them, and they only keep the block there until the others' arrives have landed, which is a matter of time and not of scope (a block may end only when nothing is still on its way to it, S:1666-1669).
- `E-listener`: every copy completes on the barrier of the block where it lands; there one thread of a warp that is idle as shipped waits for it, and tells the loading warps of the two blocks that fill this memory, and from a pair's second block also the warp in the first that multiplies for both. So a stage is loaded anew only after a wait that has heard its last landing and the multiplies that read it. As shipped only the multiplies' signal gives it back. PTX says of the multiplies' signal which operations it reports (S:45127-45135), not whether it speaks also for the copies that these had read, and a copy's own signal reports that copy alone (S:7240-7244); our model says not (D-CR), so in it the next copy races with the last. The barriers count accordingly: a stage is full after its loader's arrive and 24,576 bytes, in a pair's first block also after the other's word; it is free after two commits and two listeners. An answer about the next square is read by 928 threads instead of 800, for the listening warp follows the squares like the rest. The loading warp's arrive that begins a stage is at cluster scope, since the other block's word meets it on the same barrier. The listener's own wait acquires in full, at cluster scope, since it hands what it hears on by a release fence. The other waits at these barriers are relaxed at cluster scope, each with an acquire fence for shared memory alone behind it, whose effect PTX limits to operations on shared memory (S:27052-27054): what comes behind it, and needs it, is the loading warp's next copy or the multiplying warp's products, and these are such operations. Only the loading warp's last eight waits have no fence, since nothing follows them.
- `E-publish-init`: a fence after the last barrier's `mbarrier.init`, before other blocks may arrive on it (S:27046-27049); the shipped code has one after each barrier but the last.
- `E-px-read`: `fence.proxy.async` after each wait for the stores to have read their place in shared memory, before the epilogue writes there again (S:27078-27106). The store's four parts take turns on two places, so a place is written again while a square is still being stored.
- `E-tc-fence`: three `tcgen05.fence`s between Tensor Memory's instructions and other synchronization, as in PTX's patterns (S:41343-41395). PTX's order can be read to do without them; the model asks for each (D-ORD).
- `E-align1024`: `smem` is declared at 1,024 bytes, where the driver puts it anyway. A tile copy faults on a B300 where its shared side is not at a multiple of 128, and declared at 16 nothing promises that (D-TF).
- `E-clc-issue`: the asking lane releases its earlier requests before each new one, and an answer that says no sets the three coordinates to 0. PTX forbids a request after a failed answer was seen (S:30378-30379), and the model counts as one also an earlier request that the reader of the answer has not heard of. It calls any use of a register that nothing wrote an error; the shipped code reckons with the coordinates of a failed answer, then throws the result away.
- `E-no-peek`: no wait is skipped because a single query answered yes (D-Q1).
- `E-pickup-release`: the second block's last arrive before the free is a release, the first block's wait for it an acquire: so the first block outlives the second's part in the allocation. (PTX does not say how the second block of a pair learns of it; the model lets it read a byte in the first one's shared memory.)

The arrive by which the first block arms another's answer keeps its scope `.cta` (`mbarrier.arrive.expect_tx.shared::cluster`), since it has only to be counted: it hands on nothing of its thread's, and in the model a barrier's steps are atomic whatever their scopes (D-C1).

**What the model orders and PTX's letter does not**, as shipped. Blocks 1 to 3 wait at `.cta` scope for the answer to a request that block 0 made (702, 1023, 1147, 1539, 2297), where PTX's own example waits at cluster scope (S:30444, 7099-7104); a pair's second block waits so for the commit that the first block's warp made for both (1694); a multiply reads a stage that another block's copy filled; and a stage is filled anew by another block than the one whose multiplies read it: for both PTX's rule asks for one block (S:7349-7351). The model counts such work as done in the block whose memory it reaches (D-PLACE). And the 32 lanes of a warp store the same bytes of the result (1882), by PTX's letter a race (S:7116-7119), in our model none (D-SAME). The answer to a request is read behind the wait for it with no proxy fence, as in PTX's own example (S:30441-30449; D-CLCF). Two more orders are our reading: a commit's signal hands on the products that it reports (D-CR), and a barrier's setting up comes before the signal of a copy issued behind it (D-INIT). DETAILS.md names the other departures that the claim rests on. (A bare number is a line of `kernel.ptx`.)

**The patch** is written for CUTLASS, not for this kernel alone: the other forms of a copy, a second way to set up the barriers and one more query are changed alike and leave no trace here.

**Time.** This kernel's own time, not a served model's, on a B300 with nothing else running, against the library's build: the mean of 3 to 5 processes, with the least and the greatest.

| Load | As shipped, µs | The edits alone | The whole text |
|---|---:|---:|---:|
| 1024 × 8192 × 8192 | 65.6 | +0.3 % (0.0 to +0.5) | −5.4 % (−5.7 to −5.1) |
| 4096 × 10240 × 8192 | 281.7 | +0.4 % (+0.3 to +0.6) | −8.0 % (−8.6 to −7.2) |
| 4096 × 57344 × 8192 | 1644.7 | +0.3 % (+0.3 to +0.3) | −9.8 % (−9.9 to −9.7) |
| 1500 × 1536 × 384 | 4.8 | +3.3 % (+3.2 to +3.4) | +1.6 % (+1.3 to +1.7) |
| 1500 × 384 × 1536 | 4.9 | +2.7 % (+2.3 to +2.9) | +3.1 % (+2.9 to +3.2) |
| 300 × 2048 × 512 | 3.8 | +2.8 % (+2.5 to +2.9) | +1.8 % (+1.8 to +1.8) |
| 1024 × 2048 × 512 | 3.9 | +2.0 % (+1.9 to +2.1) | +2.8 % (+2.8 to +2.9) |
| 257 × 8 × 16 | 3.3 | +3.8 % (+3.7 to +3.9) | −2.2 % (−2.4 to −2.2) |
| 769 × 520 × 1040 | 5.3 | +3.6 % (+3.6 to +3.6) | −0.2 % (−0.3 to −0.1) |
| 5000 × 40 × 144 | 3.5 | +2.7 % (+2.7 to +2.8) | +4.5 % (+4.4 to +4.6) |
| 300 × 100000 × 16 | 30.3 | +2.8 % (+2.7 to +2.8) | +5.5 % (+5.4 to +5.5) |
| 100000 × 16 × 16 | 14.4 | +8.5 % (+8.5 to +8.5) | +12.0 % (+11.9 to +12.0) |
| 256000 × 24 × 16 | 35.0 | +10.7 % (+10.6 to +10.7) | +14.0 % (+13.9 to +14.1) |
| 300 × 2048 × 2048 | 5.5 | +1.9 % (+1.8 to +2.0) | +1.8 % (+1.7 to +1.8) |
| 1024 × 2048 × 2048 | 5.7 | +2.4 % (+2.4 to +2.5) | +3.8 % (+3.8 to +3.9) |
| 1024 × 768 × 2048 | 5.5 | +1.8 % (+1.8 to +1.8) | +1.9 % (+1.9 to +2.0) |
| 1024 × 4096 × 2048 | 9.0 | +1.2 % (+1.2 to +1.3) | −6.4 % (−6.4 to −6.4) |
| 1024 × 4096 × 4096 | 14.8 | +1.1 % (+1.1 to +1.1) | −5.0 % (−5.0 to −4.9) |
| 1024 × 14336 × 4096 | 54.2 | +0.1 % (+0.1 to +0.2) | −5.9 % (−6.6 to −5.2) |
| 8192 × 4096 × 4096 | 114.3 | +0.4 % (+0.3 to +0.4) | −8.0 % (−8.4 to −7.5) |

The edits' own cost is against SGLang's kernel with 128 numbers a stage; the whole text's is against the kernel as SGLang ships it.

