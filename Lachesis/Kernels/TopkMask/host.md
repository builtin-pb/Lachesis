# The call

FlashInfer's top-k mask `RadixTopKMaskLogitsKernel_MultiCTA` (v0.7.6.post1, f0f9df2bc4, Apache-2.0) is **this kernel** as vLLM (082951b789) calls it on a B300 before it draws the next token of each request: of a row of logits it keeps the k largest and overwrites the others with minus infinity. Its text is edited, in one place (`edits.patch`): one fence more, without which the kernel has a data race by PTX's own rules; no run on hardware has shown the race. The claim is of any number of calls, one after another on one stream, that share a buffer which the host zeroes only once. The proof is of the edited source as nvcc 13.0 compiles it, the compiler of FlashInfer's prebuilt wheel, which vLLM's image installs; the wheel's own text lacks the edit, and nothing is proved of it (Whose build, below).

**What is proved.** Every sequence of calls that `Contract` admits is safe, with no race, failed step, leak, endless loop or hang, and some run of it comes to its end (`claim`, `Claim.lean`). Every complete run leaves in each call's output the mask below, and the shared buffer as the next call needs it; and no run, stopped early or not, writes anything else in global memory (`results`, `Results.lean`; the words are defined in `Spec.lean`). Softmax, the top-p filter and the draw come after this kernel, and nothing is said of them.

**The mask.** Where a row holds no NaN, a logit is kept, bit for bit, exactly if fewer than k logits of the row are greater; every other becomes minus infinity (`Row.noNaN`). Four things belong beside it (`Row`):

- *Ties.* All logits equal to the k-th largest are kept, so more than k may be.
- *Subnormals* compare as zero. With nineteen ones, one smallest positive subnormal, zeros elsewhere and k = 20, the whole row is kept, where a comparison without that flush keeps twenty.
- *NaN.* The kernel ranks the bits, a NaN with its sign bit clear above infinity and one with it set below minus infinity. If the k-th in that order is a NaN, the whole row becomes minus infinity; else each NaN becomes minus infinity, and still counts among the k where it ranks above the k-th.
- *No top-k.* The rule for NaNs is for k below the row's length. A request that asks for no top-k has k equal to it, and its row is copied as it is, NaNs included.

**When vLLM calls it.** Only for a step in which some request asks for top-k and some for top-p, the same or another, and in which no request is greedy, has a seed of its own, or wants logprobs of the processed logits; and only where FlashInfer's sampler is on, as it is by default on a B300, and no sampling mask is asked for (M:93-95, 304-326; R:131-143). With top-k alone or top-p alone vLLM calls another kernel of FlashInfer's (O:364-385). The recorded call is a decode step of 32 requests of Qwen3-32B with the model's own defaults (temperature 0.6, k = 20, p = 0.95): 32 rows of 151,936 logits.

Files: of vLLM, `M` = `vllm/v1/worker/gpu/sample/sampler.py`, `R` = `states.py` beside it, `O` = `vllm/v1/sample/ops/topk_topp_sampler.py`; of FlashInfer, `P` = `flashinfer/sampling.py`, `T` = `include/flashinfer/topk.cuh` (lines before the patch), `B` = `flashinfer/topk.py`, `C` = `csrc/renorm.cu`. A bare number is a line of `kernel.ptx`. `S:` is a line of PTX's text (`reference/ptx-isa-9.4.txt`), and a name such as D-FAIR a place where our model differs from PTX or chooses a reading (`Lachesis/SURFACE.md`).

# What it does

A block's shared memory does not hold so long a row, so three blocks share it, a third each, and must agree on its k-th largest number. They find it one byte at a time, from the highest: each block counts how often each value of the byte occurs in its part, adds its counts to a histogram in global memory, and marks its arrival on a counter there; one thread of each block polls the counter until all three have come. Then each reads the sums and picks the same byte. After four bytes each masks its own part. The next histogram is cleared while the present one is in use, so there are three, used in turn.

Up to 49 such groups of three run at once, each with its own histograms and counter in the shared buffer, and take the rows in turn. At the end each block marks its exit, and the last of a group sets the group's part of the buffer back to zero. The next call starts from that, even with another number of rows or another length of row.

# The contract

`Launches.Admits` supplies one launch after another, disjoint allocations and arguments in range.

| Field of `Call` | The call | Host line |
|---|---|---|
| `stream`, `ordinary` | one stream, in order; a call begins when the one before has ended (no early start); outside graph capture, where each call would get a buffer of its own | T:1593; B:60-68 |
| `Contract`, `state` | a buffer of 1 MiB for each stream, zeroed when it is made and never by the host again | B:41-42, 53-68; `flashinfer/utils.py:349-366`; P:3021-3023 |
| `gpu` | a B300: 148 processors, 232,448 bytes of shared memory a block (T1552) | T:1541-1546 |
| `batch` | 1 to 1,024 rows, vLLM's default limit of running requests on such a GPU, one token each | `vllm/engine/arg_utils.py:3087-3096` |
| `width`, `chunk`, `shared` | rows of 115,180 to 172,764 logits, a multiple of 4: the lengths that the host splits in three (below). A block's part is a third, rounded up to 4; its shared memory 2,080 bytes and the part | T:42-77, 1539, 1549-1572 |
| `grid`, `block` | three blocks for each row, at most 147; 1,024 threads a block | T:1538, 1583-1593 |
| `params` | the nine arguments; the single k for all rows is 0 and not used, since k comes as an array | T:1591-1592; P:845-849 |
| `buffers`, `aligned` | k, the logits and the output, each a tensor of its own; torch aligns them to more than the 16 and 4 bytes asked | M:249-251; P:741-742 |
| `logits` | written before the call, as any numbers, NaN and infinities among them: vLLM's copy of the logits in FP32, after its logits processors, the temperatures and min-p, which may leave minus infinities | M:244-279 |
| `gathered`, `limits` | k for each row, from 1 to the row's length; vLLM puts the length for "none" or anything larger | R:73-76, 141 |

**Which lengths.** 128,256 (Llama 3), 129,280 (DeepSeek-V3) and 151,936 (Qwen3) are among the 14,397 admitted. A shorter row, down to 57,596, takes two blocks and a longer one four or more: the same text, not covered by this claim. Up to 57,592 one block does it alone, and lengths that 4 does not divide are cut otherwise: other texts.

**Between two calls.** Each call has tensors of its own, which may lie where an earlier call's lay. The kernels that fill the logits and read the output are not in the claim; it assumes that they leave the shared buffer alone, as nothing in the host gives it to them.

**What the model assumes that PTX does not state.** Every order between two accesses that the proof uses is one that PTX's text gives: a block's barrier (S:7273-7274), a mark behind a release fence that an acquiring poll reads, through the marks added in between (S:7147-7158, 7174-7186, 7247-7257), and the end of one call before the start of the next (S:7286-7296). But that a poll ends is not in PTX's text, which promises neither that the blocks of a launch run at the same time nor when a store is seen. The model takes all blocks of a launch as running at once, and a poll as seeing the last write in the end (D-FAIR). Here the three blocks of a group must be on the GPU together. An idle B300 has room, 147 blocks on 148 processors; other work on the GPU could take it, and the host asks for no guarantee. FlashInfer knows it, and refuses GPUs of at most 16 processors (T:1574-1580).

# The text

nvcc 13.0.88's output of FlashInfer's `csrc/renorm.cu` with `edits.patch`, for `sm_103a`, B300's own target; of the module the one entry is kept, with what it declares.

**The edit**, `E-last-acquire`, adds `fence.acquire.gpu` (923) after a block's exit mark (915), and changes no other line of the text. The last block to leave clears the histograms (936-938) that the two others have read (580). Its mark is a relaxed atomic, which hears what the others did before their marks only with an acquire fence behind it (S:7174-7186); a branch on what it read is no order, for causality has only program order and synchronization (S:7327-7341). So as shipped a clear and a read of the same word are a data race (S:7116-7119), whatever the numbers, at every call in which the last row that some group takes is filtered, as in the recorded one; behind a row that is only copied the group meets once more, and that orders the reads. The same shape in small is `checked` as a race, and found clean with the fence: `litmus/memory/last-block-clears-after-relaxed-atomic-races` and `last-block-clears-after-acquire-fence-clean`. On hardware a store that depends on an answer never overtook the reads before it (`hardware/index/dependencies.md`): we know of no wrong token from this.

**Time** (December 24: one shared B300, paired rounds, outputs the same byte for byte): 0.0 % at 4, 32 and 128 requests; 38.1 µs at 32. Measured on nvcc 13.3's text with the same edit, not on this one.

**The command**, with `FI` FlashInfer's source at the commit above with `edits.patch` applied, `CCCL` its pinned NVIDIA/cccl 16bd510c9b, and the headers of CUTLASS, spdlog and TVM-FFI 0.1.16 on the path:

```
cd $FI && nvcc -ptx -DPy_LIMITED_API=0x03090000 -D_GLIBCXX_USE_CXX11_ABI=1 -I$CCCL/cub -I$CCCL/libcudacxx/include -I$CCCL/thrust -isystem $TVM_FFI -isystem include -isystem csrc -isystem $CUTLASS/include -isystem $CUTLASS/tools/util/include -isystem $SPDLOG/include --expt-relaxed-constexpr --compiler-options=-fPIC -static-global-template-stub=false -DFLASHINFER_ENABLE_{FP8_E8M0,FP4_E2M1,F16,BF16,FP8_E4M3,FP8_E5M2} -arch=sm_103a -std=c++17 -use_fast_math -Xfatbin=-compress-all --compress-mode=size -DNDEBUG -O3 csrc/renorm.cu -o module.ptx
```

**Whose build.** vLLM's image does not compile this kernel: `docker/Dockerfile:942` runs `flashinfer download-kernels`, which takes the newest prebuilt wheel not above PyTorch's CUDA, 13.2 there (`flashinfer/__main__.py:121-137`): `cu130`. The wheel has this kernel's module, `sampling` (`flashinfer/aot.py:1189`, `flashinfer/jit/sampling.py:21-29`), for this target (`ci/cuda-versions.json:57-79`), and FlashInfer loads it before it would compile anything (`flashinfer/jit/core.py:580-614`). It is built in PyTorch's builder image for CUDA 13.0 (`.github/workflows/release-build.yml:229-252`), which names no patch version; 13.0.88 is ours. This is read from the sources; the wheel itself was not opened. Only without a matching wheel does the nvcc of the machine compile, 13.2 in vLLM's image. The same edited source has 825 instructions by 13.0.88, 815 by 13.2.78 and 813 by 13.3.73, with the same barriers, fences, atomics, polls and shuffles in the same order; the proof is of the first.
