# The call

FlashInfer's top-k mask `RadixTopKMaskLogitsKernel_MultiCTA` (v0.7.6.post1, f0f9df2bc4, Apache-2.0) is **this kernel** as vLLM (082951b789) calls it on a B300 before it draws the next token of each request: of a row of logits it keeps the k largest and overwrites the others with minus infinity. Its text is edited, in one place (`edits.patch`): one fence more, without which the kernel has a data race by PTX's own rules; no run on hardware has shown the race. The claim is of any number of calls, one after another on one stream, that share a buffer which the host zeroes only once. The proof covers the PTX that nvcc 13.0.88 emits with FlashInfer PR 10860's fence. The vLLM wheel's machine code for this entry matches the unedited build byte for byte. All three wheels inspected lack the fence (Whose build, below).

**What is proved.** Every nonempty sequence of calls satisfying `Launches.Admits` and `Contract` is safe, with no race, failed step, leak, endless loop or hang, and some run of it comes to its end (`claim`, `Claim.lean`). Every complete run leaves in each call's output the mask below, and the shared buffer as the next call needs it; and no run, stopped early or not, writes anything else in global memory (`results`, `Results.lean`; the words are defined in `Spec.lean`). Softmax, the top-p filter and the draw come after this kernel, and nothing is said of them.

**The mask.** Where a row holds no NaN, a logit is kept, bit for bit, exactly if fewer than k logits of the row are greater; every other becomes minus infinity (`Row.noNaN`). Four things belong beside it (`Row`):

- *Ties.* All logits equal to the k-th largest are kept, so more than k may be.
- *Subnormals* compare as zero. With nineteen ones, one smallest positive subnormal, zeros elsewhere and k = 20, the whole row is kept, where a comparison without that flush keeps twenty.
- *NaN.* The kernel ranks the bits, a NaN with its sign bit clear above infinity and one with it set below minus infinity. If the k-th in that order is a NaN, the whole row becomes minus infinity; else each NaN becomes minus infinity, and still counts among the k where it ranks above the k-th.
- *No top-k.* The rule for NaNs is for k below the row's length. A request that asks for no top-k has k equal to it, and its row is copied as it is, NaNs included.

**When vLLM calls it.** Only for a step in which some request asks for top-k and some for top-p, the same or another, and in which no request is greedy, has a seed of its own, or wants logprobs of the processed logits; and only where FlashInfer's sampler is on, as it is by default on a B300, and no sampling mask is asked for (M:93-95, 304-326; R:131-143). In O:381–383 vLLM passes k as a tensor and omits `top_k_max`. That rules out FlashInfer's compact top-k path, even for a batch of small k (P:2162–2185, 2269–2282, 2496–2512). With top-k alone or top-p alone vLLM calls another kernel of FlashInfer's (O:364-385). The recorded call is a decode step of 32 requests of Qwen3-32B with the model's own defaults (temperature 0.6, k = 20, p = 0.95): 32 rows of 151,936 logits.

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

**Which lengths.** 128,256 (Llama 3), 129,280 (DeepSeek-V3) and 151,936 (Qwen3) are among the 14,397 admitted. The host first tries (232,448 − 2,080) / 4 = 57,592 words per block. The multi-block entry's 16 static shared bytes reduce that to 57,588 on retry (T:51–75). A shorter row, down to 57,596, takes two blocks and a longer one four or more: the same text, not covered by this claim. Up to 57,592 one block does it alone, and lengths that 4 does not divide are cut otherwise: other texts.

**Between two calls.** Each call has tensors of its own, which may lie where an earlier call's lay. The kernels that fill the logits and read the output are not in the claim; it assumes that they leave the shared buffer alone, as nothing in the host gives it to them.

**What the model assumes that PTX does not state.** Every order between two accesses that the proof uses is one that PTX's text gives: a block's barrier (S:7273-7274), a mark behind a release fence that an acquiring poll reads, through the marks added in between (S:7147-7158, 7174-7186, 7247-7257), and the end of one call before the start of the next (S:7286-7296). But that a poll ends is not in PTX's text, which promises neither that the blocks of a launch run at the same time nor when a store is seen. The model takes all blocks of a launch as running at once, and a poll as seeing the last write in the end (D-FAIR). Here the three blocks of a group must be on the GPU together. An idle B300 has room, 147 blocks on 148 processors; other work on the GPU could take it, and the host asks for no guarantee. FlashInfer knows it, and refuses GPUs of at most 16 processors (T:1574-1580).

# The text

nvcc 13.0.88's output of FlashInfer's `csrc/renorm.cu` with `edits.patch`, for `sm_103a`, B300's own target; of the module the one entry is kept, with what it declares.

**The edit** in [FlashInfer PR 10860](https://github.com/flashinfer-ai/flashinfer/pull/10860) adds `fence.acq_rel.gpu` for `__CUDA_ARCH__ >= 700` and `__threadfence()` otherwise. Only the first branch enters this text. The proof is of this first form of the pull request, which has since changed to let the exit mark's atomic acquire instead of the fence, and was still open on December 28, 2026. Line 923 follows the leader's exit mark (915) and flag store (921), before the block barrier (927). The last block to leave clears the histograms (936-938) that the two others have read (580). Its mark is a relaxed atomic, which hears what the others did before their marks only with an acquire fence behind it (S:7174-7186); a branch on what it read is no order, for causality has only program order and synchronization (S:7327-7341). So as shipped a clear and a read of the same word are a data race (S:7116-7119), whatever the numbers, at every call in which the last row that some group takes is filtered, as in the recorded one; behind a row that is only copied the group meets once more, and that orders the reads. The same shape in small is `checked` as a race, and found clean with the fence: `litmus/memory/last-block-clears-after-relaxed-atomic-races` and `last-block-clears-after-acquire-fence-clean`. On hardware a store that depends on an answer never overtook the reads before it (`hardware/index/dependencies.md`): we know of no wrong token from this.

**The earlier edit** (`E-last-acquire`, `production patch`) gave `fence.acquire.gpu` here. Rebuilding both with the command below changes only line 923 of `kernel.ptx`. The same proof builds with either file. `exitFence` in `Text.lean` takes the actual instruction at decoded position 768. `History.add_acquire` checks its acquire side. Both fences now have the same opcode, so `History.counter_exit_sync` distinguishes the events by order. If the fence before an earlier increment were also the one after the winner, the winner would precede that increment in program order, contradicting coherence. No release effect of the new fence is needed.

**Time.** This kernel's own time, not a served model's, on a B300 with nothing else running, against the library's build: the mean of 5 processes, with the least and the greatest.

| Load | As shipped, µs | With the edits |
|---|---:|---:|
| 8 rows of 151936 | 36.2 | +1.1 % (+1.0 to +1.1) |
| 32 rows of 151936 | 36.7 | +1.1 % (+1.1 to +1.1) |
| 128 rows of 129280 | 107.7 | +0.4 % (+0.4 to +0.4) |

Every word equalled the exact mask in [our runs](../../../hardware/b300-2026-12-27/timing-proved-kernels/README.md), in both texts.

**The command**, with `FI` FlashInfer's source at the commit above with `edits.patch` applied, `CCCL` its pinned NVIDIA/cccl 16bd510c9b, and the headers of CUTLASS, spdlog and TVM-FFI 0.1.16 on the path:

```
cd $FI && nvcc -ptx -DPy_LIMITED_API=0x03090000 -D_GLIBCXX_USE_CXX11_ABI=1 -I$CCCL/cub -I$CCCL/libcudacxx/include -I$CCCL/thrust -isystem $TVM_FFI -isystem include -isystem csrc -isystem $CUTLASS/include -isystem $CUTLASS/tools/util/include -isystem $SPDLOG/include --expt-relaxed-constexpr --compiler-options=-fPIC -static-global-template-stub=false -DFLASHINFER_ENABLE_{FP8_E8M0,FP4_E2M1,F16,BF16,FP8_E4M3,FP8_E5M2} -arch=sm_103a -std=c++17 -use_fast_math -Xfatbin=-compress-all --compress-mode=size -DNDEBUG -O3 csrc/renorm.cu -o module.ptx
```

# Whose build

**vLLM** at 082951b789 pins FlashInfer 0.7.6.post1 (`requirements/cuda.txt:13`). Its default image installs PyTorch for CUDA 13.2 and runs `flashinfer download-kernels` (`docker/Dockerfile:25,929–942`). FlashInfer selects the highest supported minor at most 13.2 within major 13, hence `cu130` (`flashinfer/__main__.py:105–137,396–423`).

**SGLang** at fea781baba pins FlashInfer 0.7.8 (00fe7abc3b). Its Python install requires `flashinfer_python[cu13]`, which brings no sampling cache (`python/pyproject.toml:41`, FlashInfer `pyproject.toml:33` and `requirements.txt`). The release workflow sets CUDA 13.4.1 and enables that cache (`.github/workflows/_docker-build-and-publish.yml:173–175`, `docker/Dockerfile:30–31,324–337,449–450`). The earlier SGLang pin 6d3b39e41e in [Sampler](../Sampler/host.md) uses 0.7.7 and the same index. SGLang's joint draw calls `top_k_top_p_sampling_from_probs` (`python/sglang/srt/layers/sampler.py:462–467` at fea781baba). Having the mask entry in the same library does not show that this draw launches it.

**Which file.** On Linux x86-64, the cache shim pulls providers for all its architectures (`flashinfer-jit-cache/build_backend.py:46–62`). On a B300 the exact target is `sm103a` (`flashinfer/compilation_context.py:81–110`, `ci/cuda-versions.json`). The provider below supplies `flashinfer_jit_cache/providers/sm103a/jit_cache/sampling/sampling.so` under the wheel's `.data/purelib/`. The module includes `renorm.cu` (`flashinfer/jit/sampling.py:21–29`, `flashinfer/aot.py:1189` at f0f9df2bc4). FlashInfer tries a bundled file first, ranks compatible providers for each target and can fall back to local compilation on a miss or failed load (`flashinfer/jit/env.py:351–385`, `flashinfer/jit/core.py:580–614`).

| Index | Provider wheel | SHA-256 checked at fetch |
|---|---|---|
| [cu130](https://flashinfer.ai/whl/cu130/flashinfer-jit-cache-sm103a/) | `flashinfer_jit_cache_sm103a-0.7.6.post1+cu130-cp39-abi3-manylinux_2_28_x86_64.whl` | `232d2daafd71e4cd232291e878377732c4e75d7056d2fcb1fe0e39fb23839c87` |
| [cu134](https://flashinfer.ai/whl/cu134/flashinfer-jit-cache-sm103a/) | `flashinfer_jit_cache_sm103a-0.7.8+cu134-cp39-abi3-manylinux_2_28_x86_64.whl` | `879a17c516ccf0acec09e45dc5166619845bdc62397f160879f258092a0510e5` |
| [cu134](https://flashinfer.ai/whl/cu134/flashinfer-jit-cache-sm103a/) | `flashinfer_jit_cache_sm103a-0.7.7+cu134-cp39-abi3-manylinux_2_28_x86_64.whl` | `f1d552a6905ba2d9e21a7f8918e5c2174a8ddb7ffc6edd1943a3e89b389c92e2` |

## What is inside

Static inspection of each `sampling.so` found three compressed 64-bit Linux cubins, all `sm_103a`, and **no PTX image**. Only `sampling.2.sm_103a.cubin` contains the exact symbol of `kernel.ptx` (FP32, integer k, 1,024 threads, vector width four, single-CTA flag false). In all three cubins the NVIDIA tool note names `ptxas -arch sm_103a -m 64`. It gives **13.0.88** (36424714_0) for cu130 and **13.4.92** (38855100_0) for both cu134 wheels. The notes identify the assembler. The host objects agree, with `strings -a sampling.so` showing `Cuda compilation tools, release 13.0, V.88` or `Cuda compilation tools, release 13.4, V.92`. An exact rebuild with the corresponding nvcc supports that frontend version but cannot uniquely identify it or recover the wheel builder's PTX. The CUDA version of the consuming image alone would give neither patch number.

We used `cuobjdump -elf`, `cuobjdump -sass` and `nvdisasm -hex` to compare the full `.text` of this symbol including control bits and padding. Its SASS relocation table is empty. With each wheel's toolchain, a direct build of the unedited `renorm.cu` reproduces all the bytes, as well as the entry's `.nv.info`, `.nv.constant0` and `.nv.shared` dumps. As a control, all 90 SASS sections of each unedited `renorm.cu` rebuild match the corresponding wheel. The complete `cuobjdump -elf` and `nvdisasm -hex` dumps differ only in internal names. In `319d9cbd_9_renorm_cu_6a051437`, the first eight digits become `4b21b7e1` locally for 13.0 and `51a0f523` for 13.4. This check concerns what the tools expose. It does not establish identity of the entire binary.

The command above with `-cubin --keep` and `-gencode=arch=compute_103a,code=sm_103a` in place of `-ptx` and `-arch=sm_103a` retained the same module PTX. Assembling just the extracted entry gives the same code. The parameter bank symbol index changes from `0x17a` in the module to `0xb` alone, naming the same constant bank. For the multi-block entry `ptxas -v` reports 56 registers, one barrier and 16 static shared bytes. The 1,040 bytes in `cuobjdump -res-usage` include the 1,024-byte reserved prefix (see [shared layout](../../../hardware/index/tcgen05-descriptors.md)). The single-block specialization uses no static shared bytes.

| Entry | ptxas | Bytes | SHA-256 of entry code |
|---|---|---:|---|
| vLLM wheel or unedited 13.0.88 build | 13.0.88 | 18,944 | `423780577eb0307c9f82e44bc5a4cc4a82f719d3d6567a7b7cadfabe21d5b66a` |
| Proved `kernel.ptx` | 13.0.88 | 18,944 | `953d1f463b371ec67f7b84445eed3b4f99e924b0c14f589c8665abf91699ba21` |
| Either SGLang wheel or unedited 13.4.92 build | 13.4.92 | 19,840 | `2c49b5fbbb6418708c33ed3006c583567256f94aa3049acf9c2474c977e9cf5d` |
| PR source rebuilt with nvcc 13.4.92 | 13.4.92 | 19,840 | `6851658f07dd7b549619115af8346982af3adaaebb5733527a8188a21a6371cb` |
| Proved `kernel.ptx` | 13.4.92 | 19,456 | `932ab4ff50d18bdce62bfbaf5939bd8f6ffa725853635c72fd0418f4ae09244b` |
| Unedited 13.0.88 PTX | 13.4.92 | 19,456 | `00bdd435a0a0b74e7cdf0b1b498a1acbe3d84b03f2315e100228458d67b40509` |

## Every code difference

**Holding the compiler fixed.** In each column below, compare the installed code with the build of the same source plus the PR fence. Only the 13.0.88 column reaches the proved PTX. Offsets are hexadecimal bytes from the start of the entry.

| Change | 13.0.88 | 13.4.92 |
|---|---|---|
| `BSSY.RECONVERGENT B0` at PC, target before → after | 4670, 4790 → 47d0 | 4a30, 4b40 → 4b80 |
| `@P1 BRA` at PC, target before → after | 4680, 4780 → 47c0 | 4a40, 4b20 → 4b60 |
| Flag store `STS`, high 64 bits only | 4770, `0001e80008000806` → `0001e20008000806` | 4b10, `0005e80008000805` → `0005e20008000805` |
| Insert `MEMBAR.ALL.GPU`, `ERRBAR`, `CGAERRBAR`, `CCTL.IVALL` | 4780–47b0 | 4b20–4b50 |
| Remaining code shifts by 0x40 through the terminal branch to itself | 4780–4900 → 47c0–4940 | 4b20–4cb0 → 4b60–4cf0 |
| Trailing NOPs | 15 → 11 | 12 → 8 |

After that alignment all other words agree, including the relative branch to itself. The three exit offsets in the entry metadata advance by the same 64 bytes. In the earlier 13.0.88 acquire build only `CCTL.IVALL` appears at the insertion site.

**Assembling the proved PTX with SGLang's assembler.** The SGLang wheels differ from what 13.4.92 makes of our text, even with the mend removed. Rebuilding f0f9df2bc4 and 00fe7abc3b under nvcc 13.4.92 gives identical entry PTX across those source pins both before and after the edit. The unedited build reproduces both wheels. At each nvcc version the edit adds only the inline fence and its delimiters to the entry PTX. With ptxas 13.4.92 the comparison to `kernel.ptx`, with or without its mend, differs at 1,205 of the 1,216 common offsets (seven have identical printed instructions but different bits). The wheels have 24 additional slots. The differences include register allocation, signed versus unsigned predicates, arithmetic, scheduling, branches and reconvergence, an extra `WARPSYNC.ALL` and padding. In the entry metadata the wheel's warp-wide and cooperative-group offsets exceed those of the assembled `kernel.ptx` by 0x190 and the three exit offsets by 0x150. Switching the assembler alone does not bridge this gap.

**Reproduce the comparison.** Use a fresh directory with the extracted `sampling.so` as data. Set `PTXAS` to the assembler named in the note. Use CUDA 13.4.92's binary tools. Select the symbol from this folder's `kernel.ptx` and set `INPUT` to that file, the full `module.ptx`, or the unedited build. The last command lists every differing PC, opcode, operand and pair of encoding words, including control-only changes. For a byte check, `cuobjdump -xtext "$entry"` on each cubin in separate directories gives the entry bytes to compare.

```sh
entry=$(sed -n 's/^\.visible \.entry \([^(]*\)(.*/\1/p' kernel.ptx)
cuobjdump -all -lelf sampling.so
cuobjdump -all -lptx sampling.so
cuobjdump -xelf all sampling.so
cuobjdump -elf sampling.2.sm_103a.cubin | grep 'Tool '
"$PTXAS" -arch=sm_103a -m64 "$INPUT" -o rebuilt.cubin
for obj in sampling.2.sm_103a rebuilt; do
  cuobjdump -sass -fun "$entry" "$obj.cubin" |
    awk '/\/\*[0-9a-f]+\*\// {low=$0; getline; print low, $2}' > "$obj.words"
  test -s "$obj.words" || exit 1
done
diff -U0 -w sampling.2.sm_103a.words rebuilt.words
```

# From a future wheel to the proof

A merge of 10860 closes the source edit only. To make a claim about a particular installed call, keep evidence at each step.

1. **Which release reached this machine?** Pin the consumer image by digest or retain the installer report, including Python, Torch CUDA, host architecture, FlashInfer, shim and provider versions. Check the signed release provenance against the merged commit and submodule pins. Verify the wheel hash and installed member against the release. A current index listing alone says nothing about an older install.
2. **Which kernel actually ran?** On a trusted deployment, trace the resolved library, CUDA image and kernel symbol for the call, with its device and driver. Check the loaded code against the provider member. Account for a bundled module, local cache, JIT, another provider or a different sampling path. A B300 and an installed wheel alone do not select this entry.
3. **Which PTX made those bytes?** Retain the producer's full PTX, build log, tool binaries and options. Rebuild independently. Compare the exact entry and declarations with `kernel.ptx`, then assemble them and compare all code words, relocations, constants, parameter layout, shared layout and resource requirements against the selected image. If the PTX differs, prove the new text or establish equivalence. A coincident machine-code match cannot reconstruct the compiler input.
4. **What did Lean check?** Pin this repository and toolchain, rebuild `Kernels.TopkMask.Claim` and `Kernels.TopkMask.Results` with the identified file, and inspect both statements and axiom lists. Check that `decode_kernel` consumed the same bytes. The PR text here has SHA-256 `adb414d5d789c487a9526d95499c7666ad4c8b49493734d28948ca3235c86e0a`.
5. **Does the launch qualify?** Check every clause of `Launches.Admits` and `Contract` at the call boundary, including the three-block split, written k and logits, alignment, disjoint lifetimes, one-time zeroing and stream order. Compare a launch trace for a particular run. Cover all calls by host proof or enforced checks. Establish concurrent residency for each waiting group and eventual visibility for D-FAIR, or keep progress conditional.
6. **Does the machine implement the model?** Review the applicable [model departures](../../SURFACE.md). Closing the remaining trust gap would require a refinement argument from the loaded instructions and the driver's behavior on this GPU to the PTX semantics used by Lean, including synchronization, floating point and progress. Disassembly, litmus tests and output checks can find discrepancies but cannot prove that refinement. The result ends at the mask and reusable state. The later sampling steps need their own claims.
