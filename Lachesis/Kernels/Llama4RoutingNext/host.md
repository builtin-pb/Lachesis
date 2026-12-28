# The call

FlashInfer's routing kernel `routingIndicesOffsetsKernel` (main of December 23, 2026, 7a651a1fef) is **this kernel** as `flashinfer.fused_moe.trtllm_bf16_moe` launches it for a mixture-of-experts layer of Llama 4 in BF16 on a B200. Its text is edited, in one place (`E-bound-store.patch`, below), so that it is safe in our model. The claim is of one launch, whose inputs are written before it begins. **The text is nvcc 13.3's, and who installs a prebuilt wheel of FlashInfer runs another build**, made from the shipped source, without the edit, by CUDA 12.9, 13.0, 13.4 or 13.5; nothing is proved of those texts (below, Whose build).

Llama-4-Scout-17B-16E-Instruct in BF16 gives the call `num_experts` 16, `top_k` 1, all 16 experts on the GPU, routing `Llama4` and logits in BF16. A batch of more than 256 rows takes the way of three launches on one stream: `routingIndicesHistogramScoresKernel`, `routingIndicesHistogramKernel`, then this one.

The batch's rows are counted by the host. The caller may also pass `num_active_tokens`, one number on the device: only so many leading rows hold tokens. It is for a CUDA graph captured once over a buffer of fixed size, whose live rows change from step to step. Without it (`None`, the default) every row holds a token; vLLM's call (082951b789, `trtllm_bf16_moe.py:342-362`) passes none.

Files: `L` = `csrc/fused_moe/trtllm_backend/trtllm_fused_moe_routing_llama4.cu`, `R` = `.../trtllm_fused_moe_routing_runner.cu`, `K` = `csrc/trtllm_fused_moe_kernel_launcher.cu`, `B` = `csrc/trtllm_fused_moe_routing_binding.cu`, `H` = `include/flashinfer/trtllm/fused_moe/RoutingKernel.h`, `C` = `RoutingKernel.cuh` beside it, `D` = `RoutingDevKernel.h` beside it, `U` = `runner.h` beside it, `P` = `flashinfer/fused_moe/core.py`.

`S:` is a line of PTX's text (`reference/ptx-isa-9.4.txt`), and a name such as D-LO a place where our model differs from PTX or chooses a reading (`Lachesis/SURFACE.md`).

| Clause of `Contract` | The call | Host line |
|---|---|---|
| `grid`, `block` | 8 blocks of 128 threads: one for 1,024 rows, at most 1,024 (then each takes several tiles of rows). The host cannot know the count, so the grid is the rows' | L:583, 587, 590, 594-595, 615-617; C:48 |
| `cluster`, `maps` | none: only stream serialization and cooperative launch are set, and no map is passed | D:39-45 |
| `tokens_` | 8192 rows; up to 256 go to the warp or the cluster kernel, whatever the count says | L:32, 555-563, 572-582 |
| `experts_` | 16; at most 128 | L:548-550 |
| `locals_` | 0 and 16; under expert parallelism `rank * local` and `local` | K:1659-1663; R:308, 310 |
| `stride`, `each` | 0; 1 | R:309; R:275, L:545 |
| `tile_` | 64, logarithm 6, flag 1 without a tuned choice; else 8 to 128. The routing binding takes any power of two, 1 among them. NVFP4 and the staged BF16 entry may choose 192, for which the runner gives the logarithm -1, so no flag. The runner takes any size | K:1195-1225, 2066, 3493, 5440-5458; B:84; R:36-47, 306-307; H:195 |
| `places_` | 9,152 places in 143 tiles, reckoned as `int32_t`, so fewer than 2^31. For a tile of a power of two that is the clause. For another it asks for one tile less: only the fused and staged entries pass such a tile, with the hidden states of every row. The places exceed the rows by at most a tile for each expert, and no GPU holds the hidden states of nearly 2^31 rows | U:113-146; K:1701-1703, 1553, 3492 |
| `ids` | null: the logits are given, so no ids are | L:530-543; K:1530-1533; R:301 |
| `fill` | off: the routing data's default. Only `moe_sort` sets it, for another kernel | H:138; `csrc/moe_utils_binding.cu:395` |
| `given` | the count is null or the caller's tensor. `indexAt` is null, as there is no bias; the binding leaves it out too. `H` calls the three maps optional | K:984-997, 6096-6097, 6133; R:303; K:1715-1718; B:180; H:61-72 |
| `arrays`, `apart` | each its own tensor, or its own 256-byte aligned piece of one buffer. The host makes `counts` 512 words and `tokenAt` one longer: the contract speaks of what is used. The count is the caller's own tensor of one `int32` | K:1330-1361, 1694-1738; K:990-991 |
| `live` | the caller's duty: the count is written before this launch begins (below) | P:5916-5926 |
| `packed` | the first launch writes the best expert and its score for each active token, and nothing in the other rows | L:465-492; layout H:33-36 |
| `counts` | the first launch zeroes `2 * experts` words; the second adds each local expert's active tokens to the first half. (It reads the ids only where the weights have a place, which the host always gives.) | L:451-454; C:698, 708-757; K:2142-2156; B:182 |

**Which number the count is.** The host checks, in Python and again in C++, that the count is one `int32` on the device of the hidden states (`P:5711-5725`, `K:984-997`). It never reads the number (`K:981-983`), so it checks neither that it is at least zero nor that it is at most the batch's rows. All three kernels read it themselves and clamp it alike (`routingActiveTokenCount`, `H:229-239`): below zero counts as zero, above the rows as all rows. So `Contract` leaves the word free, and `active` is that clamp.

**What the host does not check about the count.** That its word has been written, that it stays the same while the three launches run, and that it lies in none of the arrays above. A caller who gives a count gives these: the docstring calls it the number of leading rows that hold tokens. The contract asks for the first and the third. The second, that the launches before saw the same number, it takes as given: `counts` and `packed` agree with the count when this launch begins. **The kernel reads the count by `ld.global.nc`** (`kernel.ptx:34`), which PTX's memory model leaves out (S:6802-6803), so its wait for the launch before does not order this load after a write there (D-NC): the caller must have the count written, and to be seen, before this launch begins, and not by the launch just ahead on the stream.

**What waits.** With `mUsePdl` (vLLM leaves it to FlashInfer, whose default is on: `P:5746`), this launch may start once the second one runs its trigger, and the kernel waits for its end first (C:789-794), before it reads the count (C:796-797); the second waits so for the first. So the arrays hold what `packed` and `counts` say when this kernel first reads. The claim is about the launch alone, where the wait has nothing to wait for; the flag is free. Each thread lets the next launch start after its own last write (C:1034-1039); a block's first such word counts for the block (S:28635-28653), so other threads of it may still be writing.

**What the arrays held before.** The outputs are new tensors: anything. Only the count, the active rows of `packed` and the first `2 * experts` words of `counts` hold values.

**The struct.** `H:149-227, 366-385`: 200 bytes. Fields that the contract does not name (weights, scores, shared experts, replay, `mUseContiguousRouteWindows`, `mPtrNumTokensPerExpert`, `mExpandedIdxPadding`) are not read, or their value is used only where `fill` is on. The contract does not name the dynamic shared memory either (the host gives none, L:618), nor the GPU's architecture, its elected lanes and its cache policies: the claim is for any that a launch of this text can have (`KLaunch.Admits`).

**What the claim is not about.** It begins where this launch begins: from packed ids and counts of this GPU's experts that agree with each other. That the two launches before make such ids and counts from the logits, and that the multiplies after it use the maps rightly, it does not say. A token whose expert is another GPU's gets no place.

# The text

nvcc 13.3's output of the kernel by the command below, with one edit, `E-bound-store.patch` here. Places and tiles are found from loaded counts and from atomics' answers, and nothing bounded them; our model lets a store at a loaded place supply that very load, by way of other threads (D-NTA), so the shipped text is not safe in it. The edited kernel reckons the arrays' lengths from its own parameters, as the host does (U:113-146) and from the host's rows, not from the count. It stores no tile beyond them, a tile's padding begins no earlier than the tile, and a place past the last one is held to the last. In a run where the counts are the host's this changes nothing, but at the end of the range: with one expert, tiles of one place and nearly 2^31 tokens the shipped loop over an expert's tiles, whose count is signed (C:869), would step past 2^31, and here, unsigned, it ends.

The patch also makes the kernel cheaper: it reckons the tiles by a shift where the tile is a power of two, and leaves out the division of a token's number by `top_k`, which this instance of the template fixes at 1, as the host checks (L:545).

**The command**, with nvcc 13.3.73, `FI` the source of FlashInfer at the commit above with `E-bound-store.patch` applied, `CU` CUTLASS 0383f97e16's `include`, and spdlog's `include` and FlashInfer's downloaded `trtllm-gen` headers on the path:

```
nvcc -ptx -std=c++17 -use_fast_math -DFLASHINFER_ENABLE_{F16,BF16,FP8_E4M3,FP8_E5M2,FP8_E8M0,FP4_E2M1} -DNDEBUG -O3 -DTLLM_GEN_EXPORT_INTERFACE -DTLLM_GEN_EXPORT_FLASHINFER -DTLLM_ENABLE_CUDA -DENABLE_{BF16,FP8,FP4} -DCUTLASS_ENABLE_GDC_FOR_SM100=1 -arch=sm_100a --expt-relaxed-constexpr -I $FI/include -I $FI/csrc/nv_internal -I $FI/csrc/nv_internal/include -I $CU -I $SPDLOG -I $TRTLLM_GEN -o module.ptx tu.cu
```

`tu.cu` includes the kernel's header and names its instance; of the module the one entry is kept, with what it declares. `sm_100a` runs on a B200; a B300 takes another text.

**Whose build.** The text is nvcc 13.3.73's. A prebuilt wheel of FlashInfer, where one is installed, is loaded before anything is compiled, and this kernel's module is in it (`fused_moe_trtllm_sm100`, `flashinfer/aot.py:1150`); its CUDA is 12.9.0, 13.0.1, 13.4.1 or 13.5.0 (`ci/cuda-versions.json`). Without one the nvcc of the machine compiles. This is read from the sources; no wheel was opened. The same source with the same edit, compiled by each (statements of the kernel; barriers, shuffles, atomics and fences are the same in the same order in all four, and our front end reads them all):

| nvcc | statements | against this text |
|---|---:|---|
| 13.3.73 | 2,919 | the same but for names |
| 13.0.88 | 2,924 | 24 branches fewer, conditions joined in their place; parameters loaded in other groups, moves more, integers typed `.u32` for `.b32` |
| 13.2.78 | 2,893 | 24 branches fewer, conditions joined in their place |
| 13.4.59 | 2,904 | the same, and a token's half word loaded wide, which takes 24 conversions fewer |

**Time.** This kernel's own time, not a served model's, on a B300 with nothing else running, against the library's build: the mean of 3 to 5 processes, with the least and the greatest.

| Load | As shipped, µs | The edits alone | The whole text |
|---|---:|---:|---:|
| 1000 tokens | 5.7 | −2.1 % (−2.1 to −2.1) | −12.7 % (−12.8 to −12.7) |
| 8192 tokens | 4.8 | +1.7 % (+1.7 to +1.8) | −12.4 % (−12.5 to −12.2) |
| 2097152 tokens | 15.6 | −0.9 % (−1.0 to −0.8) | −4.1 % (−4.4 to −3.6) |

**The gain is not the bound's.** It comes from leaving out the division by `top_k`, which is always 1 here; the shipped source can have it alone, by one line. The edits' own cost is against a shipped kernel without that division.


