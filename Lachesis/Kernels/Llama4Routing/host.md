# The call

FlashInfer's routing kernel `routingIndicesOffsetsKernel` (v0.7.6.post1, f0f9df2bc4) is **this kernel** as vLLM (082951b789) calls it for a mixture-of-experts layer of Llama 4 in BF16 on a B200. Its text is edited, in one place (`E-bound-store.patch`, below), so that it is safe in our model. The claim is of one launch, whose inputs are written before it begins. **The text is by nvcc 13.0.88, the compiler of CUDA 13.0.1, with which FlashInfer's prebuilt wheel in vLLM's image is made**; the wheel is made from the shipped source, without the edit, and nothing is proved of its text (below, Whose build).

vLLM serves Llama-4-Scout-17B-16E-Instruct in BF16. A prefill step of 8,192 tokens reaches FlashInfer as `flashinfer.fused_moe.trtllm_bf16_moe` (vLLM `vllm/model_executor/layers/fused_moe/experts/trtllm_bf16_moe.py:342-362`): `num_experts` 16, `top_k` 1, all 16 experts on the GPU, routing `Llama4`. More than 256 tokens take the way of three launches on one stream: `routingIndicesHistogramScoresKernel`, `routingIndicesHistogramKernel`, then this one. (Ids that are already given take another way, L:523-532.)

Files: `L` = `csrc/fused_moe/trtllm_backend/trtllm_fused_moe_routing_llama4.cu`, `R` = `.../trtllm_fused_moe_routing_runner.cu`, `K` = `csrc/trtllm_fused_moe_kernel_launcher.cu`, `H` = `include/flashinfer/trtllm/fused_moe/RoutingKernel.h`, `C` = `RoutingKernel.cuh` beside it, `D` = `RoutingDevKernel.h` beside it, `U` = `runner.h` beside it.

`S:` is a line of PTX's text (`reference/ptx-isa-9.4.txt`), and a name such as D-LO a place where our model differs from PTX or chooses a reading (`Lachesis/SURFACE.md`).

| Clause of `Contract` | The call | Host line |
|---|---|---|
| `grid`, `block` | 8 blocks of 128 threads: one for 1,024 tokens, at most 1,024 (then each takes several tiles of tokens) | L:561, 577-585, 605-609; C:48 |
| `cluster`, `maps` | none: only stream serialization and cooperative launch are set, and no map is passed | D:39-45 |
| `tokens_` | 8192; up to 256 tokens go to the kernels of one warp or one cluster | L:32, 37, 548-572 |
| `experts_` | 16; at most 128 | L:541-543 |
| `locals_` | 0 and 16; under expert parallelism `rank * local` and `local` | K:1622-1626; R:254, 256; vLLM `trtllm_bf16_moe.py:353-354` |
| `stride`, `each` | 0; 1 | R:255; R:222, L:538 |
| `tile_` | 64, logarithm 6, flag 1 without a tuned choice; else 8 to 128. With NVFP4 weights 192 or 256: 192 for 8,192 tokens and 16 experts, with -1 for the logarithm and no flag (vLLM `trtllm_nvfp4_moe.py:542, 581`). The routing binding takes any power of two, 1 among them: logarithm 0, no flag | K:1158-1165, 1179-1184, 1093-1165, 2023, 5330-5344; `csrc/trtllm_fused_moe_routing_binding.cu:84-85`; R:35-46, 252-253; H:185 |
| `places_` | 9,152 places in 143 tiles, reckoned as `int32_t`; the kernel's round-up of a count adds a tile less one to it, in the same type | U:102-135; C:175 |
| `ids` | null: the logits are given, so no ids are | L:523-545; R:247-248 |
| `given` | `indexAt` is null, as there is no bias; the binding leaves it out too. `H` calls the three maps optional | L:534-537, 555-558; K:1678-1681; H:59-72 |
| `arrays`, `apart` | each its own tensor, or its own 256-byte aligned piece of one buffer. The host makes `counts` 512 words and `tokenAt` one longer: the contract speaks of what is used | K:1300-1318, 1658-1715 |
| `packed` | the first launch writes each token's best expert and its score | L:461-489; layout H:33-36 |
| `counts` | the first launch zeroes `2 * experts` words; the second adds each local expert's tokens to the first half | L:445-449; C:653-714 |

**What waits.** With `mUsePdl` (vLLM leaves it to FlashInfer, whose default is on: `flashinfer/fused_moe/core.py:5483`), this launch may start once the second one runs its trigger, and the kernel waits for its end first (C:750-752); the second waits so for the first. So the arrays hold what `packed` and `counts` say when this kernel first reads. The claim is about the launch alone, where the wait has nothing to wait for; the flag is free. After its last write the kernel lets the next launch start (C:987-991).

**What the arrays held before.** The outputs are new tensors: anything. Of what this launch reads, `packed` and the first `2 * experts` words of `counts` hold values.

**The struct.** `H:136-181, 343-360`: 184 bytes. Fields that the contract does not name (weights, scores, shared experts, replay, `numTokensPerExpert`) are not read.

**What the claim is not about.** It begins where this launch begins: from packed ids and counts of this GPU's experts that agree with each other. That the two launches before make such ids and counts from the logits, and that the multiplies after it use the maps rightly, it does not say. A token whose expert is another GPU's gets no place.

# The text

nvcc 13.0's output of the kernel by the command below, with one edit, `E-bound-store.patch` here. Places and tiles are found from loaded counts and from atomics' answers, and nothing bounded them; our model lets a store at a loaded place supply that very load, by way of other threads (D-NTA), so the shipped text is not safe in it. The edited kernel reckons the arrays' lengths from its own parameters, as the host does (U:102-135), and stores no tile and no token beyond them; a tile's padding begins no earlier than the tile. In a run where the counts are the host's these tests change nothing, but at the end of the range: with one expert, tiles of one place and nearly 2^31 tokens the shipped loop over an expert's tiles would step past 2^31, and here it ends.

**The command**, with nvcc 13.0.88, `FI` the source of FlashInfer at the commit above with `E-bound-store.patch` applied, `CU` CUTLASS 0383f97e16's `include`, and spdlog's `include` and FlashInfer's downloaded `trtllm-gen` headers on the path:

```
nvcc -ptx -std=c++17 -use_fast_math -DFLASHINFER_ENABLE_{F16,BF16,FP8_E4M3,FP8_E5M2,FP8_E8M0,FP4_E2M1} -DNDEBUG -O3 -DTLLM_GEN_EXPORT_INTERFACE -DTLLM_GEN_EXPORT_FLASHINFER -DTLLM_ENABLE_CUDA -DENABLE_{BF16,FP8,FP4} -DCUTLASS_ENABLE_GDC_FOR_SM100=1 -arch=sm_100a --expt-relaxed-constexpr -I $FI/include -I $FI/csrc/nv_internal -I $FI/csrc/nv_internal/include -I $CU -I $SPDLOG -I $TRTLLM_GEN -o module.ptx tu.cu
```

`tu.cu` includes the kernel's header and names its instance; of the module the one entry is kept, with what it declares. `sm_100a` runs on a B200; a B300 takes another text.

**Whose build.** vLLM's image does not compile this kernel: `docker/Dockerfile:942` runs `flashinfer download-kernels`, which takes the newest prebuilt wheel not above PyTorch's CUDA (`flashinfer/__main__.py:121-137`), here `cu130`, built with CUDA 13.0.1 (`ci/cuda-versions.json:23`), whose nvcc is this text's. This kernel's module, `fused_moe_trtllm_sm100`, is in it (`flashinfer/aot.py:1014`, `flashinfer/jit/fused_moe.py:495, 540-550`), and FlashInfer loads it before it would compile anything (`flashinfer/jit/core.py:580-614`). This is read from the sources; the wheel itself was not opened. Only without a matching wheel does the nvcc of the machine compile, 13.2 in vLLM's image. The same edited source has 1,863 statements by 13.0.88, 1,849 by 13.2.78, 1,851 by 13.3.73 and 1,806 by 13.4.59, with the same barriers, shuffles, atomics and fences in the same order; the proof is of the first.

**Time.** What the edit costs is not known: to be measured on this text.
