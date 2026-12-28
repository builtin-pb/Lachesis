# The call

Take one expert layer of `deepseek-ai/DeepSeek-V3`, FP8 weights in 128 × 128 blocks, on a B300 in tensor parallelism of eight, one expert-parallel rank. Each GPU has a slice of every routed expert. The separate shared expert takes no route here. Use the ordinary FlashInfer TRT-LLM call from logits, without routing replay, LoRA, redundant experts or a shared workspace across calls. The model settings in the production set's index for `fi-routing-dsv3-cluster` are 256 experts, sigmoid with correction bias, eight groups, four groups retained, eight routes per token, normalized and scaled by 2.5. The inputs to routing are the gate's logits and its correction parameter. The gate, hidden-state quantization, shared expert and following products are outside the two routing launches.

The slice covers at most 256 tokens per step, no expert parallelism. The weight formula carries no numerical error bound. Safety on negative NaNs depends on D-LAY as explained in [choice.md](choice.md). The layer-3 bias counts in the README are checkpoint observations supplied by us, independent of the host contract.

## Which host

**vLLM 082951b789** pins FlashInfer 0.7.6.post1 (`requirements/cuda.txt:13`). Paths here start at `vllm/model_executor/`, and F denotes `layers/fused_moe/`. In `models/deepseek_v2.py:138–148,308–335,348–352,377–404`, V3 with no FP32 router override has BF16 gate input and weight, no output cast and an FP32 correction bias. See F `router/gate_linear.py:120–129,159–163,207–216,386–401`, `config.py:1450–1451` and `prepare_finalize/no_dp_ep.py:129–139`. Shared fusion there is AITER's (`utils.py:93–95`). With EP size one, `expert_map_manager.py:63–64` returns all experts.

The FP8 oracle prefers TRT-LLM on this path and tries its monolithic kernel first (F `oracle/fp8.py:94–110,157–163`). Grouped normalized sigmoid with bias gives `DeepSeekV3` (F `config.py:178–184`). F `experts/trtllm_fp8_moe.py:433–474,535–557,591–612,689–705` accepts this scheme and calls `trtllm_fp8_block_scale_moe` with logits, bias, local offset zero and no explicit PDL setting. With no capture sink `routing_replay_out` stays null (F `modular_kernel.py:1851–1876`).

**One difference from the index.** vLLM passes **1.0** for the router scale. On CUDA, `models/deepseek_v2.py:1265–1279` chooses output scaling (F `config.py:111–128`). F `layer.py:472–474,499–504` sends 1 to the experts, through `layers/quantization/fp8.py:848–873` and F `modular_kernel.py:2036–2050,1860–1876`. The runner applies 2.5 to the BF16 result afterwards (F `runner/moe_runner.py:435–444`). This affects weights, never selection.

**SGLang 6d3b39e41e** uses **FP32** logits and bias and passes **2.5**. Under `python/sglang/srt/`, `arg_groups/overrides.py:1004–1012,1052–1073,2000–2004` selects `flashinfer_trtllm` on Blackwell for FP8 with no all-to-all and disables shared fusion. Follow `models/deepseek_v2.py:630–650,693–709,791,877–888,923–934`, `layers/moe/topk.py:647–673,826–844` (bypass), `layers/moe/fused_moe_triton/layer.py:493–506,562` and `layers/quantization/fp8.py:3909–3937` to `layers/moe/moe_runner/flashinfer_trtllm.py:1163–1189,1323–1351,1372–1377` and `layers/moe/flashinfer_trtllm_moe.py:44–68,81–106,118`. The caller pins **0.7.7** (`python/pyproject.toml:41`). At 0.7.7 (`7ac8e6a88583dbb9ca027ba25e1787a8305cfd08`) we compared the nine supplied files with the production pin below. Both routing translation units, `RoutingKernel.h`, `RoutingKernel.cuh`, `RoutingKernelTopK.cuh` and `RoutingDevKernel.h` match byte for byte. The only change in `runner.h` is a comment at 178. The launcher and Python changes concern other paths (including ClampedRelu2, MXFP8, BF16 and localized execution). In particular the new launcher check at 1730–1735 accepts this activation, the FP8 setup and argument forwarding are unchanged and the changes at Python lines 6838 and 6868 are documentation. No difference in these files reaches either routing entry or its arguments here. This comparison does not identify the wheel binary.

## Dispatch and contract

All following lines refer to FlashInfer `f0f9df2bc4f0f8115cc128a6ea15891b2cd152bd` before edits. P denotes `flashinfer/fused_moe/core.py`, L denotes `csrc/trtllm_fused_moe_kernel_launcher.cu`. In `csrc/fused_moe/trtllm_backend/`, D and R denote `trtllm_fused_moe_routing_deepseek.cu` and `trtllm_fused_moe_routing_runner.cu`. In `include/flashinfer/trtllm/fused_moe/`, H and C denote `RoutingKernel.h` and `RoutingKernel.cuh`, A denotes `RoutingDevKernel.h`. These are source line numbers, independent of the compiler.

P:6572–6610,6827–6868 selects `FromLogits`, no precomputed winners or weights, no fused shared slots. P:3540–3545 passes empty placeholders. P:3648–3705,3721–3734 chooses one tactic and takes the ordinary path. L:6454–6513,6519–6526,6559–6564 sets the arguments. L:4976–5018 prepares the arrays, calls the routing runner and then starts the products. R:159–218 forwards the DeepSeek fields. D:488–509 excludes precomputed routing.

| Launch or size | Value | Source |
|---|---|---|
| Token rows N | 1 through 256, including a graph's padding rows. N is the input tensor height. Main launches one block per row. A valid grid is nonempty. The cluster path requires N ≤ 1024 and 8N ≤ 2048. | P:3502, L:6454,6481, D:569–574,584–598 |
| Main | N blocks of 256 threads, grouped, BF16 output. Input type follows the logits. | D:54–71,84–107,389–394,562–574, A:87–94 |
| Cluster | One cluster of eight blocks of 256 threads. Both grids and blocks are one-dimensional, no dynamic shared memory or tensor maps. Cluster dimensions come from the entry. Its `float*` score field is unused even on the BF16 call. | C:46, D:404–420,430–435,562–563, A:30–51,87–90 |
| Early start | Both launches permit programmatic stream serialization on the same stream, neither uses cooperative launch. | P:3496–3497, `flashinfer/utils.py:984–988`, R:167, D:391–394,431–435,574,597, A:33–51 |
| Tile width T | For 8N/256 ≤ 8 the tuner proposes 8, 16, 32 before tactic filtering. Default 8. The launcher also accepts explicit cached tiles 64 and 128. | L:1091–1145,1158–1187,4495–4505,5048–5052,6472–6478,6519–6525 |
| Capacity M | For X = 8N and B = min(X, 256), M = B + ⌊(X − B)/T⌋ tiles, hence MT padded positions. At N = 8 this gives 64 tiles. | `runner.h:102–135`, L:1664–1666,1694–1695 |

Each parameter is a 224-byte struct aligned to 8. The table gives byte offsets, with adjacent fields listed in order. Pointers take eight bytes, flags one, all remaining fields four. The layout follows H:136–214,282–324 and the `ld.param` offsets in the two texts. Padding bytes have no specified value. The rows below also identify each tensor's allocation. The intended tensors are distinct, contiguous, live, nonnull, naturally aligned and addressable over their full stated lengths. These are properties of these gate outputs, learned parameter and fresh workspace allocations (P:6794–6801, L:1288–1318,1658–1715,4673–4681). The binding checks shapes and types at L:1464–1477,1502–1511,1619–1633. It does not certify numerical bounds, arbitrary strided views or aliases. No initial contents of the scratch or outputs are needed.

| Bytes | Fields in order | Source |
|---|---|---|
| 0, 1 | PDL and power-of-two flags, both 1 | R:167,196, H:183–185 |
| 8 | Histogram scratch, int32[512] at main, null at cluster | L:1688–1692, R:173, D:170–175,593 |
| 16, 24 | Padded position count, int32[1], and expanded-to-permuted, int32[X] | L:1668–1671, R:174–175 |
| 32 | Permuted-to-expanded null. Only per-token GEMM1 bias would request this inverse. | P:6837, L:6456–6462,1652–1656,1678–1681, R:176 |
| 40 | Permuted-to-token, int32[MT + 1]. The extra word accommodates a GEMM read past the map. | L:1673–1676, R:177 |
| 48, 56, 64 | Tile-to-expert and tile-to-limit, each int32[M], then number of live tiles, int32[1] | L:1694–1701, R:180–182 |
| 72, 80, 88 | Weights BF16[X], separate IDs null, logits[N,256] of the gate's type | L:1480–1496,4652–4681,4690,4995–5005, R:163–165,178,187–188 |
| 96, 100, 104, 108 | N, 256, log₂ T, T | R:36–45,189–190,196–197 |
| 112, 116, 120 | Local base 0, stride logarithm 0, 256 local experts | L:6493–6494, R:198–200 |
| 124, 128, 132, 136 | 0 fused, shared offset 0, shared length N, 8 slots per token | P:6861, R:169,191,195,205–216 |
| 144, 152, 160 | Replay null, contiguous windows off, per-expert count pointer null. L allocates the latter array but the DeepSeek branch never installs it. | L:1663,4990–5005, R:159–218, H:54,132,184,197–198 |
| 168, 176, 184 | Packed routes int32[X], FP32 correction bias[256], type code 0x102008 | L:1683–1684,4662–4665, R:166,172,185, H:311–314, TRT-LLM export `trtllm/gen/DtypeDecl.h:57–60,72` |
| 188, 192, 196 | 8 groups, 32 experts each, 4 retained | R:192–193, H:316–318 |
| 200, 204, 208, 212 | Divisor 8, multiplier 0x80000001, shift 2, add sign 1 | R:194, H:319, `IntFastDiv.h:40–42,56–60,77–113` |
| 216, 220 | Scale 1 or 2.5 as above, epsilon 1e−20f | L:6496, R:201–202, H:320–321 |

## What crosses a launch

D:160–182 reads the bias and clears its scratch before waiting for earlier grids. The bias must already be available, scratch exclusive. D:185–203 reads logits after waiting. D:337–359 writes weights and packed records. The BF16 weight occupies the **low** half and the signed expert ID the **high** half (H:32–36, P:3547–3549). H:85–88's comment reverses them. A thread can trigger at D:374–379 while another in its block is still writing. The cluster waits at D:414–420 before using the array, then copies the low halves back to weights (C:365–395). The trigger alone would not suffice. C:596–605,61–66 has a block barrier and a device fence before the cluster's own trigger.

`csrc/trtllm_fused_moe_runner.cu:714–725,798–807` gives both products the padded length, tile count, expert and exclusive row limit. The first product gathers input tokens with the permuted-to-token map, whose padding is −1 (H:70–72). The second uses the permuted order. Finalization gets the forward map and weights (same file, 535–551,809–813). It gathers row `forward[8*t+k]` of the second product with weight `weights[8*t+k]` for token t and choice k (e.g. `trtllm_fused_moe_dev_kernel.cu:1140–1166` beside D). A full inverse on live positions can be specified uniquely by the forward map. The caller receives only its token projection in memory. No consumer may infer an expert's count from the unused count buffer. Its live tile limits carry that information.

## How the clauses correspond

`Contract` retains exactly the two adjacent entries D:574,597. `Call.stream` takes this slice of the stream starting with inputs available and no other user of the writable allocations. The cluster has main in flight, not a completed predecessor by assumption. This boundary abstracts the gate and quantization that may be in flight on the real stream. The first grid waits for them before using logits. No prior completion is inferred for the bias read or scratch clears. The program ends before the products. `device`, `same` and `blocks` give the common device, allocation identities, ordinary addressing and launch settings in the table. Numbering that GPU zero and the common allocations by identity just chooses names. `main`, `cluster`, `tokens` and `tactic` are the grid and size rows above. The maximum number of active routes is 2048.

For `selectArgs` and `clusterArgs` the ABI table follows `Params` in offset order. `flags` covers 0–1. `pointers` uses `Arr.offset` throughout, except for scratch as D:593 directs. `absent` covers 32, 80, 144 and 160. `shape`, `padding`, `localExperts`, `sharedExperts` and `slots` cover 96–152. `biasType`, `groups`, `divide` and `normalize` cover 184–223. `arrays` and `separate` give the extents and disjointness of the eleven nonnull buffers, `given` the only two that matter initially. No alignment beyond each element's is requested. `Real.lean` checks an example in each format, using eight zero rows, zero bias, tile eight and synthetic high addresses.

## Which build

The claim uses **nvcc 13.0.88, sm_103a**, CUDA 13.0, on FlashInfer 0.7.6.post1. A build compiles the entire DeepSeek translation unit and keeps the three named entries separately. D:389–394 selects the producer by input dtype, D:430–435 forces the cluster's float specialization on both paths. The flags come from `flashinfer/jit/fused_moe.py:472–550`, `jit/core.py:805–837`, `jit/cpp_ext.py:299–362`, and `compilation_context.py:92–111`. Compression, wheel metadata and the paths of unrelated GEMM artifacts do not enter this device code.

**What runs in an installation.** vLLM's image uses `flashinfer download-kernels` (`docker/Dockerfile:942`). For its PyTorch CUDA 13.2 the latest eligible cache is cu130 (FlashInfer `__main__.py:121–137`, `ci/cuda-versions.json:21–24,57–79`). The prebuilt module `fused_moe_trtllm_sm100` includes 10.3a and uses **nvcc 13.0.88** (`aot.py:1014`, `jit/fused_moe.py:495,540–550`, `jit/core.py:580–614`). SGLang's `docker/Dockerfile:8,30–31,314–336,447–448` defaults to CUDA 13.4.1, installs the cubin package and makes the JIT cache opt-in. Without a matching module, local JIT uses the user's toolkit. The normal installations lack these edits.

### Wheel comparison

We extracted the sm_103a ELF files with CUDA 13.0 `cuobjdump -arch sm_103a -xelf all` from the 0.7.6.post1 cu130 cache wheel’s `fused_moe_trtllm_sm100.so` (SHA-256 7691a3261237c0e741af42bbf8bea1b6693272a492e45e673ce888891d34a7de). For each entry symbol from the reproduction we found the corresponding `.text.<symbol>` with `readelf -WS` in image 6 and in both newly assembled cubins. We compared every raw section byte including control words and padding. The wheel supplies machine code. The PTX here is from the source compilation.

| Entry | Wheel bytes | SHA-256 of the wheel section | Plain | Edited |
|---|---:|---|---|---|
| FP32 producer | 10496 | ad2a77504d188c735e0440d1a94984c623562abd2bcad830344ffd6d6eb424f4 | identical | identical |
| BF16 producer | 10496 | 844699d9060698506c770832d9356f9edab00c50f8f19980a2833526a7e8fc65 | identical | identical |
| Cluster | 36224 | d89a805c841bce09d1c731e21c3be920ad917f43aacba39a3290f12dd0958f6e | identical | differs |

The edited cluster is 36096 bytes. Its first difference is byte 18 counting from zero. The five global-pointer hints below turn 120 scalar and eight vector generic stores into STG.E and STG.E.128 in the disassembly, counting unrolled and untaken paths. Allocation and scheduling also change. The claim covers the edited cluster. The two producer images match this wheel even though vLLM uses the BF16 one. Comparing these sections does not establish identity of v0.7.7 binaries or an equivalence theorem between PTX and machine code.

### Reproduction

Use Bash with FI the pinned checkout, CCCL its `16bd510c9b` checkout, CUTLASS the include directory at `0383f97e16`, SPDLOG the spdlog include directory, GEN the export-header root with `flashinfer/trtllm/batched_gemm/trtllmGen_bmm_export`, and D this directory. Use a writable copy of FI for the second compilation. Output paths are outside the source trees.

```bash
CU=/usr/local/cuda-13.0/bin
R=csrc/fused_moe/trtllm_backend/trtllm_fused_moe_routing_deepseek.cu
flags=(-ptx -std=c++17 -use_fast_math -DFLASHINFER_ENABLE_{F16,BF16,FP8_E4M3,FP8_E5M2,FP8_E8M0,FP4_E2M1} -DNDEBUG -O3 -DTLLM_GEN_EXPORT_INTERFACE -DTLLM_GEN_EXPORT_FLASHINFER -DTLLM_ENABLE_CUDA -DENABLE_{BF16,FP8,FP4} -DCUTLASS_ENABLE_GDC_FOR_SM100=1 -arch=sm_103a --expt-relaxed-constexpr --compiler-options=-fPIC -static-global-template-stub=false -I"$CCCL/cub" -I"$CCCL/libcudacxx/include" -I"$CCCL/thrust" -I"$GEN" -I"$FI/csrc/nv_internal" -I"$FI/csrc/nv_internal/include" -I"$FI/include" -I"$FI/csrc" -I"$CUTLASS" -I"$SPDLOG")
"$CU/nvcc" "${flags[@]}" "$FI/$R" -o plain.ptx
patch -d "$FI" -p1 < "$D/edits.patch"
"$CU/nvcc" "${flags[@]}" -fmad=false "$FI/$R" -o edited.ptx
for stage in fp32 bf16 kernel; do
  name=$(awk '/^\.visible .entry /{sub(/\($/,"",$3);print $3}' "$D/$stage.ptx")
  for v in plain edited; do
    awk -v s="$name(" 'NR<=12{print} $1==".visible" && $2==".entry" && $3==s{inside=1} inside{print; if ($0=="}" && last=="") exit} {last=$0}' "$v.ptx" > "$v-$stage.ptx"
    "$CU/ptxas" -arch=sm_103a -v "$v-$stage.ptx" -o "$v-$stage.cubin"
  done
  cmp "edited-$stage.ptx" "$D/$stage.ptx"
done
```

We compiled the edited entry from a fresh copy of the pinned include tree. The kept header is the first 12 lines. A closing brace after a blank line ends the entry, retaining inline PTX braces. There are no external device functions or module storage dependencies.

### Two edits and cost

1. **D-UNF**, S:11662–11667. `-fmad=false` marks the ten unmarked arithmetic operations in each producer. `__fmaf_rn` in C:143 preserves the fused sigmoid that would otherwise split. The PTX puts the tanh result first. Both resulting producer cubins compare **byte-identical** with the corresponding unmodified 13.0.88 builds by `cmp`.
2. **D-NTA**, S:7474–7477. Five `__builtin_assume(__isGlobal(...))` at C:189,514,585,591 tell nvcc that the token map (both padding and live writes), the two tile arrays and the forward map are in global memory. They describe the **bases** supplied at L:1668–1676,1694–1701. They assume nothing about an index or a read's value. They occur only on the nonnull paths for the two optional maps. The model needs the first four. The fifth, at C:585, is for speed: a place in the forward map is found from the thread's number, never from a loaded word, but the compiler can now move work ahead of the last wait and needs no more registers than for the shipped text. The compiled stores are `st.global`, with no extra arithmetic check, predicate or synchronization. A hint on the nullable token pointer at entry alone left generic stores. [The bounds proof](ordering.md) explains why explicit spaces break circular writes into shared memory even with arbitrary loaded IDs. The full inverse pointer stays null. It affects the shared header. The claim covers only these entries.

But for the fifth annotation the edits serve the model. PTX requires none of them. In particular there is no claim of a shipped race. For this build `ptxas -arch=sm_103a -v` gives 40 registers for the shipped cluster and for this one, 2176 shared bytes and no spills.

**Time.** This kernel's own time, not a served model's, on a B300 with nothing else running, against the library's build: the mean of 3 processes, with the least and the greatest.

| Load | As shipped, µs | With the edits |
|---|---:|---:|
| 32 rows | 3.3 | −0.3 % (−0.3 to −0.3) |
| 128 rows | 3.2 | +0.7 % (+0.7 to +0.7) |
| 256 rows | 3.5 | +0.5 % (+0.4 to +0.5) |

With the first four annotations alone the cluster took 2.3 to 4.1 % longer than shipped, and the two launches 1.8 to 2.5 %. The packed records, the weights, tiles, limits and totals were the shipped text's in every comparison, and the maps right in each text's order of tickets.

