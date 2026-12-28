# The call

vLLM at `082951b789` runs FlashInfer's gated delta-rule prefill on the B300 for Qwen3.5/3.6 layers with 128 keys and values per head (CUDA runtime 13, backend `auto` or `flashinfer`, batch invariance off, Q:476–500,515–516). Take the instance of Qwen3.6-35B-A3B at tensor parallel size one, with 16 query/key heads and 32 value heads here, bf16 activations, f32 recurrent state (Q:898–904,930–935,2661–2663). The state type is a configuration choice, e.g. `--mamba-ssm-cache-dtype float32`. The checkpoint can also request it (`model_executor/models/config.py:1682–1706`).

In `vllm/` let Q be `model_executor/layers/mamba/gdn/qwen_gdn_linear_attn.py`, A `v1/attention/backends/gdn_attn.py`, U `v1/worker/mamba_utils.py` and M `v1/core/single_type_kv_cache_manager.py`. In FlashInfer `v0.7.6.post1` (`f0f9df2bc4f0`), F is `flashinfer/gdn_prefill.py`. In `flashinfer/gdn_kernels/blackwell/` W is `gdn_prefill.py`, K the unmodified `gated_delta_net_chunked.py` and Sched `gated_delta_net_tile_scheduler.py`.

After convolution, `fused_post_conv_prep` normalizes the queries and keys and makes the gates, with the forget gate already exponentiated. The prefill takes the tokens left after separating decode, packs Q, K, V and the two gates contiguously, and casts the gates to f32 (Q:2654–2679,2803–2825,590–629). Q:2998–3052 selects the state rows and calls FlashInfer. Take the arm with `use_cp=False` and `plan is None`. It supplies the same pool for initial and final states and different tensors for their indices. FlashInfer routes to `chunk_gated_delta_rule_sm100` (F:2894–2958), which uses `GatedDeltaNetChunkedKernel` (W:339–470) on the caller's stream (W:588–618). The launch has programmatic stream serialization disabled.

## Launch contract

| `Contract` | What supplies it | Host lines |
|---|---|---|
| `arch` | B300 with 148 SMs, SM 10.3 | Q:494–500, W:373–374,409–414,445, `gdn_kernels/device_target.py:53–54,97–116`, `hardware/b300-2026-12-19/T1700/README.md:35` |
| `block`, `cluster`, `dyn` | Twelve warps, one block per cluster, 226,304 bytes dynamic shared memory | K:262–305,723–825,883–940 |
| `batch`, `first`, `rising`, `height` | An ordinary step of B live prefills with positive lengths. The cumulative int32 array has B+1 entries, rebased to zero after any peeled decodes. Its last entry T is the output's leading dimension | A:446–460,482–518,642–662, Q:2808–2815,3040, F:1646–1650,1655–1659,2448–2454, K:477 |
| `room` | The output alone, 8192 bytes per token, fits B300 memory. This gives B ≤ T ≤ 35,205,120, keeping the task counter, including its last advance, and the 32-way gate indexing within signed 32 bits | F:1655–1659, `hardware/b300-2026-12-19/T1651/outputs/runs/tsmoke-x1-jit.txt:2` |
| `tiles`, `grid`, `dividers` | Task 32b+h of 32B goes to block `(32b+h) % min(32B,148)`. CuTe makes fast divisors for B and 32. `Divides` asks that the multiply-high and shifts give the quotient on every used dividend | Sched:71–91,132–139,208–237,255–262, K:883–940, CuTe `cute/core.py:6355–6377,6424–6449,6602–6629` |
| `mma` | No input negations, masks clear | K:598–657, CuTe host IR `cute.make_atom` |
| `maps` | The four bf16 views have 128 contiguous elements per head. Query and key use head h/2. Value and output split h into (h%2,h/2). Each transfer box covers 64 elements by 64 rows, swizzled over 128 bytes with 16-byte atoms | K:505–551,830–878 |
| `encoded` | The device can encode the same four maps with any positive row count through T. See below | K:1753–1783,1896–1911, D-LAY |
| `pool`, `pitch` | One f32 tensor, dense within each [32,128,128] slot in head, value, key order. Slot stride ≥ 524288, possibly padded. This specialization takes all non-unit strides divisible by 128 elements | Q:604,2393,3038, F:1635–1643, W:245–275,375–440,501–509, K:552–575, U:348–359 |
| `indices`, `distinct` | One private live write row per sequence. Read that row if there is context, else read −1. Indices are int32. The allocator must ensure no other sequence touches a written row. FlashInfer documents this caller obligation, without requiring a host sync to test it | Q:2998–3003,3022–3025,3048–3049, A:690–711, U:42–100,1125–1160, M:2451–2562, F:1723–1731,1857–1868,2671–2689 |
| `aligned` | 16 bytes for Q,K,V,O and gates, 4 for cumulative counts and indices, 32 for the selected state code. CuTe assumes 128 for workspace descriptors in a fresh CUDA allocation even though the wrapper marks only 16 | W:205–213,375–389,472–517,534–548,595, K:1033–1054, CuTe `tensor_utils/tensormap.py:54–80`, torch `c10/core/AllocatorConfig.h:18–19` |
| `written`, `resumed` | Inputs from the preceding kernels, cumulative counts and indices from metadata. Only resumed rows need a prior state, copied into place when moving between cache blocks | Q:2654–2679,2998–3025, A:642–711, U:597–652,1162–1172 |
| `outputs`, `apart` | Output is a slice of a fresh tensor or a fresh allocation. The state cache is separate. Every call gets fresh workspace for 148 sets of four 128-byte maps. Inputs may share bytes with one another | Q:1743–1747,1781–1785,2393,2808–2815, F:2448–2454, W:588–595, K:193–197,5241–5275 |

`encoded` concerns the launch's reading of descriptor bits. The host supplies full maps and the kernel changes their row count per sequence. D-LAY leaves the encoding open. `KLaunch.Admits` covers the initial bits only. `Model/Step.lean:1154–1159` permits arbitrary bits when an edit has no representation. The clause asks for a representation of each legal prefix, including those used to bound stores under D-NTA. Changing just the count of rows to any positive prefix keeps it in the dimension range of `cuTensorMapEncodeTiled` (CUDA 13.3 `include/cuda.h:24840–24843`). No encoding for a zero dimension is needed. Replacing an absent axis has no effect (`Model/Tmap.lean:192–203`).

## Arguments

Number the PTX parameters from zero. The order follows K:883–940 after CuTe removes static values. The host IR (`*_clean.mlir:7562,7602–7689,7690–7697,7728–7754` in the shipped build, add 54 lines in the edited build) gives the dynamic fields below. Sizes in tensor arguments are int32, pointers and dynamic strides are 64 bits. Offsets are bytes. `Contract` leaves unused fields open.

| Parameters | Meaning |
|---|---|
| 0–4 | MMA descriptors |
| 5,7,9,13 and 6,8,10,14 | Q,K,V,O tensor maps, each followed by a coordinate tensor's dynamic size T |
| 11,12 | Forget gate and β, each a pointer and T |
| 15 | Cumulative counts, pointer and B+1 |
| 16,17 | State views, each pointer at 0, sizes 128,128,number of slots at 8,12,16, then element strides 128,16384,32768,pitch at 24,32,40,48. Unit key stride and head sizes (2,16) are static |
| 18,19 | Read and write indices, each a pointer and B |
| 20,21 | Checkpoint interval 0 and f32 scale. F:2457 defaults to 1/√128 (`0x3db504f3`). The claim allows any scale |
| 22–25 | B (unused), 32B, divisor for B, divisor for 32 (Sched:94–107). Each divisor has two words and two shift bytes |
| 26–29,30 | Q,K,V,O views, each a pointer and T, then workspace |

In the sample launch (`Sample.lean`) the cumulative counts are 0, 45, 174, 240, 500, 593. Thus B = 5, T = 593, with 160 tasks on 148 blocks. Parameters 16 and 17 have six slots at offset 16 and pitch 557056 at offset 48. Parameter 29 has 593 at offset 8. The write rows are 1 through 5 in order, with reads −1, 2, −1, −1, 5. The sample uses (divisor, multiplier, first shift, second shift) = (5, `0x9999999a`, 1, 2) and (32, 1, 1, 4). These are constructed parameters, without a capture of a live launch.

## Scope

vLLM enables prefix caching by default (`config/cache.py:274`). This text serves steps with no intervening checkpoint. A single prompt piece that starts at a cache boundary and runs **past** the next eligible boundary selects the checkpoint-writing text for the whole prefill. Ending exactly there needs only the final state. More precisely, M:2306–2344,2564–2605 chooses the greatest eligible reusable position, accounting for lookahead. It must be at least one hash block from a hash-aligned start, strictly before the piece ends, at a checkpoint-aligned offset (`v1/kv_cache_interface.py:712–743`). A:50–94,740–766 turns these offsets into one plan. See also `v1/core/sched/scheduler.py:653–708`.

For Qwen3.6-35B-A3B here, two bf16 KV heads of width 256 take 2048 bytes per token. With a four-tap convolution and three bf16 history rows of 8192 elements each, a state page needs 2097152 + 49152 bytes. Rounding 1048 tokens up to the 64-token checkpoint alignment gives **1088 tokens** and a padded pitch of 557056 floats (`platforms/interface.py:1136–1238`, Q:1068–1075, A:45–47). This explains why this text usually serves short prompts. The contract has no fixed cutoff of 1088.

With caching off, the same specialization can serve longer prompts. Q:281,3005–3021 chooses context parallelism instead when the step has at least 8192 prefill tokens in at most four prompts (32 heads each, fewer than 148 tasks, no checkpoint slots). That path drops the separate write indices. Dense and selected checkpoint writes, context parallelism, other head counts and dtypes, zero-length or padded requests, suppressed writes and weaker state alignment are outside this claim.

`Results.lean` specifies each prompt's output and final state using just its rows, incoming state and the scale. The corollary `rebatch` says that the same answer still satisfies the recurrence when other prompts, placement or slot numbers change. The relation allows different results for approximations such as `lg2` and `ex2`, for NaNs and for the model's open nonfinite MMA cases (D37).

## Source and recipe

vLLM `requirements/cuda.txt:7,13–14,26` pins FlashInfer 0.7.6.post1 and CuTe DSL[cu13] 4.8.0. W:534–579 and `gdn_kernels/device_target.py:97–140` use TVM-FFI and optimization level 3, targeting `sm_103a` on this B300. The wrapper compiles at warm-up. We call it for a B300 (10.3, 148 SMs) and stop after `cute.compile`. The compiler is the pinned 4.8.0. Two auxiliary packages differ from vLLM's pins, torch 2.14.1+cu130 and apache-tvm-ffi 0.1.16 in place of 2.14.0 and 0.1.11.

The sample's five prompts and pitch 557056 give the same shipped text as two fresh 64-token prompts with dense slots. W:413–440 leaves the outer stride dynamic. The 201 lines of host IR starting at `func.func @cutlass___call__` agree byte for byte between the shipped and edited builds.

`edits.patch` is one unified diff against FlashInfer's K at the commit above. It is for this specialization, in particular the shared input and output pool. It is applied before the kernel is compiled.

### Marks

* **`nvvm-options=-fma=0`** in `CUTE_DSL_COMPILER_OPT` specifies rounding in the compiler. S:11662–11667 permits fusion of unmarked operations. Here the option on the shipped source adds exactly 207 `.rn` modifiers, changing no other byte. This can change the binary's arithmetic and results. The claim concerns separately rounded operations (D-UNF).
* **`bra-uni`** is the sole mark applied to emitted text. CuTe DSL's polling assembly promises a uniform guard on each lane's answer. We change its 105 `@P1 bra.uni DONE;` to `@P1 bra DONE;` (S:26346–26347, D-UNI). All unguarded branches stay as emitted.

### Changes in the Python source

The lines below are in the rebuilt `kernel.ptx`. See the table of full and return words, ordering paths and schedule in `Claim.lean`.

| Change | Reason and extent |
|---|---|
| Counted barriers 1–4 | S:26734–26740,26755–26757, D-APART. Use `barrier.sync` at the 13 sites for subsets of the CTA. CuTe's short spelling assumes the whole block executes the instruction. The allocation wait calls the counted barrier directly since the allocator reconstructs a plain `NamedBarrier`. Keep common barrier 0. |
| Register decrease at 437 | S:46453–46457, D-SMR. Put a single decrease before warps 8–11 split. All four must execute the same instruction. |
| Tensor Memory lifetime at 2556,4434 | S:41255–41265, D-ORD. Enlarge the existing 128-thread join to 256 so warp 4 cannot free before the inverse group's final reads. A later MMA commit reports its own products and cannot join these readers. |
| Tensor Memory ordering | S:41255–41265,41399–41405, D-ORD. Add 18 after-fences, eight before-fences and one load wait at 3194. Move the epilogue load wait to 4405 inside the task loop. The state threads publish several completed accesses together on 464,480,496. A register dependency alone would leave the reads unordered against reuse. |
| Inverse overwrite at 1683,1720,1778 | S:34959,35197,26861–26863, D-BW. A transposed load and straight store give different lanes the same word. Lane 1 reads half 0 from row 2 column 0, written by lane 8. Join just the warp opening that square. |
| Shared reuse at 1373,2240,2358 and 3814–3818 | S:41415–41421,27078–27106, D-BW. Three proxy fences take MMA reads of inverse and QK back to generic before overwrite. V crosses in the other direction. A warp barrier gathers all its readers before lane zero fences and returns the stage. |
| K and Q refills at 5256 | An order that PTX leaves open: it does not say whether the products' commits speak also for the fills that the products had read (S:7240–7244,45127–45135). Our model says not (D-CR). By S:7162–7165,27046–27055, one elected release restricted to shared memory heads patterns on all four return commits of the pair. This carries original fills through the issuer's waits to the next fills. The products' own reads reach the loader through their commits. |
| Delete the return at 472 and its drain | S:28895–28899, D58. Even one token gives two chunks. Repeated commits with no successful query between them violate the phase rule. QS completion at 304 covers both reads of the rounded state. Leave initialization as for the three similar unused words. |
| β copies, first pair at 8013,8018 | S:7237–7240,20881–20889. Ordinary zero stores would race the asynchronous writes. Use the two copies themselves for zero fill. Both always take the inverted row predicate as `ignore-src`, avoiding the D57 equal-size exception. A full chunk has both positions in bounds. |
| Map initialization at 6228–6273,7716–7727 | S:23116–23379,27078–27106, D-LAY. Copy all 128 bytes with `autovec_copy`. CuTe's helper copies only the first 64, leaving half of the object read by each replacement uninitialized. |
| Bound writes at 4289,4303–4304,7794–7796 | D-NTA. To exclude writes to the metadata before identifying the loaded values, reject negative or out-of-pool rows and clamp output height to [1,T]. Use an explicit unsigned comparison with parameter 16's slot count and signed min/max against parameter 29's T. Neither changes a host index. |
| One lane's counts for the output warp, two shuffles at 7766–7767 | D-NTA, D-UB, D-WARP. Each lane loaded a sequence's two counts itself and branched on them. Nothing in the model stops one lane from reading a zero that exists only because of what its own block did later. Its meetings with the other lanes then fail and wait for nobody, lane 0 edits the output map under a copy, and the copy, reading one old and one new byte of the row count, stores zeros past the output and over the counts. Two blocks supply each other's zeros. Lane 0's counts now go to every lane, before the first branch on them, so the lanes always meet at one line. With this edit no store leaves its array, whatever the loads return. |

## Comparison

**Time.** This kernel's own time, not a served model's, on a B300 with nothing else running, against the library's build: the mean of 3 to 5 processes, with the least and the greatest.

| Load | As shipped, µs | With the edits |
|---|---:|---:|
| 593 tokens in 5 sequences | 22.3 | +1.6 % (+1.5 to +1.6) |
| 1048 tokens in 1 sequence | 39.5 | +1.5 % (+1.5 to +1.6) |
| 4096 tokens in 1 sequence | 123.4 | +1.7 % (+1.5 to +1.8) |
| 1 token in 1 sequence | 10.8 | +2.7 % (+2.6 to +2.8) |
| 63 tokens in 1 sequence | 11.2 | 0.0 % (0.0 to 0.0) |
| 129 tokens in 1 sequence | 14.7 | +3.2 % (+3.2 to +3.2) |
| 300 tokens in 1 sequence | 18.3 | +1.3 % (+1.3 to +1.3) |
| 576 tokens in 6 sequences | 26.9 | +1.3 % (+1.3 to +1.3) |

**B300, December 26.** We ran shipped, rounding-only and edited builds on a shared B300. At rounds 1 and 16, both the shipped and the rounding-only versions matched the edited version byte for byte in every output and every complete state pool, 0 bytes different in 40 comparisons.

The comparison used nvJitLink 13.4. It covers the sample and four seeded random batches, dense and padded states, short tails, ring wrap and task changes. After warmup and at the end it compares output and the entire state pool including padding byte for byte, prints the first difference and exits nonzero on any mismatch. It reports mean and median CUDA event times for 15 launches per version, rotating order and excluding initialization and copies. The rounding-only control separates possible contraction differences from the source edits and branch mark.

