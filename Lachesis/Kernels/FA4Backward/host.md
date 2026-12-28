# The training call

In PyTorch, use `out, lse = flash_attn.cute.interface.flash_attn_func(q, k, v, causal=True)` with Q, K, V requiring gradients and call `out.backward(G)`. The caller here is the library's autograd function. It saves Q, K, V, O and the log-sum-exp L. Its `backward` passes those tensors and the incoming gradient G to `_flash_attn_bwd`. By default no derivative of L is taken and the reductions have no prescribed order. The specialization is dense bf16 with 128 columns, eight query heads per key head, no local window, score or mask callback, sink, sparse metadata or low-precision scales.

Lines below refer to Dao-AILab/flash-attention `a05e38220c1c16196c5995aae4bb91fe2b7e3bbd`, under `flash_attn/cute/`. I denotes `interface.py`, C `config.py`, P `flash_bwd_preprocess.py`, W `flash_bwd_sm100.py`, F `flash_bwd_postprocess.py`, T `tile_scheduler.py`. The entry and defaults are I:4074–4107, the autograd path I:4151–77,3686–3781,3806–3833 and the saved tensors I:855–885,3749. Empty inputs return without these launches (I:2338–49). The tables give the host bindings for [Contract.lean](Contract.lean). PTX line numbers in this page refer to the four files in this directory, including the edited [kernel.ptx](kernel.ptx). Compiler IR numbers refer to the original B300 build.

## Which build

For a B300 the compile uses `sm_103a` for selection and emission, with 148 SMs (I:115–132). CuTe DSL 4.8.1 emitted PTX 9.4 with NVVM 13.4.59. A compile with fake tensors keeps the host's IR and PTX without running a GPU. CuTe writes every postprocess to one path, so each must be copied as it is compiled: the one for Q has a 56-byte output argument and different addressing, those for K and V are equal byte for byte.

**Time.** This kernel's own time, not a served model's, on a B300 with nothing else running, against the library's build: the mean of 5 processes, with the least and the greatest.

| Load | As shipped, µs | With the edits |
|---|---:|---:|
| 1024 tokens, 2 sequences of 8 key heads | 121.3 | +2.5 % (+2.5 to +2.5) |
| 4096 tokens, 2 sequences of 8 key heads | 1141.5 | +3.0 % (+2.9 to +3.0) |
| 8192 tokens, 2 sequences of 8 key heads | 4384.5 | +3.1 % (+3.1 to +3.2) |

At the same addresses all three gradient arrays matched the shipped kernel's, with two sequences of 1,024 × 1,024 and of 992 × 1,019 tokens.

The [edits](model.md#cost-of-the-text-edits) keep the layouts and ABI. They give the two blocks explicit fill and reuse handoffs, with each block's own copy completion and a report from the odd block.

The order of FP32 additions remains free. A [B300 comparison](../../../hardware/b300-2026-12-27/paired-transposed-a/run-me-soak-results.txt) at 992 × 1,019 tokens (1,000 calls each of the shipped program and an earlier form of the edited one) found eight one-step BF16 differences across three dQ words, all reproduced by reordering each word’s four FP32 additions.

The compile above gives the four unedited texts, and `patch -p1 --fuzz=0 <edits.patch` gives the four files of this directory byte for byte. The unedited PTX 9.4 inputs to [edits.patch](edits.patch) have the following SHA-256 digests.

| B300 capture | SHA-256 |
|---|---|
| `pre.ptx` | `307580c306537b5df663b7f2df8abb31218edf3d8228711d701e338b6b8df572` |
| `kernel.ptx` | `d5231ab157818fb55d682ce296f6df5ca8da07d7ed30d929f7fdfc762e191219` |
| `postq.ptx` | `323ac88709663fd1eccb542adbdcb5285bd975d42ab8be40fc92b2eae6a0e1e0` |
| `postkv.ptx` | `5d1d5355d0dbcb3bc8db692273f4600aee2741e1bf1d137b0082afb6e54bef0e` |

A trainer installing the 4.0.0b45 wheel receives Python source. It contains no PTX for this kernel. The user's CuTe DSL JIT emits the executable. A fresh installation resolved DSL 4.9.0. We compared the three backward files P, W and F byte for byte across the pin, that wheel and upstream 928cdea0. They match. I and C differ elsewhere, but C:3219–55,3284–3332,3363–3436,3676–3706 agree. Compiler version, options and specialization still matter. The claim names the four **edited** PTX texts in this directory. It implies nothing about another JIT output solely from the package version or selector.

Write B for sequences, H for key heads, M for query positions, N for key positions. The ordinary call here has B = 1, H = 8, M = N = 8192. The selector reads device, types, sizes and options at I:2240–70,2395–2428. C:3107–14,3589–94,3676–3706 gives a pair of 512-thread blocks, 128 keys per block and 128 packed rows per query tile. C:3160–74,3284–3332,3363–3436 tries packs of four then two. With no overrides at these widths, the first pack passing C:3219–55 wins. For four, put Y = ⌈N/256⌉, U = ⌈M/128⌉, and loss(c) = 1 − c/(148 ⌈c/148⌉). The tests reduce to

- 4U ≤ 1.25 × B × 8H × Y × U × 0.5 / 74,
- 0.6 × 512/M − 0.02 > loss(4BHY) − loss(16BHY).

At this call 256 ≤ 81920/74 and the losses of 1024 and 4096 blocks are equal. Thus the selected pack is four, with two packs contributing to each key head and no head loop. The separate vLLM copy `cb32b881` has another selector (`vllm/vllm_flash_attn/cute/config.py:2455–2547,2701–2735`). It considers a full pack of eight, whose loss here is 80/592. The gain 0.0175 cannot cover the loss increase over 48/4144. That path stays unpacked, with eight contributors (`interface.py:2869–94,3320–3362`).

For 64/8 heads and equal lengths the first test is 40BY ≥ 296. Evaluating both inequalities over B = 1,…,65535 gives these examples, before checking memory availability.

| M = N | B selecting four |
|---:|---|
| 512 | ≥ 4 |
| 1024 | ≥ 2 |
| 2048 | ≥ 1 |
| 3072 | 1 or ≥ 3 |
| 4096 | ≥ 2 |
| 8192 | ≥ 1 |
| ≥ 16384 | none |

These examples do not interpolate. At 3072 and B = 2 the extra loss is 120/888 − 36/3108, greater than 0.08. From 16384 on, gain is negative and loss(4c) ≤ loss(c) since ⌈4c/148⌉ ≤ 4⌈c/148⌉. For other dense lengths and head counts use the two tests above.

The theorem quantifies over all invocations of these texts with the stated ABI, including shapes at which the default selector would choose another pack. **Query lengths that are not multiples of 32 are outside the claim.** Arbitrary positive key lengths, including tails and unequal M and N, are allowed subject to the size limits below. No variable-length batch, deterministic path, alternative packing, forward derivative through L or partially overlapping predecessor is covered.

The original source still has the warp-wide initialization at W:1680–83, different warpgroup decrease sites at W:2051,2074,2092,2150 and the unused Kt return at W:3556. All three violate PTX or permit a lifetime failure as detailed in [model.md](model.md). Some signals between blocks also use the default CTA scope. The shared address can name the peer without extending the synchronization scope. To synchronize these blocks the scope must include both, here `.cluster` (S:7102–04,29496–29500,29949–52). See [which buffers can be reused](ordering.md#shared-bytes-and-their-owners) for the accesses whose order PTX leaves unstated. Training damage is unestablished. Identical initializers are followed by a cluster barrier, the register experiments T099, T171 and T203 found credit like one decrease in the tested cases, and substantial reduction work normally intervenes before exit. None supplies the missing PTX guarantee.

In the model, pre, postq and postkv were each walked alone to their end, and one cluster of the main text through the wait on +104 in its second turn, not to its end; the five launches were not walked on one memory ([the run](model.md#one-run-in-the-model)).

## Five launches in three stages

Let X = M/32 for M a multiple of 32, R = 128X, Tₖ = 256Y and Z = ⌈N/128⌉. All blocks and clusters have unit y and z. The IR references are the `cuda.launch_cfg` and `cuda.launch_ex` sections of the corresponding `ir-debug` dumps.

| Text | Grid | Threads | Blocks per cluster | Dynamic shared bytes | Source and IR |
|---|---|---:|---:|---:|---|
| pre | X, 2H, B | 256 | 1 | 0 | I:2677–89, P:65–66,267–326, IR 1341–53 |
| kernel | 2Y, 2H, B | 512 | 2 | 231424 | I:2876–2900,2943–81, W:1156–99,1254–1337,1525–32, IR 15880–15903 |
| postq | X, 2H, B | 128 | 1 | 32768 | I:2988–3007, F:366–72,412–485, IR 809–26 |
| postkv for K then V | Z, H, B each | 128 | 1 | 32768 | I:3009–33, F:366–72,412–485, IR 726–43 |

The two packs per key head set `dKV_postprocess` at I:2590–94. This adds both of the last two invocations. T:289–304,329–363 counts pairs only for W. The `cluster_size=2` passed at I:3016,3028 affects offsets in variable-length builds. F:480–485 launches neither postprocess in pairs. At the ordinary call the grids' x dimensions are 256, 64, 256, 64, 64.

All five use the current stream (I:2055–59,2179–84,2793,2938). Only pre permits programmatic start. Its `griddepcontrol.wait` at 64 precedes any global read (P:356–62). The model boundary takes the inputs ready and the preceding zero fills complete. A predecessor actually in flight lies outside this statement. Pre's `launch_dependents` at 204 precedes its stores. Main has programmatic start disabled, so the stores precede main's reads and reductions. Likewise all of main, including its outstanding asynchronous work, precedes the first converter and the converters run serially (S:7282–7316,28635–53 and the corresponding entries of SURFACE.md). Other streams must leave the inputs unchanged and avoid the fresh ranges during the call.

## Allocations and arguments

I:2364–77,2439–54,2473–2529 gives the tensor sizes, types, layout normalization and default scale. For the contiguous call the shapes are B × M × 8H × 128 for Q, O, G and dQ, B × N × H × 128 for K, V, dK and dV, and B × 8H × M for L. L is fp32. I:2545–58 allocates the three bf16 outputs with `empty_like`. I:2457–61,2560–2614 allocates the following fp32 scratch, counted in words.

| Buffer | Shape | First value |
|---|---|---|
| D and L₂ | B × 2H × R each | Empty, written by pre (P:491–519,534–49) |
| A_Q | B × 2H × (128R) | Empty, cleared by pre (P:521–32) |
| A_K and A_V | B × H × (128Tₖ) each | `torch.zeros`, including the padding (I:2601–14) |

The eight fresh allocations occupy disjoint ranges away from the live inputs. Their bases are 16-byte aligned. The caller must supply actual written input data. Tensor metadata alone cannot distinguish filled tensors from `torch.empty`. Aligned dense contiguous inputs qualify. `cute_dsl_utils.py:80–99,222–233` can also preserve other layouts, including broadcasts that change the compilation key (I:2757–63). The ordinary call needs no such layout, caller-provided output, deterministic semaphore or ragged descriptor workspace.

Parameter numbers start at zero. A tensor has its 64-bit address at byte 0. Strides below are **64-bit element counts**, dimensions are 32-bit. A pair of adjacent 32-bit loads can fetch a shape component the kernel never uses. The contract leaves fields without an effect free. For example, main IR 15903 passes the same views at 9,10 and 12,13. Only 12,13 are used. Of parameters 21–32 only the FP32 scale at 27 is read (kernel 2214, decoded PC 1697). The source for the packing is `pack_gqa.py:15–41`. Four consecutive heads form one pack. Token i and head 4p+l go to row 4i+l of scratch head p.

| Text and parameters | Fields used after the pointer | Basis |
|---|---|---|
| pre 0 O, 1 G | M at 8 of O. At 24,32,40,48 the strides of subhead, token, pack and batch are 128, 1024H, 512, 1024HM. | P:213–57,303–20, pre 35–45,66–113 |
| pre 3 L | At 16,24,32 the strides are M, 4M, 8HM. Token stride 1. | P:223–57, pre 49–52,74–85 |
| pre 2 D, 4 L₂, 5 A_Q and kernel 5 L₂, 6 D, 11 A_Q, 12 A_V, 13 A_K | At 24,32 the head and batch strides are R and 2HR for D,L₂, 128R and 256HR for A_Q, 128Tₖ and 128HTₖ for A_K,A_V. | W:898–925,1452–74, pre 46–58, kernel 60–74,281–90,2172–87,3683–86 |
| kernel 0 Q, 2 K | Coordinate tensors. Byte 0 holds M and N respectively in place of a pointer. | W:1452–57, kernel 58–59,257–80 |
| each post 0 | Same accumulator, **batch then head** strides at 24,32. | F:379–94,462–68, postq 33–35,63–67, postkv 33–35,55–58 |
| postq 1 dQ | M and 128 at 12,20. Strides at 24,32,40,48 are 1024HM, 128, 1024H, 512. | F:412–21, postq 36–43,468–82 |
| postkv 1 dK or dV | N and 128 at 12,20. Strides at 24,32,40 are 128HN, 128H, 128. | F:412–23, postkv 36–42,425–38 |

I:840–44,2522–23 rounds 1/√128 to float32 on argument conversion. W:1418–24,1517–18 and kernel IR 15747–48 multiply that `0x3db504f3` by `0x3fb8aa3b` in fp32, giving `0x3e0293ee` in kernel 27. Post parameter 2 is `0x3db504f3` for dQ and dK and `0x3f800000` for dV (I:2992,3012,3024). The forward build uses the very same base-two factor (flash_fwd_sm100.py:563,1130,1168 and utils.py:243–56, without score_mod). The derivative uses this factor times ln 2, so the separate rounding of the final scale is included in the error.

## Seven tensor maps

Only main has tensor maps. In the front end each is at `paramGeneric + (i+1)·2^18` for parameter i. All dimensions step by one. The element width is two bytes, the swizzle span 128 bytes and its atom 16. The `tma_gbasis` boxes are visible in kernel IR 246–252 and their `S<3,4,3>` layouts in IR 15195–15600 (W:1032–1138,1482–88). The superscript t distinguishes a copy feeding another product. It uses the same backing tensor.

| Parameters | Axes, fastest copy axis first | Byte strides | Box |
|---|---|---|---|
| 14 Q, 20 Gᵗ | 128, 4, M, 2H, B | 2, 256, 2048H, 1024, 2048HM | 64, 4, 16, 1, 1 |
| 15 Qᵗ, 19 G | Same | Same | 64, 4, 32, 1, 1 |
| 16 K, 18 V | 128, N, H, B | 2, 256H, 256, 256HN | 64, 128, 1, 1 |
| 17 Kᵗ | Same | Same | 64, 256, 1, 1 |

The physical strides nest by column, subhead, pack, token and batch for a query tensor, and column, head, token and batch for K and V (`Model/Tmap.lean`, `Tmap.Ok`). CUDA 13.3 `cuda.h:24846–60` bounds the outer byte strides below 2^40 and box extents by 256 inclusive. At rank r of cluster x, K and V each copy column slabs 0 and 64 at key 256x+128r. Kᵗ copies slab 64r at key 256x for the whole pair. Q and Gᵗ copy two slabs at query 32m+16r, Qᵗ and G one slab at 32m. The packed coordinate is always 0 at the start of a box. Thus the column starts and strides preserve 16-byte alignment. The final pair can reach beyond N on all three key-side maps, including an entirely absent second half. The loads zero-fill those coordinates and credit the full box (S:4520–27, `Tmap.bytes`). The keys past N are also masked independently.

## Range argument for the live indices

These are limits on the calls covered. The host does not test all of them. B, H, M and N are positive. Require B and 2H at most 65535, M a multiple of 32, 128R and 128Tₖ below 2³¹, and the batch strides 2048HM and 256HN each below 2⁴⁰ bytes. A partial query tile needs additional care at P:438–62, where a predicated load feeds an unconditional register reduction. The reason for retaining arbitrary N is that both its allocation and its mask already handle every final pair.

* M < 2²² and N ≤ Tₖ < 2²⁴. Both X and 2Y are below 2¹⁷ and Z ≤ 2Y. No live schedule product flattens x, y and z. The IR constructs unused totals BR and BN (P:285–87, W:1177–79). Even if such totals exceeded signed 32 bits in an abstract launch they feed neither the grid nor a PTX argument used here (T:289–304). Either would require at least 512 GiB for one input at that threshold.
* Pre uses x·128 for rows, x·16384 for A_Q. Both and every in-tile offset fit. The 4M+127 calculation at 473 also fits. A row for L is loaded only below 4M. Restrict its corresponding L₂ store to its own tile as described in [algorithm.md](algorithm.md). The duplicate store as shipped is in bounds, so an allocation bound alone misses it.
* Main at 180–202,257–80,1166–1196,2144–68,3659–82 uses 256x < N and computes 4(M+256x−N). Its magnitude is below 2²⁶. Its signed division by 128 followed by clamping below at zero gives m₀ < X even when M > N or the last cluster has only one real key. Every role has X−m₀ positive iterations, at most X. Row and mask arithmetic at 2196–211,2300–32,2444–47,3447–55 stays within ±2²⁸, including the decrement after the last body. The [mask calculation](algorithm.md) covers the partially active tile. Entirely skipped query tiles have only the prepass zeros for dQ. Empty causal rows are constant zero in the reference. The forward code uses −∞ for their L (`flash_fwd_sm100.py:3692–98,3803–08`), which P:534–35 maps to zero.
* At 2172–87 the dK and dV tile starts in words are 32768x + 16384r. The conversion to 64 bits **sign extends**. The last word, adding warpgroup offset 8192, stage offset 4096 and at most 4095, lies below 128Tₖ. Beyond the contract, x = 65536 would already give a negative start. For dQ at 3767–85 the tile product uses a wide multiply, then rank contributes 8192 and each of eight stages 1024 words. The last word lies below 128R. The shared base of 1024 (D-LAY, `Front/Decode.lean:179–187`) plus 231424 bytes fits inside 2¹⁸ before adding the cluster rank bit at 24. See [ordering.md](ordering.md) for the separate checks on reuse.
* Postq 52–99 and postkv 51–90 shift the tile number by 14. Each reads exactly a 16384-word tile and Z·128 ≤ Tₖ. Only actual rows are stored (postq 468 onwards, postkv 425 onwards). In every launch the head and batch products use 64-bit strides. Each bf16 input's batch stride is below 2⁴⁰ bytes. Each accumulator's is below 2⁴² even after doubling the element width and padding N by at most 255 positions. With B < 2¹⁶ all tensor byte offsets therefore fit in 58 bits. The allocation and launch premises keep the addresses, including their bases, below 2⁶⁴.

**Which calls get these texts.** The PTX contract quantifies over the dimensions its arguments and instructions serve. The recorded forward selector uses `pack_gqa=True` (all eight). What it passes here is the public layout of O and L, independent of that internal pack. The host's selector may pick another pack by the two tests above. The captured prepass embeds 16 in its symbol and host grid (I:2046–53,2104–22,2685 and pre IR 3,1348–49). Its device instructions use the supplied grid and strides. For H other than eight the host specializes again. The generalized PTX statement does not certify that recompilation. I:2463–71,2757–63 also partitions the cache by singleton tiles and broadcasts. The ordinary call is the one checked by compilation here. The model's all-blocks-resident fairness assumption D-FAIR is independent of any guarantee by this caller.
