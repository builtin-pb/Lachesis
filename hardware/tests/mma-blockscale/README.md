# mma-blockscale: where a block-scaled `tcgen05.mma` reads its scale factors, and what it computes

`test.cu` asks two questions (where the scales are read, what is computed) about the block-scaled MMAs the production kernels issue, on the B300 (`sm_103a`):

- `.kind::mxf8f6f4.block_scale` (scale_vec::1X): E4M3 A and B, UE8M0 scales, K = 32. DeepGEMM issues it paired, M 256, N 128 (idesc `0x10A00000`).
- `.kind::mxf4nvf4.block_scale.block16` (scale_vec::4X): E2M1 A and B, UE4M3 scales, K = 64. FlashInfer's NVFP4 GEMM issues it paired, M 256, N 256, spelled with `.collector::a::discard`, which PTX makes the default (S:44262).
- `.kind::mxf4.block_scale.block32` (scale_vec::2X, S:44211–44219): E2M1 A and B packed two to a byte (S:42818–42830), UE8M0 scales, K = 64, two scales per row and per column, each over a block of 32. DeepGEMM issues it one-CTA (`sm100_mqa_logits`, M 128, N 128) and paired (`sm100_fp8_fp4_gemm_1d1d`, M 256, N 128); see *Production spellings* below.
- `.kind::mxf4nvf4.block_scale` with UE8M0 scales, at `.block32` (scale_vec::2X) and `.block16` (scale_vec::4X), both of which Table 69 admits for UE8M0 (S:43335–43390). UE4M3 at `.block32` needs `sm_107f` (S:43405–43406) and is not built.

**Placement (the sweep).** Every scale byte starts at 1.0 (UE8M0 `0x7F`, UE4M3 `0x38`). Operands are chosen so D shows which scale changed: for mxf8f6f4 every element is 1.0 (D = 32); for mxf4nvf4 the elements of K block q are 0.5, 1, 2, 4 in both A and B (D = 340), so doubling one scale of block q adds 4, 16, 64 or 256 and names q. Then each byte of the scale region (Tensor Memory columns 256–287, all 128 lanes, all four bytes, in every CTA) is set to 2.0 alone, and the D cells that change are recorded (`raw_map.txt`). A byte changing nothing is inert. The record compares every byte with the reading below: the cells it changes must be exactly the predicted ones, and every predicted byte must change them.

The reading (PTX's Figures 237, 239 and 241 for A, 257, 258 and 259 for B, as CUTLASS lays scale factors out): row `r` of a CTA's A takes its scale for block `q` from lane `r`, column `sfa + r/32`, byte `SFA_ID + q`; column `j` of B takes its scale from lane `32p + j mod 32`, column `sfb + j/32`, byte `SFB_ID + q`, read by sub-partition `p` for its own 32 rows, in every CTA that computes column `j`. At 1X `q` is 0 and the ID names a byte; at 2X the ID (0 or 2) names a half-word (S:43434–43441, S:43556–43563), so the two blocks sit in bytes 0, 1 or 2, 3; at 4X the ID is 0 and the four blocks fill the word.

**Arithmetic.** Random operands and scales, written to the bytes the sweep found, every other byte of the region random, compared cell by cell with ports of MMA-Sim's block-scaled functions (microsoft/MMA-Sim 44b3ac0, `src/mmasim/mmasim/arithmetic/fdpa.py`: `st_fdpa` for mxf8f6f4 with F 25, e_zero −133; `gst_fdpa` for mxf4nvf4 with G 16, F 35, e_zero −139; both rounding toward zero into f32), and with alternatives that must fail somewhere: for mxf8f6f4 a 24- or 26-bit window, the products' own window scaled and then joined with C, an exact sum; for mxf4nvf4 a 34- or 36-bit window, groups of 8, a zero-sum group taking e_zero, one term per product in a 25-bit window, an exact sum, the UE4M3 byte's top bit (which PTX pads with zero, S:3496–3500) read as a sign. Campaigns (one launch each, every cell of the tile): random, accumulate, wide scales, a large C (the window), cancellation, overflow, underflow, subnormal operands, scales against C (mxf8f6f4); random, accumulate, a large C, zero-sum groups, subnormal scales, spread scales, a dominant C, zero scales, scale bytes with the top bit set (mxf4nvf4).

**Two more checks.** The production route: scales placed by eight `tcgen05.cp.32x128b.warpx4` from a 32-lane table in shared memory (DeepGEMM's descriptor: LBO 0, SBO 128), with the region first poisoned to `0xFF` (a NaN scale in both formats), compared with the same prediction. The pair: each half of the paired MMA's D against the one-CTA MMA on the same rows, bit for bit.

**Edges** (`edges` mode, `edges_of`). Fixed vectors on `f8-1cta` and `f4-1cta`, vector `v` in row `v` of A and column `v` of B, every other element zero and every other scale neutral, read at `D[v][v]`: each puts MMA-Sim's D one cell away from one alternative's (the window one bit narrower or wider, a cancelled group taking e_zero, a signed UE4M3 scale), plus value checks (scales adding, subnormal products lifted by scales), a NaN scale in each format, and `kind::mxf4nvf4` groups of zero products or under a zero scale beside a small C (T1575: anchoring either at its scales' exponent fails). `EDGE` lines print the inputs, D and every candidate; `VERDICT edges cfg=… PASS` means D equalled MMA-Sim's on every non-NaN vector. Lachesis decides the same vectors (`Tests/Numerics.lean`, `t1574` and `anchors`).

**Configurations.** `f8-1cta` (SF IDs 0, 0), `f8-1cta-id12` (1, 2), `f8-1cta-id30` (3, 0), `f8-pair` (DeepGEMM's shape and columns: SFA 256, SFB 260), `f4-1cta`, `f4-1cta-plain` (no collector qualifier), `f4-pair` (FlashInfer's shape), and `f8-1cta-swap`, `f4-1cta-swap` (SFA above SFB at other columns). The UE8M0 E2M1 configurations are in the next section.

## `kind::mxf4` and UE8M0 `kind::mxf4nvf4`

Recorded in [T1621](../../b300-2026-12-18/T1621/README.md).

**Configurations** (all K 64, SFA 264 above SFB 256 as both DeepGEMM kernels place them, except the block16 one):

| name | instruction | CTAs, M, N | SF IDs (A, B) | idesc |
|---|---|---|---|---|
| `mxf4-1cta` | `tcgen05.mma.cta_group::1.kind::mxf4.block_scale.block32` | 1, 128, 128 | 0, 0 | `0x08A00480` (DeepGEMM's first K half) |
| `mxf4-1cta-id22` | same | 1, 128, 128 | 2, 2 | `0x48A004A0` (its second K half) |
| `mxf4-1cta-id02` | same | 1, 128, 128 | 0, 2 | `0x08A004A0` |
| `mxf4-pair` | `tcgen05.mma.cta_group::2.kind::mxf4.block_scale.block32` | 2, 256, 128 | 0, 0 | `0x10A00480` (DeepGEMM's) |
| `mxf4-pair-id22` | same | 2, 256, 128 | 2, 2 | `0x50A004A0` (DeepGEMM's) |
| `nvf4-b32-1cta` | `tcgen05.mma.cta_group::1.kind::mxf4nvf4.block_scale.block32` | 1, 128, 128 | 0, 0 | `0x08A00480` |
| `nvf4-b32-1cta-id20` | same | 1, 128, 128 | 2, 0 | `0x48A00480` |
| `nvf4-b16-ue8-1cta` | `tcgen05.mma.cta_group::1.kind::mxf4nvf4.block_scale.block16` | 1, 128, 128 | 0, 0 | `0x08A00480`; SFA 256, SFB 264 |

The idesc follows Table 53 (S:40401–40600): A and B type E2M1 = 1 (bits 7–9, 10–11), scale type UE8M0 = 1 (bits 23–24), SFB ID bits 4–5 and SFA ID bits 29–30 (0 or 2 at block32, 0 at block16), N >> 3 at 17–22, M >> 7 at 27–28. Both ptxas versions compile `kind::mxf4.block32` and `kind::mxf4nvf4.block32` to the same instruction word, `UTCOMMA` (`UTCOMMA.2CTA` paired; block16 is `UTCOMMA.BLOCK16`), so the instruction's kind is not in the SASS and the idesc decides; the `nvf4-b32` rows check that PTX's two spellings agree on hardware.

**Placement.** As above, with UE8M0 1.0 (`0x7F`) as the neutral byte and 2.0 (`0x80`) as the perturbation. The baseline is the same D = 340 (elements 16h..16h+15 are 0.5, 1, 2, 4); at block32 doubling block 0's scale adds 20 and block 1's adds 320, which names the block; at block16 the shares are 4, 16, 64, 256 as before. The prediction is the reading above: at block32 with ID 0 a row's two scales are bytes 0 and 1 of its word, with ID 2 bytes 2 and 3; the other half-word is inert.

**Arithmetic.** MMA-Sim's `TCGen05MMABlockScale` takes `MMA_GST_FDPA(G 16, F 35, RZ-FP32, L_max 64, e_zero −139)` for every K 64 block-scaled kind (`nv_ptx/sim.py:180–195`); at block32 `gst_fdpa` repeats each scale over the block's two groups of 16 (`fdpa.py:263–265`), and a UE8M0 scale is 2^(x − 127) with significand 1. The port is the same function with the block size and scale type as parameters (`f4_pred`). The alternatives that must each fail somewhere: a 34- or 36-bit window, groups of 8, groups of 32 (one group per block32 scale, block32 only), a cancelled group taking e_zero, one term per product in a 25-bit window, an exact sum, and a group of zero products anchoring at its scales' exponent. The UE4M3-only alternatives (a signed scale, a zero scale anchoring) have no UE8M0 counterpart: a UE8M0 byte has no sign and no zero. Campaigns (one launch each, every cell): `rand` (scale exponents −10..10, no C), `rand-acc`, `window` (a large C), `zerosum` (groups cancelling to zero under the row's largest scale), `wide` (every non-NaN UE8M0 byte, so overflow to infinity and underflow, and C over the whole f32 range), `spread` (scales near 2^−27 or 2^23 mixed), `C-dominant`, `in-block-window` (block 0's scales 31 to 51 binades above the rest, so the other blocks' groups lose bits to the window: separates F, groups of 8 and groups of 32), `zero-products` (a block, or its first half, of zero products under the row's largest scale beside a small C). The production route (`tcgen05.cp.32x128b.warpx4`, LBO 0, SBO 128, the descriptor both DeepGEMM kernels use) and, for the paired rows, each half against the one-CTA row with the same SF IDs (`mxf4-1cta`, `mxf4-1cta-id22`) are checked as above.

**Edges** for every UE8M0 E2M1 configuration (`edges_of`, `edges_e8`), vector `v` at `D[v][v]` as above, written with a scale per group of 16 that at block32 gives a block's two groups the same scale: `scales-add` (16 · 2^3 · 2^−10), `scales-extreme` (2^−127 against 2^127, so `0x00` is 2^−127 and not zero), `window-F35` (+2^16 and −2^16 cancel, and 3 · 2^−20 keeps 2^−19 at F 35, none at F 34, all at F 36), `halves-G32` (two groups each 3 · 2^−20 in one block beside the cancelled pair: 2^−18 in groups of 16, 3 · 2^−19 in groups of 32), `cancel-anchors` (a group 36 − 36 under exponent 16 anchors the window), `nan-scale` (`0xFF`), and `zeroproducts` (groups of zero products under exponent 46 beside C = 1.5 · 2^−40: C survives if they take e_zero). Groups of 8 have no edge vector; the campaigns separate them.

**Production spellings** (read from the corpus PTX). `0e8aab3456956c87` (DeepGEMM `sm100_mqa_logits`, FP4, `.target sm_100a`): 18 `tcgen05.mma.cta_group::1.kind::mxf4.block_scale.block32 [d], adesc, bdesc, idesc, [sfa], [sfb], p`, in pairs over a K step of 128: idesc `0x08A00480` (SF IDs 0, 0) on the first 64, then `0x48A004A0` (2, 2) with both descriptors advanced 32 bytes, so a 4-byte scale word carries four blocks of 32 and the two MMAs read its two half-words. SFB is at D + 384 + 4·stage, SFA at D + 392 + 12·stage (three A tiles of 128 rows, four columns each), all placed by `tcgen05.cp.cta_group::1.32x128b.warpx4` with descriptor LBO 0, SBO 128, no swizzle (`0x400800000000` plus the address). `3b036ca302b38381` (DeepGEMM `sm100_fp8_fp4_gemm_1d1d`, FP4 A and B): 16 `tcgen05.mma.cta_group::2.kind::mxf4.block_scale.block32`, idesc `0x10A00480` then `0x50A004A0` (M 256, N 128; IDs 0, 0 then 2, 2), SFA 264 and SFB 256 for one stage, 268 and 260 for the next, placed by `tcgen05.cp.cta_group::2.32x128b.warpx4` with the same descriptor; it commits with `.multicast::cluster`. The configurations above take these shapes, idescs and the copy route; the test's own D sits at column 0 and its scale region at 256–287.

**Output.** Per configuration: `PLACEMENT … MATCH|DIFFER`, `ARITH` per campaign with mismatch counts for each of its candidates and how many cells each alternative separates from MMA-Sim's, `CP_ROUTE_TOTAL`, `PAIR_VS_1CTA_TOTAL`, and `VERDICT arith cfg=… PASS|FAIL`: PASS means MMA-Sim's function matched every cell, every alternative failed somewhere, the copy route matched, and (paired) each half equalled the one-CTA result. A run that exceeds 1750 s prints `TIMEOUT watchdog` and exits; a kernel whose MMA never completes prints `TIMEOUT cfg=…`.

```sh
CUDA_VISIBLE_DEVICES=<one GPU taken through the agent-bus board> ./run.sh <output directory on scratch> all|edges [cfg ...]
```

The new configurations alone (paired rows need their one-CTA row in the same run):

```sh
CUDA_VISIBLE_DEVICES=<GPU> ./run.sh <dir> all mxf4-1cta mxf4-1cta-id22 mxf4-1cta-id02 mxf4-pair mxf4-pair-id22 nvf4-b32-1cta nvf4-b32-1cta-id20 nvf4-b16-ue8-1cta
CUDA_VISIBLE_DEVICES=<GPU> ./run.sh <dir2> edges mxf4-1cta mxf4-1cta-id22 mxf4-1cta-id02 mxf4-pair mxf4-pair-id22 nvf4-b32-1cta nvf4-b32-1cta-id20 nvf4-b16-ue8-1cta
```

`run.sh` builds with ptxas 13.3 and 12.9, keeps each build's SASS and a `UTC…` excerpt, and runs each build.
