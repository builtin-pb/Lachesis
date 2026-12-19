# T1621 (B300) — block-scaled `tcgen05.mma` `kind::mxf4.block32` (one CTA and paired) and `kind::mxf4nvf4.block32`, UE8M0 scales, read a row's two scales from the half-word `SF_ID` names and compute MMA-Sim's `gst_fdpa` bit for bit, as does `kind::mxf4nvf4.block16` with UE8M0 scales; the two block32 kinds lower to the same `UTCOMMA`; ptxas 13.3.73 and 12.9.86

**Question.** The model gives an MMA a result only on a path hardware records measured (D15). A corpus of Blackwell kernels (DeepGEMM, CUTLASS, SGLang, vLLM) blocks on `tcgen05.mma.cta_group::1.kind::mxf4.block_scale.block32` (67 kernels) and its `.cta_group::2` form (51). [T1570](../../b300-2026-12-17/T1570/README.md), [T1574](../../b300-2026-12-17/T1574/README.md) and [T1575](../../b300-2026-12-17/T1575/README.md) measured only `kind::mxf8f6f4` and `kind::mxf4nvf4.block16` with UE4M3 scales. For `kind::mxf4` and `kind::mxf4nvf4` PTX gives the following:
- `.block32` is `.scale_vec::2X` at K 64 (S:44211–44219).
- Table 69 admits UE8M0 at `.block32` and at `.block16` for `mxf4nvf4`, and UE8M0 only at `.block32` for `mxf4` (S:43335–43390). UE4M3 at `.block32` needs `sm_107f` (S:43405–43406).
- The instruction descriptor carries E2M1 = 1 and scale type UE8M0 = 1, with `SFA_ID` and `SFB_ID` "0 or 2" (Table 53, S:40401–40600).
- At 2X "SFA_ID specifies the half word offset" (Figure 239, S:43434–43441; `SFB_ID` Figure 258, S:43556–43563).

PTX does not say which bytes a row's two scales occupy, or what is computed. MMA-Sim (microsoft/MMA-Sim 44b3ac0) answers the second:
- `TCGen05MMABlockScale` takes `MMA_GST_FDPA(G=16, F=35, rho="RZ-FP32", L_max=64, e_zero=-139)` for every K 64 block-scaled `tcgen05.mma` (`nv_ptx/sim.py:180–195`). Its shape list names `m128n{n}k64.kind::mxf4.block32…ue8m0`, `kind::mxf4nvf4.block32…ue8m0` and `kind::mxf4nvf4.block16` with UE8M0 or UE4M3 (`nv_ptx/isa_tcgen05mma.py:44–54`).
- At block32 `gst_fdpa` gives each scale to its block's two groups of 16 (`arithmetic/fdpa.py:263–265`).
- UE8M0 is read as `torch.float8_e8m0fnu` (`nv_ptx/isa_common.py:11`): `0x00` is 2^−127 and `0xFF` is NaN.
- MMA-Sim models M 128 on one CTA only: "TODO: support tcgen05mma with .ws and .cta_group::2" and "TODO: support sm_103/sm_107" (`isa_tcgen05mma.py:11–12`).

**Prediction before the run.** T1570's reading, with block `q`'s scale in byte `SF_ID + q`: at 2X with ID 0, a row's two scales are bytes 0 and 1 of its word; with ID 2, bytes 2 and 3. The arithmetic is the test's host port of `gst_fdpa` with block size and scale type as parameters (`f4_pred`, `sim`). In a host check before the run (no GPU), each fixed vector gave the D listed below as `sim`, and each alternative differed from `sim` somewhere in the random campaigns.

**Result.** Every verdict in scaled2 and scaled2-edges is PASS under both builds. The two builds' outputs are identical apart from sweep timings, and the edges outputs are byte-identical ([outputs/](outputs/)).

*Placement* (`PLACEMENT … -> MATCH`, `disagree=0 predicted_but_inert=0 odd=0`, every configuration; the sweep's `raw_map.txt` is identical in both builds):

| configuration | instruction | CTAs, M, N | SF IDs (A, B) | idesc | scale bytes predicted = found | inert bytes |
| --- | --- | --- | --- | --- | --- | --- |
| `mxf4-1cta` | `kind::mxf4.block_scale.block32` | 1, 128, 128 | 0, 0 | `0x08a00480` | 1,280 | 15,104 of 16,384 |
| `mxf4-1cta-id22` | same | 1, 128, 128 | 2, 2 | `0x48a004a0` | 1,280 | 15,104 of 16,384 |
| `mxf4-1cta-id02` | same | 1, 128, 128 | 0, 2 | `0x08a004a0` | 1,280 | 15,104 of 16,384 |
| `mxf4-pair` | same, `cta_group::2` | 2, 256, 128 | 0, 0 | `0x10a00480` | 2,560 | 30,208 of 32,768 |
| `mxf4-pair-id22` | same, `cta_group::2` | 2, 256, 128 | 2, 2 | `0x50a004a0` | 2,560 | 30,208 of 32,768 |
| `nvf4-b32-1cta` | `kind::mxf4nvf4.block_scale.block32` | 1, 128, 128 | 0, 0 | `0x08a00480` | 1,280 | 15,104 of 16,384 |
| `nvf4-b32-1cta-id20` | same | 1, 128, 128 | 2, 0 | `0x48a00480` | 1,280 | 15,104 of 16,384 |
| `nvf4-b16-ue8-1cta` | `kind::mxf4nvf4.block_scale.block16` | 1, 128, 128 | 0, 0 | `0x08a00480` | 2,560 | 13,824 of 16,384 |

So at 2X row `r` of a CTA's A takes block `q`'s scale from lane `r`, column `sfa + r/32`, byte `SFA_ID + q`. Column `j` of B takes it from lane `32p + j mod 32`, column `sfb + j/32`, byte `SFB_ID + q`, for sub-partition `p`. The other half-word is inert, and in a pair each CTA reads its own Tensor Memory. With UE8M0 at 4X the four blocks fill the word, as with UE4M3 in T1570. Every configuration's baseline was D = 340 in every cell (`SWEEP_BASE … off_expected=0`).

*Arithmetic* (`ARITH_TOTAL`, `CP_ROUTE_TOTAL`, `PAIR_VS_1CTA_TOTAL`; identical in both builds). Each cell is a mismatch count against hardware, over every cell of every campaign:

| configuration | cells | `sim` | F34 | F36 | G8 | G32 | zerosum-ezero | perproduct-F25 | exact | zeroproducts-anchor | cp route cells (mismatches) | pair = one CTA cells (differ) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `mxf4-1cta` | 294,912 | 0 | 2,751 | 2,819 | 1,590 | 1,293 | 307 | 42,703 | 45,307 | 14,466 | 65,536 (0) | |
| `mxf4-1cta-id22` | 147,456 | 0 | 1,512 | 1,566 | 919 | 717 | 207 | 21,064 | 23,502 | 7,043 | 32,768 (0) | |
| `mxf4-1cta-id02` | 147,456 | 0 | 1,276 | 1,385 | 785 | 654 | 221 | 20,361 | 22,658 | 8,715 | 32,768 (0) | |
| `mxf4-pair` | 589,824 | 0 | 5,593 | 5,638 | 3,301 | 2,603 | 931 | 81,392 | 93,749 | 31,363 | 131,072 (0) | 589,824 (0) |
| `mxf4-pair-id22` | 294,912 | 0 | 2,747 | 2,803 | 1,566 | 1,268 | 472 | 41,815 | 44,822 | 15,690 | 65,536 (0) | 294,912 (0) |
| `nvf4-b32-1cta` | 294,912 | 0 | 2,742 | 2,838 | 1,583 | 1,285 | 616 | 42,596 | 45,055 | 13,725 | 65,536 (0) | |
| `nvf4-b32-1cta-id20` | 147,456 | 0 | 1,454 | 1,436 | 876 | 666 | 241 | 20,831 | 23,048 | 8,277 | 32,768 (0) | |
| `nvf4-b16-ue8-1cta` | 294,912 | 0 | 4,027 | 4,014 | 2,267 | (block32 only) | 2,642 | 57,525 | 37,566 | 30,432 | 65,536 (0) | |

MMA-Sim's `gst_fdpa` matched every cell:
- `kind::mxf4.block32`: 1,474,560 cells, one CTA and paired.
- `kind::mxf4nvf4.block32`: 442,368 cells.
- `kind::mxf4nvf4.block16` with UE8M0: 294,912 cells.

There were no NaNs and no sentinels. The scales placed by `tcgen05.cp.32x128b.warpx4` gave the same D (491,520 cells, 0 mismatches). Each half of the paired D equalled the one-CTA MMA with the same SF IDs in 884,736 of 884,736 cells. MMA-Sim's own function covers only M 128 on one CTA, so the paired claim rests on this equality. Every alternative failed in at least 207 cells per configuration:
- groups of 32 (one group per block32 scale): 654 to 2,603;
- groups of 8: 785 to 3,301;
- a cancelled group taking e_zero: 207 to 2,642;
- a group of zero products anchoring at its scales: 7,043 to 31,363, all in the `zero-products` campaign.

*Edges* (`edges mxf4-1cta nvf4-b32-1cta nvf4-b16-ue8-1cta`, `VERDICT edges cfg=… PASS (0 of 6 non-NaN vectors off sim)` for each). Vector `v` sits in row `v` of A and column `v` of B, with every other element zero and every other scale `0x7F`. All three configurations gave the same D:

| vector | A, B (index:code) | scales A, B (block 0, block 1) | C | D (hardware = `sim`) | alternatives that differ |
| --- | --- | --- | --- | --- | --- |
| scales-add | 16 × 1.0 in group 0, both | `82 7f`, `75 7f` (2^3, 2^−10) | 0 | `3e000000` (0.125) | none (a value check) |
| scales-extreme | same | `00 7f`, `fe 7f` (2^−127, 2^127) | 0 | `41800000` (16) | none (`0x00` is 2^−127, not zero) |
| window-F35 | `0:02,16:02,32:03`, `0:02,16:0a,32:01` | `87 76` both (2^8 · 2^8; 2^−9 · 2^−9) | 0 | `36000000` (2^−19) | F34 `00000000`, F36 and exact `36400000`, perproduct-F25 `00000000` |
| halves-G32 | as window-F35 plus `48:03`, `48:01` | `87 76` both | 0 | `36800000` (2^−18) | G32, F36 and exact `36c00000`, F34 and perproduct-F25 `00000000` |
| cancel-anchors | `0:07,1:07,32:03`, `0:07,1:0f,32:01` | `87 76` both | 0 | `36000000` | zerosum-ezero, F36 and exact `36400000`, F34 and perproduct-F25 `00000000` |
| zeroproducts | none | `96 96` both (2^23 · 2^23) | `2bc00000` (1.5 · 2^−40) | `2bc00000` | zeroproducts-anchor `00000000` |
| nan-scale | 16 × 1.0 in group 0, both | `ff 7f`, `7f 7f` | 0 | `7fffffff` | the port does not model NaN (it gives `7f800000`) |

At block16 the scales are given per group: `8787 7676` for `87 76`, and so on.

Each prediction came out as made: the reading of `SF_ID` as a half-word, and the port's D on every vector and every random cell.

**Method** ([hardware/tests/mma-blockscale](../../tests/mma-blockscale/README.md), sections *`kind::mxf4` and UE8M0 `kind::mxf4nvf4`*; `test.cu` sha256 in [sha256.txt](sha256.txt), uncommitted at run time). T1570's harness is unchanged. One thread issues the MMA from shared-memory descriptors (K-major, no swizzle). D is preset by `tcgen05.st`, and the scale region (columns 256–287, every lane, both CTAs of a pair) is written by `tcgen05.st` or, on the copy route, by eight `tcgen05.cp.32x128b.warpx4` from a 32-lane table (LBO 0, SBO 128) into a region poisoned with `0xFF`.

- *Sweep.* Each scale byte is doubled alone (UE8M0 `0x7F` → `0x80`) over a baseline whose elements 16h..16h+15 are 0.5, 1, 2, 4. Doubling block 0's scale then adds 20 to D and block 1's adds 320, which names the block.
- *Arithmetic.* Nine campaigns per configuration, twice over (once when an SF ID is non-zero), each one launch with every cell compared: `rand`, `rand-acc`, `window`, `zerosum`, `wide` (every non-NaN UE8M0 byte), `spread`, `C-dominant`, `in-block-window` and `zero-products`.
- *Configurations.* They take the corpus kernels' shapes, idescs and copy route. In the one-CTA kernel `0e8aab3456956c87` (DeepGEMM `sm100_mqa_logits`), `0x08A00480` then `0x48A004A0` cover the two K halves of a K-128 step. In the paired kernel `3b036ca302b38381` (DeepGEMM `sm100_fp8_fp4_gemm_1d1d`) they are `0x10A00480` then `0x50A004A0`. In both, SFA sits 8 columns above SFB.

This change also widens the harness's per-candidate tallies from 8 to 16. T1575 brought `kind::mxf4nvf4`'s candidates to 10, so an arith run would have written past the arrays, adding zeroscale-anchor's separations to the sentinel count and forcing FAIL. Only edges mode had run since T1575, so no record is affected. scaled1's `f4-1cta` is the first arith run with 10 candidates: it shows `sentinel=0` beside `sep_zeroscale-anchor=230`.

**Controls.**
- Placement and pairing: `PREDICTOR_SELFCHECK OK` came first; its hand values now include UE8M0 at block32 and block16. Every sweep baseline was exact, and each paired configuration's sweep covers both CTAs.
- Configurations as controls: `f8-1cta` reran T1570's configuration in the same run. Placement matched (640 bytes), and so did 294,912 of 294,912 cells, with F24 68,577, F26 41,428, twostage 33,352 and exact 77,186 failing.
- Leaks and the copy route: the edges vectors share one launch per configuration, so a leak would show as a wrong D in another vector's cell; none did. The poisoned region on the copy route would show unwritten bytes as NaN; none did.
- scaled1 (13.3 only, every configuration including T1570's `f4-1cta`, [outputs/scaled1-13.3.txt](outputs/scaled1-13.3.txt)): the new configurations repeated scaled2's counts exactly. `f4-1cta` matched `sim` in all 589,824 cells and on the copy route. Its `VERDICT arith … FAIL` came from the test, not the MMA: T1575's zeroproducts-anchor alternative separated no cell on random UE4M3 data (`mm_zeroproducts-anchor=0`). Only T1575's edge vector rejects it, so "every alternative fails" was false. `run.sh` stopped after that build.

**SASS** ([sass-excerpts.txt](sass-excerpts.txt)). All three runs used one full `test.sass` per ptxas, the same sha256 as the helper's pre-run builds ([sha256.txt](sha256.txt)).
- *One machine word.* `kind::mxf4.block32` and `kind::mxf4nvf4.block32` lower to `UTCOMMA` (one CTA) and `UTCOMMA.2CTA` (paired). The one-CTA `probe<1, 2, 0, r>` and `probe<1, 3, 0, r>` kernels are byte-identical in full under both ptxas versions and both scale routes. So the instruction's kind is not in the machine code; only the idesc reaches the hardware.
- *Scale type and block size.* `kind::mxf4nvf4.block16` lowers to `UTCOMMA.BLOCK16`, and its kernel differs from the block32 one only in the MMA word: `0x800e0408060075ea` against `0xc00e0408060075ea` under 13.3, bit 62. The UE8M0 and UE4M3 `block16` rows run the same kernel (`probe<1, 1, 0, r>`, which `f4-1cta-plain` also uses), so the scale type too is only in the idesc.
- *Copies and commits.* The copy route lowers to `UTCCP.T.S.4x32dp128bit` (`.2CTA` paired). Each MMA is committed by `UTCBAR` (`UTCBAR.2CTA.MULTICAST` paired).

**Run.** 2026-12-18 on our B300 node (B300 SXM6 AC, cc 10.3), through the agent board as backfill on one GPU:
- scaled1: 18:54:53–18:56:14 EST;
- scaled2: 18:58:27–19:01:00 EST, both builds;
- scaled2-edges: until 19:01:24 EST.

The builds used ptxas 13.3.73 and 12.9.86 (`sm_103a`) and were driven by `run.sh` (scaled2: `all mxf4-1cta mxf4-1cta-id22 mxf4-1cta-id02 mxf4-pair mxf4-pair-id22 nvf4-b32-1cta nvf4-b32-1cta-id20 nvf4-b16-ue8-1cta f8-1cta`; scaled2-edges: `edges mxf4-1cta nvf4-b32-1cta nvf4-b16-ue8-1cta`). Outputs, binaries, full SASS and sweep maps are hashed in [sha256.txt](sha256.txt); the binaries, SASS and maps are kept on the node.

**Caveats.**
- One machine, K 64, N 128.
- The SF IDs are those run: `mxf4` one CTA (0,0), (2,2), (0,2); `mxf4` paired (0,0), (2,2); `mxf4nvf4.block32` (0,0), (2,0); `mxf4nvf4.block16` (0,0).
- The scale region is at columns 256–287, not production's 384 and above; SFA sits 8 columns above SFB, as in production.
- A NaN UE8M0 scale gave `0x7FFFFFFF`, as T1574 found for the other formats. The port does not model NaN, and the vector is excluded from the verdict.
- In `wide` the port predicts infinities for sums beyond the f32 range; hardware matched every cell. The output does not count how many cells were infinite (a host check before the run put it near a quarter).
- UE4M3 at block32, K 96 and K 128 need `sm_107f` and are not tested.

Status: HW+ · B only · ptxas 13.3.73 and 12.9.86 · extends [T1570](../../b300-2026-12-17/T1570/README.md) (placement and arithmetic, random data), [T1574](../../b300-2026-12-17/T1574/README.md) and [T1575](../../b300-2026-12-17/T1575/README.md) (edges, anchoring) to `kind::mxf4.block32`, `kind::mxf4nvf4.block32` and UE8M0 scales at block16.
