# T1760 (B300) — block-scaled `tcgen05.mma.kind::mxf8f6f4` with E2M1 for A, B or both computes MMA-Sim's `st_fdpa` bit for bit, one CTA and paired; the E2M1 operand is read packed, 16 elements in 8 bytes and 8 bytes of padding that change nothing

**Question.** The model reads `kind::mxf8f6f4` only for E4M3 (T1570). DeepGEMM's Mega MoE issues it paired with A E2M1 (its FP4 weights) and B E4M3, UE8M0 scales, M 256, N up to 192, SF IDs `k, k` for the four K steps of 32 (idesc `0x10B00280` at N 192). PTX gives the types' codes (Table 52: E4M3 0, E2M1 5, S:40286–40296) and the packing (S:42788–42807: at a Dense-K of 32, padding after 16 elements), not the arithmetic. T1576 measured the packing under the unscaled `kind::f8f6f4`, both operands of one type.

**Result.** Every cell matched MMA-Sim in every configuration, under ptxas 13.3 and 12.9, whose totals are equal; every alternative failed. `PLACEMENT … MATCH`, `VERDICT arith … PASS` and `VERDICT edges … PASS` in all 12 configurations of each.

| configuration | A, B | M, N, SF IDs | cells | sim | F24 | F26 | two-stage | exact |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `fp4a-1cta` | E2M1, E4M3 | 128, 192; 0,0 | 442,368 | 0 | 42,531 | 24,797 | 39,528 | 73,361 |
| `fp4a-1cta-id11`, `-id22`, `-id33` | same | 1,1; 2,2; 3,3 | 3 × 221,184 | 0 | 20,862+ | 12,159+ | 19,585+ | 36,517+ |
| `fp4a-pair` | same | 256, 192; 0,0 | 884,736 | 0 | 84,694 | 49,558 | 79,533 | 148,309 |
| `fp4a-pair-id11`, `-id22`, `-id33` | same | 1,1; 2,2; 3,3 | 3 × 442,368 | 0 | 42,436+ | 24,557+ | 39,766+ | 73,359+ |
| `fp4b-1cta`, `fp4b-pair` | E4M3, E2M1 | 0,0 | 442,368; 884,736 | 0 | 42,580; 85,433 | 25,702; 51,309 | 44,952; 90,738 | 77,387; 154,158 |
| `fp4ab-1cta`, `fp4ab-pair` | E2M1, E2M1 | 0,0 | 442,368; 884,736 | 0 | 24,858; 49,483 | 16,530; 33,385 | 24,943; 49,884 | 55,391; 111,040 |

(5,971,968 cells per toolchain; `+`: the least of the three.) Scales copied by `tcgen05.cp.32x128b.warpx4` gave the same (`CP_ROUTE_TOTAL … mm_sim=0`), and each half of a paired D equalled the one-CTA MMA (`PAIR_VS_1CTA_TOTAL … differ=0`). The scales lie where T1570 found them.

**Method** ([hardware/tests/mma-blockscale](../../tests/mma-blockscale/README.md), configurations `fp4*`, added here). T1570's sweep, campaigns, alternatives and edge vectors, with E2M1 codes uniform over all 16 and every padding byte of an E2M1 operand random in every campaign, so a cell that read padding would miss.

**Controls.** `PREDICTOR_SELFCHECK OK` (now with a mixed pair and a mixed subnormal product); each sweep's baseline exact; every alternative fails in every configuration.

**SASS** ([sass-excerpts.txt](sass-excerpts.txt)). `UTCQMMA` and `UTCQMMA.2CTA`, as T1570's: the types travel in the instruction descriptor.

**Run.** 2026-12-22 00:06–00:15 EST, our B300 node (B300 SXM6 AC, cc 10.3, driver 620.70.10), through the agent board as backfill on one shared GPU. Outputs in [outputs](outputs/), hashed with the binaries in [sha256.txt](sha256.txt).

**Caveats.** One machine; K-major, unswizzled, UE8M0, `scale_vec::1X`; no E5M2, E2M3 or E3M2 under this kind; NaN operands not run.

Status: HW+ · B only · ptxas 13.3.73 and 12.9.86 · extends [T1570](../../b300-2026-12-17/T1570/README.md) and [T1576](../../b300-2026-12-17/T1576/README.md).
