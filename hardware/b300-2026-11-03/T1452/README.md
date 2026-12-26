# T1452 (tmem-lane, B300): a lane other than the elected one uses a fresh Tensor Memory grant in its own order, as compiled, and the warp frees it after that lane's waits alone, both calibrated under load; the elected lane stores the base

This is `HWALLOC1`'s test, filed as T1452. It is two runs: the main run (`run.out`) and a rerun of the P3 calibration after a probe fix (`rerun.out`).

**Run.** one B300 GPU (NVIDIA B300 SXM6 AC, 148 SMs, driver 13040), 2026-11-25 21:59–22:12, by us.
- Code: `HWALLOC1` at `3eca403d4`. [The test's README](../../tests/tmem-lane/README.md) there gives the rows, predictions and reading rules.
- Toolchains: ptxas 12.9.86 and 13.3.73, `sm_103a`, offline cubins, cuobjdump 13.3.

Files:
- `run.out`: the main run's output, ending `DONE rc=1` because of `cal_free`'s watchdogs;
- `rerun.out` and `rerun/<toolchain>/`: the rerun, at `04ba929db` on GPU 2 at 22:46 with `ROWS="cal_free_quiet cal_free_load p3_lane5_load"`, ending `DONE rc=0`. MODE 6's guard was fixed in `a1bd2961b`; `p3_lane5`'s PTX is unchanged since `3eca403d4`, and its harness now prints `predecessors`;
- `preflight.out`: the `ASSEMBLE_ONLY=1` pass (no ptxas failure);
- per toolchain, `tmem-lane-<row>.{ptx,cubin,sass,out,window}` and `toolchain.txt` (the `.window` files are `sass.py`'s);
- `sha256.txt`.

**Rows.** Each of the 18 rows ran once per toolchain, under one of two conditions:
- **quiet:** 75,776 CTAs (512 launches of 148, one per SM) of 256 trials each, so 19,398,656 trials per row. In the rows with an MMA and a check, that is 3.18e11 checked words.
- **load:** 2,424,832 CTAs (2,048 launches of 1,184, two per SM), one trial each plus the final phase, with the busy warps running. Each row had 2,121,728 queued grants: `long_trials` = CTAs − 148 × 2,048 exactly, since every SM was used in every launch.

`words_checked` in the `.out` files is trials × 16,384 for every row, including the S rows, which check no D. Only the P rows' counts are checked words.

## Result

Every count below holds on both 12.9.86 and 13.3.73 unless a pair is given. "Every row" means every row of the main run that finished (`cal_free`'s four there have no totals) and every row of the rerun.

- **P2 (`p2_lane5`: lane 5 issues the MMA to address 0 after the alloc, with no fence and no barrier).** No fault, `wrong=0`, `final_wrong=0`, `base_bad=0`, quiet and load. The lane-0 control `p2_lane0` read the same.
  - **Under load: calibrated.** `cal_early` load issues lane 5's MMA before the alloc. It fired in every predecessor: `ctas_final_wrong` = 2,121,728 = predecessors (here equal to `long_trials`), so p = 1. Its successors read their predecessors' sentinel refill in every word: `sentinel` = 34,762,391,552 = 16,384 × 2,121,728. With n = 2,121,728 queued grants in `p2_lane5` load, (1 − p)^n = 0 < 0.01.
  - **Quiet: no order shown.** `cal_early` quiet read `wrong=0` too: an MMA before the grant writes free columns, which no access check guards (T1449), and reads back right. So the quiet rows show only no fault and the right result.
- **P3 (`p3_lane5`: lane 5 waits on FULL and on the readers' DONE and fences; warp 0 frees with no barrier).** No fault and no watchdog, so every re-allocation was granted: 255 per CTA in the trials plus the final one when quiet, and the final one under load. Also `base_bad=0`, `wrong=0`, `final_wrong=0`, quiet and load; the control `p3_lane0` read the same.
  - **Under load: calibrated, by the rerun.** In the main run `cal_free` hung in all four rows (`HOST_WATCHDOG`, `row_exit=124`, no totals). Its trials had no MMA: at `3eca403d4` the MMA and commit were under `#if MODE == 0`, though MODE 6 used the P2 block, so FULL never completed. All four listings have no `UTCHMMA`. This was fixed in `a1bd2961b`.
  - **What the rerun read.** `cal_free` frees at once after relinquishing, where a premature P3 free would fall.
    - Load: `ctas_final_wrong` = 2,424,831 of 2,424,832 CTAs, with `predecessors` = 2,121,728 and `long_trials=0` (its successors find the columns free and never queue).
    - Its trials read the predecessors' sentinel: 111,343 CTAs (12.9.86) and 134,206 (13.3.73), every wrong trial word being the sentinel.
    - Quiet read 0, as predicted.
    - `p3_lane5` load, in the same rerun, was clean again: `wrong=0`, `final_wrong=0`, `long_trials` = 2,121,728.
  - **p and its denominator.** `ctas_final_wrong` exceeds `predecessors` because in `cal_free` a CTA with no successor in its launch is written too: its predecessor's late sentinel refill lands in the columns it freed early. `final_sentinel` = 5,813,551,552 (12.9.86) and 5,817,341,248 (13.3.73), more than the 303,104 such CTAs × 16,384 words.
    - So `ctas_final_wrong / predecessors` (1.14) is not a probability.
    - P3's hazard is a queued successor writing a holder's columns, and its opportunities are the CTAs with a successor: n = `predecessors` = `long_trials` = 2,121,728 in `p3_lane5` load.
    - Over the same set, at most 303,104 of the 2,424,831 firing CTAs lack a successor, so at least 2,121,727 of the 2,121,728 predecessors fired: p ≥ 1 − 4.7e-7. (Over all CTAs, p = 2,424,831 / 2,424,832.)
    - Either way (1 − p)^n is 0 to any precision, far below 0.01.
  - **Quiet: no order shown,** as for P2: no other CTA can claim the freed columns.
- **S.** `s_lane0=0`, `s_lane5=0`, `s_any=0`, `s_other=0`, `s_mask=00000000`, quiet and load. This is the smoke check the README predicts: no shape within the allocating warp must see the sentinel.
  - `s_cal` fired. 12.9.86: 19,398,656 of 19,398,656 quiet and 2,424,832 of 2,424,832 load. 13.3.73: 19,391,604 quiet (99.96%) and 2,400,454 load (99.0%).
- **`elected_lanes=00000001` in every row:** `elect.sync` under a full mask picked lane 0.
- **`warp0_off` = `warp4_off` = 75% of CTAs in every row:** 56,704 of 75,776 quiet, 1,818,624 of 2,424,832 load. Read below.
- **One prediction missed.** The README predicted `final_xonly` would be most of `cal_early` load's foreign words. It was 0.90% (310,378,496 of 34,529,607,680), because a successor's rows land shifted in its predecessor's view (below). The detector reads `final_wrong`, so its calibration stands.

## SASS (every row, both toolchains; the `.window` files)

Addresses and registers below are from the quiet listings; the load listings differ only in them.

- **The alloc: the elected lane runs it alone and stores the base.**
  - The branch is `ELECT P`, then `@!P BRA` to a `WARPSYNC.ALL`.
  - Inside the elected branch: `DEPBAR`, `UTCATOMSWS.FIND_AND_SET.ALIGN`, a retry loop with `NANOSLEEP 0x64`, the ownership record's `ATOMS.OR` (one in 12.9.86, two in 13.3.73), and an unpredicated `STS` of the base to `[dst]` (the probe's `slot`, shared offset 32,784, `[UR8+0x8010]` in the quiet listings).
  - The other lanes branch straight to the `WARPSYNC.ALL` and wait there.
  - 12.9.86 also has a failure path: an `STS` of −1 and a `CALL.REL.NOINC`, entered by every lane before the ELECT on a flag test (`LDS.U8`).
- **P2: one `WARPSYNC.ALL` alone orders lane 5's MMA after the find-and-set.** After the `WARPSYNC.ALL` closing the alloc branch come `ISETP.NE.U32.AND P, PT, R116, 0x5` and `@P BRA`. Lane 5 alone then runs `R2UR` of the constant 0 and the `UTCHMMA` (`tmem[UR]` from 0, `idesc` `0x8200010`). There is no ELECT loop and no dependence on the grant's value.
  - In `cal_early`, the `UTCHMMA` and `UTCBAR` precede the find-and-set: before the allocation's ELECT in 12.9.86, and between that ELECT and the find-and-set in 13.3.73.
- **P3: a second `WARPSYNC.ALL` alone orders the free after lane 5's waits.**
  - Lane 5's branch: `UTCHMMA`, `UTCBAR`, then `SYNCS.PHASECHK.TRANS64.TRYWAIT` on FULL and on DONE (retries out of line, with `YIELD`). The after-fence leaves nothing but a `NOP` there.
  - The other lanes branch to the `WARPSYNC.ALL` that closes lane 5's branch: 13.3.73 `@P0 BRA 0xf30` quiet and `0x1050` load, distinct from the alloc's at `0xe20` and `0xf40`.
  - The dealloc follows that `WARPSYNC.ALL`: each lane's ownership check (an `LDS` of the record, and a `CALL.REL.NOINC` on a mismatch, T725's check), a `VOTEU.ANY`/`UFLO` election, and `UTCATOMSWS.AND`.
  - The final-phase free (`dealloc1`) has the same lead-in: DONE's `TRYWAIT`, then the `WARPSYNC.ALL`.
- **S:** after the alloc's `WARPSYNC.ALL`, lane 0's and lane 5's `LDS` are predicated reads.

## Reading

- **WARPACT1's question 1 (P2), as compiled by 12.9.86 and 13.3.73.** A lane other than the elected one used a fresh grant through its own instruction order. With a successor queued, no successor's MMA landed in its predecessor's held columns in 2,121,728 grants per build: a calibrated zero.
  - What orders it is the `WARPSYNC.ALL` closing the elected allocation branch, ptxas's convergence of a `.sync.aligned` instruction (S:41560–41566), not a separate hardware order of the `tcgen05` pipeline. Given that SASS, the zero tests that the `WARPSYNC.ALL` holds lane 5 until the grant.
  - `cal_early`'s MMA, issued while the successor queues, is the failure a lane skipping that convergence would show.
  - A landing in the last microsecond or so before the predecessor's free (after its check and refill) would be invisible. The calibration's rate includes that window.
  - A lowering without the convergence is not excluded by this run.
  - Status: CO for the order, HW0 cal. for no early landing (load).
- **P3, as compiled.** The whole warp frees after lane 5's waits alone, held by the `WARPSYNC.ALL` that closes lane 5's branch, and every re-allocation was granted with no fault (CO). Under load, no free took effect while the readers still checked, in 2,121,728 queued successors per build, calibrated by `cal_free` (HW0 cal.). The blind window is the same as P2's: a write landing after the check and refill but before the free.
- **The storing lane.** The `STS` runs in the elected branch alone. The branch opens with the same full-warp `ELECT` that picked lane 0 for `elect.sync` in every CTA (deterministic for a membermask, S:28688–28689), so the base is stored by lane 0. That is an inference: the S rows cannot tell which lane stores.
  - It is consistent with today's model (lane 0's step and store, `Front/Tcgen05.lean:108–111`).
  - W's "any lane" store is stricter.
  - Every lane's later read saw the base (the smoke check), as S:41122–41123's same-address order for the allocation's store reads.
- **Lane quarters (`warp0_off`, `warp4_off`).**
  - **Placement.** In 75% of CTAs, warp 0's `%warpid % 4` was not 0, and `warp4_off` equalled `warp0_off` in every row. So the test README's premise, that warp w sits on sub-partition w % 4, is false as a placement.
  - **Within a CTA, addresses follow rank.** Every CTA's reader warps 4–7 read their own MMA's rows in the P rows (`wrong=0`), at offsets other than 0 (75% of CTAs) as at 0. A warp's Tensor Memory lane addresses therefore follow its rank in its warpgroup, as PTX's table states: warp-rank and warpgroup at S:36520–36525, access at S:41649–41670. The MMA's rows follow the same mapping. `%warpid` names only a thread's current location (S:46752–46760). Within a CTA this cannot be told apart from quarters fixed by `%warpid % 4` with an address map rotated by placement; only the offsets 1 and 2 appear in the examples.
  - **Across CTAs, cells follow placement.** Equal addresses were not equal cells. In `cal_early` load, none of the 34,529,607,680 foreign words was the same cell's: the totals match rows shifted by +1 or +2 quarters exactly.
    - Per predecessor, 16,274.3 wrong and 146.3 exponent-only words: the one predecessor in seven with tag 3 gives 16,384 and 256, the rest 16,256 and 128. Shifts of 0 or 3 quarters do not fit.
    - Sixteen identical decoded examples (launch 0, tag 0, eight SMs per build) show a predecessor's row 48, column 127, holding 69,632 = 16 · 128 · 34: the successor's row 16 at tag 1, one quarter over, at the same lane within the quarter.
  - This extends `hardware/index/tcgen05.md`'s one-warp finding (successive CTAs rotate over the quarters) to warpgroup CTAs. This run does not itself tie `%warpid` to cells; that rests on T869.

## Open

- A lowering of `alloc` or `dealloc` without the convergence (another ptxas, or JIT) is untested.
