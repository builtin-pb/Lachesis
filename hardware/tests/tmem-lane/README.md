# tmem-lane (HWALLOC1): which lane holds a fresh Tensor Memory grant, and which lane stores alloc's base

**Question.** The model gives `tcgen05.alloc`/`dealloc`/`relinquish_alloc_permit`'s one effect, and alloc's store of the base column to `[dst]`, to lane 0 alone ([allocator and base store](../../../Lachesis/Front/Tcgen05.lean#L113-L119)); PTX says one warp performs the instruction and every thread executes it (S:41549–41551, S:41560–41566) and names no storing thread (S:41571–41572). WARPACT1's design W (`<work>/final.md`) makes the effect the warp's: each lane's later `tcgen05` steps follow the grant in its own order, and the store is any lane's. W certifies more than today and waits for these rows. T631 (`hardware/index/tcgen05-alloc.md`) showed ELECT, a find-and-set loop and one `STS`, but not which lane stores; T1412's listings (`hardware/b300-2026-11-03/T1412/sass/`) put that `STS` inside the elected lane's branch, before a `WARPSYNC.ALL`.

**What the hardware can and cannot show.** Tensor Memory accesses outside a CTA's allocation do not fault (T1449: a holder read a peer's MMA output in freed columns, no fault). So "no fault" alone does not show that lane 5's MMA came after the grant: in a quiet row an MMA issued before the grant writes the same free cells and reads back right. The rows under load add a detector: a successor CTA queues in its own `alloc` while the holder keeps its 512 columns and checks a pattern in them; a successor's `tcgen05` write landing before its grant lands in the holder's held columns and shows in the holder's check. `cal_early` puts lane 5's MMA before the alloc on purpose, to show the detector fires. P3's hazard, a free taking effect before lane 5 has passed its wait, is likewise visible only when another CTA can claim the freed columns while this CTA's readers still use them, so P3's no-barrier free is repeated in the final phase with a successor queued, and `cal_free` frees there at once to show that detector fires.

## The probe

One kernel (`probe.ptx.in`), rows by defines (`run.sh`), eight warps per CTA, a multiple of four, so the readers form a warpgroup. This was meant to keep warp w on sub-partition w % 4 (`hardware/index/tcgen05.md`: a warp's Tensor Memory lane quarter follows `%warpid % 4`); the run refuted that as a placement (75% of CTAs sat at other offsets), but the readers' quarters followed their warp rank at every offset (Results). Warp 0 allocates all 512 columns, frees them, and its lane `ISSUER` issues. Warps 4–7, a warpgroup, read D: warp w reads Tensor Memory lanes 32(w % 4) to 32(w % 4) + 31 (S:41649–41670), and warp 0's lanes never read. Warps 1–3 hammer shared-memory atomics under load and sleep (`nanosleep`) when quiet, until warp 0 is done.

**The MMA.** One `tcgen05.mma.cta_group::1.kind::f16 [0], adesc, bdesc, idesc, false`: M = 128, N = 128, K = 16, f16 A and B, f32 D, idesc `0x08200010` (S:40100–40200: D f32 at bits 4–5, N >> 3 = 16 at bits 17–22, M >> 4 = 8 at bits 24–28). A and B are K-major with the 128-byte swizzle (carry-hop's descriptors, S:39895–39935). Row i of A holds f16 (i + 1) throughout and row j of B holds f16 (j + 1) · 2^tag, so the swizzle, which permutes 16-byte chunks within a row only, cannot matter, and D[i][j] = 16 (i + 1) (j + 1) 2^tag exactly (below 2^22) at Tensor Memory lane i, column j. tag is this SM's CTA count mod 4 (a per-SM atomic), so successive CTAs on one SM differ by tag alone, and a word that differs from its expected value in the exponent only is another CTA's write of the same cell (`xonly`). The readers check all 16,384 words of D per trial and refill D with a sentinel (`0x7FC0DEAD`) before each free, so a lost MMA reads the sentinel. Lane 5 uses Tensor Memory address 0 directly (the only base a 512-column grant can have), never the address `[dst]` holds: reading `[dst]` without synchronization is the S question.

**The rows.** Each condition runs every row; each toolchain runs every condition.

| row | MODE | sequence per trial |
| --- | --- | --- |
| `p2_lane5` | 0 | warp 0 allocates 512; lane 5 alone issues the MMA (no fence, no barrier), commits to FULL and waits on FULL; readers wait on FULL, after-fence, check D, refill; fenced `bar.sync` of warp 0 and the readers; warp 0 reads `[dst]` (must be 0) and frees |
| `p2_lane0` | 0 | the same with lane 0 issuing (the control: today's model admits it) |
| `cal_early` | 2 | as `p2_lane5`, but lane 5's MMA and commit come before the alloc; readers begin after warp 0's alloc (fenced named barrier) |
| `p3_lane5` | 1 | as `p2_lane5` to the readers' refill; readers before-fence and arrive on DONE (count 128); lane 5 waits on FULL and on DONE, then `tcgen05.fence::after_thread_sync` in lane 5 only; warp 0 frees with no barrier; the next trial's 512-column alloc is the re-allocation |
| `p3_lane0` | 1 | the same with lane 0 issuing, waiting and fencing (the control) |
| `cal_free` | 6 | trials as `p2_lane5`; in the final phase warp 0 frees right after relinquishing, while the readers still hold and check |
| `s` | 3 | thread 0 stores the sentinel to `[dst]`; `bar.sync`; warp 0 allocates; lane 0 alone reads `[dst]` (`ld.volatile`), then lane 5 alone; fenced `bar.sync`; warp 0 frees |
| `s_all` | 4 | as `s`, but every lane of warp 0 reads `[dst]` once right after the alloc (ballot of the sentinel) |
| `s_cal` | 5 | as `s`; warp 0 arrives on a named barrier just before its alloc, and warp 4, waiting on it, reads `[dst]` from its lane 0 at once (T631's firing control) |

**Final phase (every row, once per CTA).** Warp 0 allocates 512 again (in P3, the last re-allocation); readers store the expected D; warp 0 relinquishes the permit, so a successor CTA can start on the SM and queue in its alloc (T140, T254); readers spin `HOLD_NS`, check the pattern (the detector: `final_*`), refill the sentinel; warp 0 frees after a fenced barrier of warp 0 and the readers; the busy warps stop. In P3 the last free has P3's shape instead: the readers before-fence and arrive on DONE, `ISSUER` waits on DONE and fences, and warp 0 frees with no barrier, so a free taking effect before `ISSUER`'s wait would let the queued successor's MMA land in the columns the readers are checking. In `cal_free` warp 0 frees right after relinquishing.

**Conditions.** `quiet`: one CTA per SM (footprint over half the SM's shared memory), 256 threads, 256 trials per CTA, `HOLD_NS` 0, 512 launches: about 19M trials per row on 148 SMs. `load`: two CTAs per SM by footprint (2c ≤ per-SM shared < 3c, registers checked, carveout 100, two CTAs' registers within the SM's under `.maxnreg 128`), 256 threads, 1,184 CTAs per launch (8 per SM), one trial per CTA, `HOLD_NS` 20,000, 2,048 launches: every CTA after an SM's first queues behind its predecessor's final phase, so its trial's alloc is a contended grant (about 2.1M per row), and lane 5's MMA follows a grant that came out of ptxas's retry loop.

**Output.** One `total` line per row: `ctas`, `ctas_wrong`, `ctas_final_wrong`, then sums: `trials`, `wrong`, `sentinel`, `xonly` (the trials' checks), `final_wrong`, `final_sentinel`, `final_xonly` (the final check), `base_bad` (`[dst]` read after a fenced barrier not 0), `s_lane0`, `s_lane5` (S reads of the sentinel), `s_observer` (`s_cal`'s warp-4 reads of the sentinel), `s_any` (`s_all`'s trials with any lane reading it), `s_other` (S reads neither the sentinel nor 0), `long_trials` (trials over 10 µs from before the alloc to after the free: queued grants), `busy_iters`; `s_mask` (OR of `s_all`'s ballots), `longest_ns`, `elected_lanes` (bit k set when `elect.sync` under a full mask picked lane k in warp 0), `warp0_off` and `warp4_off`, `predecessors`, `words_checked` (P rows). Up to eight `example` lines show a CTA's whole row when it has a wrong word, a bad base or an odd S read. A fault ends the row with the CUDA error and `row_exit=1`; a lost dealloc leaves the next 512-column alloc waiting forever and ends the row at the four-second host watchdog (`HOST_WATCHDOG`, `row_exit=124`).

## Predictions

"Today" is the model at main (`Front/Tcgen05.lean`'s `allocator`: lane 0's allocator step and store; a grant reaches another thread only through `tcgen05.fence::before_thread_sync`, D52). "W" is WARPACT1's design. The verdicts below are argued from those rules for these exact programs, not decided in Lean: the probe uses forms the model does not load (`%globaltimer`, busy warps). WARPACT1's nearest decided programs differ: its `mmaAt k` (`Witnesses.mma0_clean`, `Witnesses.mma5_lifetime` today; `Probe.probe_mma5_clean` under W's time order) has a before-fence and `bar.warp.sync` after the alloc and reads the base from `[dst]`; its `exampleSynced` (`Probe.today_example_lifetime`, `Probe.probe_example_clean`) is PTX's Example 1 with `bar.warp.sync`; `readAt k` (`Witnesses.read0_clean`, `Witnesses.read5_race`) reads `[dst]` from lane k after the alloc with no synchronization, as `s` does.

| row | today | W | hardware, predicted |
| --- | --- | --- | --- |
| `p2_lane5` | `lifetime` fault: lane 5's MMA is not after lane 0's grant | clean | no fault, `wrong=0`, `final_wrong=0`, `base_bad=0` |
| `p2_lane0` | clean | clean | the same; this row voids every P row if it fails |
| `cal_early` quiet | `lifetime` | `lifetime` | `wrong=0` (no holder sees it: the quiet rows cannot see an early MMA) |
| `cal_early` load | `lifetime` | `lifetime` | `final_wrong>0` (`final_xonly` mostly) in the predecessors; the successor's own check reads the predecessor's refill (`sentinel>0`) |
| `cal_free` quiet | a fault (readers use freed columns) | the same | `final_wrong=0` (nobody claims the columns) |
| `cal_free` load | a fault | the same | `final_wrong>0` in the predecessors (the successor's MMA in the columns they check) |
| `p3_lane5` | a fault at the dealloc: lane 0's dealloc is not after lane 5's MMA or the readers' accesses | clean | no fault, no watchdog (every re-allocation granted), `base_bad=0`, `wrong=0`, `final_wrong=0` |
| `p3_lane0` | clean | clean | the same |
| `s` | lane 0 never reads the sentinel (its own store, in its order); lane 5 may (a race) | both may (a race) | `s_lane0=0`, `s_lane5=0`, `s_other=0` |
| `s_all` | lanes other than 0 may | every lane may | `s_any=0` |
| `s_cal` | warp 4 may (no synchronization) | the same | `s_observer` close to `trials`; this row voids `s` and `s_all` if it reads 0 |

**SASS, predicted** (from T1412's listings, `cta_group::1`): every alloc is an elected branch (`ELECT P0`, `@!P0 BRA` to a `WARPSYNC.ALL`, inside: the `UTCATOMSWS.FIND_AND_SET.ALIGN` retry loop with `NANOSLEEP`, two `ATOMS.OR` to the compiler's ownership record and an unpredicated `STS` of the base), so the elected lane alone stores and every other lane resumes only at the `WARPSYNC.ALL`, after the `STS`; lane 5's MMA then lies behind its own branch on `issuer` (perhaps an ELECT/`VOTEU` loop around the `UTCHMMA`). A dealloc is an ownership check in every lane, then an ELECT/`VOTEU.ANY` loop around `UTCATOMSWS.AND` (T725); in `p3_lane5` the question is what lies between lane 5's DONE wait (`SYNCS.PHASECHK`) and the `UTCATOMSWS.AND`: a reconvergence (`WARPSYNC`/`BSYNC`) predicted. `elected_lanes=00000001` predicted (lane 0).

## Reading

Judge each toolchain by its own rows, never pooled, and quiet and load apart.

- **Validity.** `p2_lane0` and `p3_lane0` must read `wrong=0`, `final_wrong=0`, `base_bad=0`, no fault: otherwise the encoding or check is wrong and every P row is void. Load rows count only with `busy_iters>0` and `long_trials` near `ctas` less 148 × launches (successors queued); otherwise the load condition did not happen.
- **Calibrated zero.** A load question row's `final_wrong=0` is calibrated when (1 − p)^n < 0.01, n being the question row's `predecessors` (CTAs with a later CTA on their SM in the launch: blocks less the SMs used, per launch; its `long_trials`, the successors that queued, should be close) and p, from the same toolchain, `cal_early` load's `ctas_final_wrong / predecessors` for `p2_lane5` (a successor's MMA before its grant) and `cal_free` load's for `p3_lane5` (a free before `ISSUER`'s wait; there the successors find the columns free and do not queue, so `long_trials` is near 0). A premature P3 free later in the hold than `cal_free`'s (right after the relinquish, where the non-issuer lanes would reach it) leaves a shorter overlap, so `cal_free`'s rate overstates the detection of such a free. The detector reads `final_wrong`, not only `final_xonly`: a successor whose warps sat on other sub-partitions would write shifted rows (`warp0_off`, `warp4_off` count CTAs whose warp 0 or warp 4 is off sub-partition 0). A write landing after the holder's check and refill but before its free (about a microsecond of fences, barrier and dealloc) is invisible; the calibrations' rates include that blind window. Quiet P rows show only no fault and the result word for word; their zero says nothing about order (`cal_early` quiet predicted 0). `s` and `s_all` are a smoke check, not a measurement: within the allocating warp no PTX-valid shape must read the sentinel, since the allocation's shared-memory store keeps same-address order with later non-tcgen05 instructions (S:41122–41123) and every lane resumes only after the whole warp executed it (S:41560–41561), so their zero is predicted whichever lane stores and cannot be calibrated. `s_cal` shows only that the sentinel is installed and an unsynchronized reader can see it (T631's control).
- **P2/P3 lane 5 clean on both toolchains and both conditions, calibrated:** a lane other than the elected one used a fresh grant, and freed it, through its own instruction order, as compiled; the SASS names what orders it (the allocator branch's reconvergence). This is the hardware evidence W's question 1 asks for.
- **Any fault, wrong word, `final_wrong`, or watchdog in `p2_lane5` or `p3_lane5` with its control clean:** W is unsound on this machine; do not land it.
- **`s_lane0 > 0`:** today's model certifies a read that went wrong (it is unsound). **`s_lane5 > 0`, `s_lane0 = 0`:** the store is lane 0's, as today says. **Both 0 (predicted):** nothing about the storing lane; with the `STS` in the elected branch before the reconvergence, every lane's later read saw the base as compiled, which S:41122–41123 also reads as stating, so a looser reading could be priced later, and W stays stricter.
- **Which lane stores:** the lane that runs the allocator branch holding the `STS` (the SASS), taken to be the lane `elect.sync` under a full mask picks (`elected_lanes`), since election is deterministic for a membermask (S:28688–28689) and the branch opens with the same full-warp ELECT; this is an inference, not an observation of the store.

## Results (T1452, `hardware/b300-2026-11-03/T1452/`)

The main run was at `3eca403d4` on a B300 under ptxas 12.9.86 and 13.3.73, every row once per toolchain. A rerun of `cal_free` and `p3_lane5_load` followed at `04ba929db`. The record's README has the counts, the SASS and the reading. In brief:

- **P2.** `p2_lane5` and `p2_lane0` were clean quiet and under load: no fault, `wrong=0`, `final_wrong=0`, `base_bad=0`. `cal_early` load fired in all 2,121,728 predecessors per build, so `p2_lane5` load's zero is calibrated, (1 − p)^n = 0. `cal_early` quiet read 0, as predicted.
- **P3.** `p3_lane5` and `p3_lane0` were clean, with no watchdog: every re-allocation was granted.
  - In the main run `cal_free` hung in all four rows: its trials lacked the MMA (`#if MODE == 0`; fixed in `a1bd2961b`).
  - In the rerun, `cal_free` load fired in 2,424,831 of 2,424,832 CTAs, and `p3_lane5` load was clean again with n = 2,121,728 queued successors. So P3's zero is calibrated: p ≥ 2,121,727 / 2,121,728 over the CTAs with a successor.
  - `ctas_final_wrong / predecessors` exceeds 1, because a CTA without a successor is written by its predecessor's late refill, so it is not the rate.
  - `cal_free` quiet read 0, as predicted.
- **S.** Every S count was 0. `s_cal` fired in 99.0–100% of trials. `elected_lanes=00000001`.
- **SASS.** The alloc is an elected branch whose unpredicated `STS` stores the base, closed by a `WARPSYNC.ALL`. Lane 5's `UTCHMMA` follows that `WARPSYNC.ALL`, with no data dependence on the grant. P3's dealloc follows a second `WARPSYNC.ALL`, which closes lane 5's branch after its waits. Both orders are compiled (CO).
- **Lane quarters.** `warp0_off` = `warp4_off` = 75% in every finished row. Yet the P rows' checks were right at every placement: addresses follow the warp's rank (S:36520–36525, S:41649–41670), while cells follow the CTA's placement.
- **A missed prediction.** A successor's rows land +1 or +2 quarters over in its predecessor's view, so `final_xonly` was only 0.90% of `cal_early` load's foreign words, missing the prediction "`final_xonly` mostly". The detector reads `final_wrong`, so the calibration stands.

## Commands

Preflight (no GPU; read every row's `.window` before the run):

`ASSEMBLE_ONLY=1 OUT=/abs/new/dir CUDA_HOME=/usr/local/cuda-13.3 PTXAS_LIST="/usr/local/cuda-12.9/bin/ptxas /usr/local/cuda-13.3/bin/ptxas" hardware/tests/tmem-lane/run.sh`

Run (B300, one device):

`OUT=/abs/new/dir2 CUDA_HOME=/usr/local/cuda-13.3 CUDA_VISIBLE_DEVICES=<n> PTXAS_LIST="/usr/local/cuda-12.9/bin/ptxas /usr/local/cuda-13.3/bin/ptxas" hardware/tests/tmem-lane/run.sh`

`PTXAS_LIST` is required (`jit` may be added). Each toolchain's 18 rows land in `OUT/<ptxas version>/tmem-lane-<row>.{ptx,cubin,sass,out,window}`; each row is capped at 15 s. `QUIET_LAUNCHES`, `QUIET_TRIALS`, `LOAD_BLOCKS`, `LOAD_LAUNCHES` and `HOLD_NS` override the defaults above.
