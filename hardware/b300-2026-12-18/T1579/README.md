# T1579 (B300): after one relaxed query saw a barrier's phase complete, another warp that waited for the querier's later flag never saw it incomplete, with a release flag or a relaxed one: 0 of 59,200,000 a row and build; the release rows uncalibrated

**Question.** Causality's observation arm ([S:7356–7366](../../../reference/ptx-isa-9.4.txt#L7356)) orders a write X before Y when a read Z observes X and Z precedes Y in proxy-preserved base causality. For an mbarrier, X is an arrive, Z a query and Y a later access to the same barrier, possibly by another thread through a release and an acquire. The model's D-COBS (`Cause` in [Model.lean](../../../Lachesis/Model/Model.lean)) withholds the arm at a query that does not acquire. One relaxed query's answer is not waited on by the thread's next store ([T1039](../../index/queries.md)), and CTA-scope membars do not hold it ([query-holds.md](../../index/query-holds.md)). So can a warp that waits for the querier's later flag query the same barrier and find the phase incomplete, when the querier's query found it complete?

**Result.** Weak outcome (warp 1's query true, warp 2's later query false), per row and build, summed over four levers of 14,800,000 trials each:

| Row | Warp 1 after its query | Warp 2 before its query | ptxas 13.3 | ptxas 12.9 | Status |
|---|---|---|---:|---:|---|
| R0 | `st.relaxed.cta` flag | `ld.relaxed.cta` poll (control) | 0 | 0 | HW0 uncal. |
| R1 | `st.release.cta` flag | `ld.acquire.cta` poll (question) | 0 | 0 | HW0 uncal. |
| R2 | `fence.acq_rel.cta`, `st.relaxed.cta` flag | `ld.acquire.cta` poll | 0 | 0 | CO |
| R3 | `st.relaxed.cta` flag | none: its own random delay (calibration) | 24,951,368 | 24,094,315 | HW+ |

Per lever (delay range in cycles, warp 1's own backlog of private queries before the measured one), R3's weak count under 13.3 / 12.9: 0–511, 8: 7,737,432 / 7,370,163; 0–2,047, 8: 4,186,803 / 3,951,538; 0–2,047, 64: 6,921,992 / 6,643,982; 0–8,191, 256: 6,105,141 / 6,128,632. Warp 1's query was true in 9.96–14.76 million of each row's 14.8 million trials per lever; no poll timed out ([outputs](outputs/)). An earlier run of the first two levers gave the same zeros (R3: 4,812,142 and 3,018,029 under 13.3, 4,845,935 and 3,040,243 under 12.9).

So no row broke the arm. But the relaxed control never broke it either: within one CTA, a warp that waited for a flag stored after another warp's query always saw at least what that query saw. The zeros of R1 show the hardware keeps more than PTX asks here, not that the release is what keeps it.

## Program

[hardware/tests/relaxed-query-acquire](../../tests/relaxed-query-acquire/README.md) `test-c.cu`. 148 CTAs of 256 threads, one per SM, 100,000 trials per CTA and launch with the four rows interleaved, four launches per lever. Each trial is a fresh phase of a count-one barrier (parity `t & 1`). Warp 0's lane 0 waits a random delay and arrives `.relaxed.cta` (X). Warp 1's lane 0 waits its own delay, then makes `LQ` relaxed queries of a private barrier whose phase never completes (its own backlog in the barrier unit). In one `asm` statement it then queries the barrier once, `test_wait.parity.relaxed.cta` (z), stores the flag `t + 1` as the row says, and records z with `selp`. Warp 2's lane 0 polls the flag (at most 65,536 reads) and queries the barrier (z'); in R3 it waits its own delay instead. Five warps flood the barrier unit and shared memory throughout. A CTA barrier ends each trial after X's arrive.

## SASS

[sass-excerpts.txt](sass-excerpts.txt) (`audit.py`). In both builds the R0 and R3 flag store (`STS`) waits on nothing after the query (`SYNCS.PHASECHK.TRANS64`, write scoreboard 0). In R1, `st.release.cta` is `MEMBAR.ALL.CTA` then the `STS`, which waits only on the membar's scoreboard. So R0, R1 and R3 are hardware-decided. In R2 ptxas moves the `selp` (`SEL`, which waits on the query) above `fence.acq_rel.cta`, and the fence's `NOP` (13.3) or the `STS` (12.9) waits on every scoreboard: compiled order. Warp 2's query is reached only through the poll loop's exit.

## What the zeros show

The calibration (R3) shows the weak outcome is counted when warp 2's query is not tied to warp 1's. No lever opened the window through the flag, relaxed or release: the barrier unit served one CTA's queries of one barrier in issue order. Equivalently, warp 1's query was answered before its flag reached warp 2 and warp 2's query reached the unit. Earlier tests closing a phase through a flag stored after a query also never opened that window within a CTA ([queries.md](../../index/queries.md), open questions: T647, T652, T668, T709); only an L1 flood stalling the flag store about 6,000 cycles did, in 0.005–0.01% of trials (T668 `test-c.cu`).

For the model: no machine shows an observation by a relaxed query failing to carry to a later access to the same barrier. Here the hardware gives that order even with a relaxed flag. In the same thread, a relaxed query is never answered after the thread's later `inval` and re-`init` of the barrier (T632, HW0 cal.; B, H, A). And a retry loop's later accesses wait on its exit branch.

## Run

2026-12-18, 02:44–02:47 EST, our B300 node (B300 SXM6 AC, cc 10.3, driver 620.70.10), GPU 7 through the agent board as backfill. Another member's timing benchmark started on GPU 7 a minute before (`bus ls`: "decode step bound ... timing only"), so the two shared it for about three minutes. Our kernels use under 1 GB. ptxas 13.3.73 and 12.9.86. Outputs, binaries and SASS are hashed in [sha256.txt](sha256.txt); the binaries and full SASS are kept on the node.

## Caveats

- One machine, one CTA; no H200 or JIT run.
- Uncalibrated for the release: R0's zero means the levers never opened the window the arm closes.
- Only a later query as Y. A later `inval`, re-`init` or arrive by the second thread is not tested.
- One releaser kind for X: a same-CTA warp's relaxed arrive.

Status: HW0 uncal. (R0, R1), CO (R2), HW+ (R3, the calibration) · B only · ptxas 13.3.73 and 12.9.86.
