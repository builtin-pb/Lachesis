# T1580 (B300): after one relaxed query saw a barrier's phase complete, the barrier's later `inval` and re-`init`, the querier's own right after the query or another warp's after the querier's flag, never let the observed arrive land on the fresh object: 0 of 47,360,000 a row and build; the release rows not separating

**Question.** Causality's observation arm ([S:7356–7366](../../../reference/ptx-isa-9.4.txt#L7356)) orders an arrive X before Y when a query Z observes X and Z precedes Y in proxy-preserved base causality. The litmus files of the arm's former departure D-COBS make Y the barrier's `mbarrier.inval`: the querier's own (`litmus/open-faults/mbarrier-inval-after-oneshot-test-wait-races`), or one after a wait loop (`litmus/mbarrier/relaxed-wait-hides-inval-reuse-race-bad`). [T1579](../T1579/README.md) tested only a later query as Y, by another warp. Here Y is an `inval` and re-`init`, by the querier right after its one-shot relaxed query, or by another warp after the querier's flag. If the inval and init took effect before the query was answered, X could land on the fresh object and the query report it: the query true with the fresh object's phase 0 complete.

**Result.** Weak outcome (the query true, the fresh object's phase 0 complete), per row and build, summed over four levers of 11,840,000 trials each:

| Row | The querier after its query | Who re-initializes, after what | ptxas 13.3 | ptxas 12.9 | Status |
|---|---|---|---:|---:|---|
| R0 | `st.relaxed.cta` flag | warp 2, after an `ld.relaxed.cta` poll (control) | 0 | 0 | HW0 cal., not separating |
| R1 | `st.release.cta` flag | warp 2, after an `ld.acquire.cta` poll (question) | 0 | 0 | HW0 cal., not separating |
| R2 | `fence.acq_rel.cta`, `st.relaxed.cta` flag | warp 2, after an `ld.acquire.cta` poll | 0 | 0 | CO |
| R3 | `st.relaxed.cta` flag | warp 2, at its own random time (calibration) | 15,744,601 | 9,484,239 | HW+ |
| R4 | its own `inval` and `init`, in the same `asm` (question) | the querier | 0 | 0 | HW0 cal. |

Per lever (delay range in cycles, the querier's own backlog of private queries), R3's weak count under 13.3 / 12.9: 0–511, 8: 3,169,271 / 75,551; 0–2,047, 8: 2,961,169 / 1,793,903; 0–2,047, 64: 4,859,948 / 3,255,388; 0–8,191, 256: 4,754,213 / 4,359,397. The query was true in 8.2–11.8 million of the 11.84 million trials per lever in R0–R2 and R4 (3.4–5.8 million in R3), and in those four rows the fresh object's phase completed up to 2,586,929 times a lever (none at the first lever), always on a false answer: the arrive landed after the re-`init` only when the query had not seen it. No poll timed out ([outputs](outputs/)).

So no row broke the arm, the querier's own `inval` included, though its code issues the `inval` right after the query without waiting for the answer. The relaxed flag (R0) never broke it either, so for the release rows the zeros show the hardware keeps more than PTX asks, not that the release is what keeps it.

## Program

[hardware/tests/relaxed-query-acquire](../../tests/relaxed-query-acquire/README.md) `test-d.cu`, [T1579](../T1579/README.md)'s harness. 148 CTAs of 256 threads, one per SM, 100,000 trials per CTA and launch with the five rows interleaved, four launches per lever. Each trial starts from a fresh count-one barrier (phase 0). Warp 0's lane 0 waits a random delay and arrives `.relaxed.cta` (X). Warp 1's lane 0 waits its own delay and makes `LQ` relaxed queries of a private barrier whose phase never completes. In one `asm` statement it then queries the barrier once, `test_wait.parity.relaxed.cta` (z), and stores the flag as the row says or (R4) runs `mbarrier.inval` and `mbarrier.init` of the barrier with count one, then records z with `selp`. Warp 2's lane 0 polls the flag (at most 65,536 reads), or (R3) waits its own delay, and runs the same `inval` and `init`. Five warps flood the barrier unit and shared memory. After a CTA barrier, thread 0 spins 4,096 cycles, tests the fresh object's phase 0, stores the answer (so it is in hand before the object changes), and initializes the barrier again for the next trial.

## SASS

[sass-excerpts.txt](sass-excerpts.txt) (`audit.py`). In both builds the R0 and R3 flag store (`STS`) waits on nothing after the query (`SYNCS.PHASECHK.TRANS64`, write scoreboard 0). In R1, `st.release.cta` is `MEMBAR.ALL.CTA` then the `STS`, waiting only on the membar. In R4 the `inval` (`SYNCS.CCTL.IV`) follows the query directly, waiting on nothing, then `FENCE.VIEW.ASYNC.S` and the `init` (`SYNCS.EXCH.64`). So R0, R1, R3 and R4 are hardware-decided. In R2 the `SEL`, which waits on the query, comes before `fence.acq_rel.cta`'s code: compiled order. Warp 2's `inval` is reached only through its poll loop's exit; thread 0's check waits on its answer (`SEL`, then the `STS`) before its `inval`.

## What the zeros show

The detector works: when warp 2's re-`init` is not tied to the query (R3), the arrive lands on the fresh object and a later query sees it complete, up to 41% of trials. Neither a flag, relaxed or release, nor the querier's own next instructions ever let a re-`init` take effect before a query issued earlier had been answered: the barrier unit served the CTA's operations on one barrier in issue order, as in T1579 and, for an unanswered query, [T622](../../index/query-loops.md) (whose calibration did not separate true answers).

For the model: no machine shows an observation by a relaxed or one-shot query failing to order the barrier's later `inval` and re-`init`, the querier's own or another warp's after a release.

## Run

2026-12-18, 03:34–03:35 EST, our B300 node (B300 SXM6 AC, cc 10.3, driver 620.70.10), GPU 6 through the agent board as backfill, alone on it (2 MiB in use before). ptxas 13.3.73 and 12.9.86. Outputs, binaries and SASS are hashed in [sha256.txt](sha256.txt); the binaries and full SASS are kept on the node.

## Caveats

- One machine, one CTA; no H200 or JIT run.
- Not separating for the release: R0's zero means the levers never opened the window the arm closes.
- One releaser kind for X: a same-CTA warp's relaxed arrive; one count (one).

Status: HW0 cal. (R0, R1, R4; R0 and R1 not separating), CO (R2), HW+ (R3, the calibration) · B only · ptxas 13.3.73 and 12.9.86.
