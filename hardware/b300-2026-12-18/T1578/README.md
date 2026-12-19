# T1578 (B300): a relaxed mbarrier query, then `fence.acquire`, ordered the thread's later loads after the release it observed, loop and one-shot, `.cta` and `.cluster`: 0 stale, the unfenced controls stale up to every trial; as compiled (the fences wait for the answer)

**Question.** PTX's acquire pattern includes "a strong read on M followed by an acquire memory fence", and its example observes a completion with `mbarrier.try_wait.relaxed p, [barrier]; @p fence.acquire;` ([S:7184–7194](../../../reference/ptx-isa-9.4.txt#L7184)). The model's D-RQ (`HeadsAcquire` in [Model.lean](../../../Lachesis/Model/Model.lean)) lets no relaxed query head a pattern, and [T720](../../index/query-loads.md) tested the form only with `fence.sc.cta`. With `fence.acquire` itself, in a retry loop and as one query, at CTA and at cluster scope, does a B300 ever let the load after the fence miss the release the query saw?

**Result.** Stale loads among true answers, per build (ptxas 13.3.73 and 12.9.86):

| Program, row | Query, fence | ptxas 13.3 | ptxas 12.9 | Status |
|---|---|---:|---:|---|
| `test-a` (same CTA, `ld.shared`; 1,420,800,000 lane-trials a row) R0 | relaxed `test_wait`, none (calibration) | 2,266,592 of 818,797,248 | 2,208 of 803,752,384 | HW+ |
| R1 | relaxed `test_wait`, `fence.acquire.cta` | 0 of 809,107,712 | 0 of 803,906,304 | CO |
| R2 | relaxed `test_wait`, `@q fence.acquire.cta` (PTX's form) | 0 of 830,011,200 | 0 of 848,581,696 | CO |
| R3 | relaxed `try_wait` loop, `fence.acquire.cta` | 0 of 1,420,800,000 | 0 of 1,420,800,000 | CO |
| R4 | relaxed `try_wait` loop, none (control) | 604,122,016 of 1,420,800,000 | 0 of 1,420,800,000 | HW+ (13.3); CO (12.9) |
| R5 | relaxed `test_wait`, `fence.sc.cta` (T720's row 1) | 0 of 853,261,376 | 0 of 853,607,008 | HW0 cal. |
| `test-b` (cluster peer, `ld.global.ca` after an L1 warm-up; 22,200,000 trials a row) V0 | relaxed `.cluster` loop, none (control) | 22,200,000 of 22,200,000 | 22,199,999 of 22,200,000 | HW+ |
| V1 | relaxed `.cluster` loop, `fence.acquire.cluster` | 0 of 22,200,000 | 0 of 22,200,000 | HW0 cal., as compiled |
| V2 | relaxed `.cluster` loop, `fence.acquire.cta` (scope control) | 22,189,364 of 22,200,000 | 22,186,845 of 22,200,000 | HW+ |
| V3 | relaxed `.cluster` `test_wait`, `@p fence.acquire.cluster` (PTX's form) | 0 of 6,632,277 | 0 of 6,631,299 | HW0 cal., as compiled |
| V4 | relaxed `.cluster` `test_wait`, `fence.acquire.cluster` | 0 of 6,630,806 | 0 of 6,632,393 | HW0 cal., as compiled |
| V5 | relaxed `.cluster` `test_wait`, none (control) | 6,636,321 of 6,638,639 | 6,634,349 of 6,637,019 | HW+ |
| V6 | `.acquire.cluster` loop, none (reference) | 0 of 22,200,000 | 0 of 22,200,000 | CO |

No load read a value newer than the release's, and none was neither old nor new. In `test-b` the warm-up load read an older line in nearly every trial of the rows with no L1 invalidate (V0, V2, V5, and V3 after a false answer), never in V1, V4 or V6 ([outputs](outputs/)).

So PTX's pattern held wherever PTX gives it: a relaxed query, in a loop or alone, followed by `fence.acquire` at a scope covering the releaser. `fence.acquire.cta` after a peer CTA's `.release.cluster` arrive left the reload stale (V2), as PTX allows: a `.cta` fence is not morally strong with the peer ([S:7099–7108](../../../reference/ptx-isa-9.4.txt#L7099)).

## Program

[hardware/tests/relaxed-query-acquire](../../tests/relaxed-query-acquire/README.md): `test-a.cu`, `test-b.cu`, `run.sh`, `audit.py`. `test-a` is T720's harness: 148 CTAs of 256 threads, 300,000 trials per CTA and launch with the six rows interleaved, six launches. Warp 0's lane 0 waits 0–1,023 cycles, stores `t + 1` to a shared word and arrives `.release.cta` on a count-one barrier. Every lane of warp 1 waits its own 0–1,023 cycles and runs the row in one `asm` statement. Six flood warps query a never-completing barrier and make 32-way conflicted shared loads. `test-b` is T731's harness: 74 two-CTA clusters, rank 1 thread 0 the producer, rank 0 thread 0 the consumer, 100,000 trials per cluster and launch, each variant launched three times. The one-shot rows spin 0–5,999 cycles before the query, count only true answers, and after the measured load drain the phase with a relaxed loop.

## SASS

[sass-excerpts.txt](sass-excerpts.txt) (`audit.py`; write scoreboard, read scoreboard and wait mask of each instruction from the query to the measured load). On sm_103a, both builds:

- `fence.acquire.cta` is a `NOP` whose wait mask holds every scoreboard (`111111`), the query's included (R1; R2 as `@P0 NOP`; R3 after the loop's exit branch, which already waits on the answer). These rows are compiler-ordered.
- `fence.sc.cta` is a bare `MEMBAR.SC.CTA`, and the `LDS` after it waits on neither it nor the query (R5): hardware decides, as in T720.
- R0's `LDS` waits on nothing. In R4 ptxas 13.3 issues the `LDS` between the first `TRYWAIT` and the loop's exit branch, and a retry branches back past it, so the loaded value can predate the answer that exits ("weak loads rise above a relaxed wait loop's first `TRYWAIT`", [compiler.md](../../index/compiler.md)); ptxas 12.9 loads after the exit branch.
- `fence.acquire.cluster` is a `CCTL.IVALL` waiting on every scoreboard (V1, V4; `@P0 CCTL.IVALL` in V3), as the `.acquire.cluster` loop's own `@P1 CCTL.IVALL` (V6). `fence.acquire.cta` is again a waiting `NOP` with no invalidate (V2). In V3–V5 ptxas places the reload after a branch on the answer, so it issues only after a true one.

## What the zeros show

The calibrations fired in the same runs: R0 (both builds) and R4 (13.3) for `test-a`, V0, V2 and V5 for `test-b`, at up to every trial. The question rows' zeros are compiled order: each acquire fence's code waits for the query's answer, and `fence.acquire.cluster` also invalidates L1. They hold "as compiled by ptxas 13.3 and 12.9" on one machine. Where PTX's pattern is decided by hardware alone, R5 (`fence.sc.cta`, T720's form) kept the load fresh again, 0 of about 853 million true answers per build.

They do not cover every acquire fence. After a one-shot query, `fence.sc.cta` does not wait for the answer, and a late true answer let the thread's next `tcgen05.mma` read the operand from before the observed bulk copy (T513 row 4, HW+; `litmus/queries/successors-one-shot-acquire-query-fence-sc-cta-mma-stale-operand`, `allowed`). The model reads `fence.sc` as an acquire fence (D-SC). So the one-shot form of PTX's pattern is not something the model may grant from these zeros. The loop form is safe: its exit branch waits for the answer, so any fence after it follows the answer.

## Run

2026-12-18, 02:38–02:41 EST, our B300 node (B300 SXM6 AC, cc 10.3, driver 620.70.10), GPU 7 through the agent board as backfill (free on the board; 79 GB held by another process). `test-b` was run twice: the second run, kept here, split the first run's counter of odd values into reloads newer than the release (none) and warm-up loads older than the trial. The first run had the same zeros and calibrations. Outputs, binaries and SASS are hashed in [sha256.txt](sha256.txt); the binaries and full SASS are kept on the node.

## Caveats

- One machine and two ptxas builds; no H200, A100 or JIT run.
- Every question row is compiler-ordered; the hardware question (a fence that does not wait) is answered here only for `fence.sc.cta` (R5), as T720 answered it.
- One producer kind per program: a thread's release arrive. A bulk copy's completion (T513's producer) is not tested here.

Status: CO (R1–R3, V1, V3, V4: HW0 cal. as compiled), HW0 cal. (R5), HW+ (R0, R4 under 13.3, V0, V2, V5) · B only · ptxas 13.3.73 and 12.9.86 · extends [T720](../../index/query-loads.md) (ra5's relaxed form) to `fence.acquire` at `.cta` and `.cluster`.
