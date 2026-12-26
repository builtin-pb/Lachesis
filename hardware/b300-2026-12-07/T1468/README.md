# T1468 (B300): a `barrier.arrive` in one round of a named barrier never left its warp's earlier store unseen by a waiter of the next round: HW0 cal.

**Question.** PTX: "A bar{.cta}.sync or bar{.cta}.red or bar{.cta}.arrive operation synchronizes with a bar{.cta}.sync or bar{.cta}.red operation executed on the same barrier" ([S:7273–7274](../../../reference/ptx-isa-9.4.txt#L7273)); a completed barrier "is reinitialized so that it can be immediately reused", and the arrive "guarantees that when the barrier completes, prior memory accesses requested by this thread are performed relative to all threads participating in the barrier" ([S:26707–26714](../../../reference/ptx-isa-9.4.txt#L26707)). The draft models read the synchronization as holding within one round (one completion) of the barrier. variant 29 lets an arrive synchronize with the syncs of every round, which no suite file separated. Take round A, warp 0's `barrier.arrive 1, 64` completed by warp 1's `barrier.sync 1, 64`, then round B, warp 3's arrive and warp 2's sync on the same barrier. Warp 2 joins round B only after warp 1 hands it a relaxed flag. Under the drafts, warp 0's earlier store and warp 2's later load of the same word race, and a stale load is admitted. Under the variant they do not race and the stale load is forbidden: ours judges the program `bad [race], outcome admitted`, and its variant 29 `clean, outcome forbidden`. ours refuses it for a counted barrier whose rounds are timing (`drafts.txt`, the program in the drafts' format with the verdicts). Does the B300 ever show the stale load? If it does, an `allowed` litmus file kills the variant. If calibrated runs never show it, the order may be granted and no file is written.

**Program** (`hardware/tests/bar-rounds/probe.ptx.in`, `run.sh`). 128 threads per CTA; lane 0 of each warp runs and the other lanes exit at entry (a warp's arrival counts once its non-exited threads arrive, S:26702–26707). Each CTA does 1,024 trials on its own 128-byte DATA and FLAG words. Each trial writes a fresh value v (a per-CTA epoch carried across launches times the trial count, plus the trial index, plus 1), and every trial ends with `barrier.sync 2, 128` by all four warps. Within a trial:
- warp 0 stores v to DATA, then `barrier.arrive 1, 64` (round A);
- warp 1 runs `barrier.sync 1, 64` (completing round A), then stores v to FLAG with `st.relaxed.cta`;
- warps 2 and 3 spin with `ld.relaxed.cta` until FLAG equals v;
- warp 3 then runs `barrier.arrive 1, 64` and warp 2 `barrier.sync 1, 64` (round B);
- warp 2 then loads DATA with a plain `ld`, counting a stale value (below v) or a fresh one (equal to v).

Round A holds only warps 0 and 1: warps 2 and 3 arrive only after FLAG, which warp 1 writes after round A completed. Rows:
- `q_global` and `q_shared`, the question, with DATA and FLAG in global or in shared memory.
- `cal_<space>_d<delay>`, the calibration: warp 0's store moved after its arrive, behind a `%clock` spin of 0 or 2,000 cycles, so round B can complete before the store.

Each row ran 296 CTAs × 64 launches × 1,024 trials = 19,398,656 trials, under ptxas 13.3 (V13.3.73), ptxas 12.9 (V12.9.86) and the driver JIT (release 13.4, V13.4.89, in the JIT cubins' notes; driver 615.71.10), for `sm_103a`.

**Result.** Stale loads per row, of 19,398,656 trials each (`outputs/run-*.txt`):

| row | ptxas 13.3 | ptxas 12.9 | driver JIT |
|---|---|---|---|
| `q_global` (question) | 0 | 0 | 0 |
| `q_shared` (question) | 0 | 0 | 0 |
| `cal_global_d0` | 0 | 0 | 0 |
| `cal_global_d2000` | 19,398,451 | 19,398,392 | 19,398,315 |
| `cal_shared_d0` | 1,362 | 1,428 | 0 |
| `cal_shared_d2000` | 19,398,656 | 19,398,656 | 19,398,656 |

Every row exited 0 within its cap, and no launch hit the harness's four-second watchdog. In each cell the 2,000-cycle calibration fired in the same run (same GPU, same process sequence) while the question gave 0. Under both ptxas versions, the shared calibration fired even with no spin: a store issued just after the arrive was missed in 1,362 and 1,428 trials, while the same store just before the arrive never was.

**SASS** (`sass-excerpts.txt`). In every build each warp's instructions keep the PTX order:
- warp 0: `@P3 STG.E [data]` then `@P3 BAR.ARV 0x1, 0x40`; with DATA in shared memory, `STS` then `BAR.ARV`;
- warp 1: `BAR.SYNC.DEFER_BLOCKING 0x1, 0x40` then `STG.E.STRONG.SM [flag]` (or `STS`);
- warps 2 and 3: a spin of `LDG.E.STRONG.SM` (or `LDS`) on FLAG, then `BAR.ARV 0x1, 0x40` (warp 3) or `BAR.SYNC.DEFER_BLOCKING 0x1, 0x40` (warp 2); warp 2 then issues a plain `LDG.E [data]` (or `LDS`).

The calibration rows, the no-spin ones included, place warp 0's store after its `BAR.ARV`, behind `S2UR …, SR_CLOCKLO` reads. The excerpts keep the `UMOV UR4, …` lines that give each shared access its word; the JIT addresses every shared access through `[UR4]`.

**Caveats.** All warps of a CTA share one SM, so only the SM-local path is tested, and DATA is one word. B300 only, one GPU. It ran on GPU 1 through the agent board as a backfill (`bus run`, 2026-12-07 02:43–02:53 EST), at 100% utilization (`outputs/gpu.txt`); the agent board listed an ml-testbed training run and another user's job on GPU 1. On that loaded node whole harness runs took 30–53 s whether they made 1 launch or 8 (a timing run with the same binaries), so start-up dominated, past `common/run.inc`'s 15 s row cap. Earlier attempts under that cap gave no result and are not counted: one passed 0 blocks, which the harness refuses; one ran 256 launches × 4,096 trials; and a smaller timing probe, kept in the raw outputs, ended every row at the cap. `run.sh` therefore calls the harness itself with its own cap (`ROW_CAP`, default 120 s), as `init-publication/run.sh` calls it with a fixed 30 s cap.

The detector's reach differs by cell. The no-spin calibration fired only for shared memory under ptxas (1,362 and 1,428). It gave 0 for global memory under every compiler and for shared memory under the JIT, so those cells are calibrated only at 2,000 cycles: a lag from the arrive to the store's visibility shorter than the window between round A and warp 2's load would go unseen there. Shared DATA and FLAG start each launch uninitialized; a leftover FLAG equal to the first trial's v would let warps 2 and 3 run ahead into round A. Such a coincidence is improbable, and no CTA's line fell outside its stale and fresh counts.

**Meaning.** The outcome that would refute variant 29 was not observed while the detector fired: HW0 cal., B only, one machine and three compilers, so provisional. That outcome is a stale load by a waiter of a later round of the arrive's barrier. The record shows only that the stale load never occurred. It cannot tell an arrive-to-round-B edge from the order round A's sync and warp 1's flag already give on one SM. No litmus file is written for it. What was tested is narrower than the variant's class:
- earlier stores, not loads;
- the immediately next round;
- the non-aligned `barrier.arrive` and `barrier.sync`, not `bar` / `.aligned` (S:26755–26757) or `.red`;
- round B reached through a relaxed `.cta` flag written by round A's waiter;
- within one CTA.

A grant (a departure, looser, citing this record) would need tests covering the class it grants, and its own design.

**Files.** `outputs/run-13.3.txt`, `outputs/run-12.9.txt` and `outputs/run-jit.txt` (each row's result lines: `[stale, fresh, trials, 1]` per CTA per launch, with counts); `outputs/gpu.txt` (`nvidia-smi` at the start, the visible GPU and the trial counts); `outputs/status.txt` (each toolchain's exit and seconds); `sass-excerpts.txt` (every row, every toolchain); `drafts.txt`; `sha256.txt`. Raw outputs, with every row's PTX, cubin, SASS and output, the timing run and the failed 15 s probe, are in `<hw-outputs>/t1468/` on our B300 node (`SHA256SUMS`). Rerun: `TRIALS=1024 LAUNCHES=64 SASS_DIR=<dir> CUDA_HOME=/usr/local/cuda-13.3 PTXAS=/usr/local/cuda-13.3/bin/ptxas hardware/tests/bar-rounds/run.sh` (drop `PTXAS` for the driver JIT).
