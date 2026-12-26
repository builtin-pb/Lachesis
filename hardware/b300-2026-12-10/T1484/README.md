# T1484 (B300): a load before `barrier.arrive 1, 64` in one round of a named barrier never returned a store that a warp joining only the next round made after it, and a store before the arrive was never read stale there: HW0 cal.

**Question.** D-BAR makes a CTA barrier's arrival a release and its wait an acquire on one word whose history runs across rounds, so an arrival synchronizes with the waits of every later round. PTX: "A bar{.cta}.sync or bar{.cta}.red or bar{.cta}.arrive operation synchronizes with a bar{.cta}.sync or bar{.cta}.red operation executed on the same barrier" ([S:7273–7274](../../../reference/ptx-isa-9.4.txt#L7273)), naming no round; the arrive "guarantees that when the barrier completes, prior memory accesses requested by this thread are performed relative to all threads participating in the barrier", after which the barrier "is reinitialized so that it can be immediately reused" ([S:26709–26716](../../../reference/ptx-isa-9.4.txt#L26709)). Read per round, warp 0's access before round A and warp 2's access after round B race; under D-BAR they do not. T1468 tested a store before round A and a load after round B. This record adds the other direction, `Tests/Ends.lean` `war_phase_publishes` on ours: warp 0 loads `x` before round A and warp 2 stores `x` after round B. Does the load ever return the later store? It can only if the load is still in flight when round B completes, so the load is made slow. T1468's direction is rerun beside it with a store flood.

**Program** (`hardware/tests/bar-war/test.cu`, `run.sh`, `audit.py`). 128 threads per CTA, all lanes live, 296 CTAs (two per SM), 1,024 trials per CTA per launch, each trial ending with `barrier.sync 2, 128`. Trial t writes v = launch × 1,024 + t + 1. In a trial of `kern<D,F,Q,M>` (load then store):
- warp 0's lanes each issue Q loads (the flood), then load X, then run `barrier.arrive 1, 64` (round A). The flood is `ld.global.cg` from a 128-byte line of their own (global X) or `ld.shared` 8 bytes apart on one bank (shared X). The flood's values are consumed only after the arrive. X's address adds bit 63 of a `%clock64` read taken after the flood (always 0), because ptxas otherwise hoisted the load above the flood;
- warp 1 runs `barrier.sync 1, 64` (completing round A), then lane 0 stores v to FLAG with `st.relaxed.cta`;
- warps 2 and 3 spin with `ld.relaxed.cta` on FLAG until it equals v; warp 3 then runs `barrier.arrive 1, 64` and warp 2 `barrier.sync 1, 64` (round B), after which warp 2's lane 0 stores v to X with a plain `st`;
- warp 0 counts a load of X that returned v as *overtaken*, anything below v as *old*, and anything else as *other*.

`kraw<D,F,Q,M>` (rows `r…`, store then load) is the same, except that warp 0 floods and writes with stores, writing v to X, and warp 2 loads X after round B and counts a value below v as *stale*. Global X is a fresh 128-byte line per trial; launches take eight regions in turn, and X is cleared before each row. Shared X is one word. Row names give D (`dg` global, `ds` shared), F (`fg`, `fs`: FLAG global or shared, the flag apart from the data where they differ) and Q (`q0` to `q64`). Modes:
- `q`: the question, flood, then X, then the arrive;
- `cal_pre`: the calibration of the same shape, the arrive moved before the flood, so X is issued after it;
- `cal_mid`: the arrive between the flood and X;
- `cal_spin`: the arrive, a 2,000-cycle `%clock64` spin, the flood, then X;
- `part`: as `q`, but the store (or load) after the rounds is made by warp 1, round A's own participant, after its `barrier.sync`. This is PTX's own order, for contrast;
- `part_cal`: `part` with `cal_pre`'s order.

**Runs.** Each row ran 296 CTAs × 256 launches × 1,024 trials = 77,594,624 trials under ptxas 13.3 (V13.3.73), 12.9 (V12.9.86), 13.0 (V13.0.88), 13.1 (V13.1.115) and 13.2 (V13.2.78) for `sm_103a`, and under the driver JIT. The JIT built compute_103a PTX from nvcc 13.3, compiled by driver 620.70.10 (release 13.5, V13.5.41 in the cubin's notes). All ran on GPU 7 through `bus run` backfill.
- Run 1: the load-then-store rows, 12:17–12:18 EST (entry `…-121722-…`).
- Run 2: those rows again plus the store-then-load rows, 12:43–12:49 (entry `…-123033-…`).

The two runs' load-then-store kernels have identical PTX. Every build exited 0, and no row met the 10 s per-launch watchdog.

**Result.** Every question row (`q_*`, `rq_*`) and every participant row (`part_*`, `rpart_*`) gave 0 in every build of both runs: 0 overtaken (or stale) and 0 *other* in 77,594,624 trials per cell, 465,567,744 per row over the six builds. The same-shape calibrations in the same processes (run 2; run 1's in `outputs/run1/`):

| row | 13.3 | 12.9 | 13.0 | 13.1 | 13.2 | JIT |
|---|---|---|---|---|---|---|
| `cal_pre_dg_fs_q64` | 77,594,624 | 77,592,949 | 77,593,091 | 77,592,433 | 77,594,027 | 77,594,624 |
| `cal_pre_dg_fs_q32` | 50,340 | 42,996 | 42,597 | 41,929 | 46,402 | 112,384 |
| `cal_pre_ds_fs_q64` | 77,593,415 | 77,594,533 | 77,594,513 | 77,593,367 | 77,594,179 | 77,594,624 |
| `cal_pre_ds_fg_q32` | 1,919,343 | 40,177,985 | 40,032,260 | 3,012,434 | 2,772,016 | 1,050 |
| `cal_pre_ds_fs_q32` | 2 | 28,847,732 | 22,406,768 | 4 | 1 | 0 |
| `cal_pre_dg_fs_q8`, `_q0`, `cal_pre_dg_fg_q8` | 0 | 0 | 0 | 0 | 0 | 0 |
| `rcal_pre_dg_fs_q64` | 77,594,602 | 77,594,604 | 77,594,601 | 77,594,598 | 77,594,624 | 77,594,595 |
| `rcal_pre_ds_fs_q64` | 77,573,927 | 77,588,760 | 77,584,630 | 77,583,556 | 77,590,404 | 77,594,514 |
| `rcal_pre_ds_fg_q64` | 77,575,924 | 77,579,261 | 77,578,500 | 77,590,503 | 77,594,005 | 77,593,586 |
| `rcal_pre_dg_fs_q0` | 0 | 0 | 0 | 0 | 0 | 0 |

Run 1 gave `cal_pre_dg_fs_q64` 77,590,633–77,591,421 and `cal_pre_ds_fs_q64` 77,591,271–77,594,366 across builds, and `cal_pre_ds_fs_q32` 0 under 13.3, 13.1, 13.2 and the JIT. Every `cal_spin` row fired in every build (77,590,294–77,594,624), and so did every `part_cal` row but `part_cal_dg_fs_q0` (0–14; `rpart_cal_dg_fs_q0` 12,484,326–12,586,930). `cal_mid` fired for global X at Q = 64 (665,266–699,553), for `ds_fg_q32` under 12.9 and 13.0 only (37.3M, 37.5M), and otherwise 0–69.

A zero counts as HW0 cal. where its build's `cal_pre` of the same configuration fired in the same run: global X at Q = 64 and 32, shared X at Q = 64, `ds_fg_q32` in every build, `ds_fs_q32` under 12.9 and 13.0 (and barely 13.3, 13.1, 13.2 in run 2), and every store-then-load configuration but Q = 0. The Q = 0 and Q = 8 global cells are calibrated only by the 2,000-cycle spin: there a load issued after the arrive with nothing ahead of it was never overtaken, so those cells' zeros say nothing about an access issued before the arrive.

**SASS** (`sass-excerpts.txt`: every `q`, `cal_pre` and `part` kernel of run 2 in every build; `outputs/run2/audit.txt` and run 1's audits, `audit.py`). In every build, the JIT's included, warp 0 issues the flood, then X (`LDG.E`, `LDS`; `STG.E`, `STS`), then `BAR.ARV 0x1, 0x40`, in the written order. No instruction from X to the arrive waits on X's scoreboard, and none is a fence. Under 12.9 and 13.0 with shared X, a `CS2R` or `BRA.DIV` before the arrive waits on some flood scoreboards (part of the flood drains first; X does not). Warp 2's store (or load) follows its `BAR.SYNC.DEFER_BLOCKING 0x1, 0x40` within six instructions. The JIT's `part_ds_fs` rows are the exception: there it is seven instructions, so the audit prints `CHECK`, and the order was confirmed by hand in `test-jit.sass`. The flood stays queued ahead of X: in every question and participant kernel of every build, at most one flood load is waited on before X issues; in the calibration kernels, at most nine (`hardware/tests/mbar-phase/drain.py`; `outputs/run2/drain.txt`). The machine, not the compiler, decides every row.

**What a zero shows and what it cannot.** On one B300, in six builds, an access of warp 0 issued before its `barrier.arrive` and still queued behind its own flood was never overtaken by, and never missed, an access made after a later round of the same barrier by a warp that joined only that round, while the same access issued after the arrive was overtaken (or missed) in nearly every trial. So the machine keeps the order D-BAR grants in this shape, in both directions. The zero cannot separate D-BAR's edge, an arrive to a later round's wait, from what PTX already grants plus the hardware's in-order relay. PTX's participant guarantee performs warp 0's prior accesses relative to warp 1 when round A completes, and warp 1's relaxed flag then reaches warps 2 and 3 in order on one SM. The `part` rows, which PTX orders, gave the same zeros by the same mechanism. With shared X, `cal_mid` ≈ 0 shows the arrive itself queued behind the warp's earlier shared accesses. With global X, a load issued just after the arrive, behind the same flood, was sometimes overtaken (`cal_mid`), while one issued just before it never was. What was tested is narrower than D-BAR's class:
- the non-aligned `barrier.arrive` and `barrier.sync`, not `bar`, `.aligned` or `.red`;
- the immediately next round, joined through a relaxed `.cta` flag written by round A's waiter;
- one CTA on one SM, one word of X.

**Caveats.** B300 only, one GPU. GPU 7 also carried another process (16.6 GB, `outputs/run*/gpu-*.txt`). Three earlier smoke runs of the same harness, before its two fixes (the hoisted load and values repeated across rows), are not counted.

**Files.**
- `outputs/run1/`: `run-<build>.txt`, `gpu-121722.txt`, `bus-full.txt`, `jitsass.txt`, and `audit-offline.txt` and `audit-jit.txt` for the five ptxas builds and the JIT.
- `outputs/run2/`: the same, with `audit.txt` covering all six builds.
- `outputs/build.txt`: the nvcc lines and versions.
- `sass-excerpts.txt` and `sha256.txt`.

Raw outputs (binaries, full SASS, the JIT's PTX and cubin) are in `<hw-outputs>/t1484/` on our B300 node (`SHA256SUMS`). To rerun: `hardware/tests/bar-war/run.sh build OUT`, then `run.sh run OUT GPU 256`. The H200 command is in `hardware/tests/h200-owed/run.sh`.
