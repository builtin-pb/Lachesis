# T1486 (B300): a cluster peer's remote access to a CTA's shared memory, made before an earlier round of a named barrier, never landed after (or read past) the CTA's own access made after a cluster release that follows the later round: HW0 cal. for stores; for loads only a spin calibration fired, in 0.02–0.13% of trials

**Question.** `Tests/Ends.lean` `lifetime_phase_hidden` on `origin/ours`: rank 1's warp 0 stores into rank 0's shared memory and completes a round of barrier 1. Rank 1's warp 1, reached only through a relaxed flag, completes the next round and releases a flag at cluster scope. Rank 0 acquires that flag and exits. D-BAR (an arrival synchronizes with the waits of every later round; T1484's README gives the PTX) orders the remote store before the exit, so the model finds no fault. Read per round, nothing orders them, and the store may reach a CTA that has exited: PTX gives no defined behaviour to an access to an exited CTA's shared memory ([S:1666–1669](../../../reference/ptx-isa-9.4.txt#L1666)), and on the B300 a remote store pending at its destination's exit faults the launch (T734). Does a machine ever let that store land after rank 0's later access? Does a remote load made there ever read rank 0's later store? An exit would turn either into the fault. Here both CTAs stay resident, so the late access is counted rather than faulting.

**Program** (`hardware/tests/bar-peer/test.cu`, `run.sh`; the SASS audit is `hardware/tests/mbar-phase/audit.py`). Clusters of two CTAs, one CTA per SM: the dynamic shared memory is half an SM's plus 1 KiB, so the two ranks sit on different SMs. 148 CTAs and 512 trials per cluster per launch, each trial ending with `barrier.cluster.arrive; barrier.cluster.wait`. Trial t writes v = launch × 512 + t + 1. In both shapes, rank 1's warp 0 (A) first floods: each lane sends Q = 64 (or 16) remote `st.shared::cluster.v4` (or `ld.shared::cluster`) into rank 0's shared memory. A's lane 0 then accesses rank 0's word S: `st.shared::cluster` of v (`st` rows) or `ld.shared::cluster` (`ld` rows). S's address adds bit 63 of a `%clock64` read taken after the flood (always 0), so the access issues behind the flood. A's load flood is consumed after the barrier, starting from a second `%clock64` read and chained by multiply-add, so no consumer waits on the flood before the access issues (run 2; in run 1 ptxas hoisted the consumers of the calibrations' load floods above the access, below). Two more warps of rank 1 send the same remote flood every trial in every mode. Rank 0's lane 0 (R) polls FLAG2 with `ld.acquire.cluster` until it equals v, then reads S (`st` rows: *late* if below v) or stores v to S (`ld` rows: *overtaken* if A's load returned v). FLAG2 is a global word (`f2g`, as the Lean program) or R's own shared word written over DSMEM (`f2s`).
- **Separated shape** (`ksep`, 192 threads; rows `s…`), the brief's form, as T1484: A runs `barrier.arrive 1, 64` (round A) and publishes nothing; warp 1 runs `barrier.sync 1, 64`, then stores a relaxed `.cta` flag in rank 1's shared memory; warps 2 and 3 poll it and form round B (`barrier.arrive 1, 64`, `barrier.sync 1, 64`); warp 2's lane 0 then runs `st.release.cluster` to FLAG2. Modes:
  - `sq`: the question;
  - `scal_pre`: A's arrive before its flood and access;
  - `scal_spin`: the same with a 2,000-cycle spin after the arrive;
  - `spart`: warp 1, round A's own participant, releases FLAG2 itself (PTX's order);
  - `spart_cal`: `spart` with `scal_pre`'s order.
- **Literal shape** (`kern`, 128 threads), the Lean program's: A runs `barrier.sync 1, 32` alone, then stores the relaxed flag itself; warp 1 polls, runs `barrier.sync 1, 32` alone, and releases FLAG2. Modes:
  - `q`;
  - `cal_pre`: the barrier before the flood;
  - `cal_spin`;
  - `cal_post`: the barrier, the flag, then the flood and the access;
  - `part`: one round, `barrier.sync 1, 64` of A and warp 1;
  - `part_cal`.

**Runs.** Each row ran 74 clusters × 512 launches × 512 trials = 19,398,656 trials under ptxas 13.3 (V13.3.73), 12.9 (V12.9.86), 13.0 (V13.0.88), 13.1 (V13.1.115) and 13.2 (V13.2.78) for `sm_103a`, and under the driver JIT. The JIT built compute_103a PTX from nvcc 13.3, compiled by driver 620.70.10 (release 13.5, V13.5.41). Both runs used GPU 7 through `bus run` backfill, and every build exited 0.
- Run 2 (counted): 13:11–13:24 EST, entry `…-131151-…`, the source as committed with this record.
- Run 1: 12:35–12:43, entry `…-123033-…`. Its load-direction calibrations (`scal_pre_ld`, `scal_spin_ld`, `spart_cal_ld`, `cal_pre_ld`, `cal_spin_ld`, `part_cal_ld` at Q = 64, and `cal_post_ld_q64_f2g`) and its `spart_ld` kernels waited for every flood load before the access issued (`outputs/run1/drain.txt`: 64 of 64 drained; 4 or 16 at Q = 16), because ptxas hoisted the flood's consumers above it. The question kernels kept their flood queued (0 drained). So run 1's load calibrations were not of the question's shape. They fired in 12–30% of trials (8–30% with the spin), but only with the access issued after the flood's data had returned. Run 1's store-direction calibrations fired as run 2's do. Its numbers are in `outputs/run1/`.

**Result.** Every question row (`sq_*`, `q_*`) and every participant row (`spart_*`, `part_*`) gave 0 late or overtaken, and 0 *other*, in every build of both runs. Run 2's calibrations in the same processes:

| row | 13.3 | 12.9 | 13.0 | 13.1 | 13.2 | JIT |
|---|---|---|---|---|---|---|
| `scal_pre_st_q64_f2g` | 18,221,733 | 19,311,735 | 19,309,878 | 19,310,166 | 19,392,966 | 18,255,268 |
| `scal_spin_st_q64_f2g` | 19,398,656 | 18,409,965 | 18,085,371 | 18,083,404 | 18,477,044 | 19,398,656 |
| `spart_cal_st_q64_f2g` | 19,398,564 | 19,395,713 | 19,394,566 | 19,393,544 | 19,398,558 | 19,398,556 |
| `scal_pre_st_q64_f2s` | 19,398,656 | 19,398,656 | 19,398,552 | 19,398,656 | 19,398,086 | 19,398,656 |
| `scal_pre_ld_q64_f2g` | 0 | 1 | 1 | 1 | 0 | 1 |
| `scal_spin_ld_q64_f2g` | 18,289 | 13,275 | 14,806 | 14,592 | 25,683 | 16,294 |
| `spart_cal_ld_q64_f2g` | 3,402,342 | 3,406,568 | 3,360,043 | 3,382,021 | 3,401,244 | 3,437,762 |
| `scal_pre_ld_q64_f2s` | 0 | 0 | 0 | 0 | 0 | 0 |
| `scal_spin_ld_q64_f2s` | 3,048 | 4,311 | 5,851 | 6,053 | 5,981 | 3,656 |
| `spart_cal_ld_q64_f2s` | 5,177 | 8,852 | 8,709 | 8,344 | 5,495 | 4,206 |
| `cal_post_st_q64_f2g` | 19,398,642 | 19,398,653 | 19,398,653 | 19,398,656 | 19,398,655 | 19,398,643 |
| `cal_post_ld_q64_f2g` | 0 | 0 | 0 | 0 | 0 | 0 |
| `part_cal_ld_q64_f2g` | 3,607,158 | 3,712,865 | 3,717,502 | 3,712,723 | 3,658,060 | 3,654,309 |
| `part_cal_ld_q64_f2s` | 132,237 | 128,995 | 118,631 | 124,270 | 138,843 | 131,064 |
| `cal_pre_*`, `cal_spin_*` (literal), `*_q16_*` | 0 | 0 | 0 | 0 | 0 | 0 |

In run 2 no kernel of any build waits on a flood load before the access issues (`outputs/run2/drain.txt`: 0 drained in all 336 kernels).
- **Stores, separated shape: calibrated.** `scal_pre_st`, `scal_spin_st` and `spart_cal_st` were late in 93–100% of trials in every build and configuration.
- **Loads, separated shape: weakly calibrated.** With the access queued behind the flood, a load issued after A's arrive was almost never read past: `scal_pre_ld` 0–1 in 19,398,656. Only the 2,000-cycle spin opened a window: `scal_spin_ld` 13,275–25,683 (FLAG2 global) and 3,048–6,053 (FLAG2 shared). PTX's own order with the same timing did better: `spart_cal_ld`, warp 1 releasing FLAG2 itself, read past in 3.4M (global) and 4,206–8,852 (shared). So in this shape the path from round A through round B to R's store is usually slower than A's queued load. A load-direction zero rests on a calibration that fires in about one trial in a thousand.
- **Literal shape.** It is calibrated only by `cal_post` (stores) and `part_cal` (both directions). Its `cal_pre` and `cal_spin`, an access after A's lone `barrier.sync` but before A's own flag, never fired: A's own flag store after the access held it in every trial. In run 2 `cal_post_ld` fired 0–7 times (10.2M in run 1, whose load flood had drained). So in the literal shape the barrier is not separated from A's program order to its flag; the separated shape is the record's answer. The Q = 16 literal rows fired no calibration and say nothing.

**SASS** (`outputs/run2/audit.txt` and `drain.txt`, every kernel in every build; `sass-excerpts.txt`, A's access through its barrier for every `q`, `sq`, `part` and `spart` kernel). In every build, the JIT's included, A issues its flood, then the measured access (`ST.E` or `LD.E` through the cluster window), then `BAR.ARV 0x1, 0x40` (separated) or `BAR.SYNC.DEFER_BLOCKING 0x1, 0x20` (literal), in the written order. Nothing between is a fence or waits on the access's scoreboard. The machine decides every row.

**What a zero shows and what it cannot.** On one B300, in six builds, a remote DSMEM store issued before `barrier.arrive` was never late against rank 0's access. The store was queued behind 64 remote stores per lane of its own warp (and two more warps' worth). Rank 0's access came after a cluster-scope acquire of a release made after the barrier's next round, by a warp that joined only that round. The same store issued after the arrive was late in 93–100% of trials. So for stores the machine keeps the order D-BAR uses to call `lifetime_phase_hidden` clean, in this shape. A remote load issued before the arrive was never read past either, but the same shape rarely opens a window for loads (above). As in T1484, the zero cannot separate D-BAR's edge from PTX's participant guarantee for round A plus the in-order relaxed relay: `spart`, PTX's own order, gave the same zeros. What was not tested:
- an actual exit of rank 0, where T734's fault would show;
- clusters wider than two, or ranks on one TPC chosen apart;
- `bar`/`.aligned` forms and rounds further apart.

**Caveats.** B300 only, one GPU, shared with another process: 16.6 GB in run 1 (`outputs/run1/gpu-123532.txt`); 41.3 GB at 55% utilization when run 2 began (`outputs/run2/gpu-131152.txt`), though the board listed the GPU free. The first version of the literal shape had no `cal_post` and fired no calibration. It was rebuilt with the Q = 64 rows, the helper warps and the separated shape before run 1. A helper-flood address 4 bytes off a 16-byte boundary raised `cudaErrorMisalignedAddress` in one smoke launch and was fixed (`+warp*128`). None of that is counted.

**Files.**
- `outputs/run2/`: `run-<build>.txt`, `gpu-131152.txt`, `bus.txt` (the entry also ran T1487), `jitsass.txt`, `audit.txt` and `drain.txt`.
- `outputs/run1/`: the same for run 1, with its `sass-excerpts.txt`.
- `outputs/build.txt`: run 2's nvcc lines.
- `sass-excerpts.txt` (run 2) and `sha256.txt`.

Raw outputs (binaries, full SASS, the JIT's PTX and cubin, both runs) are in `<hw-outputs>/t1486/` (`SHA256SUMS`). To rerun: `hardware/tests/bar-peer/run.sh build OUT`, then `run.sh run OUT GPU 512`. The H200 command is in `hardware/tests/h200-owed/run.sh`.
