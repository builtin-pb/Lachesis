# T1472 (B300): a CTA barrier in a runtime-bounded loop published every iteration's store to another warp: HW0 cal.; the next iteration's store stayed behind that warp's load, which the reader consumes before the next round: CO

**Question.** PTX: when a barrier completes, "prior memory accesses requested by this thread are performed relative to all threads participating in the barrier", and the barrier "is reinitialized so that it can be immediately reused" ([S:26709–26716](../../../reference/ptx-isa-9.4.txt#L26709)); "A bar{.cta}.sync or bar{.cta}.red or bar{.cta}.arrive operation synchronizes with a bar{.cta}.sync or bar{.cta}.red operation executed on the same barrier" ([S:7273–7274](../../../reference/ptx-isa-9.4.txt#L7273)). In a loop every iteration runs the same barrier instructions, each execution a new round. 15 of the 22 central kernels repeat a barrier, warp collective or mbarrier phase inside a loop (the Taste Guard's count with parser over the first release's `kernels/index.json`); reset's front end refuses a barrier in a loop, and no record had the shape: T1471's trial loop holds one barrier per trial and guards the word's reuse with a 2,000-cycle spin, not a barrier. The shape here is K:d06-triton-ln-bwd-lock:322–339: `bar.sync 0` at the loop head (:324), one thread's `atom.cas` and `st.shared` of its result (:329, :333), `bar.sync 0` (:336), every thread's `ld.shared` of that word (:337), and a back edge on the loaded value (:339). Does the B300 ever show, in iteration i, the reader loading an earlier iteration's value (or the launch's 0), or a later iteration's (the head barrier failing to hold the next store behind the read)?

**Program** (`hardware/tests/bar-loop/probe.ptx.in`, `run.sh`). 128 threads (four warps) per CTA, 296 CTAs, 64 launches per row. The loop's trip count, 8,192, is read from a global word (`ld.volatile`) and the loop is marked `nounroll`, so every iteration runs the same instructions: the SASS has one `BAR.SYNC` per barrier inside the loop in every row and toolchain (below). The storing lane is k = 0, 17 or 31 by CTA index mod 3 (99, 99 and 98 CTAs), so each row covers all three with the same code. Iteration i stores v = epoch × 8,192 + i + 1, the epoch carried per CTA across launches; the shared word is zeroed at each launch. Per iteration:
- the head `bar.sync 0` (all threads);
- warp 0's lane k stores v to the shared word (`st.shared`);
- the publishing `bar.sync 0` (all threads);
- warp 1's lane 0 loads the word (`ld.shared`) and counts it stale (below v: an earlier iteration's value or the launch's 0), fresh (v) or newer (above v: a later iteration's).

Rows (`<form>_<row>`; form `bar`, `bar.sync 0`, or `barrier`, `barrier.sync 0` at the same sites):
- `q`: the question.
- `qp`: q with warp 0 spinning 1,000 cycles after the head barrier, before its store, so it arrives last at the publishing barrier.
- `qr`: q with the reader spinning 1,000 cycles after the publishing barrier, before its load, so a next-iteration store not held by the head barrier would land first (but the compiled reader consumes its load before the head barrier: SASS, below).
- Calibrations: `late` and `late_d2000` (lane k's store after the publishing barrier, behind 0 or 2,000 cycles); `nopub` and `nopub_p` (the publishing barrier removed, without and with qp's spin); `nohead` and `nohead_r` (the head barrier removed, without and with qr's spin: newer values).

Every spin is a `%clock64` loop started after a `ld.volatile.shared` of a zero gate word read after the preceding barrier and branched on (to a `trap` never taken), since an instruction after `BAR.SYNC.DEFER_BLOCKING` that touches no memory may run before the barrier completes (T987). Each row ran 296 CTAs × 64 launches × 8,192 iterations = 155,189,248 iterations (51,904,512 for lanes 0 and 17, 51,380,224 for lane 31) under ptxas 13.3 (V13.3.73), ptxas 12.9 (V12.9.86) and the driver JIT (driver 620.70.10, CUDA 13.5 UMD), all for `sm_103a`.

**Result.** Stale and newer loads per row, of 155,189,248 iterations each (`outputs/run-*.txt`); where any is nonzero, the count per storing lane k = 0 / 17 / 31:

| row | ptxas 13.3 | ptxas 12.9 | driver JIT |
|---|---|---|---|
| `bar_q` | 0 stale / 0 newer of 155,189,248 | 0 stale / 0 newer of 155,189,248 | 0 stale / 0 newer of 155,189,248 |
| `bar_qp` | 0 stale / 0 newer of 155,189,248 | 0 stale / 0 newer of 155,189,248 | 0 stale / 0 newer of 155,189,248 |
| `bar_qr` | 0 stale / 0 newer of 155,189,248 | 0 stale / 0 newer of 155,189,248 | 0 stale / 0 newer of 155,189,248 |
| `bar_late` | 39,472,024 stale / 0 newer of 155,189,248 [k0/17/31: 12,659,966 / 13,363,946 / 13,448,112] | 39,840,119 stale / 0 newer of 155,189,248 [k0/17/31: 12,988,921 / 13,479,654 / 13,371,544] | 29,788,232 stale / 0 newer of 155,189,248 [k0/17/31: 9,913,009 / 10,363,313 / 9,511,910] |
| `bar_late_d2000` | 155,189,248 stale / 0 newer of 155,189,248 [k0/17/31: 51,904,512 / 51,904,512 / 51,380,224] | 155,189,248 stale / 0 newer of 155,189,248 [k0/17/31: 51,904,512 / 51,904,512 / 51,380,224] | 155,189,248 stale / 0 newer of 155,189,248 [k0/17/31: 51,904,512 / 51,904,512 / 51,380,224] |
| `bar_nopub` | 62,494 stale / 0 newer of 155,189,248 [k0/17/31: 16,659 / 28,931 / 16,904] | 37,816 stale / 0 newer of 155,189,248 [k0/17/31: 4,339 / 16,860 / 16,617] | 542 stale / 0 newer of 155,189,248 [k0/17/31: 176 / 190 / 176] |
| `bar_nopub_p` | 155,189,248 stale / 0 newer of 155,189,248 [k0/17/31: 51,904,512 / 51,904,512 / 51,380,224] | 155,189,248 stale / 0 newer of 155,189,248 [k0/17/31: 51,904,512 / 51,904,512 / 51,380,224] | 155,189,248 stale / 0 newer of 155,189,248 [k0/17/31: 51,904,512 / 51,904,512 / 51,380,224] |
| `bar_nohead` | 0 stale / 0 newer of 155,189,248 | 0 stale / 0 newer of 155,189,248 | 0 stale / 0 newer of 155,189,248 |
| `bar_nohead_r` | 0 stale / 155,170,032 newer of 155,189,248 [k0/17/31: 51,898,088 / 51,898,081 / 51,373,863] | 0 stale / 155,170,002 newer of 155,189,248 [k0/17/31: 51,898,080 / 51,898,071 / 51,373,851] | 0 stale / 155,170,074 newer of 155,189,248 [k0/17/31: 51,898,091 / 51,898,106 / 51,373,877] |
| `barrier_q` | 0 stale / 0 newer of 155,189,248 | 0 stale / 0 newer of 155,189,248 | 0 stale / 0 newer of 155,189,248 |
| `barrier_qp` | 0 stale / 0 newer of 155,189,248 | 0 stale / 0 newer of 155,189,248 | 0 stale / 0 newer of 155,189,248 |

Every row exited 0, every CTA's counts summed to its iterations, and no result row was left unwritten. In each toolchain the question rows read neither stale nor newer, while in the same run:
- moving the store after the publishing barrier was missed in 19–26% of iterations with no spin, and in every one behind 2,000 cycles;
- removing the publishing barrier gave 542–62,494 stale loads with no spin, and every iteration behind qp's spin, the same spin under which `qp` read 0;
- removing the head barrier gave no newer value with no spin, but a newer one in all but about 19,000 iterations behind qr's spin, the same spin under which `qr` read 0; with the head barrier that direction is the compiled order (CO, SASS below), not a calibrated one.

For every storing lane k (0, 17, 31) the reader read stale or newer values in every calibration that fired, and none in any question row.

**SASS** (`sass-excerpts.txt`, every row and toolchain). Each loop is one block from its back edge's target to the back edge, with no `MEMBAR`, `CCTL` or fence in any row:
- `bar_q`, 13.3: `BAR.SYNC.DEFER_BLOCKING 0x0` (0x3a0, the head), `@P0 STS [R18+0x80]` (lane k, 0x420), `BAR.SYNC.DEFER_BLOCKING 0x0` (0x430), `@!P1 LDS R10, [R20+0x80]` (the reader, 0x440), the back edge to 0x3a0;
- 12.9: the same at 0x380–0x420;
- the JIT: `STS [UR4]` at 0x490, `BAR.SYNC` at 0x4a0, `LDS [UR4]` at 0x4b0 after the head `BAR.SYNC` at 0x430.

In every row and toolchain the reader's loaded value is consumed by an `ISETP` before the back edge to the head barrier (13.3 `bar_q`: `LDS` 0x440, `ISETP` 0x450, back edge 0x4f0; `bar_qr`: 0x4f0, 0x520, 0x600; 12.9 and the JIT alike), so the load has returned before the reader arrives at the next round.

The `barrier` form compiles to the same instructions as the `bar` form in every toolchain (`BAR.SYNC.DEFER_BLOCKING 0x0`), its store scheduled one to three slots apart, so the two forms are one machine program, not a contrast. In the gated rows the gate `LDS`, the branch to `BPT.TRAP` and the `CS2R …, SR_CLOCKLO` spin sit between the barrier and the measured access (13.3 `bar_nohead_r`: `BAR.SYNC` 0x400, gate `LDS` 0x430, `CS2R` 0x460–0x470, the reader's `LDS` 0x4e0). The `nopub` rows have one barrier in the loop and the `nohead` rows one, as built.

**Caveats.**
- All four warps of a CTA share one SM, so only the SM-local path is tested.
- Shared memory only, one 32-bit word.
- The storing lane is one of three per CTA, not all 32.
- B300 only, one GPU (GPU 4), through the agent board as a backfill (`bus run`, 2026-12-09 04:14–04:21 EST). Another member's backfill job shared the GPU from 04:13; it was at 98–100% utilization in 237 of 249 one-second samples (`outputs/util.txt`).
- The driver was 620.70.10, not T1468–T1471's 615.71.10.
- The run was preceded by a smoke pass (2 launches × 256 iterations, ptxas 13.3, same rows), kept in the raw outputs; it agreed with the full run.

The detector's reach differs by direction:
- **Stale (read-after-write).** The no-spin `late` row fired in about a fifth of iterations in every toolchain. A store issued at the publishing barrier's completion is therefore often missed by a load issued then, and the question row's zero is not explained by the store landing early.
- **Newer (write-after-read).** The no-spin `nohead` row never fired: without the reader's delay, its load always beat the next iteration's store. `nohead_r` shows that a next-iteration store landing first would be seen at qr's delay, but in `qr`, as in every row, the reader consumes its load before arriving at the head barrier (SASS), so `qr`'s zero is the compiled order (CO), not the barrier's hold of an outstanding load.

**Meaning.** In a loop whose iterations run the same barrier sites, each round of `bar.sync 0` (and `barrier.sync 0`) ordered the storing lane's store of that iteration before the other warp's load of that iteration. An earlier iteration's value, the outcome refuting this, was not observed while calibrations fired in the same run: HW0 cal., B only, one machine and three compilers. The next round, at the loop head, kept the next iteration's store behind that load, but the reader had consumed the load's value before arriving there: CO. These are PTX's orders (S:26709–26716, S:7273–7274); the record supports `forbidden` for the loop files and their unrolled copies:
- `collectives/bar-sync-0-loop-head-and-publish-reader-sees-each-iteration`
- `collectives/bar-sync-0-two-iterations-unrolled-second-read-not-first-value`

It supports `bad` for their twins without the head barrier: `nohead_r` showed the race's outcome in nearly every iteration.

**Files.**
- `outputs/run-13.3.txt`, `outputs/run-12.9.txt`, `outputs/run-jit.txt`: each row's result lines `[stale, fresh, newer, k]` per CTA per launch, with counts.
- `outputs/gpu.txt`: `nvidia-smi`'s device table at the start, without the process list.
- `outputs/util.txt`: utilization samples of the GPU, one per second.
- `outputs/status.txt`: each toolchain's exit and seconds.
- `sass-excerpts.txt`: every row, every toolchain.
- `sha256.txt`.

Raw outputs, with every row's PTX, cubin, SASS and output and both smoke passes, are in `<hw-outputs>/t1472/` on our B300 node (`SHA256SUMS`). Rerun: `SASS_DIR=<dir> CUDA_HOME=/usr/local/cuda-13.3 PTXAS=/usr/local/cuda-13.3/bin/ptxas hardware/tests/bar-loop/run.sh` (drop `PTXAS` for the driver JIT; `ROWS` selects rows by their `form:row:form:mode:head:pre:ld:rd` specs).
