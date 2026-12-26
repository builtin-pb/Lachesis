# A100 (Ampere) runs of B300 tests, November 4, 2026


**Machine and runs.**
- Della `<a100-node>`, NVIDIA A100-SXM4-40GB (sm_80, 108 SMs), driver 610.57.04, one GPU under Slurm.
- Job 16786331 ran the batch in 45 s. Job 16823057 ran T115b.
- Built with CUDA 13.3, `nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80` (`build.sh`); run by `run.sh`, each test in its own process under a kill timeout. T101 and T111 ran each variant in its own process, with a one-block sanity kernel before and after; every sanity check passed.
- Sources are the as-run B300 sources, unchanged, in `../b300-2026-11-03/T<n>/` (T107 is its `test-b.cu`), except `T115/test-b.cu`, T115b, added here.
- Raw output is in `out/`, SASS in `sass/`.
- Only tests that use no Hopper or Blackwell features fit: no clusters, distributed shared memory, mbarrier transactions, bulk copies or tcgen05.
- T115b was built and run separately (`job-ampere-b.sh`), on an A100-SXM4-40GB whose node was not recorded; `build.sh` and `run.sh` do not include it.
- No separate critic reviewed these runs before they ran; one checked the claims afterwards.

| test | A100 result | B300 result |
|---|---|---|
| T124 load buffering, calibration | (1,1) 3,516 of 7,776,000 | 196,463 of 10,656,000 |
| T124 with `fence.acq_rel.cta` | **3,517** | **0** |
| T124 with `st.release.cta` | 3,466 | 189,100 |
| T124 with `fence.acq_rel.gpu` | 0 | 0 |
| T124 64- / 512-cycle spin | 2,933 / 1,218 | 107,856 / 5,620 |
| T124 store buffering (0,0) | 3,543 | 212,428 |
| T122 nothing / spin / `bar.warp.sync` / `barrier.sync 1,32` / `fence.acq_rel.cta` / `shfl.sync` / `fence.acq_rel.gpu` | 1,513 / 1,048 / 1,514 / 1,431 / **1,454** / 1,445 / 0 of 4,320,000 | 57,415 / 54 / 53,101 / 58,324 / **0** / 56,442 / 0 of 5,920,000 |
| T122 Part A, `fence.acq_rel.cta` passed / load returned | 151 / 619 cycles | 812 / 824 cycles |
| T117 independent store; stores depending on two loads (S1–S4) | 221,478 of 17,694,720; 0 each (loads differed about 12,800 times) | 1,635; 0 each |
| T085 FTZ bands | minimum normal in 32,768 of 32,768 for each class | the same |
| T101 two-site non-aligned collectives | 0 wrong in every variant (one site at the machine level: not comparable) | 0 wrong |
| T111 same-key barrier splits | all 8 variants complete, 0 data errors (one site at the machine level: not comparable) | the same |
| T107b admission window beside a foreign grid | 0 violations in all 9 variants, minimum slack 0 | 0 violations |
| T115 admission bound under churn | 0 to 4,204 violations per row (10 of 18 rows nonzero, including rows with no foreign work) | 0 |
| T115b (T115 with its detector fixed) | **0 violations in all 18 configurations** | — |

**SASS.**
- **`fence.acq_rel.cta`** on sm_80 is a bare `MEMBAR.ALL.CTA` followed by the store (T124 0x14b0–0x14c0), with no `NOP` waiting on the scoreboards. On sm_103a (B300) ptxas follows the same `MEMBAR.ALL.CTA` with a `NOP` waiting on every scoreboard, which is what gave B300 its zero. Decoded: on sm_80 the load at 0x1490 sets scoreboard 5; the `MEMBAR` (0x14b0) and the store (0x14c0) have empty wait masks, and the first wait on scoreboard 5 comes after the store (0x1840). T122's sm_80 litmus is the same (load 0x14d0, `MEMBAR` 0x17a0, store 0x18a0, all without a wait on the load).
- **T115** fences before its finished-counter increment: the target ends `MEMBAR.SC.GPU; RED.E.ADD.STRONG.GPU; BAR.SYNC; EXIT` (0x03c0–0x0420), so a CTA can retire with its fire-and-forget increment in flight. T115b moves the fence after the increment (`RED; MEMBAR.SC.GPU; EXIT`), as T077's and T107's detectors do.
- **T101 and T111 on sm_80** have no `WARPSYNC.COLLECTIVE` in any file. Each site function's divergent path (`BRA.DIV`/`BRA.CONV ~URZ`) calls one shared helper per instruction kind: T101's `shflA` and `shflB` both call `WARPSYNC R17; SHFL.IDX` at 0x10c0, and T111's sync sites call `WARPSYNC 0xffffffff; BAR.SYNC 0x0, R10` at 0x09a0. The inline variants T111-2 and T111-3 funnel too. So on the A100 a split warp's two halves meet at one PC, and these runs test a one-site encounter, unlike B300's per-site collective regions.
- **T117's** shapes S1–S3 keep two strong loads of the word on sm_80 too.

**Licenses.**
- **On the A100 (sm_80), `fence.acq_rel.cta` does not order a prior load before a later store for an observer on another SM.** Load buffering through it ran at the calibration rate in both harnesses (3,517 against 3,516; 1,454 against 1,513).
- Added delay does not explain it. The fence barely changed the (0,0) count (48,116 against the calibration's 37,358; on B300 the fence raised it to 51%), while the 512-cycle spin cut load buffering to 35% of calibration, so the harness does register a delay.
- On B300 it gave 0 only because ptxas inserts a scoreboard wait on sm_103a. So the scope-free fence order that B300 appeared to show (T124) is a property of ptxas 13.3's sm_103a output, which PTX does not promise, not of the fence. A model that certified it would certify runs an A100 produces. The PTX reading (CTA-scope points order only for the scope's observers) matches both machines.
- T122's Part A (151 against 619 cycles) is not independent evidence: the clock read has no wait and the `MEMBAR` sets no scoreboard, so the clock can issue before the `MEMBAR` completes.
- CTA-scope sync points (`shfl.sync`, `barrier.sync 1,32`) and `st.release.cta` let the load load-buffer at the calibration rate, as on B300. `fence.acq_rel.gpu` gave 0 on both.
- Stores depending on two loads of one word never load-buffered, with the loads kept separate, as on B300.
- The FTZ rule A bands (T085) behave identically on Ampere.
- The admission window (fewer than C lower-index CTAs unretired) held beside foreign grids (T107b) and under churn (T115b), as on B300.
- **T115's A100 violations were its detector's.** The source and SASS differ from T115b only by the fence's position, and every one of T115's 10 nonzero rows went to 0 in T115b. The violations also behave like a visibility lag: they vanish at 100 µs holds and grow with C (worst slack 9, 26 and 82 at C = 108, 216 and 432).
- So on the A100 a later CTA can start and read the counter with `ld.acquire.gpu` before an earlier, retired CTA's `atomicAdd` (no return value) is visible. That the earlier CTA had retired is inferred from its `RED; BAR.SYNC; EXIT` ending and from the admission bound, which T115b and T107b support. A model in which a CTA's retirement orders its own fire-and-forget reductions before later CTAs' starts would certify a stale read here.
- B300's T115 null stands, since this flaw could only inflate violations.
- T101 and T111 completing on the A100 says nothing about two distinct sites, because sm_80's lowering funnels both halves into one shared helper; completion is by construction.

**Limits.**
- One A100 (40 GB), one run per test.
- In T028's harness, load-buffering rates on the A100 were lower than on B300: 41 times in T124 and 28 times in T122. So the A100's nulls there (the `.gpu` fence's, whose calibration-rate expectation was about 3,500, is still decisive) carry less weight per trial than B300's; the positive findings are unaffected. In T117's harness the A100's rate was higher (1.25% against 0.0067%).

## Job 16890732: T146d (write-to-write causality through a data and a control dependency)

**Machine and run.**
- Della `<a100-node>`, NVIDIA A100-SXM4-40GB (sm_80, 108 SMs), driver 610.57.04, one GPU under Slurm. Job 16890732 ran on November 5 in 2 min 32 s (`job-ampere-c.sh`).
- `T146d` was built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`, no messages) from `../b300-2026-11-03/T146/test-d.cu` (md5 92a28f23). That is T146c plus two additions:
  - after each launch's classifier, a second kernel re-reads every chained instance's x with strong `ld.relaxed.gpu` loads and counts final x = 1 again;
  - up to 64 inversions per mode are recorded, with their launch, group and SMs.
- It ran all ten modes for 15 s each, as one process under a 300 s kill timeout, with a sanity kernel before and after (both passed). Raw output `out/T146d.txt`, SASS `sass/T146d.sass`.
- No critic reviewed this run before it ran. The design is the B300 test's, which a critic reviewed, with T146c's mode 9 and the second reading added.

**Shape.** As in `../b300-2026-11-03/T146/README.md`. T0 stores x = 1. T1 polls x, then stores the value it read to z. T2 polls z and, if it read 1, stores x = 2. An inversion is T2 having read 1 with final x = 1. All accesses are strong relaxed `.gpu` global accesses on separate 128-byte lines.

**SASS (`sass/T146d.sass`, kernel `litmus`).** The B300's chain.
- T1: an `LDG.E.STRONG.GPU` poll of x (0x21a0), its `ISETP` waiting on the load's scoreboard (0x21e0), then `STG.E.STRONG.GPU [z], R5` of the loaded register (0x2220).
- T2: a poll of z (0x2300, waited at 0x2340), `ISETP.NE R5, 1`, then `@!P0 STG.E.STRONG.GPU [x], 2` (0x2370–0x2390). The control dependency compiled to a store predicated on the loaded value, not a branch, as on B300 and H200.
- The second reading's x load is `LDG.E.STRONG.GPU`.

| mode | chained trials | inversions | second reading (strong, later kernel) |
|---|---|---|---|
| 0 three SMs | 284,073,984 | 0 | 0 |
| 1 T0 and T1 together, T2 apart | 398,573,568 | 0 | 0 |
| 2 T1 and T2 together | 384,970,752 | 0 | 0 |
| 3 T0 and T2 together | 395,476,992 | 0 | 0 |
| 4 one CTA | 717,520,896 | 0 | 0 |
| 5 mode 0 + L2 stress | 172,081,152 | 0 | 0 |
| 6 mode 0 + store flood in T0's CTA | 92,676,096 | **60** | **60** |
| 7 mode 4 + store flood | 71,884,800 | 0 | 0 |
| 9 mode 1 + store flood | 67,018,752 | **1** | **1** |
| 8 unchained control | 340,549,632 | 161,788,435 (47.5%) | 161,788,435 |

- In every chained mode, every T1 read 1 and every T2 read 1, so every trial formed the chain. No final x was outside {1, 2}, and no start barrier timed out.
- Mode 6's 60 inversions are spread out: 58 distinct launches, 40 distinct T0 SMs, 38 distinct T2 SMs and 54 distinct SM triples, none repeated more than twice.
- Mode 9's one inversion had T0 and T1 on SM 6 and T2 on SM 68.

**Licenses.**
- **On this A100 too, a store reached through a data link and a control link from another thread's read of an earlier store to the same word was coherence-ordered before that earlier store.** That was 60 times in 9.27e7 chained trials with a store flood on the first writer's SM and three SMs, and once in 6.70e7 with the flood and T0, T1 on one SM.
  - The strong second reading in a later kernel agrees in count, mode by mode, so the inversions are not stale reads by the classifier across the kernel boundary.
  - They are spread over 58 launches and 54 SM triples, so they are not a burst on one group.
  - It is the PTX-permitted WWC+data outcome that seed S4's promise rule excludes (L673). The same source shows it on an H200 (`../h200-2026-11-04/`, batch 5: 61 in 2.34e8 even without the flood, and 15,976 in 9.68e7 with it), and not on B300 (0 in 2.18e9).
- On the A100 it appeared only with the store flood on the first writer's SM and T2 on another SM. Modes 0–5 (no flood) gave 0 in 2.35e9 together, and mode 7 (flood, all in one CTA) gave 0. The H200 showed it without the flood.

**Limits.** One run, one node. Strong relaxed `.gpu` accesses only. A fresh critic checked this section against the raw output, SASS and source and found no errors. The flood's effect on the first store's queueing is assumed, not measured.

## Jobs 16910063 and 16911171: T257, T258 and T259 (all zeros compiler-ordered or uncalibrated)

**Machines and runs.**
- T257: Della `<a100-node>`, NVIDIA A100-SXM4-80GB (sm_80, 108 SMs), driver 610.57.04. Job 16910063 ran in 4 s (`job-ampere-e.sh`), elapsed 1.725 s in the test.
- T258 and T259: `<della-node>`, NVIDIA A100-PCIE-40GB, driver 610.57.04. Job 16911171 ran in 17 s (`job-ampere-f.sh`).
- Each test was built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`, no messages) from the proposal unchanged, which is `../b300-2026-11-03/T<n>/test.cu`. The source on Della was compared byte for byte.
- Each ran as one process under a 150 s kill timeout, with a sanity kernel before and after (all passed, `rc=0`). Raw output is in `out/T257.txt`, `out/T258.txt` and `out/T259.txt`; SASS is in `sass/T257.sass`, `sass/T258.sass`, `sass/T259.sass` and, for the fixed T258b, `sass/T258b.sass`.
- No critic reviewed these runs before they ran. The designs are the B300 tests' (READMEs in `../b300-2026-11-03/T257/`, `T258/`, `T259/`).

**T257 (a shuffle between a pending load and an independent store).** 54 cross-SM pairs, 12 launches, 1,296,000 trials per mode, no timeouts, no pair on one SM.

| mode | 00 | 01 | 10 | 11 |
|---|---|---|---|---|
| 0 nothing | 14,291 | 639,157 | 639,871 | **2,681** (0.21%) |
| 1 shuffle of lane ID | 837,127 | 229,005 | 229,868 | **0** |
| 2 shuffle of the load | 938,457 | 178,673 | 178,870 | **0** |
| 3 dead shuffle | 23,903 | 634,910 | 634,850 | **2,337** (0.18%) |
| 4 shuffle + `fence.acq_rel.gpu` | 1,271,294 | 12,340 | 12,366 | **0** |

SASS (`sass/T257.sass`, kernels `trial<N>`; the measured load is the `LDG.E.STRONG.GPU` at 0x1510 in mode 0 and 0x1570 in the others; the sample store is the `STG` of the constant 1):
- Mode 0: load 0x1510 (scoreboard 2), store 0x1570. The first wait on the load is the record's `SEL` at 0x15c0, after the store: live.
- Mode 3: load 0x1570 (scoreboard 5), store 0x1630, `SEL` waiting on the load 0x1670. There is no `SHFL`, as on B300: live.
- Mode 2: load 0x1570 (scoreboard 5), then `SHFL.IDX` of the loaded register at 0x15c0, waiting on scoreboard 5, then the store at 0x1690. ptxas kept the shuffle before the store, so the store waits for the load through the shuffle's register wait: compiler-ordered.
- Mode 1: load 0x1570 (scoreboard 5), lane-ID `SHFL.IDX` 0x15f0 (no wait), then the record's `SEL R27, R27` at 0x16b0, waiting on scoreboard 5, just before the store at 0x16c0: compiler-ordered by the record, not by the shuffle.
- Mode 4: `SHFL.IDX` waiting on the load (0x15c0), `MEMBAR.ALL.GPU`, `CCTL.IVALL` waiting on all (0x1600), store 0x16c0: compiler-ordered.
- On the not-converged paths (`BRA.CONV`/`BRA.DIV` to a `CALL` at 0x15d0 in mode 1, via 0x1800 in mode 2 and at 0x15b0 in mode 3), the call also waits on scoreboard 5. The rows above describe the converged path, where modes 0 and 3 stay live.

So the A100's zeros in modes 1, 2 and 4 are ptxas's, and the large (0,0) counts there (65–98%) are the store waiting for the load's return. As on B300, the run never asked hardware whether a collective waits for its input. Mode 2 compiled on sm_80 in the order D264's waiting prerequisite expects, with the shuffle before the store, so the A100 does not contradict that prerequisite. On sm_103a the same source put the store first (`../b300-2026-11-03/T257/`), so whether compiled code keeps the order depends on the target, and the B300 counterexample stands. Modes 0 and 3 load-buffered at 0.21% and 0.18%, 9 to 10 times below B300's 1.77% and 1.83%. B300's GPU was heavily shared and had about 600 timeouts per mode, where this run had none, so the rates are not matched.

**T258 (does a CTA fence keep an earlier `atom` before a later store?).** 54 cross-SM pairs, 36 launches of 4,000, 7,776,000 instances per row, no timeouts, no pair on one SM. On sm_80 row 4's `fence.acquire.cta` is compiled as `fence.acq_rel.cta`, the source's fallback.

| row | (0,0) | (0,1) | (1,0) | (1,1) |
|---|---|---|---|---|
| 0 LB calibration | 36,929 | 3,868,450 | 3,867,240 | **3,381** |
| 1 LB + `fence.acq_rel.cta` | 46,395 | 3,862,358 | 3,863,772 | **3,475** |
| 2 atom LB calibration | 36,070 | 3,867,927 | 3,868,503 | **3,500** |
| 3 atom + `fence.acq_rel.cta` | 5,484,347 | 1,146,587 | 1,145,066 | **0** |
| 4 atom + `fence.acquire.cta` (as `acq_rel`) | 5,483,459 | 1,148,026 | 1,144,515 | **0** |
| 5 atom + `fence.acq_rel.gpu` | 7,646,742 | 65,196 | 64,062 | **0** |

SASS (`sass/T258.sass`, kernel `litmus`):
- ptxas warp-aggregated every `atom.relaxed.gpu.add`: `VOTEU.ANY`, `FLO`, an `ATOMG.E.ADD.STRONG.GPU` by the leader lane (scoreboard 2), then a `SHFL.IDX` broadcasting the returned value, which waits on scoreboard 2.
- Rows 3 and 4 (`ATOMG` 0x1760 and 0x15a0, the latter reached when the variant is 4 by the `ISETP` at 0x1540): the waiting `SHFL.IDX` (0x1770, 0x15b0) precedes a bare `MEMBAR.ALL.CTA` and the `STG`. So the store waits for the atom's return: compiler-ordered.
- Row 5: `ATOMG` 0x1630, waiting `SHFL` 0x1640, `MEMBAR.ALL.GPU`, `ERRBAR`, `CCTL.IVALL` waiting on all (0x1670), `STG` 0x1680: compiler-ordered.
- Row 2: `ATOMG` 0x16e0, `STG` 0x16f0, then the waiting `SHFL` 0x1700: live. Row 0: `LDG` 0x14a0, `STG` 0x14b0: live.
- Row 1: `LDG` 0x1460 (scoreboard 5), bare `MEMBAR.ALL.CTA` 0x1470, `STG` 0x1480, with no wait: live.

So:
- Row 1 repeats T124 on this machine: across a bare `MEMBAR.ALL.CTA`, a load load-buffered at the calibration rate (3,475 against 3,381).
- An unfenced relaxed `atom` with a returned value load-buffered at the plain load's rate (3,500 against 3,381), as on B300.
- The zeros of rows 3–5 are ptxas's, through the aggregation's broadcast, so the fence question is untested on the A100 as on B300. Row 2's positive count is the calibration such a zero needs, and T258b keeps it. The sm_90a build of T258b orders every fence row with a `NOP` waiting on all scoreboards (`../h200-2026-11-04/sass7/T258b.sass`: 0x1500, 0x1630, 0x16d0 `CCTL.IVALL`, 0x17b0), `fence.acquire.cta` being that `NOP` alone. So the H200 cannot answer it either.
- T258b (`../b300-2026-11-03/T258/test-b.cu`) adds `%laneid` (0 for the tester) to the atom's address. On sm_80 that removes the aggregation (`sass/T258b.sass`: `ATOMG` 0x1580 and 0x16b0, then a bare `MEMBAR.ALL.CTA` and the `STG`, with no wait). It is queued as job 16912123.

**T259 (warp-sync cumulativity).** 54 pairs, 32 launches of 4,000, 6,912,000 instances per row. Every row, including the RELAXED calibration, read fresh x = 1 in all 6,912,000 informative instances (stale 0), with no exclusions and no timeouts. The calibration never fired, as on B300, so the run is not informative. Both `ld.global.ca` loads are `LDG.E.STRONG.SM` on sm_80 too (0x0750, 0x0af0). B300's explanation, that lane 0's strong poll of y on the same SM refreshes the primed sector, plausibly applies here too, but the A100's L1 behaviour was not checked.

**Limits.** One run per test, on two A100 models (T257 on an SXM4-80GB; T258 and T259 on a PCIe-40GB), so comparisons across tests are not matched. A fresh critic checked every count and SASS claim in this section against the raw output, SASS and sources and found no error; its corrections (the rate ratio, the convergence paths, the calibration row and the D264 wording) are applied.

## Job 16911952: T260 and T261 (token byte positions; contraction through a pack and unpack)

**Machine and run.** Della `<a100-node>`, NVIDIA A100-SXM4-80GB (sm_80), driver 610.57.04. Job 16911952 ran in 3 s (`job-ampere-g.sh`). Both tests were built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`, no messages) from the proposals unchanged (`../b300-2026-11-03/T260/test.cu`, `T261/test.cu`). Each ran as one process under a 60 s kill timeout, with a sanity kernel before and after (all passed, `rc=0`). Raw output is in `out/T260.txt` and `out/T261.txt`, SASS in `sass/T260.sass` and `sass/T261.sass`.

**T260.**
- Tokens: phase 0 `0x7fffffff3fffffff`, phase 1 `0xffffffff3fffffff`. Unlike on B300, the low word is nonzero.
- Answers for blocks 0 and 1 (direct, rebuilt, swapped, low2, high2): phase 0 `1,1,1,1,1`; phase 1 `1,1,0,0,1`, the same as B300.
- All 32 blocks: `controls_failed=0`, `phase1_swap_false=32/32`, `phase1_low2_false=32/32`.
- SASS (`sass/T260.sass`): sm_80 lowers the mbarrier in software.
  - The init is an `STS.64` of {`0x3fffffff`, `0x7fffffff`} (0x0040).
  - Each arrive is `MEMBAR.ALL.CTA` then `ATOMS.ARRIVE.64`, which returns the barrier's old 64-bit word as the token (0x0050–0x0060, 0x02e0–0x02f0).
  - Each `test_wait` is an `LDS` of the barrier's high word, then `LOP3.LUT P, lds, 0x80000000, operand_high, 0x48`. That is true when bit 31 of the two high words differs. Phase 0 (0x0070–0x01a0) tests direct `R5`, rebuilt `R5`, swapped `R4`, low2 `R4` and high2 `R5`; phase 1 repeats this at 0x0300–0x03f0.
- So on the A100 the answer is ptxas's ALU test of the operand's bit 63 against the barrier's phase bit. No hardware query instruction is involved, and the operand's low word never enters the computation.
- Each changed operand still answered false after its arrive's phase completed. D270's reading, under which the query is true, is contradicted for compiled sm_80 code as for sm_103a. Here the nonzero low word removes B300's confound, since swapped and low2 have the high word `0x3fffffff`, not zero. But the lowering shows directly that only bit 63 matters.

**T261.**
- direct fused 4,096 of 4,096 (`0xa8800000`), explicit_rn separate 4,096 (`0x00000000`), mixed_pack_unpack fused 4,096 of 4,096: the same as B300.
- SASS: `probe<2>` is `FFMA R7, R0, R7, -R6` (0x00e0), the same as `probe<0>` (0x00e0); `probe<1>` is `FMUL` (0x00d0) and `FADD` (0x00f0).
- So ptxas for sm_80 also deletes the pack and unpack and contracts. D271's literal whole-value erasure is rejected for compiled sm_80 code too. This is a ptxas fact.

**Limits.** One run. No critic reviewed the run before it ran; the SASS claims were checked by the measuring session.

## Job 16912123: T258b (a CTA fence after a returning atom, without warp aggregation)

**Machine and run.** Della `<a100-node>`, NVIDIA A100-SXM4-80GB (sm_80, 108 SMs), driver 610.57.04. Job 16912123 ran on November 5 from 12:45:35 for 13 s (`job-ampere-h.sh`). It was built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`, no messages) from `../b300-2026-11-03/T258/test-b.cu` (md5 cc39285c). That is T258 with `%laneid` added to the atom's address. The tester is thread 0, so its address is unchanged, but ptxas can no longer prove the address warp-uniform. It ran as one process under a 150 s kill timeout, with a sanity kernel before and after (both passed, `rc=0`). Raw output is in `out/T258b.txt`, SASS in `sass/T258b.sass`. No critic reviewed the fix before it ran.

**SASS (`sass/T258b.sass`, kernel `litmus`).** No `VOTEU`, `FLO` or `SHFL` remains around the atoms. Each atom row is `S2R SR_LANEID`, `IMAD.WIDE.U32` (the address plus lane times 4), then `ATOMG.E.ADD.STRONG.GPU` (scoreboard 5):
- The two fenced atom rows, mapped by shape and the `ISETP` against 4 at 0x1540 (the jump table was not decoded): `ATOMG` 0x1580, bare `MEMBAR.ALL.CTA` 0x1590, `STG` 0x15a0; and `ATOMG` 0x16b0, bare `MEMBAR.ALL.CTA` 0x16c0, `STG` 0x16d0. Neither the `MEMBAR` nor the `STG` waits on anything, and the only waits on scoreboard 5 are after the rows join (0x1780) and in row 5 (0x1610).
- On sm_80 `fence.acquire.cta` compiles as `fence.acq_rel.cta`, so the two blocks are the same code and row 4 replicates row 3.
- Row 5: `ATOMG` 0x15e0, `MEMBAR.ALL.GPU`, `ERRBAR`, `CCTL.IVALL` waiting on all scoreboards (0x1610), `STG` 0x1620: compiler-ordered.
- Row 2: `ATOMG` 0x1660, `STG` 0x1670. Row 1: `LDG`, bare `MEMBAR.ALL.CTA`, `STG`, as in T258.
- So rows 3 and 4 ask the hardware whether a `MEMBAR.ALL.CTA` holds a later store until an earlier atom has performed.

7,776,000 instances per row (54 cross-SM pairs, 36 launches of 4,000), no timeouts, no pair on one SM:

| row | (0,0) | (0,1) | (1,0) | (1,1) |
|---|---|---|---|---|
| 0 LB calibration | 38,051 | 3,868,700 | 3,865,686 | **3,563** |
| 1 LB + `fence.acq_rel.cta` | 48,437 | 3,861,761 | 3,862,392 | **3,410** |
| 2 atom LB calibration | 36,829 | 3,868,216 | 3,867,441 | **3,514** |
| 3 atom + `fence.acq_rel.cta` | 47,917 | 3,861,959 | 3,862,817 | **3,307** |
| 4 atom + `fence.acquire.cta` (as `acq_rel`) | 48,430 | 3,862,486 | 3,861,826 | **3,258** |
| 5 atom + `fence.acq_rel.gpu` | 6,066,481 | 855,037 | 854,482 | **0** |

**Repeat (job 16912425, `job-ampere-i.sh`, `out/T258b-rep.txt`).** The same binary ran on another A100-SXM4-80GB node, `<a100-node>`, excluding the first node, on November 5 from 12:50:21 for 13 s. Again there were no timeouts, no pair on one SM, and sanity passed before and after. (1,1) per row: plain load 3,530; load + `fence.acq_rel.cta` 3,507; atom 3,600; atom + `fence.acq_rel.cta` **3,362**; its replicate **3,302**; atom + `fence.acq_rel.gpu` 0.

**Licenses.**
- **On this A100, as compiled by ptxas 13.3, a `fence.acq_rel.cta` between an `atom.relaxed.gpu.add` whose value is returned and a later `st.relaxed.gpu` did not keep the atom's read before the store, for an observer on another SM.** The fenced row and its replicate load-buffered at 3,307 and 3,258 of 7,776,000, within about 7% of the unfenced atom's 3,514 (and the plain load's 3,563). On a second node they gave 3,362 and 3,302 against 3,600. The small drop plausibly comes from the fence's added latency: its (0,0) count rose from about 37,000 to 48,000, as in the plain-fence row.
- So a meaning in which a CTA-scope fence holds an earlier RMW's read at every scope (DSD1332's hold) would certify a program this A100 breaks. PTX's reading, in which CTA-scope ordering binds only the CTA's observers, is consistent with it; no row here has an observer inside the CTA.
- The B300 and H200 zeros in the same rows come from their compilers' all-scoreboard `NOP` after the fence (`../b300-2026-11-03/T258/`, `../h200-2026-11-04/sass7/`). They are a property of ptxas's sm_103a and sm_90a output, which PTX does not promise, as T124 found for loads.
- Row 5's zero is compiler-ordered and says nothing about hardware.

**Limits.** Two runs on two A100-SXM4-80GB nodes, with one binary from one ptxas (13.3). The PCIe A100's T258 run was compiler-ordered, so no other A100 model has shown the positive. Strong relaxed `.gpu` accesses, one atom kind (`add 0`, its result first used after the store), global memory. Rows 0–2 repeat T258's (a cluster job, on a PCIe A100) within 6%. A fresh critic checked the counts, the SASS (including scoreboard aliasing and branch paths), the source change and the alternatives, and found the claim standing; its corrections (the replicate, the row mapping, the (0,0) argument, the 7% and the ptxas scope) are applied.

## Job 16916021: T262 (consumer before an independent flag)

**Machine and run.** Della `<a100-node>`, NVIDIA A100 80GB PCIe (sm_80, 108 SMs), driver 610.57.04. Job 16916021 ran on November 5 from 13:24:52 for 2 s (`job-ampere-j.sh`). It was built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`, no messages) from the proposal unchanged (`../b300-2026-11-03/T262/test.cu`). It ran as one process under a 120 s kill timeout, with a sanity kernel before and after (both passed, `rc=0`). Raw output is in `out/T262.txt`, SASS in `sass/T262.sass`.

**Results.** 54 pairs, 4 repetitions of 4,096 trials, 7,077,888 words per mode, no aborted repetition, no unexpected value or consumer error.
- mode 0 (consumer, then flag): 0;
- mode 1 (flag first, the calibration): **8**;
- mode 2 (cancelled consumer, then flag): 0.

**SASS (`sass/T262.sass`).**
- Mode 0: the consumers' `IADD3`s wait on scoreboards 2–5 (0x0450–0x04a0) before the flag store (0x0550): compiler-ordered, as on sm_103a.
- Mode 1: the flag store (0x0420) follows the eight loads (0x0360–0x03d0) with no wait.
- Mode 2: ptxas folded the cancelled consumer to the constant 7 (`IMAD.MOV R27, 0x7`, 0x0400). Eight constant stores (0x0460–0x04d0) come before the flag store (0x04e0), none waiting on a load.

**Licenses.** Unlike on B300, the calibration fired on this A100, but only 8 times in 7.08e6 words. Counts are words, and the eight words of one trial are correlated, so the 8 may come from as few as one trial. Mode 2's zero is therefore not evidence against load buffering: besides the tiny calibration, its flag store issues behind eight more stores than mode 1's. Mode 0's zero is ptxas's. So T262 stays inconclusive on the A100, as on B300, and no fixed harness is planned (agreed with we), since mode 0 is compiler-ordered on all three targets.

**Limits.** One run on one A100 model. The SASS claims were checked by the measuring session.

## Jobs 16916398 and 16916399: the 32 sm_80-compatible tests of T155–T253

**Machines and runs.**
- These are the two halves of `job-ampere-d.sh`, split to fit Della's `gputest` partition (45 minutes or less), which starts the same day where a 75-minute job waited days. The original job, 16907962, was cancelled unrun.
- Job 16916398 (`job-ampere-d1.sh`, the first 16 tests) ran on `<a100-node>`, NVIDIA A100 80GB PCIe, on November 5 from 13:45:27 for 4 min 55 s (`out-d/gpu-80-d1.txt`). Job 16916399 (`job-ampere-d2.sh`, the last 16) ran on `<a100-node>`, A100-SXM4-80GB, from 13:47:04 for 2 min 43 s (`out-d/gpu-80-d2.txt`). Driver 610.57.04.
- Each test was built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from the as-run B300 source (T192b from `../b300-2026-11-03/T192/test-b.cu`), and ran in its own process under a 150 s kill, between sanity kernels; all 32 exited `rc=0` and every sanity passed. T170, T182 and T195 had only unused-variable build warnings. Raw output `out-d/`, SASS `sass-d/` (not demangled).
- The blocks below were drafted from the raw output, the sm_80 SASS and the B300 READMEs, and the measuring session rechecked the most consequential: T194's mode 2 SASS and counts, T212's, T225's and T249's rows.

**What changes (the measuring session's summary).**
- **T194 mode 2 answers the CTA-fence question a second way.** On sm_80 the atom (`ATOMG` 0x0820, scoreboard 5) is followed by a bare `MEMBAR.ALL.CTA` (0x0850) and the flag store (0x0860) with no wait; the first wait on the atom is the result store at 0x0870. The observer saw the flag and still won the RMW race in 2,964,939 of 26,873,856 trials, against 2,986,366 of 26,984,448 unfenced. So on this A100, as compiled by CUDA 13.3, `fence.acq_rel.cta` did not order an earlier `atom.relaxed.gpu.add` before a later store for another SM's observer, which repeats T258b (`Job 16912123`) in an independent harness. The `.gpu` and `.sc.gpu` fences (modes 4, 8, 9) gave 0; mode 4 is compiler-ordered, and modes 8 and 9 (red, no returned value) are hardware zeros with no delay-matched control.
- Several B300 rows that ptxas ordered on sm_103a are live on sm_80, where `fence.acq_rel.cta` is a bare `MEMBAR` and returning atomics on uniform addresses are warp-aggregated: see T157, T209, T243, T249.

**T155 (aligned-site-unrolled, `out-d/T155.txt`): as on B300 (one predicated barrier site per kernel, V4 hangs).**
- A100 (864 CTAs, 2.76e8 checks per variant; B300 378,880,000): V0 completed, data_errors=0, 6.5 ms (B300 11.9 ms); V3 0 errors, 85.4 ms (83.1); V1 0 errors, 85.4 ms (83.1); V2 0 errors, 240.6 ms (292.1); V4 `HANG (no completion within 8 s) errors_before_hang=0 last_progress_mark=0` (B300: HANG after 8 s, same fields). Here the five variants ran in one process, V4 last; the post-run sanity kernel passed after the hang and rc=0.
- sm_80 SASS: `k<3>`, `k<2>` and `k<1>` each hold one barrier site, `@!P0 WARPSYNC` 0x2c0 and `@!P0 BAR.SYNC.DEFER_BLOCKING 0x0` 0x2d0, with the pass loop still rolled (back-edge `@!P1 BRA` 0x310) and the delay inside `BSSY/BSYNC` (0x140-0x220). `k<0>` has `BAR.SYNC` 0x150 with no `WARPSYNC`. `k<4>` has two sites, `CALL` 0x250 into `WARPSYNC`/`BAR` 0x590/0x5a0 and `CALL` 0x290 into 0x550/0x560. Same structure as sm_103a, so V1-V3 are again one predicated site and V4 a real control.
- Licenses (on this A100, as compiled by CUDA 13.3 for sm_80): the lane-skewed predicated single-site loop completed with 0 errors in 2.76e8 checks per variant, and the two-site shape hung. This repeats the B300 result and says nothing about site duplication, which was not produced. Elapsed times order as on B300 (V2 > V1 = V3 > V0).
- No harness problem.

**T157 (lb-atomic-fence-cta, `out-d/T157.txt`): the AA+fence.cta row is compiler-ordered on sm_80 too, so it does not decide the question; the calibrations fire.**
- A100 (54 pairs, 6,480,000 instances per variant, none timed out; B300 8,880,000): LB 3,034 (B300 164,828); LB+fence.cta 2,913 (0); AA 2,978 (172,372); AA+fence.cta 0 (0); AA+fence.gpu 0 (0); AA+spin512 0 (4,818). No pair shared an SM. H200 (7,920,000): LB 100,121, AA 99,901, every fence row 0.
- sm_80 SASS (`litmus`): LB `LDG.E.STRONG.GPU` 0x1460 then `STG` 0x1470, no wait: live. LB+fence.cta is `LDG` 0x1420 (wb5), a bare `MEMBAR.ALL.CTA` 0x1430, `STG` 0x1440, no `NOP`, nothing waiting on scoreboard 5: live, unlike sm_103a. AA is `ATOMG` 0x1700, `STG` 0x1710, `SHFL` 0x1720: live.
- AA+fence.cta (0x1780-0x17b0) is `ATOMG` wb2, then a warp-aggregation `SHFL.IDX` 0x1790 with wait mask 000100 on the atom's scoreboard, then `MEMBAR.ALL.CTA` 0x17a0, `STG` 0x17b0: the `SHFL` is a value consumer that waits for the atom's reply before the fence and store, so the row is ordered by ptxas. AA+fence.gpu (0x1560-0x15b0) has the same `SHFL` 0x1570 then `MEMBAR.ALL.GPU`, `ERRBAR`, `CCTL.IVALL` waiting on all (0x15a0). AA+spin512 has the `SHFL` 0x1620 before the spin, so the atom has returned before the 512-cycle delay: it is not a delay control here, and its 0 (4,818 on B300) says nothing.
- Licenses: relaxed atomics load-buffer across SMs like plain loads on this A100 (AA 2,978 against LB 3,034 of 6.48e6), so a meaning forbidding that with no fence is rejected on a second machine. A bare `MEMBAR.ALL.CTA` did not hold an earlier relaxed load before the later store (LB+fence.cta 2,913, equal to LB within noise), so a CTA-scope fence order for loads, for observers on another SM, is rejected on this A100 as well. The AA+fence.cta and AA+fence.gpu zeros are not hardware's. The atom-then-CTA-fence question is answered live by T194 mode 2, where the fence is not waited on (see T194).
- No harness problem; the B300 README's note that the A100 row would decide is not borne out for this ptxas.

**T166 (stale-token-parity, `out-d/T166.txt`): same answers as B300, but on sm_80 they are a ptxas computation, not a hardware query.**
- A100 (216 blocks, 43,200 queries per cell, 2,592,000 trials; B300 59,200 per cell, 3,552,000): all 60 cells without mixed replies. Arm 0 equals arm 1 in all 60 cells and is true exactly for even m (30 cells) for c = 1, 2, 3; arm 2 and arm 4 equal arm 0 (43,200 or 0 in each cell), vacuously, since arm 2 and arm 4 change only bits the sm_80 lowering never reads (it compares bit 31 of the high word); arm 3 is the complement; arms 5 and 6 are equal and true exactly for odd m. Summary `rows=60 tok==par0:60 tok-all-true:30 tokOnB1==par0OnB1:60 rows-with-mixed-replies:0`, identical to B300.
- Raw tokens differ from B300: b0 tokens are `0x7fffffff00000000` / `0xffffffff00000000` (c=1, phases alternate), with the arrive position in the high word's low bits (c=2: `0x7ffffffe...`, `0x7fffffff...`); b1 tokens carry a nonzero low word (for example `0x18`, `0x1b`, `0x1e`). Bit 63 is the phase parity as on B300.
- sm_80 SASS: mbarrier is lowered in software. `arrive` is `ATOMS.ARRIVE.64` (0x1f0 and others; the returned state is the token) and `test_wait` is `LDS` of the barrier's high word (0x18e0, 0x1900, 0x1960-0x19e0) plus `LOP3` testing bit 31 of the state against bit 31 of the token's high word (mask 0x80000000 at 0x19f0-0x1aa0; the bit-63 flip is `LOP3 ... 0x3c` at 0x1a70). The reply is the XOR of two bits computed in registers.
- Licenses: the result says how ptxas's software `test_wait` treats a stale or foreign token (only the token's top bit is compared, no object tag, no fault) on sm_80; it is not an observation of hardware mbarrier behavior, since there is no mbarrier hardware here. It does not give the B300 result a second machine for the hardware parity register; it shows the two lowerings agree on the parity algebra up to m = 19.
- No harness problem.

**T170 (2p2w-release-first, `out-d/T170.txt`): differs from B300 in rate only; every row fires at the calibration rate, as on B300.**
- A100 (54 pairs x 8 warps; (1,2) rate = count / trials), stagger 0 / 1: v0 `st.relaxed.gpu` 8,648,392 of 1,145,733,120 (0.755%) / 8,111,827 of 1,054,605,312 (0.769%); v1 `st.release.cta` 8,527,473 (0.746%) / 8,058,183 (0.765%); v2 `st.release.gpu` 8,029,392 (0.823%) / 7,513,037 (0.851%); v3 `atom.release.gpu.exch` 6,585,668 (0.714%) / 6,953,440 (0.828%); v4 fence control 7,456,595 (0.771%) / 7,044,009 (0.806%). B300: 4.00% / 3.93%, 3.98 / 3.92, 3.53 / 3.49, 3.76 / 3.75, 3.66 / 3.61. H200: 1.59 / 1.57, 1.59 / 1.57, 1.63 / 1.60, 1.62 / 1.60, 1.50 / 1.47. Same-half and cross-half (1,2) outcomes split about 37:63 on A100 (B300 42:58). No timeouts, no "other" final value.
- sm_80 SASS (`litmus`): the first store precedes the second `STG.E.STRONG.GPU` (0x1110 on P, 0x1310 on Q), whose wait mask is empty, in every variant. v0 `STG` 0x1070; v1 `MEMBAR.ALL.CTA` 0x10a0 + `STG.E.STRONG.SM` 0x10b0; v2 `MEMBAR.ALL.GPU`, `ERRBAR` 0x10e0-0x10f0 + `STG` 0x1100; v3 `MEMBAR.ALL.GPU`, `ERRBAR`, `ATOMG.E.EXCH.STRONG.GPU` 0xfc0-0xfe0 (wb5, no later wait before 0x1110); v4 membar, `ERRBAR`, `CCTL.IVALL` (wait all, 0x1030), `STG` 0x1040. All the fences precede both stores, so none is compiler-ordered. No `CGAERRBAR` on sm_80.
- Licenses (this A100, sm_80): a release store (`.cta` or `.gpu`) and a release RMW were observed landing after the same thread's later relaxed store to another line, at 94-111% of the relaxed calibration. This rejects every meaning in which a release access is never performed after its thread's later accesses, as on B300, now on a second and a third (H200) machine. The fence control is positive (0.77-0.81%), so a fence before both stores does not close the window here either. The v2 and v3 rates exceed the calibration in places, so no release row is below the calibration on A100.
- No harness problem.

**T175 (aligned-skew-unrolled, `out-d/T175.txt`): as on B300.**
- A100 (432 two-warp CTAs, 20,000 iterations; B300 592 CTAs): all six variants completed with threads_with_stale_read=0; ms V0 4.5, V1 79.5, V2 227.5, V3 79.5, V4 4.3, V5 77.4 (B300 2.8, 55.1, 215.7, 55.4, 2.8, 53.2).
- sm_80 SASS: each kernel has two `BAR.SYNC 0x0` and two `BAR.SYNC 0x1`, as on sm_103a. In `k<1>`, `k<2>` and `k<3>` the loop barrier is one site, `WARPSYNC` 0x390 + `BAR.SYNC 0x0` 0x3a0, with the skip branch `@P0 BRA 0x3b0` 0x2b0 and the spin bracketed by `BSSY B2`/`BSYNC B2` (0x2d0-0x370), so the delayed lanes reach one PC in a later pass; the reader's `BAR.SYNC 0x0` is 0x5c0. `k<5>` joins the arms at `BSYNC B1` 0x310 before `WARPSYNC` 0x330 + `BAR` 0x340. `k<0>` and `k<4>` use a predicated `@!P0 WARPSYNC` 0x170 + `@!P0 BAR` 0x180. Nothing was duplicated or unrolled.
- Licenses: the within-warp one-PC rendezvous shape completed with no stale read on this A100, as on B300. As on B300 the `WARPSYNC` before each loop barrier and the stale-read check's construction mean the zeros cannot separate `BAR.SYNC` from `WARPSYNC`; V0 and V4 cannot fire. This repeats the B300 result and adds a second machine; it does not reject a meaning that forbids a split.
- No harness problem; each variant ran as one process here (B300 as six).

**T178 (aligned-rejoin, `out-d/T178.txt`): as on B300; the detector fires at the same 75%.**
- A100 (216 CTAs, 2,159,997 joined rounds, 276,479,616 thread-round checks per variant; B300 2,959,995 and 378,879,360): V1 control 0 errors (20.2 ms); V2 detector 207,359,712 (75.0%; B300 284,118,311, 75.0%) (37.0 ms); V0 0 (39.1 ms); V3 0 (22.2 ms). B300: 0, 284,118,311, 0, 0.
- sm_80 SASS: `k<0>` thread 0's spin is inside `BSSY B2`/`BSYNC B2` (0x1f0-0x260) and both arms reach one `WARPSYNC` 0x290 and one `BAR.SYNC.DEFER_BLOCKING 0x0` 0x2a0, with no `BSYNC` between the arms and the barrier. `k<3>`: `WARPSYNC` 0x2b0, `BAR` 0x2c0, one site. `k<1>`: `BSYNC` 0x220, `STS` 0x230, `BAR` 0x240 (no `WARPSYNC`). `k<2>` has no barrier 0. The separator is `BAR.SYNC 0xf` (0x5e0 in `k<3>`, 0x5c0 in `k<0>`). Same shape as sm_103a.
- Licenses: the detector fired, so the V0 and V3 zeros are real on this A100: one aligned `bar.sync` reached along two rejoined arms behaved as one rendezvous in 2.76e8 checks per variant. As on B300 the `WARPSYNC` before the `BAR` means the zeros cannot separate the barrier from `WARPSYNC`. Agrees with B300, second machine.
- No harness problem.

**T181 (lb-dep-then-indep, `out-d/T181.txt`): differs from B300: the one-sided control v1 and the question row v2 fire on the A100; v3-v5 are zero for compiler reasons.**
- A100 (54 of 54 cross-SM pairs), skew 0 / 255, `11 (LB)` counts: v0 256,484 of 61,489,152 (0.42%) / 263,680 of 60,604,416 (0.44%) (B300 17,983 / 7,626); v1 1,154 / 1,888 (B300 0 / 0); v2 1,148 / 1,816 (0 / 0); v3 0 / 0; v4 0 / 0; v5 0 / 0 (B300 0 everywhere). v1 is 1.9e-5 and 3.1e-5 per trial, v2 1.9e-5 and 3.0e-5.
- sm_80 SASS (`lit<v>`, role 0): v2 `LDG.E.STRONG.GPU` 0x4f0 (wb2), `STG.E.STRONG.GPU [y]` 0x510 with an empty wait mask, then `ISETP` 0x530 (first wait on the load) and E1 `STS` 0x540: the independent store passes E1, as on B300. v1 `LDG` 0x4e0, `STG` 0x500, wait at 0x520: live. v3 (`ISETP` 0x530 wait, then E1 `STG` 0x540, `STG [y]` 0x560), v4 (the same at 0x530-0x560) and v5 (`SHF` 0x520 waits for the address, then `STG`s 0x590, 0x5a0) are compiler-ordered, as on B300.
- Licenses: v2's weak count equals the one-sided control's (1,148 against 1,154, 1,816 against 1,888), so on this A100 the independent store, issued before the load returned, was visible before the load returned whether or not E1 follows it in the source; as on B300, ptxas put the store ahead of E1, so this does not test hardware with a dependent effect issued first. Unlike B300, the harness here does see a T0-only reordering (v1 > 0), so the B300 caveat that the harness could not show one does not apply on this A100. The v3-v5 zeros are ptxas's.
- No harness problem.

**T182 (lb-store-behind-dependent-effect, `out-d/T182.txt`): as on B300 (same SASS, same pattern), at a lower rate.**
- A100 (54 pairs, 4,320,000 instances per arm; B300 5,920,000), (1,1): V_LB 1,980 (B300 131,961); V_SWAP 1,999 (131,953); V_PRED_W 1,963 (131,956); V_PRED_S 0 (0); V_DATA_W 1,982 (129,790); V_DEP 0 (0). No timeouts, no same-SM pairs. H200 (5,280,000): 55,586, 64,435, 72,199, 0, 73,830, 0.
- sm_80 SASS (one `litmus` kernel): V_LB 0x14c0 (`LDG` wb5, `STG` 0x14d0, no wait); V_SWAP 0x1460; V_PRED_W 0x1600 (`STG [y]` 0x1610 before `ISETP` 0x1620 and the predicated store 0x1630); V_DATA_W 0x1580 (`STG [y]` 0x1590, then the data store 0x15a0 waits on the load, mask 000100); V_PRED_S 0x1650 (`ISETP` 0x1660 waits, then the strong predicated store 0x1670, then `STG [y]` 0x1680: ordered by ptxas); V_DEP 0x15c0 (`LOP3` 0x15d0 waits). Same as sm_103a, so the measuring rows (V_PRED_W, V_DATA_W) again have the independent store hoisted.
- Licenses: as on B300, ptxas hoists the independent store, so the weak counts equal the calibration (V_DATA_W 1,982 against 1,980 here; B300's was 1.6% below) and show only that the hoisted store can be visible before the load returns. Not a hardware rejection of a first-effect-stall rule. V_PRED_S and V_DEP zeros are ptxas's. Agrees with B300; the three-machine comparison (A100, B300, H200) shows the same pattern.
- No harness problem; header text carries no "B300" label.

**T184 (read-gate-relay, `out-d/T184.txt`): as on B300 in the forbidden columns (0); the late p load was again not seen, and the mode mix of X=0/X=5 is very different.**
- A100 (108 groups per launch, 45 s; B300 148 groups): mode 0 44,184,528 trials: X=0 27,519,600, X=5 16,664,928 (B300 29,455,256: 2,816,218 / 26,639,038); mode 1 33,975,180: X=0 15,566, X=5 33,959,614 (B300 28,003,080: 29,753 / 27,973,327); mode 2 35,510,400: X=0 26,012,286, X=5 9,498,114 (B300 31,321,536: 196,637 / 31,124,899). TARGET X=106 with r2=5, X=101 and other: 0 in all three modes and 113,670,108 trials (B300 0 of 88,779,872). In mode 2, p and o were on different SMs in 31,236,000 of 35,510,400 trials (B300: all cross-SM); modes 0 and 1 were all cross-SM.
- sm_80 SASS (`litmus`): p's `@!P5 LDG.E.STRONG.GPU` 0x1b50 (wb5), bare `@!P5 MEMBAR.ALL.CTA` 0x1bb0, release `@!P5 STS` 0x1bc0 (empty wait mask), and the first wait on the load is `STG` 0x1c00 (mask 100000): the load is pending across the release, as on B300; the fence has no all-scoreboard `NOP`. q's poll is `LDS` and its read `LDG` 0x2500, dependent `STG` 0x2520.
- Licenses: on this A100, as compiled for sm_80, a load left pending across `st.release.cta` was not observed to return a value produced by the later relayed chain in 113.7 million trials, 109.4 million of them cross-SM. As on B300 no late p load was seen and there is no positive control, so the result does not separate D229, D220 and the defense; it does not reject PTX's permission. The flood moved X toward 5 as on B300 (X=0 from 62% to 0.05%), but in mode 2 X=0 returned to 73%, unlike B300 (0.6%).
- Harness: mode 2's same-SM pairs (4,274,400 of 35,510,400) are counted as chained; they are not an A100 vs B300 difference in the target outcomes (all 0).

**T185 (relay-late-load, `out-d/T185.txt`): as on B300 (X=0 in every trial).**
- A100 (108 groups per launch, 45 s): mode 0 44,783,712 trials, X=0 44,783,712; mode 1 34,428,456, X=0 34,428,456; mode 2 35,823,924, X=0 35,823,924 (p and o on different SMs in 31,511,785); X=2, X=1, other 0 in all 115,036,092 trials (B300: X=0 in all 110,947,756, 148 groups).
- sm_80 SASS: `@!P5 LDG.E.STRONG.GPU` 0x1b30 (wb5), bare `@!P5 MEMBAR.ALL.CTA` 0x1b90, release `@!P5 STS` 0x1ba0 (empty wait mask), first wait on scoreboard 5 is `STG` 0x1be0. q's Y and g stores (`STG.E.STRONG.GPU` 0x24c0, 0x24d0) are back to back. The load is pending across the release as on B300.
- Licenses: on this A100 p's load returned 0 in every trial in all three modes; the late-load window was never opened, as on B300. No positive control, so it does not reject D229 or support it beyond "no late load seen" and does not reject PTX's permission.
- No harness problem.

**T187 (strict-order-foreign, `out-d/T187.txt`): as on B300, with no long waits.**
- A100 (C = 108 or 216; B300 148 or 296): all four rows (k=1 and k=2, foreign high and same), 10 launches each, 60,000 target and 60,000 foreign one-slot starts per row, 0 out of order; SUMMARY target_one_slot_starts=240000 contested=120000 target_out_of_order=0 foreign_one_slot_starts=240000 foreign_out_of_order=0 stalled=0 aborted=0 first_wave_flag_late=0. "With foreign pending" is 0 for the high rows and 60,000 for the same rows, as on B300. Slots crossing grids 2,140, 1,070, 4,300, 2,150 (= C-1 per launch per direction, as on B300). Longest waits for a start 4.1, 3.1, 8.2 and 9.2 us (B300 up to 2,649.6 us).
- SASS: not examined for the order check, as on B300. The tickets use `ATOMG.E.ADD.STRONG.GPU` (foreignK 0x90), release `MEMBAR.ALL.GPU` 0xd0 + `STG.E.STRONG.GPU` 0xf0 and acquire `LDG.E.STRONG.GPU` 0x120 + `CCTL.IVALL` 0x140, so no row is ordered by compiler-placed delay.
- Licenses: no single freed slot went to a CTA other than its grid's lowest unstarted index in 240,000 target and 240,000 foreign starts on this A100, 120,000 with foreign CTAs pending; this makes strict index order beside foreign work more plausible on a second machine and rejects nothing. As on B300 cross-grid arbitration was exercised only in the first C-1 starts per launch; one slot free at a time only.
- No harness problem.

**T192b (lb-same-location-dependent-store, `out-d/T192b.txt`): differs from B300 in the control rate (about 140 times higher); compiled code is the same, so the same rows measure.**
- A100 (54 of 54 cross-SM pairs, 7,077,888 trials per row; B300 9,699,328), both-loads-returned-e: S0 control first 73,862 (B300 739); S3 pred-other 0 (0); S5 pred-line 0 (0); S1 dep-same 74,004 (731); S2 pred-same 0 (0); S4 dep-same-cxx 74,073 (682); S0 control last 74,383 (690). Rates 1.04% first and 1.05% last (B300 7.6e-5 and 7.1e-5); one-side counts: S0 6,858,926, S3 3,874,046, S5 3,871,893, S2 3,886,044. 95% bound for each zero 4.24e-7.
- sm_80 SASS: S0 (`lit<0>`) `LDG.E.STRONG.GPU` 0x4c0 (wb2) and `STG.E.STRONG.GPU` 0x520 with no wait on the load; S1 (`lit<1>`) one store to b only (0x520), ptxas dropped the earlier `st [b],r`; S4 (`lit<4>`) `LD.E.STRONG.GPU` 0x4c0, `ST.E.STRONG.GPU` 0x520, one store; S2 and S3 `ISETP` 0x520 waits on the load (mask 000100) before the guarded `STG` 0x560 and the unguarded `STG` 0x580; S5 `ISETP` 0x570 waits before `STG` 0x5b0 and 0x5d0. Same as sm_103a. `test-b.cu` was assumed from the six-row output (the proposal itself does not build).
- Licenses: S0, S1 and S4 are live and S1 and S4 equal the control only because the earlier store is absent from the SASS; S2, S3 and S5 zeros are ptxas's (the compare waits) and say nothing about hardware. As on B300 nothing decides whether hardware would let an unguarded store pass a guarded one to the same word. The A100's control is far stronger, so a hardware row of this shape, if compiled live, would have more power here.
- No harness problem.

**T194 (rmw-order-across-drain, `out-d/T194.txt`): differs from B300: on the A100 the `.cta`-fence rows (modes 2 and 6) are live and invert at the unfenced rate; modes 4, 8, 9 are zero; cluster modes are skipped.**
- A100 inversions / trials: mode 0 (st f then atom) 3,121,413 of 26,873,856 (11.6%; B300 79,430 of 186,863,616); mode 1 (atom, no K) 2,986,366 of 26,984,448 (11.1%; 76,984); mode 2 (atom, `fence.acq_rel.cta`) 2,964,939 of 26,873,856 (11.0%; B300 0 of 145,641,472); mode 3 skipped (no cluster scope before sm_90); mode 4 (atom, gpu) 0 of 19,353,600 (0); mode 5 (red, no K) 4,021,709 of 36,052,992 (11.2%; 80,487); mode 6 (red, cta) 4,006,134 of 36,052,992 (11.1%; 69,738); mode 7 skipped; mode 8 (red, gpu) 0 of 25,546,752 (0); mode 9 (red, `fence.sc.gpu`) 0 of 25,546,752 (0); mode 10 (atom, no flood) 2,274 of 214,880,256 (1.1e-5; 193 of 192,622,592). No start timeouts, final c != 2 was 0 and no same-SM groups in any mode. H200: modes 0, 1, 5, 6, 10 positive (4.97%, 4.96%, 5.21%, 4.19%, 5.2e-5), modes 2, 3, 4, 7, 8, 9 zero (in modes 2–4 the `NOP` orders the atom; modes 7–9 are reds, fence-after-red zeros like the A100's).
- sm_80 SASS: mode 2 is `ATOMG.E.ADD.STRONG.GPU` 0x820 (wb5), a bare `MEMBAR.ALL.CTA` 0x850 with no `NOP`, flag `STG.E.STRONG.GPU` 0x860 with an empty wait mask; the first wait on the atom's scoreboard is the later `STG` 0x870 storing its reply. The returning atom is a single-thread `ATOMG` (no warp-aggregating `SHFL`). So the flag store can pass the atom: live. Mode 4 is the same with `MEMBAR.ALL.GPU`, `ERRBAR`, `CCTL.IVALL` waiting on all (0x850-0x870): ordered by ptxas, as on B300. Mode 6: `RED` 0x820, `MEMBAR.ALL.CTA` 0x830, `STG` 0x840: live. Modes 8 and 9: `RED` 0x820, `MEMBAR.ALL.GPU` (or `MEMBAR.SC.GPU`), `ERRBAR`, `CCTL.IVALL` (0x850, waits on the red's operand-read scoreboard only, or none in mode 9), `STG` 0x860: the red has no completion scoreboard, so only `MEMBAR` orders it, as on B300.
- Licenses (this A100, sm_80): an atom or red followed by `fence.acq_rel.cta` and a flag store was observed performed after the flag was visible to another SM, at the unfenced rate (11.0% against 11.1% for the atom; 11.1% against 11.2% for the red). This rejects every meaning in which a CTA-scope fence holds an earlier returning atom for observers on other SMs, a case B300 and H200 could not reach because their fence is followed by an all-scoreboard `NOP`. Modes 8 and 9 (red then a GPU-scope `MEMBAR`) were not observed to invert in 25.5 million trials each, against 11.2% without the fence: this makes a GPU-scope drain for earlier red writes more plausible on a second machine; there is still no delay-matched control, so the `MEMBAR`'s latency alone may account for it. Mode 4's zero is ptxas's.
- Harness: modes 3 and 7 skipped by `__CUDA_ARCH__` (sm_80 has no cluster scope); the cluster rows have no A100 number.

**T195 (ctrl-dep-hoist, `out-d/T195.txt`): as on B300 (same SASS, same pattern), at a much lower rate.**
- A100 (54 pairs, 16 launches x 4,000 instances per delay, 3 delays; `11` counts are summed over delays 256 / 1,024 / 4,096 for 10,368,000 instances per variant; B300 about 14.2M): V0 1,582 + 1,495 + 1,529 = 4,606 (B300 379,742); V1 1,640 + 1,519 + 1,534 = 4,693 (368,028); V2 0 (0); V3 0 (0); V4 0 (0). V2, V3, V4 are mostly `00` (for example V2 at delay 256: 00=2,770,328) as on B300. Timeouts 0 and same-SM pairs 0 in every variant (B300 timeouts: V0 189, V1 96, V3 764, V4 1,116).
- sm_80 SASS (`litmus<V>`, if-converted, no branch): V0 `LDG` 0x1500 (wb2), `STG.E.STRONG.GPU` 0x15a0 with no wait, wait at 0x15c0: live. V1 `LDG` 0x1520, `STG` 0x15e0 above the compare `ISETP` 0x15f0: V0's code, live. V2 `ISETP` 0x1610 waits, then `@!P0 STG` 0x1630, then `STG` 0x1650: ordered by ptxas. V3 `ISETP` 0x15b0 waits before `@!P0 STG` 0x15d0: ordered. V4 `LOP3` 0x15a0 waits before `STG` 0x15d0: data dependency.
- Licenses: V1's weak count equals V0's (4,693 against 4,606 of 10.4M) because ptxas hoisted the store above the compare, so it rejects an issue-blocking control dependency only for the PTX program as compiled and says nothing about hardware behavior across a pending branch. V2-V4 zeros are ptxas's. Agrees with B300.
- No harness problem; the unused-variable warning is the same as on B300.

**T197 (index-order-beside-foreign, `out-d/T197.txt`): as on B300.**
- A100 (C = 108, 216, 432, 864 for k = 1, 2, 4, 8; f = 2, 8, 54 at k = 1 and 2, 8, 54, 108 at k = 2, 4, 8; C' from 106 down to 54 at k = 1, 214 down to 108 at k = 2, 430 down to 324 at k = 4, 862 down to 756 at k = 8; B300 f up to 74 and 148): 15 settings, 30 launches each counted 30 of 30, 240,000 completed handoffs per setting, mid-chain displaced=0 (max |ticket-b| 0), stuck=0, disturbed=0, gate_fail=0, holder_timeouts=0. SUMMARY handoffs=3,600,000 mid_displaced=0 stuck=0 stuck_with_overtaking_start=0 disturbed=0 settings_cut_by_time=0; VERDICT no out-of-order start observed beside foreign work (B300 identical totals).
- SASS: not examined, as on B300; tickets are atomics and acquire/release polls.
- Licenses: no start out of index order and no stuck chain in 3.6 million one-slot handoffs beside 2 to 108 held foreign slots at 1 to 8 CTAs per SM on this A100; makes strict index order beside held foreign slots more plausible on a second machine, rejects nothing outright. The holders are static foreign CTAs; no mid-chain frees.
- No harness problem.

**T201 (aligned-rejoin, `out-d/T201.txt`): as on B300.**
- A100 (864 CTAs, 20,000 iterations, 552,960,000 checks per variant; B300 757,760,000): V0 completed, stale_reads=0 (86.6 ms; B300 89.1); V1 0 (86.5 ms; 100.1); V2 0 (107.6 ms; 117.2).
- sm_80 SASS: shape1 (`k<1>`): the bridge lanes branch to a spin (`BSSY B2`/`BSYNC B2` 0xda0-0xe10, `STS` 0xe40) and fall into the join, the other lanes branch `@P0 BRA 0xe70`; one `WARPSYNC` 0xe70 and one `BAR.SYNC.DEFER_BLOCKING 0x0` 0xe80. shape2 (`k<2>`): `last` loaded by `LD.E.STRONG.SYS` on each path (0xda0, 0xe90), both paths reach `WARPSYNC` 0xed0 + `BAR` 0xee0: one site. The reader's `BAR.SYNC 0x0` is separate (0xcf0 in `k<1>`, 0xd20 in `k<2>`) and the separator is `BAR.SYNC 0xf`. `k<0>` (V0, non-aligned) has `BAR.SYNC 0x0` at two PCs (0xf00 fast path, 0xf50 call target); not a question row. Same shape as sm_103a.
- Licenses: one aligned barrier reached by a warp along distinct rejoined paths completed with no stale read in 5.5e8 checks per variant on this A100; there is no in-test stale-read detector, and the `WARPSYNC` before `BAR` means the zeros cannot separate the barrier from `WARPSYNC`. Repeats B300; nothing rejected; the site-split reading was not produced.
- No harness problem.


**T207 (exit-store-landing, `out-d/T207.txt`): as on B300 for the questions; the `late` sensitivity control is stronger on A100.**
- A100: `exit` 0 inversions in 6 × 65,536,000 trials (every trial waited; B300: 0 in 6 × 65,536,000, 65,535,840 waited in the first row); `probe` first0 0 of 32,768,000 twice (B300: 0); `synced` 0 of 13,107,200 twice (B300: 0). `late`: inversions 6,550,936 / 6,540,868 / 6,521,348 / 4,714,432; `w1_issued_first` 2,486 / 12,328 / 32,163 / 6, with `inversions_issued_first` 225 / 1,064 / 2,508 / 0 (B300: `w1_issued_first` 0, 0, 90, 0; issued_first inversions 0, 0, 70, 0).
- sm_80 SASS: warp 1's burst `STS` (0xd20–0xd80, 0xdf0), `STS` x (0xe40), `CS2R` (0xe50), `STS.64` te (0xe70), then `ISETP` (0xea0, waits only scoreboard 0, the store's operand read) and `@P0 EXIT` (0xeb0): nothing waits for the stores' completion before the exit, so landing is hardware's, as on sm_103a. Warp 0: `CS2R` ta (0x0c0), `WARPSYNC; BAR.SYNC` (0x0f0–0x100), `STS` x = 2 (0x610), poll `LDS` (0x6b0), `probe` `LDS` (0x770). The layout differs from the B300's but the question sites are the same kind.
- On this A100, as compiled by CUDA 13.3 for sm_80, a store issued just before a warp's `exit` was not observed to land after another warp's store made once the exit-released barrier returned (0 of 393,216,000), and no unlanded read was observed (0 of 65,536,000 `probe` trials). This is a second machine for the D233 exit-drain premise. The `late` control fires with W1 issued first in 7.8–9.0% of the 2,486, 12,328 and 32,163 trials (B300: 70 of 90 in one row), so a backlog can delay a shared store here; it still spins instead of releasing from a barrier, so it does not reproduce the exit-time condition. Nothing is rejected.

**T209 (release-read-cover-3t, `out-d/T209.txt`): runs to completion on A100 (B300 aborted), but every row is uninformative: both calibrations show no weak outcome.**
- A100 (9,720,000 instances per variant, timed out 0, `x not written` 0, same-SM pairs 0): C-rlx, C-rel, C-cum, C-fence, G-rlx and G-rel all r=1: 0, r=0: 9,720,000, with zero in each of the four skew buckets. The harness itself prints UNINFORMATIVE for every row. B300: C-rlx 0 of 13,320,000, C-rel aborted with 99,371 timeouts, the rest not reached.
- sm_80 SASS: every variant's `LDG.E.STRONG.GPU` (0x1c80, 0x1cb0, 0x1d40, 0x1d70, 0x1dd0, write scoreboard 5) is first waited at 0x1e50 (`wait100000`), after the handoff. C-rel and C-fence T0 are the same sequence, `LDG` / bare `MEMBAR.ALL.CTA` (0x1cc0, 0x1de0) / `STS`, with no waiting `NOP`. So C-fence is not compiler-ordered on sm_80 (its "ptxas waits; expect 0" label comes from the B300 SASS), and all six rows ask the hardware. G-rel is `MEMBAR.ALL.GPU` 0x1d90 + `ERRBAR` + `STG` 0x1db0; C-cum's T1 adds `MEMBAR.ALL.CTA` 0x1aa0.
- Licenses: none. C-rlx and G-rlx are the calibrations and did not fire in 9,720,000 each, so the zeros in C-rel, C-cum, C-fence and G-rel cannot be read. Same conclusion as the B300's; the A100 removes the timeout abort but not the missing calibration, so C-cum is still unmeasured.

**T212 (mma-subnormal-c-window, `out-d/T212.txt`): decisive rows 3–7 as on B300; control row 2 differs (0x1, not 0x2).**
- A100 rows 0–1: `true` 4,194,304 (B300: same). Row 2 (C = 0, prediction 0x2): `true` 0, `clip_only` 0, `other` 4,194,304, every sample 0x00000001 (B300: `true` 4,194,304; H200 also `true`). Rows 3–7 (C = 0x1, 0x2, 0x3, 0x10, 0x007fffff): `clip_only` 4,194,304, `true` 0, `other` 0, outputs equal C (B300 and H200: same).
- sm_80 SASS: `HMMA.16816.F32.BF16 R4, R4, R10, R12` at 0x0120, 0x0500, 0x08e0, 0x0cc0, operands from arguments; no ordering involved.
- On this A100, as compiled by CUDA 13.3 for sm_80, the decisive rows return exactly C for a nonzero subnormal C, rejecting the own-exponent meaning on a third `mma.sync` machine (B300, H200, A100). The row-7 caveat (needs F = 25) and the `tcgen05.mma` gap stand. The control that the B300 used to show that products survive (row 2) did not pass as written: C = 0 gave 0x1, half the exact sum 0x2, so products survive but not exactly. One reading that fits (not tested here) is that sm_80 sums the k = 16 products in two k = 8 steps and the second step's products fall below the window once the first step's result is a subnormal; the harness reports row 2 as `other`, not as a fault.

**T213 (fma-memory-roundtrip, `out-d/T213.txt`): as on B300, and the SASS agrees; a ptxas fact.**
- A100 (5 launches × 32 lanes): V0 fused 160 (lane 0 0xa8800000); V1–V6 separate 160 each (lane 0 0x00000000), other 0. B300: same in every row.
- sm_80 SASS: V0 `FFMA R7, R0, R3, R6` (0x00c0); V1 `FMUL` 0x00a0 then `FADD` 0x0110; V2 and V3 forward the value (one `FMUL R11` 0x00b0 feeds `FADD` 0x0130/0x0140 and the kept `STS` 0x00f0 and `STG` 0x0170); V4 `STS` 0x0180, `BAR.SYNC`, `LDS` 0x01b0, `FADD` 0x01c0; V5 `STS` 0x01f0, `LDS` 0x0200, `FADD` 0x0210; V6 `LDS` 0x0260, `FADD` 0x0270, separate.
- As compiled by ptxas 13.3 for sm_80, an unmarked multiply was not fused into its add through a same-thread shared or global store and reload; same as sm_103a. A fact about ptxas, not hardware; the B300 limits stand.

**T214 (lb-diamond-merge, `out-d/T214.txt`): as on B300, null by construction for S1–S4; the control fires far more often on A100.**
- A100 (10,616,832 trials per shape; 54 of 54 pairs cross-SM): both-sides-current S0 115,664 (1.09%); S1 0; S2 0; S3 0; S4 0. One-side-current 10,232,464 / 5,082,889 / 5,212,921 / 5,031,424 / 1,582,014. B300 (14,548,992): S0 1,150, S1–S4 0.
- sm_80 SASS: as on sm_103a, each diamond is if-converted to complementary predicated stores after an `ISETP` that waits on the load. S1 (`lit<1>`): `LDG` 0x04c0, `ISETP` 0x0520, `@P0 STG` 0x0550, `@!P0 STG` 0x0560; S2 `LDG` 0x04f0, `ISETP` 0x0530, `@P0 STG` 0x0540, `@!P0 STG` 0x0580; S3 `LDG` 0x04e0, `ISETP` 0x0540, `@P0 STG` 0x0570, `@!P0 STG` 0x0590; S4 `ISETP` 0x0530, `@P0 STG` 0x0540, `@!P0 STG` 0x05a0/0x05b0. S0: `STG` 0x0520 before the `ISETP` 0x0530.
- On this A100 the zeros in S1–S4 say nothing about hardware (compiler-ordered); the control firing at 1.09% (T117's A100 rate was 1.25%) shows the harness provokes load buffering. The ptxas fact (these diamonds if-convert, not merge) extends to sm_80. D265's merge rule is untested on hardware, rejected nothing.

**T221 (fma-carrier-boundary, `out-d/T221.txt`): as on B300 in all 12 rows; a ptxas fact, now for sm_80.**
- A100 (4,096 inputs, all with a nonzero residual): fused 4,096 for direct, `mul x1.0`, I `min t,t`, I `mul.rn x1.0`, I `mul.ftz;neg.ftz;add`; separate 4,096 for explicit `.rn`, B `mul.ftz x1.0`, B `add +0.0`, B `add.ftz -0.0`, B `max.ftz t,t`, B `cvt.f64.f32`, I `max t,-inf`; other 0, controls OK. Identical to B300 and H200.
- sm_80 SASS agrees row by row: fused `FFMA` at 0x00f0 (`FFMA.FTZ` for `neg.ftz`), `FFMA R11, R2, R5, RZ` then `FADD` for `add +0.0`, `FMUL`/`FADD` (`FADD.FTZ ..,-RZ`) for the ftz rows, `FMUL`/`FMNMX`/`FADD` for `max t,-inf`, `FMUL`/`F2F.F64.F32`/`DADD` for the widening.
- As compiled by ptxas 13.3 for sm_80, no B row fused and `min t,t` and `mul.rn x1.0` did; the D238/D266 listed-transport lists stay rejected for those two steps. A ptxas fact, not a hardware fact; a third target with the same decisions.

**T224 (mixed-size-byte-coherence, `out-d/T224.txt`): as on B300; violations 0 in every question row, and the MP control fires only weakly.**
- A100 P0 (108 groups; 256 epochs): CoRR loads 7,580,418,048 (weak-load rows) and 7,283,146,752 (relaxed-load rows), violations 0, overlapping 5.31e9 / 5.37e9 (weak-load) and 7.02e9 / 7.01e9 (relaxed-load) (B300: 3.4% overlapping in the weak-load rows, 75% in the relaxed-load rows). MP four modes 5.757e9 checks each, violations 0. CONTROL (relaxed flag): 18,389 of 6,808,102,552 (2.7e-6; B300 257,880,991 of 260,263,266, about 99%). P1 alike: CoRR 0, MP 0, control 18,323 of 6,808,840,659. Totals over P0 and P1: 5.95e10 CoRR loads and 4.6e10 MP checks, no violation.
- Overlapping loads: 2.81e10 in the relaxed-load rows and 2.09e10 in the weak-load rows (sum over P0 and P1), against about 2.0e10 and 1.0e9 on B300. Reader-apart is 4,641/5,508 (84%) in P0's rows (B300: all groups apart); in P1 it is every group.
- sm_80 SASS: weak rows `LDG.E`/`STG.E`, relaxed rows `.STRONG.GPU`; seven loads 0x07c0, 0x3cb0, 0x5710, 0x6490, 0x6b40, 0x85c0, 0x9320, each followed by a consumer that waits on its scoreboard before the next load (no two loads outstanding, unlike the B300's 0x62d0/0x62e0 pair). MP: flag acquire `LDG.E.STRONG.GPU` 0x0600 + `CCTL.IVALL` 0x0610 (wait on sb2); release `MEMBAR.ALL.GPU` 0x1010 then `STG.E.STRONG.GPU` 0x1030; the control path (`@!P3`) has a bare load 0x0620 and a bare store 0x1040.
- On this A100, as compiled by CUDA 13.3 for sm_80, a counter decrease or return to 0 was not observed in about 5.9e10 CoRR loads (4.9e10 overlapped the writers), and the MP byte check did not see bytes below the flag's value in 4.6e10 checks while a mixed-size u16 writer raced the same word. This makes the "axioms always" premise more plausible on a second machine, with about 33 times the B300's MP checks and 1.4 times its overlapped relaxed-load CoRR loads; it rejects nothing, since PTX withdraws the axioms from mixed-size races. The control fires (18,389 and 18,323 times) but at 2.7e-6 where B300's fired in about 99% of its checks, so the checker is live yet far less sensitive here, and the zeros are weaker per check than the counts suggest.

**T225 (warp-sync-cumulativity, `out-d/T225.txt`): differs from B300: the reordering controls fire on A100, and V2–V4 stayed 0, but without a delay-matched control.**
- A100: V0 stale 714,866,688 of 714,866,688; V1 0 of 2,823,344,775; V2 0 of 2,306,056,688; V3 0 of 2,325,000,066; V4 0 of 2,307,832,655; V5 control 14,435 of 2,469,918,177 (5.8e-6); V6 control 56 of 2,591,163,516 (2.2e-8). Pairs on 2 SMs in every row. B300: V0 1,277,823,184 of 1,277,833,120; V2 0 of 3.48e9; V3 0 of 3.48e9; V4 0 of 3.44e9; V5 0 of 4.2e9; V6 0 of 4.3e9.
- sm_80 SASS: no `WARPSYNC` for `bar.warp.sync` (only `BSYNC B0`), as on B300, so the test does not exercise `bar.warp.sync`. Lane 0's stores are before the reconvergence, lane 31's publish after: V2/V4 `MEMBAR.ALL.GPU` 0x0b20 (`@P0`), `ERRBAR` 0x0b30, `STG.E.STRONG.GPU` 0x0b40; V3 `MEMBAR.ALL.GPU` 0x0b60, `ERRBAR`, `CCTL.IVALL` 0x0b80 (wait 111111), `STG` 0x0b90; V6 a bare `STG.E.STRONG.GPU` 0x0b10; V1 `STG` data 0x0c70, `MEMBAR` 0x0c80, `STG` 0x0ca0. The consumer: `LDG.E.STRONG.GPU` 0x0280, `ISETP` 0x0290 (waits), `CCTL.IVALL` 0x02a0, weak data `LDG` 0x0300. No fence row has a waiting `NOP`.
- On this A100, as compiled by CUDA 13.3 for sm_80, an unfenced pair was reordered (V5 14,435, V6 56), and behind a warp-wide `MEMBAR.ALL.GPU` issued by lane 31 after lane 0's store, a stale read was not observed in 6.9e9 checks. The `MEMBAR` is one instruction per warp, so this asks whether the hardware's warp-level membar covers a store another lane issued earlier: it did not fail. It does not test `bar.warp.sync`, which emits nothing. V6's 56 is a thin calibration (a rate of 2.2e-8), so V2–V4 exclude only a rate above about 1e-9. V2–V4 put `MEMBAR.ALL.GPU` and `ERRBAR` (V3 also a `CCTL.IVALL` waiting on all) before lane 31's store (0x0b20–0x0b40, 0x0b60–0x0b90), and that delay alone may close a window this narrow; there is no delay-matched control, so the zero need not show that the membar covers lane 0's store. B300 never reordered, so this is the first run of the test whose controls fired, not a decisive one.

**T228 (cta-release-cumulativity, `out-d/T228.txt`): not informative as on B300; no aborts on A100, but the positive control did not fire.**
- A100 (5,184,000 instances per variant, 54 pairs, timeouts 0, same-SM pairs 0): CUM-REL-CTA weak 0, CUM-BAR 0, CTL-RELAXED 0, CTL-REL-GPU 0; C saw y in all 5,184,000 each. B300: weak 0 in all four; CTL-RELAXED 0 of 7,104,000; two variants aborted at the 1% timeout rule.
- sm_80 SASS: A's load `LDG.E.STRONG.GPU` 0x1ff0 (write scoreboard 5) is first waited at 0x21f0, after the handoff. CUM-REL-CTA: `MEMBAR.ALL.CTA` 0x20c0 then `STS` 0x20d0 (no wait on sb5, no `NOP`); CTL-RELAXED: `STS` 0x20a0; CTL-REL-GPU: `MEMBAR.ALL.GPU` 0x2070, `ERRBAR`, `STS` 0x2090. CUM-BAR: `WARPSYNC` 0x2170, `BAR.SYNC 1,0x40` 0x2180, preceded by `BRA.CONV ~URZ` 0x2120 / `CALL.REL.NOINC` 0x2150 whose wait mask (100011) includes sb5; the warp is reconverged at `BSYNC B0` 0x20e0, so the call is probably skipped, but I did not establish that, so CUM-BAR may be ordered by that call on a divergent path. B relays with `MEMBAR.ALL.GPU` 0x18d0 + `STG` 0x18f0 and, after the barrier, 0x19c0–0x19e0.
- Licenses: none. CTL-RELAXED showed no weak outcome in 5,184,000, so the zeros of CUM-REL-CTA, CUM-BAR and CTL-REL-GPU could not have been seen; nothing is rejected or made more plausible; C-nta-104's relay case stays unmeasured. The A100 clears the timeout aborts but not the calibration.

**T230 (warp-sync-participant-stale, `out-d/T230.txt`): as on B300 in every arm.**
- A100 (SMs 108; 28,991,029,248 lane-trials per arm): SHARED 0 stale, GLOBAL-CA 0, SHARED-NONE 7,247,473,727 (25.0%), GLOBAL-NONE 7,247,537,301 (25.0%), other 0. B300 (39,728,447,488): 0, 0, 9,931,722,903, 9,931,738,686.
- sm_80 SASS: the barrier arms lower differently from sm_103a: `kern<0>` (shared) `STS` 0x0270 then `CALL.REL.NOINC 0x5a0` (0x02b0, wait mask 000011, the store's operand read, not its completion) into a `WARPSYNC R9` routine (0x05a0), then `LDS` 0x02d0; a second site 0x0340 / `LDS` 0x0360; a third (end of iteration) 0x0490. `kern<1>` (global) is the same with `STG`/`LDG.E.STRONG.SM` (the `.ca` load compiled to a strong SM load; CALL at 0x0360, 0x03f0, 0x0540). The no-barrier arms (`kern<2>`, `kern<3>`) contain no `CALL`/`WARPSYNC`. Two sites, as in T101, but `WARPSYNC R` by a call rather than `WARPSYNC.COLLECTIVE`.
- On this A100, as compiled by CUDA 13.3 for sm_80, a stale participant read was not observed in 2.9e10 lane-trials per arm with the divergent `bar.warp.sync` lowering. As on B300 the null is what in-order same-SM issue predicts and the controls cannot show memory-level staleness (they give the 25% program-order race), so it makes the participant row more plausible on a second machine without testing it beyond that.

**T240 (conditional unused-read load buffering, `out-d/T240.txt`): differs from B300 in the outcome only: (1,1) was not observed in any variant, calibration included, so it is uninformative; SASS as on B300.**
- A100 (972,000 cross-SM trials per variant; same-SM 0, invalid/timeout 0 in every variant): v0 00=492,468 01=479,532 10=0 11=0; v1 492,129 / 479,871 / 0 / 0; v2 492,054 / 479,946 / 0 / 0; v3 492,563 / 479,437 / 0 / 0. B300 (1,332,000): (1,1) 9, 8, 16, 21, with invalid/timeout 0, 71, 103, 149.
- sm_80 SASS: as on B300, the unused reads and the predicate are absent; every T0 path is `LDG.E.STRONG.GPU` x then `STG.E.STRONG.GPU` y,1 (0x1030/0x1050, 0x1060/0x1070, 0x10a0/0x10b0, 0x10e0/0x10f0), no wait between. T1 is `LDG` 0x1110, `STG` 0x1120 waiting on the load (sb2). So v1–v3 are v0's code on sm_80 too (ptxas fact), and all four rows ask the hardware.
- Licenses: nothing. v0, the calibration, shows no (1,1) in 972,000, and the B300 rate (6.8e-6) scaled by the A100's lower load-buffering rate in this harness family (about 1/30, T243's calibration 5.3e-4 against 1.7e-2) predicts 0.2 events, so a zero is expected whatever the hardware does. The B300 finding that ptxas deletes the unused read stands and now holds for sm_80's ptxas; whether the machine would keep the store behind a retained read remains unmeasured.

**T243 (lb-atom-fence-cta, `out-d/T243.txt`): atom rows as on B300, but every fence row (and the spin row) is compiler-ordered on sm_80 by the atom's warp-aggregation `SHFL`; the load + fence row is live and shows the bare `MEMBAR.ALL.CTA` does not hold a load.**
- A100 (7,776,000 per variant; 54 pairs; timed out 0; pairs on one SM 0), (1,1): LB calibration 4,138; atom calibration 4,097; atom + `fence.acq_rel.cta` (question) 0; load + `fence.acq_rel.cta` 3,975; atom + `fence.acq_rel.gpu` 0; atom + 64-cycle spin 0; SB (0,0) 4,205. B300 (10,656,000): 178,195; 188,336; 0; 0; 0; 100,973; SB 194,903.
- sm_80 SASS (kernel `litmus`): the atom is warp-aggregated (`VOTEU.ANY` 0x1410, `FLO`, `@P0 ATOMG.E.ADD.STRONG.GPU` 0x1440, write sb2). Question row: `SHFL.IDX` 0x1460 waits `wait000100` (sb2, the atom), then `MEMBAR.ALL.CTA` 0x1470 (bare, no `NOP`), `STG` 0x1480. So the store follows a wait on the atom's result: compiler-ordered. Atom + `fence.acq_rel.gpu`: `ATOMG` 0x17c0, `SHFL` 0x17e0 waits, `MEMBAR.ALL.GPU`, `ERRBAR`, `CCTL.IVALL` 0x1810 (wait 111111), `STG` 0x1820: ordered. Atom + spin: `ATOMG` 0x1630, `SHFL` 0x1640 waits, spin 0x1650–0x16b0, `STG` 0x16d0: ordered (on B300 this row was live). Atom calibration: `ATOMG` 0x1520, `STG` 0x1540, then `SHFL` 0x1550 waits: the store issues first, live. LB calibration `LDG` 0x14b0 / `STG` 0x14c0 live. Load + fence.cta: `LDG` 0x1730 (sb5), `MEMBAR.ALL.CTA` 0x1750, `STG` 0x1760, no wait on sb5: live.
- On this A100, as compiled by CUDA 13.3 for sm_80, an `atom.relaxed.gpu.add` 0 load-buffers like a plain load (4,097 against 4,138), repeating B300 and rejecting a meaning that holds a relaxed RMW's read before a later relaxed store. A load followed by a bare `MEMBAR.ALL.CTA` (the sm_80 `fence.acq_rel.cta`) load-buffered at the calibration rate (3,975), repeating T124 and T258b, so the B300's zero there was ptxas's `NOP`. The question row's zero is ptxas's (the `SHFL` wait), not a hardware answer, and says nothing about an RMW behind a CTA fence; T258b (lane-dependent address, no aggregation) already answered it on the A100: atom + `fence.acq_rel.cta` 3,362 and 3,302, not held. This run adds nothing to that. Harness: the spin row's label ("a 64-cycle spin keeps the atom pending") does not hold on sm_80 for the same reason.

**T244 (relay-late-load, `out-d/T244.txt`): differs from B300 in two rows: every instance is the ordinary outcome (X = 0, final x = 2), including the Y/G reorder that B300 saw; calibrations did not fire.**
- A100 (7,776,000 instances per variant; timed out 0; pairs on one SM 0): RELAY, NO-Y, GPU-RELEASE and LB: X read o's store 0, L952 outcome 0, PTX-forbidden 0, and the histogram is `[X=0][final x=2]` 7,776,000 in all four (so (X=0, final x=1) is 0). B300 (10.6M): X read o's store 0, 0, 0, 72 (LB); (X=0, final x=1) 169 (RELAY) and 143 (GPU-RELEASE); timed out 12,498, 18,790, 0, 0.
- sm_80 SASS: p's load `LDG.E.STRONG.GPU` 0x1b90 (write sb5), first waited 0x1cc0 after the stores. RELAY: bare `MEMBAR.ALL.CTA` 0x1bf0/0x1c10 then `STG.E.STRONG.SM` 0x1c00/0x1c20 (no wait on the load, no `NOP`): hardware's. GPU-RELEASE: `MEMBAR.ALL.GPU` 0x1c50, `ERRBAR`, `STG.STRONG.GPU` 0x1c70. q: acquire poll `LDG.E.STRONG.SM` 0x1860/0x1910 with `ISETP` waiting on it; Y and G are consecutive `STG.E.STRONG.GPU` 0x1990 and 0x19a0 with no fence between, as on B300.
- Licenses: the L952 outcome was not observed in 7,776,000 and the test cannot discriminate (the LB calibration through the CTA-scope release did not fire: 0, B300 72); it does not support the uniform gate. The late-Y half did not occur either: B300 saw consecutive relaxed.gpu stores Y, G to different lines become visible out of order at 1.3e-5 to 1.6e-5 (about 100 expected here), and none was observed in 7,776,000 on this A100, a difference between the machines for this harness, not explained. A100's timeouts are 0 where B300 had 12,498 and 18,790, so the B300 timeout difference was not the A100's.

**T247 (lb-shifted-ctrl, `out-d/T247.txt`): as on B300: V0 positive, V1–V3 compiler-ordered.**
- A100 (10,800,000 per variant; 54 pairs; timed out 0; same-SM 0), (1,1): V0 947; V1 0; V2 0; V3 0. B300 (14,800,000): V0 38,412 (0.26%); V1–V3 0. A100 V0 is 8.8e-5, in line with the A100's lower rate in T028-family harnesses.
- sm_80 SASS: V0 `LDG.E.STRONG.GPU` 0x15d0 (sb5), `STG` 0x15f0, no wait: live. V1: `LDG` 0x1540, `ISETP` 0x1570 (`wait000100`, waits the load), `@P0 BRA` over the sink load 0x1590, `STG` 0x15a0; V2: `LDG` 0x1460, `ISETP` 0x1490 (waits), branch, sink load 0x14b0, sink store 0x14c0, `STG` 0x14d0; V3: `LOP3` 0x1510 (waits), `STG` 0x1520. The second role repeats at 0x1690–0x1770. The store is behind the load's wait in V1, V2 and V3 on sm_80 as on sm_103a (in V1 ptxas branches over the sink load where B300 predicated it).
- Licenses: V0 reproduces load buffering on a second machine at a lower rate. V1 and V2's zeros are ptxas's and neither confirm nor reject the positional-dependency reading; V3 is forced. Nothing is rejected.

**T249 (lb-acquire-load, `out-d/T249.txt`): S1 and S2 as on B300 (compiler-ordered); S3 differs: it fired on A100 and is a live row.**
- A100 (17,694,720 trials per shape; cross-SM pairs 54/54 in every launch; loads-differed 0), both-sides-current: S0 112,214 (0.63%); S1 0; S2 0; S3 8,099 (0.046%). One-side-current 17,259,235 / 9,905,300 / 9,673,319 / 13,884,405. B300 (24,248,320): S0 1,837; S1 0; S2 0; S3 0.
- sm_80 SASS: S0 `LDG.E.STRONG.GPU` 0x04c0, `STG` 0x0520 then `ISETP` 0x0530. S1 (`lit<1>`): `LDG.E.STRONG.SM` 0x04c0, `ISETP` 0x0520 (waits `wait000100`), `NOP`, `STG` 0x0540. S2: `LDG.E.STRONG.GPU` 0x04c0, `ISETP` 0x04f0 (waits), `CCTL.IVALL` 0x0500, `STG` 0x0590. S3: role 1 (`@P1`, P1 set from ctaid&1 at 0x0220), the relaxed role, bare `LDG` 0x04c0 / `STG` 0x0500, live; role 0 (`@!P1`), the acquire role, `LDG.E.STRONG.SM` 0x0510, `ISETP` 0x0530 (waits), `NOP`, `STG` 0x0550, ordered, matching the B300's role split. So S1, S2 and one role of S3 are compiler-ordered, as on sm_103a.
- On this A100, as compiled by CUDA 13.3 for sm_80, S1 and S2's zeros say nothing about hardware (the load completes before the store by ptxas's wait). S3 is live on the relaxed role: 8,099 of 17,694,720 had both loads current although one side is ordered, so the single relaxed load/store pair buffered across the other side's whole load-and-store. B300's zero there was not a failed control and is now a rate difference between machines. Nothing is rejected beyond a meaning that forbids both-current when only one side is relaxed; the acquire-load question itself is still unasked on hardware, on both machines. Whether sm_90a lowers the acquire loads with the same waits is answered by the H200's SASS, not this run.

**T253 (ftz-conversion-scope, `out-d/T253.txt`): as on B300 in all eight rows; the ftz and plain columns are one instruction.**
- A100: all 8 rows identical to the B300 table (narrow ftz = plain: 0010, 0001, 03ff, 8010, 8001, 83ff, 3c00, 0000; widen ftz = plain: 33800000, 35800000, 387fc000, b3800000, b5800000, b87fc000, 3f800000, 00000000), `unstable=0`, `source_rows=8/8`, `blanket_zero_rows=0/6`.
- sm_80 SASS: ptxas merged the four conversions into one `F2F.F16.F32` (0x00d0) and one `HADD2.F32` (0x00e0), no FTZ modifier; the 4,096 repetitions only compare registers (loop from 0x00f0), so the `.ftz` and plain columns are equal by construction and `unstable=0` is vacuous, as on B300.
- On this A100, as compiled by ptxas 13.3 for sm_80, `cvt.rn.ftz.f16.f32` and `cvt.ftz.f32.f16` did not flush any of the six rows: the `.ftz` modifier is dropped and the results are the plain conversions'. D256's literal procedure is rejected for ptxas-compiled code on a second target; a lowering fact plus the `F2F`/`HADD2` hardware result, not a statement about an emitted FTZ conversion (none was emitted).

## Jobs 16916676 and 16916677: a carve-out for floating choices resting on B300 alone (mma.sync numerics, 16-bit narrowing, vector tearing, admission order)

**Machines and runs.**
- k1 (job 16916676, `job-ampere-k1.sh`): `<a100-node>`, NVIDIA A100-SXM4-80GB, November 5 from 13:37:34 for 55 s. k2 (job 16916677, `job-ampere-k2.sh`): `<a100-node>`, A100 80GB PCIe, from 13:51:34 for 13 s. Driver 610.57.04 (`out-k/gpu-k1.txt`, `gpu-k2.txt`, `progress-k1.txt`, `progress-k2.txt`).
- Chosen with we from the older sweep (job 16858989, still queued) as the tests behind design leans that rested on the B300 alone and fit sm_80. `elect.sync` (T006, T037, T071), T100's cluster-shared tearing and T003's cluster admission need sm_90 and went to the H200 instead.
- Built by `build-k.sh` with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from sources byte-identical to the B300 pool (checked by md5 on Della), each binary in its own process under a kill timeout, with a one-block sanity kernel before and after; all exited `rc=0` and every sanity passed. T058's build had only an unused-function warning. Raw output `out-k/`, SASS `sass-k/`.
- The measuring session rechecked the decisive lines: T058's verdict and per-row counts, T017's V1 and V6, and the k2 admission outputs.

**What changes (the measuring session's summary).**
- **The B300's `mma.sync` numerics do not hold on the A100, while an H200 matches the B300 in every probe** (`../h200-2026-11-04/`, batch 8), so the A100 is the odd one. T058 rejects MMA-Sim's Blackwell function for sm_80 `mma.sync` (`MMA_SIM_REJECTED_FOR_MMA_SYNC`, 3,744,803 of 10,485,760 cells differ, against `MMA_SIM_MATCHES_ALL` on B300). Cancelling large products overflow when they sit in different K halves (T017 V1: 5,760 of 11,520 elements ±inf; B300 none). R2's single 25-bit truncating window over the whole instruction (`../b300-2026-11-03/README.md`, R2) is a B300 fact, not a property of `mma.sync`. A model meaning that fixes the B300's result for `mma.sync` would certify outputs the A100 does not produce. The writer's fit (two K halves, each aligned like MMA-Sim and truncated with 24 fractional bits, C in the first half, fp32 between halves) is an inference from the rows, not a measured mechanism, and should not be used as the A100's model. A fresh critic confirmed the counts and ruled out harness causes (layout checks pass on both machines, sources are byte-identical, each instruction is one `HMMA`); the B300's mma-sync-edges baseline rests on its README, since its raw output is missing.
- 16-bit narrowing (T002, T005, T057), vector tearing (T011, T035, T059) and the admission window (T001's ordinary grids, T077 admit, T256) match the B300 on this A100. T077's and T108's B300 anomalies (skew at or above C, long gaps beside foreign work) did not appear here; the B300 ran beside other groups' processes, so whether the difference is hardware or sharing is not established.

No H200 run exists for any test below. "mma-sim" means MMA-Sim's Blackwell function as the B300 harnesses implement it (aligned truncation, 25 fractional bits). One structural fact recurs across the numerics blocks, so it is stated once: every A100 row of t017, t020, t1, t1c and mma-sync-edges that I checked by hand fits one description, "the instruction's K is split into two halves (k0-7 and k8-15 for f16/bf16 `HMMA.16816`; k0-3 and k4-7 for tf32 `HMMA.1688`), each half aligns to its largest term with 24 fractional bits and truncates, C enters with the first half, and the running value passes between halves as fp32 (an overflowed half gives ±inf)". That is a fit to the rows, not a measured mechanism, and no probe here was designed to test it. A fresh critic re-derived t1, t1c, t017 and t020 under it and found them consistent; how an infinite C or the sign of an overflowing half behaves is not tested by any row. T058's 3.7M recorded cells could test the fit offline; that was not done.

**t017 (T017, mma overflow of cancelling products, `out-k/t017.txt`): same on the L227 inputs, but cancelling arrangements overflow on the A100 when the cancelling terms sit in different K halves.**
- V0, the L227 inputs (exact 1), 100 launches: A100 12,800 of 12,800 elements +0; B300 12,800 of 12,800 +0.
- V1, all 70 sign arrangements of four +2^127 and four -2^127 products (exact 1): A100 11,520 elements = 5,760 +0, 3,040 +inf, 2,720 -inf, 0 NaN; B300 11,520 of 11,520 +0.
- V2 all-positive: 128 of 128 +inf on both. V5 C = 2^127 with cancelling products: 128 of 128 0x7f000000 on both. V7 eight 2^124 products: 128 of 128 0x7f000000 on both. V3 and V4 zero inputs: all zero on both.
- V6, mixed 2^127 and 2^100 terms (exact 2^102): A100 128 of 128 0x72800000 (2^102, exact); B300 128 of 128 +0 (the 2^100 terms vanish under one 25-bit window).
- The A100's unbalanced arrangements (a half holding other than two of each sign; 34 of the 70 arrangements by count, against the observed 5,760 of 11,520, which is half; the 72 column slots wrap, so two arrangements repeat, and I did not reconcile the counts) are where it returns ±inf, with the sign of the first overflowing half; balanced ones return 0. V6 fits the 2^127 terms cancelling inside their own half.
- Licenses, on this A100 as compiled by CUDA 13.3 for sm_80: L227's overflow premise is not contradicted for the L227 inputs (V0), as on B300. B300's reading "no internal overflow when large products cancel" is contradicted as a general statement, since it fails on a second architecture for 5,760 of 11,520 V1 elements and the 2^100 survival in V6 contradicts "one window for the whole instruction". Any meaning for `mma.sync` overflow must admit a result that depends on which K slots the cancelling products occupy.

**t020 (T020, mma cancelling overflow, `out-k/t020.txt`): same controls and thresholds as B300, two of twelve cancelling rows overflow.**
- Layout checks 0/128 on both formats (B300 the same). Three reps agree in every row.
- Cancelling rows (7 bf16, 5 tf32; B300 0 in all 12): A100 0 in 10 rows; `bf16 bf16 cancel ++++ k0..3; ---- k12..15, C=1` +inf; `tf32 cancel ++ at k6,k7; -- at k0,k1, C=1` -inf. The other rows with both signs in one half (bf16 `++ at k6,k7; -- at k0,k1`, tf32 `++ at k0,k4; -- at k1,k5`) stay 0.
- Controls identical to B300: a+a +inf, -a-a -inf, h+h (2^128) +inf, a alone with C = 1 finite (0x7f400000), both large-C rows finite.
- Threshold rows: 2^128 - 2^103 and 2^128 - 2^104 both returned 0x7f7fffff (max-finite) on A100 and B300, so truncation at the top of the range agrees; RN-to-inf is rejected on both.
- Licenses (A100, CUDA 13.3, sm_80): "no partial-sum overflow when large finite products cancel" holds on B300 and fails on this A100 when the products cancel only across K halves. Truncation (not RN) at the overflow threshold has a second architecture.

**t058 (T058, `mma.sync` random vs MMA-Sim, `out-k/t058.txt`, zero-sign.cu): differs a great deal: A100 differs from MMA-Sim in 3,744,803 of 10,485,760 cells (35.7%), B300 in 0.**
- Verdict `MMA_SIM_REJECTED_FOR_MMA_SYNC` (B300 `MMA_SIM_MATCHES_ALL`). Layout checks 0/8,192 in all four tuples. `hw!=mma-sim` per 524,288 cells, A100 (B300 0 in all):
  - f32.f16: random 226,173 (43.1%); cancel 441,181 (84.1%); subnormal 225,878; wide 145,131; tiny 214,268.
  - f32.bf16: random 154,875; cancel 282,441 (53.9%); subnormal 202,472; wide 60,117 (11.5%); tiny 187,741.
  - f32.tf32: random 132,492; cancel 240,105 (45.8%); subnormal 176,907; wide 50,496 (9.6%); tiny 183,681.
  - f16.f16: random 125,565; cancel 332,837 (63.5%); subnormal 120,895; wide 112,204; tiny 129,344.
- The A100 is not the exact sum rounded to nearest either: `hw==exactRN` is 3.6% to 79.1% of cells in the f32 rows (B300 5.7% to 75.9%) and 35.4% to 78.6% in f16.f16, where B300 is 99.99% or more except the cancel row (84.5%).
- Zero sign: 29 f16.f16 `tiny` cells equal MMA-Sim up to the sign of zero (B300 38); all 8 printed cells are hw +0 (0x0000) against MMA-Sim -0 (0x8000), the B300 direction. No f32 row has one (0 of 7,864,320, as on B300), and the count is taken only among cells that otherwise match, so with 24.7% of the A100's `tiny` cells already different it does not test the f16 negative-to-zero rule.
- SASS: `HMMA.16816.F16/F32/F32.BF16` and `HMMA.1688.F32.TF32`, the same shapes as the B300 sources.
- Licenses (A100, CUDA 13.3, sm_80): MMA-Sim's Blackwell function is not this A100's `mma.sync` result function. A B300-only reading "MMA-Sim is the `mma.sync` function" has no second architecture; it is contradicted as a statement about NVIDIA GPUs in general, and survives only as a statement about the B300 (sm_103a). What both machines share is truncation (no RN, no fp32 order; see t1b), not the window width (24 bits per K half on the A100, 25 over the whole instruction on B300).

**mma-sync-edges (session/mma-sync-edges, f16 accumulators, subnormal inputs, tf32 decode, `out-k/mma-sync-edges.txt`): 10 of 14 probes as on B300 (whose raw output is missing); four differ in the width of the window and its slot dependence, not its anchoring.**
- B300's raw `out.txt` in the pool is empty (0 bytes); its README states "all 36 probes match MMA-Sim". This binary prints 28 probe rows (14 probes in two K placements, `s0` and `s1`) and 6 `cvt.rna.tf32` lines, so the B300 count of 36 cannot be reconciled with it from the files.
- A100: SUMMARY `probes=28 match_mma_sim=20`, differ #2, #7, #8, #9; layout checks 0/128 in all four forms.
- Matching rows, both placements: #0 and #1 f16 D = ±(1+2^-10) (RNE, not RZ); #3 1+2^-11+2^-26 gives 1; #4 16 x 256^2 gives +inf (0x7c00, no saturation); #5 1.5·2^-25 gives 2^-24 (subnormal result kept); #6 f16 subnormal 2^-20 x 2^15 gives 2^-5 (kept); #10 to #13 tf32 registers read as ±1, low 13 bits ignored; all six `cvt.rna.tf32.f32` outputs equal f32-bits RNA, and each reads back unchanged as an operand.
- #2 (1+2^-11+2^-25, f16 D): A100 1 (0x3c00) in both placements, MMA-Sim 1+2^-10. It equals exactRZ and seqRN, but #0 shows the final rounding is not RZ, so the 2^-25 term is lost before an RNE tie.
- #7 (f16 subnormal 2^-24 x 2^15 plus 1.5·2^-24): A100 2^-9 in both placements, MMA-Sim 2^-9+2^-24; neither the true-magnitude anchor (2^-9+1.5·2^-24) nor flushing (1.5·2^-24) was seen; the subnormal product is kept and the small term is lost.
- #8 and #9 (bf16 and tf32 subnormal): `s0` returns 2^-30+1.5·2^-51 (equal to exactRN), `s1` returns 2^-30; MMA-Sim 2^-30+2^-51. The two K placements disagree, which is the case the B300 harness's second placement exists to catch.
- With MMA-Sim's nominal-exponent anchor, a 24-bit window explains #7 (a 2^-23 grid loses 1.5·2^-24) and #8/#9 `s1` (a 2^-50 grid loses 1.5·2^-51), while `s0` differs because the small term sits in the other half. So the A100 anchors like MMA-Sim; only the width and the halves differ.
- Licenses (A100, CUDA 13.3, sm_80; the B300 side rests on its README, since its raw output is missing): the B300 results on f16 final rounding, overflow, subnormal output, subnormal input handling (kept, not flushed) and the tf32 low-bits decode (truncation) have a second architecture, and their alternatives (RZ to f16, saturation, output flush, input flush, rounded tf32) are rejected on both. B300's result for #2 and #7 to #9 does not transfer: the window is narrower (24 bits) and slot-dependent on the A100. A single-placement probe would have shown #8 as "true-magnitude anchor", so a reading fitted to B300's #7 to #9 alone is not licensed.

**t1 (src/t1_mma.cu, R2's single-term probes, `out-k/t1.txt`): differs: 24 of 30 rows are not B300's result.**
- B300 (R2) returns 1·2^-25 or 0.125·2^-25 in every K slot for the cancelling rows. A100 returns 0 in 23 rows where B300 returns 1·2^-25 or 0.125·2^-25 (f16 8, bf16 8, tf32 7 of 10 rows each), and one tf32 row returns the exact 1.5·2^-25 (`C=1, -1@k0, 1.5*2^-25@k5`). The "alone" row (1.5·2^-25) and the "no cancel" row (33554432·2^-25) are the same on both, in all three formats (6 rows).
- Placement matters on the A100: tf32 `-1@k0, 1.5·2^-25@k5` gives the exact value, tf32 `1.5·2^-25@k0, -1@k7` gives 0. The f16 and bf16 rows with k0 to k7 give 0 whichever slots are used.
- Layout checks 0/128. SASS has `HMMA.16816.F32`, `.F32.BF16` and `HMMA.1688.F32.TF32`.
- Licenses (A100, CUDA 13.3, sm_80): R2's "1·2^-25 in every K slot" is the B300's, not this A100's. The "truncates toward zero, no fp32 summation order" part of R2 has a second architecture; the 25-bit window and slot-independence do not.

**t1b (src/t1b_mma.cu, `out-k/t1b.txt`): differs in the values, as on B300 in the verdict: "OUTSIDE" the fp32-order set in 3 of 10 eps rows per format (B300 4 of 10).**
- eps = 15.99, 7.996, 3.998 (·2^-25): A100 14, 6, 2 (·2^-25) in f16, bf16 and tf32 alike, all OUTSIDE the sets {15.99 16 12}, {7.996 8 4}, {3.998 4 0}. B300 15, 7, 3, and also eps 1.999 gives 1 (OUTSIDE); A100 returns 0 there, which is in the set (not decisive).
- The A100 value is the eps truncated to a multiple of 2^-24 (14 = 2·7, 6 = 2·3, 2 = 2·1), the B300's to a multiple of 2^-25. Smaller eps rows return 0 on both. The final-rounding line, `1 + 1.75·2^-24 -> 1 (truncates)`, is identical on both for all three formats.
- Licenses (A100, CUDA 13.3, sm_80): fp32 summation orders under RN or RZ are rejected on a second architecture (9 rows outside the sets, 3 per format), and the truncating final rounding agrees. The 25-bit figure is the B300's.

**t1c (src/t1c_mma.cu, K-slot and negative-sum rows, `out-k/t1c.txt`): differs: 11 of 17 rows are not B300's result.**
- Same on both (6 rows): the negative-sum row (-33554432·2^-25) in all three formats, and `C=1, -1@k0, 2.5·2^-25@k1` (2·2^-25) in all three.
- Differ (A100 against B300's 1·2^-25 or -1·2^-25): f16 and bf16 `-1@k9, 1.5@k12`, `-1@k8, 1.5@k15`, `+1@k0, -1.5@k1`, `+1@k9, -1.5@k14` give 0 (8 rows) and tf32 `+1@k0, -1.5@k1` gives 0 (1 row); f16 and bf16 `-1@k3, 1.5·2^-25@k11` give the exact 1.5·2^-25 (2 rows, k3 and k11 in different halves).
- Layout checks 0/128.
- Licenses (A100, CUDA 13.3, sm_80): B300's slot-independence across k0-15 does not hold on this A100, where cancellation inside a half loses the small term and cancellation across halves keeps it. Truncation toward zero of negative sums agrees on both.

**t002 (T002, int16 promotion, `out-k/t002.txt`): as on B300.**
- All 12 shapes (A to L): overflow narrow = 10,485,760, promoted = 0, other = 0, controls agree 10,485,760; `SUMMARY promoted_observed=0 other_observed=0 control_failures=0`. The output (apart from the sanity lines) is byte-identical to B300's `out.txt`.
- Licenses (A100, CUDA 13.3, sm_80): the narrow reading of these shapes has a second architecture, but the limit stands: it cannot tell hardware without a promoted path from ptxas masking.

**t005 (T005, add.u16 then shr.u16, `out-k/t005.txt`): as on B300.**
- 8 cases (6 where narrow and promoted differ, 2 controls): `raw_differs_from_narrow=0 control_mismatches=0 outside_two_readings=0`; output byte-identical to B300's.
- Licenses (A100, CUDA 13.3, sm_80): the same as t002; it adds nothing beyond it.

**t057 (T057, int16 pressure chains, `out-k/t057.txt`): as on B300.**
- Unrolled and runtime-loop variants: 25,165,824 chains each, 437,687,131 and 437,696,624 overflowing 16-bit steps; every consumer (`shr.u16`, `setp.lt.s16`, `cvt.u32.u16`, `cvt.s32.s16`, `div.u16`, `rem.s16`, `min.s16`, `mul.hi.u16`) 0 mismatches against the narrow value. The output is byte-identical to B300's, including the failed variety check (1 distinct final `a` of 65,536, 25,165,824 of 25,165,824 at 0), so the B300 caveat applies unchanged.
- SASS, whole file: 2,128 `LOP3.LUT … 0xffff, RZ, 0xc0` masks (B300 2,128), 606 `PRMT … 0x7710` (602), 312 `PRMT … 0x9910` (240), 532 `STL` (532).
- Licenses (A100, CUDA 13.3, sm_80): the narrow reading under pressure; the explicit masks and extensions are ptxas's, so this is a ptxas fact on a second target, not a hardware one.

**t011 (T011, `v2.u32` tearing, global, `out-k/t011.txt`): as on B300, 0 torn.**
- 108 SMs, 27 writer blocks, three layouts (32 adjacent, 32 one per line, 4,096 adjacent), `timeouts=0`. `st/ld.relaxed.gpu.global.v2.u32`: 0 torn in 3.66e9 reads that saw 3.35e9 value changes (B300: 0 in 2.94e10, 7.02e9 changes).
- Controls tore in every layout. Two `u32` stores read as one `v2` load: 480 / 6,655,370,722 / 609,680 (adjacent / per line / 4,096; B300 1,280 up to 4.9e10). One `v2` store read as two `u32` loads: 6,212,048 / 1,540,423,886 / 19,275,072 (B300 6.1e6 up to 1.9e9).
- SASS: `STG.E.64.STRONG.GPU` and `LDG.E.64.STRONG.GPU`, a single 64-bit access.
- Licenses (A100, CUDA 13.3, sm_80): an aligned 8-byte relaxed gpu-scope global `v2.u32` access behaves as one access on a second architecture (0 torn against controls that tear). A zero is "not observed"; the controls tore at 480 up to 6.7e9, so the harness could see tearing. Shared memory, `v4`, other scopes and weak accesses are not covered.

**t035 (T035, generic `v2.u32` tearing, `out-k/t035.txt`): as on B300, 0 torn.**
- Generic `st/ld.relaxed.gpu.v2.u32`: 0 torn in 3.67e9 reads, 3.37e9 value changes (B300 0 in 7.21e10, 3.05e10). Controls: two generic `u32` stores read as `v2`: 597,600 / 6,516,101,848 / 305,616; `v2` store read as two loads: 5,885,088 / 1,467,250,206 / 17,931,952 (B300 up to 7.05e10 and 1.07e10).
- SASS: generic `ST.E.64.STRONG.GPU` and `LD.E.64.STRONG.GPU`, as on B300.
- Licenses (A100, CUDA 13.3, sm_80): with t011, the `v2.u32` single-access reading holds whether addressed globally or generically, on a second architecture, for the instructions ptxas emitted.

**t059 (T059, 16-byte tearing, `out-k/t059.txt`): as on B300, 0 torn in the question modes.**
- Torn counts (adjacent / one per line / 4,096): mode 0 `v4.u32` 0 / 0 / 0; mode 1 `v2.u64` global 0 / 0 / 0; mode 2 `v2.u64` generic 0 / 0 / 0; mode 5 `b128` 0 / 0 / 0, in 2.55e9 to 2.62e9 reads each (B300 about 4.5e10).
- Controls: mode 3 two `v2.u32` stores read as `v4` 6,896 / 4,408,467,480 / 943,344 (B300 18,368 / 4.98e10 / 2,744); mode 4 `v4` store read as two `v2.u32` loads 4,092,744 / 1,068,826,003 / 21,905,216 (B300 7.72e6 / 3.71e9 / 1.21e7). Readers saw 1.4e9 to 4.7e9 value changes per mode, no timeouts.
- The A100's writers completed the nominal 276,480,000 stores in every row; B300's one-per-line rows reached 48 to 80% of nominal.
- SASS: modes 0, 1, 5 `STG.E.128.STRONG.GPU` and `LDG.E.128.STRONG.GPU`; mode 2 generic `ST.E.128` and `LD.E.128`; control halves `.64`. As on B300, modes 0, 1 and 5 are one instruction, so one observation.
- Licenses (A100, CUDA 13.3, sm_80): an aligned strong 16-byte global access did not tear on a second architecture, as `v4.u32`, `v2.u64` (global or generic) or `.b128`. A zero is "not observed", weighed against controls that tore in every layout. Shared memory, weak accesses and other scopes remain untested.

**t001 (T001, admission order, `out-k/t001.txt`): as on B300 for the shapes that ran; both cluster rows skipped on sm_80.**
- A100 80GB PCIe, 108 SMs, 1 CTA per SM at 165,888 B dynamic shared memory. 1D CTAs: units 432 (cap 108), first wave in [108,108], 1,635 rounds, 1,635 match; 2D (16 x n): 432 units, 1,635 of 1,635; 3D (8 x 4 x n): 448 units, 1,695 of 1,695. No extra, missing or partial rounds, no timeouts. B300 for the same shapes: 2,254, 2,254, 2,313 rounds, all matched.
- Skipped on sm_80: `1D clusters of 2` and `1D clusters of 4` ("cluster occupancy 0 (a kernel launch error has occurred due to cluster misconfiguration)"); B300 ran 1,125 and 500 rounds there. The skip is the source's runtime check, not a build fallback.
- `rounds_with_out_of_order_start=0 non_prefix_first_waves=0`.
- Licenses (A100, CUDA 13.3, sm_80): in-order, slot-filling admission for ordinary 1D, 2D and 3D grids on an idle device has a second architecture (4,965 staged rounds, 0 out of window). Clusters have none. PTX does not promise the order.

**t077 (T077, admission skew bound, `out-k/t077.txt`): differs from B300 in V0: skew < C held on every variant on the A100.**
- Skew from a ticket counter, max skew (C = 108 on A100, 148 on B300): V0 106 (B300 **163**, violated); V1 106 (147); V2 55 (76); V3 (4/SM, C = 432) 218 (303); V4 10 (147). Every A100 variant prints `skew<C=held` and the summary reads "bounded-skew reading not contradicted"; B300's V0 read "REJECTED". `strict_order=violated` appears in every variant on both machines, as ticket arrival order.
- A100 mean per-trial max skew in V0 is exactly 106.00 over 40 trials and in V1 106.00 over 60; B300's V0 mean was 131.45, with a max above C.
- Licenses (A100, CUDA 13.3, sm_80): the B300's V0 breach of the bound (163 against 148) was not reproduced; the A100's V0 is below C by 2. A bounded-skew reading therefore has a second architecture for T077's kernel shape, and the B300-only counterexample stays a B300 observation, neither generalised nor contradicted. The A100's skew is exactly 106 in every V0 trial (ticket skew exactly 107 in every diag and admit trial), which looks structural rather than a margin. The B300 ran beside 24 foreign GPU processes and the A100's process list was not recorded, so the difference may be sharing, not hardware; the SASS was not compared.

**t077_admit (T077's `admit.cu`, clock-free admission check, `out-k/t077_admit.txt`): as on B300.**
- 1 CTA per SM at spins of 0, 2,000, 4,000, 10,000 and 20,000 cycles (C = 108, grid 864) and 4 CTAs per SM at 0 and 4,000 cycles (C = 432, grid 3,456), 40 trials each: `d_i < i+1-C` violated 0 times, minimum slack 0 in all seven rows; `d_i < i-2C+2` violated 0 times, minimum slack 107 (1 per SM) and 431 (4 per SM). Max ticket skew 107 and 413. B300: 0, 0, slack 147 and 591, skew 147 and 591.
- Licenses (A100, CUDA 13.3, sm_80): prefix-in-order admission as a necessary condition holds in every CTA on a second architecture, and the weaker bound holds with slack C - 1. As on B300, the check supports in-order admission and does not prove it.

**t077_diag (T077's `diag.cu`, V0 timestamp diagnostic, `out-k/t077_diag.txt`): differs: no ticket skew reached C, and the timestamps are too coarse to repeat B300's comparison.**
- 40 trials: max ticket skew 107 (B300 183) with 0 CTAs at or above C = 108 (B300 36); max start-order skew 106 (B300 147), 0 at or above C (0 on B300). Ticket atomic latency mean 33 ns, max 1,024 ns.
- Printed trials show every start stamp as `+0 ns` and the atomic as `0 ns`, and the largest latency is 1,024 ns, which suggests `%globaltimer` advances in steps of about 1 µs on this A100. B300's 0.7 µs offset between CTA 34 and CTA 217 could not be resolved here, so the diagnostic cannot say whether the ticket order and the start order disagree at that scale.
- Licenses (A100, CUDA 13.3, sm_80): the A100's two skew measures both stay below C, so the B300's disagreement between them (ticket 183, start 147) is not seen. It gives no evidence on whether B300's gap came from timer offsets across SMs or a late atomic.

**t108 (T108, admission order beside foreign work, `out-k/t108.txt`): differs: no gap over 300 µs beside foreign work on the A100; cluster variants skipped.**
- 108 SMs; chain 1 or 2 per SM, foreign 1 or 2. "note: cluster variants skipped" (max 2-CTA clusters 0), so the B300's cluster2 rows were not run.
- Controls: over-capacity wait-up timeouts 108 (capacity 108; B300 148 of 148); delayed-start 120 gaps over 300 µs (every 16th CTA delayed over 3 reps of 648 CTAs predicts 120; B300 166 of about 166), max gap 1,000.4 µs.
- Rows, gaps over 300 µs (B300 in brackets): 1d-idle 0 (0); 1d-foreign 0 (**6**, max 1,454.9 µs), with 16,200 chain CTAs beside 113,000 foreign CTAs in 25 of 25 reps; 2d-idle 0 (0); 2d-foreign 0 (**7**, 2,628.3 µs), 16,200 and 113,000; twoPerSM-idle 0 (0); twoPerSM-foreign 0 (0 in T108, 2 in T108b), 32,400 chain beside 221,000 foreign. Timeouts 0 everywhere; the largest gap on any line was 1.0 µs, the timer step.
- Licenses (A100, CUDA 13.3, sm_80): the B300's index-order inversions beside foreign grids (in 1D and 2D grids) were not observed in 50 foreign repetitions on the A100's 1D and 2D lines (0 gaps in 25 each) with the detector shown working by the delayed-start control. A zero is "not observed", with the rate on B300 itself 6 to 7 per 25 repetitions, so it does not show the A100 is immune. It gives no second architecture for the B300's inversions, and no contradiction of them. Clusters are untested on sm_80.

**t108b (T108's `test-b.cu`, pause detector, `out-k/t108b.txt`): differs as t108: 0 long gaps, so there is no pause to explain.**
- Same device and note ("cluster variants skipped"). Rows (B300 in brackets): ctl-delayed-start 120 gaps over 300 µs, 0 with a timer step over 50 µs, largest step 1.0 µs (165); 1d-foreign 0 gaps, largest step 0.0 µs (0); 2d-foreign 0 (0); twoPerSM-foreign 0, 32,400 chain CTAs beside 221,000 foreign (2 gaps, 1,473.5 µs). Timeouts 0. The B300's cluster-2 row (6 gaps, 3,314.7 µs) was not run.
- Licenses (A100, CUDA 13.3, sm_80): as t108. The pause detector had nothing to test, since no long gap occurred. The A100's other-process list was not recorded, unlike B300's 24 foreign users.

**t256 (T256, admission window by flat index, `out-k/t256.txt`): as on B300, no violation observed.**
- 108 SMs, 84,224 B shared memory per CTA, occupancy 1, bound B = 108. Six grids of 432 CTAs (4 x B): 432x1, 1x432, 7x62, 31x14, 8x8x7, 16x4x7, 20 trials each; every row valid = 20, timeout = 0, violating_trials = 0, max id 107, `first_bad_id=0`. Total valid = 120, timeout = 0, `NO_VIOLATION_OBSERVED` (B300: valid = 120, timeout = 0, max id 147, bound 148).
- Licenses (A100, CUDA 13.3, sm_80): the first-wave set {0..107} over 1D, 2D and 3D grids has a second architecture, so D253's flat window is not B300-only for these shapes. As on B300, it shows the set of first-wave ids, not their order, and says nothing about foreign work.

Index lines:

## Job 16919116: T263 (tf32 subnormal-accumulator floor)

**Machine and run.** Della `<a100-node>`, NVIDIA A100 80GB PCIe (sm_80), driver 610.57.04. Job 16919116 ran on November 5 for 2 s (`job-ampere-l.sh`). It was built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`, no messages) from the proposal unchanged (`../b300-2026-11-03/T263/test.cu`). It ran as one process under a 120 s kill, with a sanity kernel before and after (both passed, `rc=0`). Raw output `out/T263.txt`, SASS `sass/T263.sass` (`HMMA.1688.F32.TF32` at 0x0190 and 0x0590, A and C from kernel parameters).

**Results** (4,194,304 components per row, deterministic):
- Rows 0 and 1 (C = bits 2, bits 4; eight tf32 products of 2^-152): C returned in every component (`floor` 4,194,304 each), as on B300.
- Row 2 (C = 0, the same products): **0 in every component** (`zero` 4,194,304), where B300 returned bits 1 (one subnormal unit, 2^-149) and every candidate the proposal listed predicted bits 1.
- Row 3 (zero products, C = bits 2): C returned, as on B300.

**Licenses.** On this A100, as compiled by CUDA 13.3 for sm_80:
- A subnormal C survived eight tf32 products of 2^-152 unchanged, so D278's normalized relation (C + 1 unit) is excluded on a second architecture, as on B300.
- But the same products with C = 0 vanished entirely, which none of the listed readings predicts, and which B300 did not do. T212's bf16 control row on this A100 is the same kind of loss (C = 0 gave `0x1` where B300 and the H200 gave `0x2`). So on sm_80 the products are dropped even with no C to anchor against, and the B300's floor reading does not describe the A100. A mechanism is not established here (the carve-out section's two-halves fit is an untested inference, and these rows were not designed to test it).

**Limits.** One run, one input pattern per row. The SASS claims were checked by the measuring session.

## Jobs 16932237 and 16933864: T269 (cross-lane store into `ldmatrix`) and T273 (load buffering past a branch around a weak store)

**Machines and runs.** T269: `<a100-node>`, A100-SXM4-80GB, job 16932237 (`job-ampere-m.sh`), November 5 from 17:58:29 for 4 s. T273: `<a100-node>`, A100-SXM4-40GB, job 16933864 (`job-ampere-n.sh`), from 18:38:45 for 8 s. Driver 610.57.04. Both were built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from the proposals unchanged (`../b300-2026-11-03/T269/test.cu`, `T273/test.cu`), each as one process under a kill timeout (60 s and 150 s), between sanity kernels (all passed, `rc=0`). Raw output is in `out/T269.txt` and `out/T273.txt`, SASS in `sass/T269.sass` and `sass/T273.sass`.

**T269.** 0 stale and 0 other in every mode and repetition:
- mode 0 (lane 31's stores, then the warp's `ldmatrix`, no source sync): 11,059,200,000 lane checks per repetition;
- mode 1 (same-thread control): 345,600,000;
- mode 2 (`__syncwarp`): 11,059,200,000.

As on B300, ptxas puts a `WARPSYNC` between lane 31's last store and the `LDSM` in mode 0 (0x0800 `STS.128`, 0x0810 `WARPSYNC`, 0x0820 `LDSM`; the pair at 0x0380/0x03a0 is mode 1's). The zero is compiler-ordered (the B300 record's classification), not a cross-lane ordering guarantee.

**T273.** (1,1) of 4,320,000 per arm:
- calibration 2,091;
- branch around one weak store 1,929;
- T182's predicated reference 1,995;
- branch around four weak stores 1,958;
- value-dependent control 0.

No timeouts, no pair on one SM. On sm_80, as on sm_103a, ptxas if-converts both branch arms and issues the independent `STG.E.STRONG.GPU [y]` before the `ISETP` that waits on the load (`LDG` 0x1460, `STG` 0x1470, `ISETP` 0x1480; the four-store arm at 0x1530–0x1590). So D285's step-ordinal residual identity is rejected for compiled code on this A100 too, at the calibration rate.

**Limits.** One run each. The SASS claims were checked by the measuring session.

## Job 16945481: T284 (load buffering past a division by the loaded value)

**Machine and run.** `<a100-node>`, A100 80GB PCIe (108 SMs, 54 cross-SM pairs), driver 610.57.04, job 16945481 (`job-ampere-o.sh`), November 5 from 22:10:46 for 7 s. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from the proposal unchanged (`../b300-2026-11-03/T284/test.cu`), as one process under a 120 s kill, between sanity kernels (both passed, `rc=0`). Raw output is in `out/T284.txt`, SASS in `sass/T284.sass`.

**SASS (arms after the `BRXU` at 0x1450).** On sm_80 every division arm puts the independent `STG.E.STRONG.GPU [y]` right after the `LDG`, with no wait:
- calibration `LDG` 0x1460, `STG` 0x1470;
- dead division `LDG` 0x14a0, `STG` 0x14b0 (division deleted);
- division by r+2 `LDG` 0x1530, `STG` 0x1540, `I2F.U32.RP` 0x1560;
- live division by r `LDG` 0x1700, `STG` 0x1710, then the `I2F.U32.RP` of r waiting on the load at 0x1720. Unlike sm_103a, where this arm is compiler-ordered, it is live here.
- The negative control's `LOP3` waits on the load before its `STG` (0x16b0–0x16e0).

| arm | (0,0) | (0,1) | (1,0) | (1,1) | timed out |
|---|---|---|---|---|---|
| calibration | 20,933 | 2,147,453 | 2,149,652 | **1,962** | 0 |
| dead division | 21,077 | 2,148,877 | 2,148,042 | **2,004** | 0 |
| live division by r | 20,839 | 2,149,672 | 2,147,517 | **1,972** | 0 |
| live division by r+2 | 20,798 | 2,149,608 | 2,147,619 | **1,975** | 0 |
| negative control `r|1` | 2,907,733 | 706,660 | 705,607 | **0** | 0 |

Out of 4,320,000 per arm; no pair was placed on one SM.

**Licenses.** On this A100, as compiled by CUDA 13.3 for sm_80:
- (1,1) occurred at the calibration's rate behind all three divisions, including the live division by the loaded value itself, whose quotient is stored after the store to y.
- The rejection of D297's division-fault support rests on the division by r+2, as on the B300 (see `../b300-2026-11-03/T284/README.md`). That arm never divides by zero, yet D297 puts the load in the store's support. So D297 is rejected for compiled code on a second architecture.
- The x and y words start at 0, so the dead and live-by-r arms reach a division by zero, which D297 makes Bad; their (1,1) shows only that the compiled code load-buffers. On sm_80 that includes the live division by r, which on the B300 was ptxas-ordered.

**Limits.** One run. The SASS claims were checked by the measuring session.

## Job 16947213: T288 (bar.arrive does not wait) and T289 (load buffering past a division by r+1)

**Machine and run.** `<a100-node>`, A100-SXM4-80GB (108 SMs), driver 610.57.04, job 16947213 (`job-ampere-p.sh`, gputest), November 5 from 22:51:07 for 10 s. Both were built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from the proposals unchanged (`../b300-2026-11-03/T288/test.cu`, `T289/test.cu`), each as one process under a 120 s kill, between sanity kernels (all passed, `rc=0`). Raw output is in `out/T288.txt` and `out/T289.txt`, SASS in `sass/T288.sass` and `sass/T289.sass`.

**T288.** `BAR.ARV 0x1, 0x40` (0x0270), then `LDS` (0x0280) with no wait, then `BAR.SYNC 0x2, 0x40`; B's `STS` (0x0220) precedes its `BAR.SYNC 0x1` and `0x2`. Of 65,536,000 trials per setting:
- delay 0: r = 0 in 65,529,920, r = 1 in 6,080;
- delay 200: r = 0 in 65,534,912, r = 1 in 1,088;
- delay 2,000: r = 0 in 65,535,872, r = 1 in 128.

So on sm_80 too, the arriving thread read the old value in nearly every trial, and D298's `roundSync` (which forces r = 1) is rejected on a second architecture. Unlike on the B300, B's store sometimes landed first, and less often as its delay grew, as a timing race would.

**T289.** On sm_80 every division arm's store follows the load with no wait:
- calibration `LDG`/`STG` 0x1650/0x1670;
- dead division 0x1610/0x1620 (division deleted);
- live division `LDG` 0x1440, `STG` 0x1450, then `IADD3` waiting on the load at 0x1460.
- The negative control's `LOP3` waits before its `STG` (0x15c0–0x15f0).

(1,1) of 4,320,000 per arm:
- calibration 1,842;
- dead division 1,953;
- live division 1,947;
- negative control 0.

No timeouts, and no pair was placed on one SM. Since r + 1 is never 0, both division programs are Safe under D298, which excludes (1,1). So D298 is rejected for compiled code on this A100 too, including for a division whose quotient is used, which on the B300 was ptxas-ordered.

**Limits.** One run each. The SASS claims were checked by the measuring session.

## Job 16948190: T290 (store buffering past `fence.sc.cta`) and T291 (load buffering with a branch shifting step indices)

**Machine and run.** `<a100-node>`, A100-SXM4-80GB (108 SMs), driver 610.57.04, job 16948190 (`job-ampere-q.sh`, gputest), November 5 from 23:06:08 for 4 s. Both were built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from the proposals unchanged (`../b300-2026-11-03/T290/test.cu`, `T291/test.cu`), each as one process under a 120 s kill, between sanity kernels (all passed, `rc=0`). Raw output is in `out/T290.txt` and `out/T291.txt`, SASS in `sass/T290.sass` and `sass/T291.sass`.

**T290.** Mode 1 is `STG` (0x01d0), `MEMBAR.SC.CTA` (0x0210), `LDG` (0x0220). Mode 2 is `MEMBAR.SC.GPU`, `ERRBAR`, `CCTL.IVALL` (0x0210–0x0230), then `LDG`. Both-zero out of 786,432 pairs:

| mode | pairs | different SM | both zero (all on different SMs) |
|---|---|---|---|
| 0 no fence | 786,432 | 783,762 | **11,803** |
| 1 `fence.sc.cta` | 786,432 | 783,810 | **10,775** |
| 2 `fence.sc.gpu` | 786,432 | 783,873 | 0 |

So on sm_80 too, a CTA-scoped SC fence did not forbid store buffering between CTAs on different SMs, at close to the no-fence rate. D304's scope-blind SC-fence order is rejected on a second architecture, and PTX's scope-sensitive reading matches.

**T291.** In 409,600 trials per variant, (r0s0, r0s1, r1s0, r1s1):
- A: 384,210, 25,390, 0, 0;
- B: 389,906, 19,694, 0, 0;
- C (calibration): 384,894, 24,706, 0, 0.

No `other` outcomes. About 92,000 pairs per variant ran on one SM. Here the pairs did overlap (T1 saw T0's store in about 6% of trials), but the calibration never gave r = s = 1. So the run is uninformative about D302, as on the B300 (see `../b300-2026-11-03/T291/README.md` for why the shape leaves little window). B is compiler-ordered on sm_80 (`ISETP` 0x0360 waits on the load of x before the `STG [y]` at 0x0370).

**Limits.** One run each. The SASS claims were checked by the measuring session.

## Jobs 16956514 and 16957415: T297 (load buffering past loop arms) and T298 (subnormal FP16 C in `mma.sync`)

**Machine and runs.** `<a100-node>`, A100-SXM4-80GB (108 SMs), driver 610.57.04: T297 in job 16956514 (`job-ampere-r.sh`, gputest), November 6 from 02:03:55 for 8 s; T298 in job 16957415 (`job-ampere-s.sh`), from 02:04:28 for 3 s. Both were built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from the proposals unchanged (`../b300-2026-11-03/T297/test.cu`, `T298/test.cu`), each as one process under a 120 s kill, between sanity kernels (all passed, `rc=0`). Raw output is in `out/T297.txt` and `out/T298.txt`, SASS in `sass/T297.sass` and `sass/T298.sass`.

**T297.** The sm_80 shapes match sm_103a: the branch around the counted loop is unrolled and if-converted with the independent `STG` first (`LDG` 0x1460, `STG` 0x1470); the independent loop is live (`STG` 0x1990); the trip-count loop is compiler-ordered (`LOP3` waits on the load at 0x1590, then the loop and the `STG` at 0x1670). (1,1) of 4,320,000 per arm:
- calibration 1,933;
- branch around a constant-trip loop 1,972;
- independent runtime-bound loop 1,257;
- loop with trip count (r&3)+1 0 (compiler-ordered);
- negative control 0.

No timeouts, and no pair was placed on one SM. As on the B300, a loop that ptxas flattens under a branch on the loaded value does not hold the later store, and neither does a surviving loop that does not read the load.

**T298.** One `HMMA.16816.F16` (0x0250). In all 16,384 cells per variant:
- C + H: 0x01fe;
- C + H + 2^-40: 0x01fe;
- C − H − 2^-40: 0x01fe;
- normal C 2^-14 + H + 2^-40: 0x0400;
- zero C, H + 2^-40: 0x0001.

`controls_ok=1`. These are exactly the B300's values. So for FP16 C and D in c47's form, the A100 also drops the residual when a subnormal C is present, as format-floor anchoring predicts (given a window of F ≥ 24; see `../b300-2026-11-03/T298/README.md`). Unlike T263's F32-C zero-C control, the zero-C row here agrees with the B300.

**Limits.** One run each. The SASS claims were checked by the measuring session.

## Job 16962114: T302 (dependent shared loads by control and address)

**Machine and run.** `<a100-node>`, A100-SXM4-80GB (108 SMs), driver 610.57.04, job 16962114 (`job-ampere-t.sh`, gputest), November 6 from 03:39:19 for 3 s. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from the proposal unchanged (`../b300-2026-11-03/T302/test.cu`), as one process under a 120 s kill, between sanity kernels (both passed, `rc=0`). Raw output is in `out/T302.txt`, SASS in `sass/T302.sass`.

**SASS.** Warp 2 keeps program order in every variant:
- A: `LDS` y (0x0380), `ISETP` waiting (0x03b0), `@!P1 LDS` x (0x03c0);
- B: the address selected after the comparison, then `LDS [R6]` (0x03d0);
- C: `LDS` y (0x0380), then `LDS` x (0x03a0).

**Result.** 0 weak outcomes in every repetition of every variant, of 2,160,000 trials per repetition (10,800,000 per variant), with r1 = r2 = 1 in 466,869 trials in every repetition and variant. So, as on the B300, ptxas keeps dependent shared loads behind their guard or address on sm_80, and the zeros do not separate meanings in hardware.

**Limits.** One run. The SASS claims were checked by the measuring session.

## Job 16968853: T334 (cumulativity through a `.cta` hop, delay-matched)

**Machine and run.** `<a100-node>`, A100-SXM4-80GB (108 SMs, 54 pairs), driver 610.57.04, job 16968853 (`job-ampere-u.sh`, gputest), November 6 from 07:28:44 for 48 s. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from the proposal unchanged (`../b300-2026-11-03/T334/test.cu`), as one process under a 150 s kill, between sanity kernels (both passed, `rc=0`). Raw output is in `out/T334.txt`, SASS in `sass/T334.sass`. `sass/T334b.sass` is the SASS of the unrun stress variant (`../b300-2026-11-03/T334/test-b.cu`).

**SASS.** Writer warp 0 issues eight scratch `STG.E.STRONG.GPU` and the x `STG` (0x0cc0), then `BAR.SYNC 0x1, 0x40`. In the fence arm, warp 1 runs `BAR.SYNC 0x1` (0x0a10), then the clock read, `MEMBAR.ALL.GPU` (0x0a60), `ERRBAR` and `CCTL.IVALL` waiting on all scoreboards (0x0a80), the clock read, and then the y `STG` (0x0b10). The observer's `LDG.E.STRONG.GPU` y is followed by an `ISETP` waiting on it (0x0610), then `CCTL.IVALL` and the predicated x `STG` (0x0640).

**Result.** The fence latency was p50 423, p99 550 and max 1,102 cycles. There were 1,162 launches per arm, 250,992,000 instances per arm, and no same-SM pair. Weak (1,1) outcomes were 0 in every arm, the calibration A0 included. The (1,2) counts were:
- A0: 158,209,380;
- A1 fence: 113,259,236;
- D1 (423 cycles): 109,855,820;
- D2 (550): 93,828,207;
- D3 (1,100): 42,300,523.

So, as on the B300 (0 of 231,472,000 calibration instances), the calibration never fired, and the run is uninformative about cumulativity. T161, which differs in layout (separate x and y arrays), stress warps and delays, did fire on the B300 and H200, but T161 was never run on the A100. The p50 spin delayed y's visibility slightly more than the fence (A1's (1,2) count is 3.1% above D1's). See `../b300-2026-11-03/T334/README.md`.

**Limits.** One run. The SASS claims were checked by the measuring session.

## Job 16969893: T337 (query, then acquire fence, then a shared load; rows 0–1)

**Machine and run.** `<a100-node>`, A100-SXM4-80GB (108 SMs), driver 610.57.04, job 16969893 (`job-ampere-v.sh`, gputest), November 6 from 08:01:10 for 3 s. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from the proposal unchanged (`../b300-2026-11-03/T337/test.cu`), as one process under a 150 s kill, between sanity kernels (both passed, `rc=0`). Raw output is in `out/T337.txt`, SASS in `sass/T337.sass`. Rows 2–4 need sm_90 and are compiled out.

**SASS.** The producer stores x (`STS` 0x0520), runs `MEMBAR.ALL.CTA` (0x0530, the release arrive's), then `ATOMS.ARRIVE.64` (0x0540). The reader's `test_wait` is a software `LDS` of the barrier word (0x05f0), then a `NOP`. Row 0 then loads x (`LDS` 0x0610) with no wait on the barrier `LDS`. Row 1 runs `MEMBAR.ALL.CTA` (0x0610, the lowering of `fence.acq_rel.cta`; sm_80 has no `fence.acquire`) and then loads x (0x0620), again with no wait on the barrier `LDS`. Both rows are hardware-decided.

**Result.** Each row ran 1,769,472 trials. Row 0 (calibration: query, then load): 0 stale of 595,100 true queries. Row 1 (query, `fence.acq_rel.cta`, then load): 0 stale of 592,608. The calibration never fired, so row 1's zero is uncalibrated and says nothing about the fence, as the proposal anticipated. As before on this machine, no same-SM shared-memory weak outcome has been seen. See `../b300-2026-11-03/T337/README.md`.

**Limits.** One run. The SASS claims were checked by the measuring session.

## Job 16979731: T360 (signed division and remainder with negative operands)

**Machine and run.** `<a100-node>`, A100 80GB PCIe (sm_80), driver 610.57.04, job 16979731 (`job-ampere-w.sh`, gputest), November 6 from 11:19:56 for 5 s. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from the proposal unchanged (`../b300-2026-11-03/T360/test.cu`), as one process under a 150 s kill, between sanity kernels (both passed, `rc=0`). Raw output is in `out/T360.txt`, SASS in `sass/T360.sass` (software division sequences: `I2F`, `MUFU.RCP`, `IMAD.HI`).

**Result.** Exactly the B300's. Over 8,192 cases, the 32-bit pairs were 4,335 both / 3,857 truncation only / 0 floor only / 0 other, and the 64-bit pairs 4,235 / 3,957 / 0 / 0. MIN / −1 gave MIN rem 0 at both widths. Signed division and remainder truncate toward zero as compiled on this A100. See `../b300-2026-11-03/T360/README.md`.

**Limits.** One run. This is a PCIe A100, not the SXM4 parts used in earlier jobs.

## Job 16989370: T381b (a `.cta` acquire-class fence between a load and a later `cp.async`, through a cross-SM release chain)

**Machine and run.** `<a100-node>`, A100-SXM4-80GB (sm_80), driver 610.57.04, job 16989370 (`job-ampere-x.sh`), November 6 from 13:53:30 for 6 s. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/T381/test-b.cu`, which replaces `fence.acquire.cta` (rejected below sm_90) by `fence.acq_rel.cta`, so arm 1 is arm 2 here. It ran as one process under a 150 s kill, between sanity kernels (both passed, `rc=0`). Raw output is in `out/T381b.txt`, SASS in `sass/T381b.sass`.

**Result.** Every arm, in all three repetitions, gave 0 weak outcomes in 524,288 trials, the calibration (no fence) included. In arms 1–2 the load stays pending across a bare `MEMBAR.ALL.CTA` into the `LDGSTS`, so they are hardware-decided, but without a firing calibration their zeros decide nothing. In arm 0 ptxas issued the load after the copy, and it still never returned T2's overwrite. See `../b300-2026-11-03/T381/README.md`.

**Limits.** One run. The SASS claims were checked by the measuring session.


## Job 17014912: T396 and T396b (a CTA's start read or RMW of a counter against fire-and-forget `red`s of CTAs the admission window says had retired)

**Machine and run.** `<a100-node>`, A100-SXM4-80GB (sm_80), driver 610.57.04, job 17014912 (`job-ampere-y.sh`), November 6 from 21:14:05 for 2 s. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/T396/test.cu` (the proposal, unchanged) and `test-b.cu` (adding window controls and a shortfall histogram), each as one process under a 150 s kill, between sanity kernels (all passed, `rc=0`). Raw output is in `out/T396.txt` and `out/T396b.txt`, SASS in `sass/T396.sass` and `sass/T396b.sass` (as on B300 without `CGAERRBAR`; the exit `RED.E.ADD.STRONG.GPU` follows the exit fence with no wait).

**Result.** With C = 108 × 32 = 3,456, of 483,840 starts per row: `ld.acquire.gpu` 75,092, 50,767 and 76,984 below the window (largest shortfall 929); `atom.relaxed.gpu.add 0` 4,052, 4,368 and 4,232 (497); `atom.acq_rel.gpu.add 0` 54, 54 and 56 (83). With the exit bump performed before exit (a consumed `atom`, after a load or a relaxed RMW) or held by `fence.acq_rel.gpu` after the `red`, 0 in each row. As on B300: an RMW at a CTA's start can miss `red`s of CTAs that retired before it started; the controls are separate launches with unreported slack, and the misses' sizes (hundreds) rule out a window failure, as B300's same-launch witness (T396c) shows. See `../b300-2026-11-03/T396/README.md`.

**Limits.** One run per row (two for T396's load and T396b's RMW rows). One counter, so all bumps contend for one line.

## Job 17015592: T396c (T396 with a same-launch window witness)

**Machine and run.** `<a100-node>`, A100-SXM4-80GB (sm_80), driver 610.57.04, job 17015592 (`job-ampere-z.sh`), November 6 from 21:39:58 for 2 s. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/T396/test-c.cu`, one process under a 150 s kill, between sanity kernels (both passed, `rc=0`). Raw output in `out/T396c.txt`, SASS in `sass/T396c.sass`.

**Result.** With C = 3,456, of 483,840 starts per row, the `red` counter fell below the window in 183,236 load starts (largest shortfall 1,168), 156,901 and 156,792 relaxed-RMW starts (418, 459) and 20,198 `acq_rel` starts (330), and in every one of them the same start's read of the counter bumped by a consumed `atom` before each `red` was at or above the window (none below in 1.94M starts; slack 0 in 11 starts). As on B300: `red`s in flight after their CTA retired, with the window witnessed in the same launch. See `../b300-2026-11-03/T396/README.md`.

**Limits.** One run per row (two for relaxed RMWs).

## Job 17017529: T404 (a query versus its own later `cp.async` arrival, across a bare CTA membar)

**Machine and run.** `<a100-node>`, A100-SXM4-40GB (sm_80), driver 610.57.04, job 17017529 (`job-ampere-a2.sh`), November 6 from 22:26:12 for 1 s. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/T404/test.cu`, the proposal unchanged, one process under a 150 s kill, between sanity kernels (both passed, `rc=0`). Raw output in `out/T404.txt`, SASS in `sass/T404.sass`: the query is a shared load of the barrier's high word on scoreboard 1, whose bit test comes after the copy; the copy waits on it in no row but the compiler-ordered GPU-fence row.

**Result.** Of 27,648 trials per row (108 SMs × 256), with and without bank-conflict pressure: the arrive-first control true in every trial; the no-fence calibration, `fence.acq_rel.cta` and `fence.acq_rel.gpu` rows 0. The calibration never fired, so the fenced zeros decide nothing. See `../b300-2026-11-03/T404/README.md`.

**Limits.** One run; 256 trials per SM per row.

## Job 17018391: T413 (an acquire fence between a `test_wait` and the thread's own later `cp.async.mbarrier.arrive`)

**Machine and run.** `<a100-node>`, A100 80GB PCIe (sm_80), driver 610.57.04, job 17018391 (`job-ampere-a3.sh`), November 6 from 22:42:09 for 2 s. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/T413/test-80.cu`, which differs from the proposal only in replacing `fence.acquire.cta` (sm_90 and later) with `fence.acq_rel.cta` below sm_90. One process under a 150 s kill, between sanity kernels (both passed, `rc=0`). Raw output in `out/T413.txt`, SASS in `sass/T413.sass`.

**Result.** 0 early of 7,077,888 trials in every row (7 rows, flood off and on). Every row is compiler-ordered at the arrival: the query is `LDS [barrier+4]` on scoreboard 0, and a `LOP3.LUT` testing its bit waits on that scoreboard before `ARRIVES.LDGSTSBAR.64`, the arrival that alone completes the phase. So no row could fire, and L1328's A100 case stays open. See `../b300-2026-11-03/T413/README.md`.

**Limits.** One run per row.

## Job 17022038: T423 (T404 revised: the parity load delayed on its own bank)

**Machine and run.** `<a100-node>`, A100 80GB PCIe (sm_80), driver 610.57.04, job 17022038 (`job-ampere-a4.sh`), November 6 at 23:59:41 (under 1 s). Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/T423/test.cu`, the proposal unchanged, one process under a 150 s kill, between sanity kernels (both passed, `rc=0`). Raw output in `out/T423.txt`, SASS in `sass/T423.sass`: the query is `LDS [0x4]` (the barrier's high word) on scoreboard 1, and nothing before the arrival waits on it in modes 0 and 1. Mode 1's `fence.acq_rel.cta` is a bare `MEMBAR.ALL.CTA` on sm_80 (no all-scoreboard wait), so both rows are hardware-decided.

**Result.** Of 27,648 trials per row, with and without bank pressure: the arrive-first control true in every trial; the no-fence calibration, `fence.acq_rel.cta` and `fence.acq_rel.gpu` rows 0. The calibration never fired, so the fenced zeros decide nothing. See `../b300-2026-11-03/T423/README.md`.

**Limits.** One run; 256 trials per SM per row.

## Job 17023264: T426 (scalar f32 signed-zero arithmetic against D330)

**Machine and run.** `<a100-node>`, A100 80GB PCIe (sm_80), driver 610.57.04, job 17023264 (`job-ampere-a5.sh`), November 7 at 00:34:25 (1 s). Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/T426/test.cu`, the proposal unchanged, one process under a 150 s kill, between sanity kernels (both passed, `rc=0`). Raw output in `out/T426.txt`, SASS in `sass/T426.sass` (`FMUL`, `FFMA`, `FADD.RM`, `FMNMX`; nothing folded).

**Result.** Bit for bit as on B300: mul(−0, 1), mul(+0, −1), add.rm(1, −1), sub.rm(1, 1), fma.rn(−0, 1, −0) and min(+0, −0) gave −0; mul(−0, −1) and max(−0, +0) gave +0. Seven of eight words differ from D330's `FpOp.result`, which is refuted on the A100 as well. See `../b300-2026-11-03/T426/README.md`.

**Limits.** One input set, one thread.

## Job 17027863: T433 (do collectives PTX leaves undefined complete, block or fault)

**Machine and run.** `<a100-node>`, A100-SXM4-80GB (sm_80), driver 610.57.04, job 17027863 (`job-ampere-a6.sh`), November 7 from 02:35:21 for 7 s. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/T433/test.cu`, the proposal unchanged; each row in its own process under a 30 s kill, between sanity kernels (all passed, `rc=0`). Raw output in `out/T433.txt`, SASS in `sass/T433.sass`: rows B and D are bare `SHFL.IDX` with no `WARPSYNC`; row A takes a `WARPSYNC` path when diverged; C is `BAR.SYNC.DEFER_BLOCKING 0x1, R0`.

**Result.** Rows A, B and D completed in all 1,184 lanes with the predicate true (A: neither the lane's own value nor the source's; B: the lane's own value in every lane; D: the source lane's value in every lane). C32 and C64 completed (2,368 warps each). **C48 (`bar.sync 1, 48`) faulted: "an illegal instruction was encountered"**, neither hanging nor releasing. See `../b300-2026-11-03/T433/README.md`.

**Limits.** One run per row.

## Job 17028663: T434 (a query versus its own later native arrive on another barrier, relayed back)

**Machine and run.** `<a100-node>`, A100 80GB PCIe (sm_80), driver 610.57.04, job 17028663 (`job-ampere-a7.sh`), November 7 from 03:08:03 for 1 s. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/T434/test.cu`, the proposal unchanged, one process under a 150 s kill, between sanity kernels (both passed, `rc=0`). Raw output in `out/T434.txt`, SASS in `sass/T434.sass`: row 2's native arrive (`ATOMS.ARRIVE.64`) issues before the query's bit test (hardware-decided); row 4's bit test waits on the query's load before `ARRIVES.LDGSTSBAR` (compiler-ordered).

**Result.** Rows 2 and 4, both stresses: 0 true first queries of 3,538,944. With no working calibration, the zero decides nothing. See `../b300-2026-11-03/T434/README.md`.

**Limits.** One run per row.

## Job 17029336: T438 (do `.gpu` and `.sys` fences hold a query before its thread's own later `cp.async.mbarrier.arrive`)

**Machine and run.** `<a100-node>`, A100-SXM4-80GB (sm_80), driver 610.57.04, job 17029336 (`job-ampere-a8.sh`), November 7 from 03:43:05 for 2 s. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/T438/test.cu`, the proposal unchanged, one process under a 150 s kill, between sanity kernels (both passed, `rc=0`). Raw output in `out/T438.txt`, SASS in `sass/T438.sass`.

**Code.** Every row, the calibration included, is compiler-ordered: the query is `LDS R10, [0x4]`, and the `LOP3.LUT` that turns it into the predicate waits on that load before `ARRIVES.LDGSTSBAR`, the only arrival that can complete the barrier. CUDA 11.8's build (`../b300-2026-11-03/T438/test-80-118.sass`) places it the same way.

**Result.** 0 true queries of 1,769,472 in every row and stress, as the code requires. See `../b300-2026-11-03/T438/README.md`.

**Limits.** One run; the shape cannot calibrate on sm_80 as compiled by CUDA 11.8 or 13.3.

## Job 17030042: T443 and T444 (a query, then a fence or a second query, then a load, on sm_80)

**Machine and run.** `<a100-node>`, A100-SXM4-80GB (sm_80), driver 610.57.04, job 17030042 (`job-ampere-a9.sh`), November 7 from 04:17:42 for 6 s. Built with `nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80` from `../b300-2026-11-03/T443/test.cu` (the proposal, CUDA 13.3), `../b300-2026-11-03/T443/test-b.cu` (this session's T443b, CUDA 13.3 and 11.8) and `../b300-2026-11-03/T444/test.cu` (the proposal, CUDA 13.3), each in its own process under a 150 s kill, between sanity kernels (all passed, `rc=0`). Raw output in `out/T443.txt`, `out/T443-b.txt`, `out/T443-b-118.txt` and `out/T444.txt`; SASS in `sass/` under the same names.

**Code.** In `T443.sass` every arm loads `x` only after a branch on the query's predicate (compiler-ordered). In `T443-b.sass` and `T443-b-118.sass` the calibration, `fence.acq_rel.cta` (a bare `MEMBAR.ALL.CTA`) and `fence.sc.cta` arms wait on nothing the query sets; `fence.acq_rel.gpu` is compiler-ordered under 13.3 (`CCTL.IVALL` on all scoreboards) and not under 11.8; the spin arms are compiler-ordered under both (the bit test precedes the spin). In `T444.sass` no row's second query waits on the first.

**Result.** T443b, shared `x` with the lever: no arm read stale, the unfenced calibration included (0 of 64,948 and 0 of 67,600 true answers), so the fenced zeros are uncalibrated; global `x` had at most 11 true answers per row. T444: no regression in 8,371 windows. See `../b300-2026-11-03/T443/README.md` and `../b300-2026-11-03/T444/README.md`.

**Limits.** One run per build.

## Job 17037528: T469 (does a CTA-scope fence after a `.gpu` flag make the reader's L1 copy fresh)

**Machine and run.** `<a100-node>`, A100-SXM4-80GB (sm_80), driver 610.57.04, job 17037528 (`job-ampere-a10.sh`), November 7 from 08:37:54 for 4 s. Built with `nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80` from `../b300-2026-11-03/T469/test.cu`, the proposal unchanged, with CUDA 13.3 and CUDA 11.8, each in its own process under a 150 s kill with a sanity kernel before and after (`SANITY OK`, `rc=0`); outputs `out/T469.txt`, `out/T469-118.txt`, SASS `sass/T469.sass`, `sass/T469-118.sass`.

**Code.** Mode 1 compiles to `fence.acq_rel.cta` on sm_80 (no `fence.acquire`): `MEMBAR.ALL.CTA`, as mode 2; mode 3 is `MEMBAR.SC.CTA`; none invalidates L1. Mode 4 is `MEMBAR.ALL.GPU; ERRBAR; CCTL.IVALL`. The reader's prime and reload are separate `LDG.E.STRONG.SM`, the fence between the poll loop and the reload.

**Result.** Modes 1–3: 522,533 to 530,566 stale of about 590,000 eligible per row (89%), the unfenced rate (526,100 of 590,436 and 527,636 of 594,283); mode 4: 0 of about 35,400. No timeouts. See `../b300-2026-11-03/T469/README.md`.

**Limits.** One run per build.

## Jobs 17038423, 17038564 and 17038690: T473, T473b and T473c (load buffering with a same-address store between)

**Machines and runs.** Job 17038423 (`job-ampere-a11.sh`, `test.cu`) on `<a100-node>`, A100 80GB PCIe, from 09:00:40 for 52 s. Job 17038564 (`job-ampere-a12.sh`, T473b) on `<a100-node>`, A100-SXM4-80GB, from 09:03:54 for 52 s. Job 17038690 (`job-ampere-a13.sh`, T473c) on `<a100-node>` from 09:10:28 for 53 s. All on November 7, driver 610.57.04, each built with `nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80` under CUDA 13.3 and 11.8 from `../b300-2026-11-03/T473/`, each binary in its own process under a 150 s kill with a sanity kernel before and after (`SANITY OK`, `rc=0`). Outputs are `out/T473*.txt`, SASS `sass/T473*.sass`.

**Code.** Each role's two stores issue without waiting on its load (`LDG.E.STRONG.GPU`); only the result store waits on it.

**Result.** `test.cu` and T473b, with `y` the line after `x`: no load buffering in either mode (0 of 7.9 and 1.6 billion plain trials). T473c, with `y` 39 MB away: plain load buffering in 0.16% (661,669 of 423,788,544 and 589,409 of 378,445,824), and the same-address-store outcome in 0.29% (928,168 of 315,187,200 and 847,293 of 288,866,304). See `../b300-2026-11-03/T473/README.md`.

**Limits.** One run per build and repetition pair.

## Job 17039209: R22 (which separations between two racing global words allow load buffering)

**Machine and run.** `<a100-node>`, A100-SXM4-40GB (sm_80), driver 610.57.04, job 17039209 (`job-ampere-a14.sh`), November 7 from 09:25:54 for 40 s. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/R22/test.cu`, one process under a 150 s kill with a sanity kernel before and after (`SANITY OK`, `rc=0`); output `out/R22.txt`, SASS `sass/R22.sass`.

**Result.** No load buffering at any separation under 1 KiB (adjacent lines within or across a 256-byte block, 256 and 512 bytes; 0 of about 139 million each); 241,448 to 346,918 of about 139 million (0.17–0.25%) from 1 KiB to 37.5 MiB. See `../b300-2026-11-03/R22/README.md`.

**Limits.** One run per separation.

## Job 17039312: T334c and T334d (cumulativity through a `.cta` hop, `y` in its own allocation)

**Machine and run.** `<a100-node>`, A100-SXM4-80GB (108 SMs, 54 pairs), driver 610.57.04, job 17039312 (`job-ampere-a15.sh`), November 7 from 09:36:15 for about 96 s. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/T334/test-c.cu` and `test-d.cu`, each one process under a 150 s kill with a sanity kernel before and after (`SANITY OK`, `rc=0`); outputs `out/T334out-c.txt`, `out/T334out-d.txt`, SASS `sass/T334-c.sass`, `sass/T334-d.sass`. No same-SM pair.

**Result.** T334c (no stress): calibration 161 weak of 262,008,000, the fence and every spin 0, so it does not decide. T334d (T161's stress; fence latency p50 3,567, p99 6,718 cycles): calibration 11,864 of 37,800,000, `fence.acq_rel.gpu` 0, spin p50 132, spin p99 2, spin 2×p99 0; about 80 expected for the fence as a pure delay. See `../b300-2026-11-03/T334/README.md`.

**Limits.** One run per variant; 175 launches per arm in T334d.

## Job 17039846: R23 (does pairing two SMs of one TPC suppress load buffering)

**Machine and run.** `<a100-node>`, A100 80GB PCIe (sm_80), driver 610.57.04, job 17039846 (`job-ampere-a16.sh`), November 7 from 09:57:27 for 14 s. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/R23/test.cu`, one process under a 150 s kill with a sanity kernel before and after (`SANITY OK`, `rc=0`); output `out/R23.txt`, SASS `sass/R23.sass`.

**Result.** CTAs b and b+P landed on SMs (0,1), (2,3), ... (all 54 pairs on SMs 2k, 2k+1) and load-buffered in 0.19% of trials (281,561 and 281,074 of 149,575,680); consecutive CTAs landed on (0,2), (4,6), ... (none on 2k, 2k+1) and load-buffered in 0.55% (829,406 and 828,219 of about 150 million). See `../b300-2026-11-03/R23/README.md`.

**Limits.** One separation, two runs per pairing.

## Job 17041907: T485 (does a non-bulk `cp.async.wait_group 1` leave its sole group pending)

**Machine and run.** `<a100-node>`, A100-SXM4-80GB (sm_80), driver 610.57.04, job 17041907 (`job-ampere-a17.sh`), November 7 at 10:49:38 for 2 s. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/T485/test.cu` (the proposal), one process under a 150 s kill with a sanity kernel before and after (`SANITY OK`, `rc=0`); output `out/T485.txt`, SASS `sass/T485.sass` (mode 1: `LDGSTS; LDGDEPBAR; DEPBAR.LE SB0, 0x1; LDS; STG; DEPBAR.LE SB0, 0x0`).

**Result.** In both passes: no wait (mode 0) old in all 1,048,576 samples; `wait_group 1` (mode 1) old in all 1,048,576; `wait_group 0` (mode 2) fresh in all 1,048,576. The partial wait left the thread's only committed group pending. See `../b300-2026-11-03/T485/README.md`.

**Limits.** One run, two passes.

## Job 17044104: T396d (does a retired CTA's `red` then a GPU fence reach a later CTA's start read, beyond the fence's delay; `orders.md` ln3)

**Machine and run.** `<a100-node>`, A100 80GB PCIe (sm_80), driver 610.57.04, job 17044104 (`job-ampere-a18.sh`), November 7 at 11:55:32 for 2 s. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/T396/test-d.cu`, one process under a 150 s kill with a sanity kernel before and after (`SANITY OK`, `rc=0`); output `out/T396d.txt`, SASS `sass/T396d.sass` (exit: `RED.E.ADD.STRONG.GPU`, then `MEMBAR.ALL.GPU; CCTL.IVALL` or `MEMBAR.SC.GPU; CCTL.IVALL`, or a spin).

**Result.** C = 3,456, 483,840 counted starts per row. Exit `red` alone: 10,095 below-window starts (repeat 9,854); `red` then `fence.acq_rel.gpu` or `fence.sc.gpu`: 0 (81% of those exits under 1,024 cycles); `red` then a 1,024-cycle spin: 1,233; 2,048: 487; 4,096 and longer: 0; consumed `atom`: 0. With `ld.acquire.gpu` starts: 37,402 unfenced, 0 behind either fence. See `../b300-2026-11-03/T396/README.md`.

**Limits.** One run per row (two for the calibration and `fence.acq_rel.gpu`).

## Job 17044266: R26 (does one lane's `st.shared` reach its warp's later `ldmatrix`; `orders.md` br3, with a firing calibration)

**Machine and run.** `<a100-node>`, A100-SXM4-80GB (sm_80), driver 610.57.04, job 17044266 (`job-ampere-a19.sh`), November 7 at 12:03:41 for 4 s. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/R26/test.cu`, one process under a 150 s kill with a sanity kernel before and after (`SANITY OK`, `rc=0`); output `out/R26.txt`, SASS `sass/R26.sass`.

**Result.** 5,529,600,000 lane checks per row: lane 31's `cp.async` with no wait (calibration) stale 4,872,712,744 and 4,864,620,004 (88%); `st.shared` then `ldmatrix` 0 and 0; the same in 32-way bank conflicts, with no `WARPSYNC`, 0 and 0; `cp.async` with `wait_all` 0. Compiler-ordered, as the B300 record (the `LDSM` follows the stores only in issue order). See `../b300-2026-11-03/R26/README.md`.

**Limits.** One run, two repetitions of the question and calibration rows.

## Jobs 17044800 and 17045098: R27 (are a warp's independent shared loads performed in program order; `orders.md` po5, with spin sensitivity rows)

**Machine and run.** `<a100-node>`, A100-SXM4-80GB (sm_80), driver 610.57.04. Job 17044800 (`job-ampere-a20.sh`) ran `../b300-2026-11-03/R27/test.cu` on November 7 at 12:19:36; job 17045098 (`job-ampere-a22.sh`) ran `test-c.cu` at 12:37:27. Each built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`), one process under a 150 s kill with a sanity kernel before and after (`SANITY OK`, `rc=0`); outputs `out/R27.txt` and `out/R27c.txt`, SASS `sass/R27.sass` and `sass/R27c.sass` (warp 2's loads in program order, as on B300). Compiler-ordered, as the B300 record: the loads are relaxed loads of different locations, which ptxas could legally swap.

**Result.** 6,480,000 trials per row, summed over three repetitions (outcome / trials with r2 = k):
- Row 0 (y then x, both `LDS`): 0 / 851,807 in both jobs.
- Row 2 (y in a 32-way bank conflict, then x): 0 / 894,988 and 0 / 894,991.
- Row 1 (y global by `LDG`, then x): 0 / 997,447 and 0 / 995,903.
- Row 3 (x then y, no gap): 0 / 872,514.
- Row 4 (x, a 64-cycle spin, y): 144,382 / 1,668,120 (8.7%).
- Row 5 (x, a 256-cycle spin, y): 833,780 / 2,891,574 (29%).

See `../b300-2026-11-03/R27/README.md`.

**Limits.** Row 0's count of trials with r2 = k repeated exactly across the two jobs (same seeds, an otherwise idle GPU), so the repetitions vary less than the trial count suggests; the per-trial hashed delays still vary every trial.

## Job 17045419: T493 (does `mma.sync` with all-zero products keep an infinite accumulator; D344's `mmaElement`)

**Machine and run.** `<a100-node>`, A100-SXM4-80GB (sm_80), driver 610.57.04, job 17045419 (`job-ampere-a23.sh`), November 7 at 12:38:30 for 2 s. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/T493/test.cu`, one process under a 150 s kill with a sanity kernel before and after (`SANITY OK`, `rc=0`); output `out/T493.txt`, SASS `sass/T493.sass` (one `HMMA.16816.F32` fed by run-time loads).

**Result.** 16,384 outputs per row: C = +0 and 1 reproduced; C = +infinity gave +infinity and C = −infinity gave −infinity in every output; C = quiet NaN gave NaN 0x7fffffff. `FINITE_CALIBRATION PASS`, `ALL_NONFINITE_NAN REFUTED`, as on B300. See `../b300-2026-11-03/T493/README.md`.

**Limits.** One run; deterministic values.

## Job 17051550: T502 (`test-b.cu`) and T504 (single acquiring query gates; exit- and spin-gated stores)

**Machine and run.** `<a100-node>`, A100-SXM4-80GB (sm_80), driver 610.57.04, job 17051550 (`job-ampere-a24.sh`), November 7 at 14:48:16 for 4 s. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/T502/test-b.cu` and `../b300-2026-11-03/T504/test.cu`, each one process under a 150 s kill with a sanity kernel before and after (`SANITY OK`, `rc=0`); outputs `out/T502b.txt`, `out/T504.txt`, SASS `sass/T502b.sass`, `sass/T504.sass`.

**Result.**
- T502b: about 226,000–229,000 true single queries per row and 0 stale loads in every arm, the calibration (arm 0) included, so the A100 window never opened. On sm_80 the query is an `LDS` of the barrier word plus a bit test. Arm 1's `EXIT` and arm 2's branch wait on that test before the load, so both are compiler-ordered.
- T504: 0 load buffering in every arm, the calibration included. The pairs (CTAs b and b + P) landed on SMs 2k and 2k + 1, where R23 found reordering rare.

See `../b300-2026-11-03/T502/README.md` and `../b300-2026-11-03/T504/README.md`.

**Limits.** Neither calibration fired; nothing here decides the questions on the A100.

## Job 17053346: T511 (`test-b.cu`; a query before the thread's own later `cp.async` arrival)

**Machine and run.** `<a100-node>`, A100-SXM4-80GB (sm_80), driver 610.57.04, job 17053346 (`job-ampere-a25.sh`), November 7 at 15:36:17 for 2 s. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/T511/test-b.cu`, which polls the round's bounded completion by `test_wait` because sm_80 has no `try_wait`. One process under a 150 s kill with a sanity kernel before and after (`SANITY OK`, `rc=0`); output `out/T511b.txt`, SASS `sass/T511b.sass`.

**Result.** 0 early in all six arms over three repetitions (8,192 trials each), the unfenced calibration (arm 0) included, so nothing is decided here. On sm_80 the query is an `LDS` of the barrier word, and the later `ARRIVES.LDGSTSBAR` goes to the same shared word from the same thread. Arm 1's `fence.acq_rel.gpu` (`MEMBAR.ALL.GPU`, `ERRBAR`, `CCTL.IVALL`) waits on the load; arm 0 and arm 2 (`fence.sc.gpu`, `MEMBAR.SC.GPU`) do not, but the same-address order in the shared-memory pipeline likely keeps the load ahead of the arrive. See `../b300-2026-11-03/T511/README.md`.

**Limits.** The calibration never fired.

## Job 17055533: T521 (two in-flight queries of one mbarrier; the four sm_80 forms)

**Machine and run.** `<a100-node>`, A100-SXM4-80GB (sm_80), driver 610.57.04, job 17055533 (`job-ampere-a26.sh`), November 7 at 16:42:39 for 3 s. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/T521/test.cu`, which compiles its four default and relaxed `test_wait` forms there. One process under a 150 s kill with a sanity kernel before and after (`SANITY OK`, `rc=0`); output `out/T521.txt`, SASS `sass/T521.sass`.

**Result.** 0 regressions (first true, second false) in every arm, 442,368 trials per arm and lever over two repetitions. With the flood on, the barrier's completion fell between the two queries (first false, second true) in only 33–571 trials per arm, so the window is narrow here. On sm_80 each query is an `LDS` of the barrier word, so same-thread, same-word program order gives the result directly. See `../b300-2026-11-03/T521/README.md`.

**Limits.** A weak calibration (tens to hundreds of window trials).

## Job 17063233: T549 and T552 (FTZ on subnormal inputs: approximate f32 sqrt, rsqrt, lg2, rcp; `mul.f16`)

**Machine and run.** `<a100-node>`, A100-SXM4-80GB (sm_80), driver 610.57.04, job 17063233 (`job-ampere-a27.sh`), November 7 at 19:42:01 for 3 s. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/T549/test.cu` and `../b300-2026-11-03/T552/test.cu`. Each was one process under a 150 s kill with a sanity kernel before and after (`SANITY OK`, `rc=0`); outputs `out/T549.txt`, `out/T552.txt`, SASS `sass/T549.sass`, `sass/T552.sass` (`MUFU.SQRT`, `MUFU.RSQ`, `MUFU.LG2`, `MUFU.RCP` twice each; `HMUL2` and `HMUL2.FTZ`).

**Result.** Bit-identical to B300 in every row of both tests. `.ftz` flushes a positive subnormal input of the approximate f32 operations, so `rsqrt.approx.ftz` and `rcp.approx.ftz` return +∞, `lg2.approx.ftz` returns −∞ and `sqrt.approx.ftz` returns +0. `mul.rn.ftz.f16` flushes subnormal inputs (sign kept) and a subnormal result to zero, while `mul.rn.f16` keeps both. See `../b300-2026-11-03/T549/README.md` and `../b300-2026-11-03/T552/README.md`.

**Limits.** Deterministic arithmetic; one compiler.

## Job 17111210: T578 (load buffering past a dead-spin arm; identical stores in both arms) and T584 (`cp.async` read completed by `wait_all` before another SM's overwrite)

**Machine and run.** `<a100-node>`, A100-SXM4-80GB (sm_80, 108 SMs), driver 610.57.04, job 17111210 (`job-ampere-a28.sh`), November 8 from 13:49:05 for 8 s. Both were built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/T578/test.cu` (md5 34e20380; nvcc's set-but-unused warning only) and `../b300-2026-11-03/T584/test.cu` (md5 1fa36896; no messages). Each was one process under a 150 s kill with a sanity kernel before and after (`SANITY OK`, `rc=0`; `T578/out-80.txt`, `T584/out-80.txt`, SASS beside them).

**Results.**
- **T578.** Of 4,320,000 instances per variant (54 pairs on distinct SMs, no timeouts), (1,1) came in 1,844 for the plain calibration and 1,963 past the branch to the dead-spin arm (`V_FWD`), and in none for identical stores in both arms (`V_ARMS`) or the negative control. The sm_80 SASS has the B300's structure: `V_FWD`'s spin deleted and the strong store issued right after the load; `V_ARMS`'s two predicated stores waiting on a compare of the loaded value. So D402's `Forces` is refuted for `V_FWD` on the A100 too (HW B H A), at the A100's lower load-buffering rate (0.04%).
- **T584.** Both arms, the calibration (`wait_all` after the flag) included, found 0 overwritten words of 819,200,000 per repetition (32 pairs on distinct SMs). The calibration never fired, so nothing is decided here.

**Limits.** One run per test; one compiler.

## Job 17124867: T604 (load buffering through a guard comparing two weak reads of one word)

**Machine and run.** `<a100-node>`, A100-SXM4-80GB (sm_80, 108 SMs), driver 610.57.04, job 17124867 (`job-ampere-a29.sh`), November 8, 18:35:42–18:36:08 EST. Both sources were built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/T604/test.cu` (md5 5f6ac1e1) and `test-b.cu` (md5 8213f539, this session's: per-side 0–4,095-cycle delays and seven stress warps per block), with empty build logs. Each was one process under a 150 s kill with a sanity kernel before and after (`SANITY OK`, `rc=0`; `T604/out-80.txt`, `T604/out-b-80.txt`, SASS beside them).

**SASS.** V1 (two `ld.global.u32` of `x`, store to `y` only if equal): one `LDG.E`, then the unpredicated `STG.E.STRONG.GPU` to `y`, the guard folded away (as in every sm_103a and sm_90a build). V2 (the word and its low half) keeps `LDG.E` and `LDG.E.U16` and a predicated store; V3 a predicated store after a compare of the load.

**Results (load-buffered outcomes r1 = s = 1 of 25,600,000 trials per variant).** test.cu: V0 (unguarded store, calibration) **1,178**, V1 **1,456**, V2 0, V3 0. test-b: V0 **18,429**, V1 **18,337**, V2 0, V3 0. So V1 load-buffers at the calibration's rate: the outcome D409's gate forbids, produced because ptxas merges the two reads and deletes the guard. The B300 never load-buffered in this harness (its calibration did not fire; `../b300-2026-11-03/T604/README.md`).

## Job 17136083: T632 (an unheld mbarrier query before the thread's own `mbarrier.inval` and re-`init`)

**Machine and run.** `<a100-node>`, A100-SXM4-80GB (sm_80), driver 610.57.04, job 17136083 (`job-ampere-a30.sh`), November 8, 22:40:42–22:40:44 EST. The source was built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/T632/test.cu` (md5 91d3d8a0), with an empty build log, in one process under a 150 s kill with sanity kernels around it (`SANITY OK`, `rc=0`; files in `a30/`). Consolidated in `../b300-2026-11-03/R60/`.

**SASS.** On sm_80 the source uses the default `test_wait` and `arrive`. The arrive is `MEMBAR.ALL.CTA; ATOMS.ARRIVE.64`, the query an `LDS` of the barrier's phase word, the inval emits nothing, and the init is an `STS.64` to the same object that does not wait on the query's `LDS`.

**Results.** Mode 0 (query, inval, init, then the answer) false 0 of 884,736 with and without the flood; mode 1 all true; mode 2 all false. As on the B300 and H200.

## Job 17146766: T643 (a weak reload after a strong poll of the same word, with the poll on another line or on the word's own line as calibrations)

**Machine and run.** `<a100-node>`, A100 80GB PCIe (sm_80), driver 610.57.04, job 17146766 (`job-ampere-a32.sh`), November 9, 00:38:02–00:38:03 EST. The source was built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/T643/test.cu` (md5 69c15593), with an empty build log, in one process under a 150 s kill with sanity kernels around it (`SANITY OK`, `rc=0`; files in `a32/`). Job 17146597 (`job-ampere-a31.sh`, T642) was cancelled while pending, since T643 supersedes it. Consolidated in `../b300-2026-11-03/R64/`.

**SASS.** As on sm_103a: the prime is `LDG.E.STRONG.SM`, the poll an `LDG.E.STRONG.GPU` loop, then the zero-offset `LDG.E.STRONG.GPU` and the reload (`LDG.E.STRONG.SM` in Q0, CAL and CAL2, `LDG.E` in Q1) at an address waiting on it.

**Results.** 54 pairs, 0 timeouts, 0 same-SM pairs. Informative trials (of 1,769,472 per row): Q0 1,760,924, Q1 1,761,037, CAL 1,769,405, CAL2 1,761,758; the rest are primes that already read the write (8,548, 8,435, 67 and 7,714). Stale: Q0 0, Q1 0, CAL 1,767,618 (99.90%), CAL2 0. As on the B300 and H200.

## Job 17149322: T651 (what a CTA reads from shared memory it has not written)

**Machine and run.** `<a100-node>`, A100 80GB PCIe (sm_80), driver 610.57.04, job 17149322 (`job-ampere-a33.sh`), November 9, 01:41:30–01:41:31 EST. The source was built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/T651/test.cu` (md5 360d6716), with an empty build log, in one process under a 150 s kill with sanity kernels around it (`SANITY OK`, `rc=0`; files in `a33/`). Consolidated in `../b300-2026-11-03/R67/`.

**SASS.** Three `LDS` and two `STS`, as on sm_103a and sm_90a.

**Results.** 108 SMs, 1,728 CTAs of 96 KiB per launch (one per SM at a time), six launches; the calibration read back every CTA's own marker. Launch 0: 39,813,120 of 42,467,328 words carried same-launch markers (93.75%), no other nonzero word, 1,620 CTAs saw a marker (all but the first wave of 108). Launches 1–5: every word nonzero, the same 39,813,120 same-launch and 2,654,208 earlier-launch markers (the first wave's whole windows), all 1,728 CTAs saw a marker. As on the H200, shared memory carried over between launches.

## Jobs 17153921 and 17153986: T664 (does `ld.global.nc` return the launch image across a plain launch boundary; the proposal's harness, then `test-b.cu` with a calibration without the reader's fence)

**Machine and run.** `<a100-node>`, A100 80GB PCIe (sm_80), driver 610.57.04. Job 17153921 (`job-ampere-a34.sh`, `test.cu`, md5 3da7ec2e) on November 9, 03:12:06–03:12:07 EST; job 17153986 (`job-ampere-a35.sh`, `test-b.cu`, md5 c8e5a4d6) at 03:14:44–03:14:45. Both built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/T664/`, with empty build logs, each in one process under a 150 s kill with sanity kernels around it (`SANITY OK`, `rc=0`; files in `a34/` and `a35/`). Consolidated in `../b300-2026-11-03/R71/`.

**SASS.** Every load of `x` is `LDG.E.CONSTANT`. In the proposal's calibration B, ptxas splits the reader's `__threadfence`: `MEMBAR.SC.GPU; ERRBAR` before the `.nc` reread loop and `CCTL.IVALL` after it (on sm_103a and sm_90a the whole fence precedes the reread). Calibration C has no fence in the reader.

**Results.** 108 SMs, grid 432. A (launch boundary): stale 0 of 2,654,208,000 in both jobs. B (same launch, reader fence): 6,144,000 of 6,144,000 in both. C (same launch, no reader fence): 6,144,000 of 6,144,000. As on the B300 for A and C; B fired here only because the compiled invalidation follows the reread.

## Job 17219021: T732 (the price of the coherent-load edit for `.nc` gathers)

**Machine and run.** `<a100-node>`, A100-SXM4-80GB (sm_80, 108 SMs), driver 610.57.04, job 17219021 (`a36/job-ampere-a36.sh`), November 9, 20:12:24–20:12:32 EST. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/T732/test.cu` (md5 e3f68efa), with an empty build log, in one process under a 300 s kill with sanity kernels around it (`SANITY OK`, `rc=0`; `a36/b4/T732/out-80.txt`). The job's GPU was its own (0 MiB used, 0% busy at start).

**Results.** CO/NC median ratios 0.9998–1.0003 in all six configurations, every 90% interval within 0.9992–1.0014 and overlapping its null interval; both arms correct (`summary all_ok 1`). The coherent-load edit is free here, as on the B300 and H200 (T732).


## Job 17230742: T741 (cold non-bulk `cp.async` source-read handback)

**Machine and run.** `<a100-node>`, A100 80GB PCIe (sm_80, 108 SMs), driver 610.57.04, job 17230742 (`a37/job-ampere-a37.sh`), November 9, 23:11:21–23:11:23 EST. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/T741/test.cu` (md5 13adb487; the build log holds only warning #177, an unused constant), two processes each under a 120 s kill with sanity kernels around them (`SANITY OK`, `rc=0`; `a37/b4/T741/out-80.txt`, `out-80-r2.txt`). The job's GPU was its own (0 MiB used at start).

**Results.** 16 reader/writer pairs on distinct SMs, 4,096 trials per pair, both repetitions, both processes: WAIT and EARLY, `.cg` and `.ca`, each `old=262144 overwrite=0 other=0 timeouts=0 sameSM=0`. The EARLY calibration never fired, so the WAIT zero decides nothing (T741).

## Job 17230798: T742 (load buffering past a self-store re-poll arm)

**Machine and run.** `<della-node>`, A100-PCIE-40GB (sm_80, 108 SMs), driver 610.57.04, job 17230798 (`a38/job-ampere-a38.sh`), November 9, 23:13:25–23:13:29 EST. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`) from `../b300-2026-11-03/T742/test.cu` (md5 b6d021fb; the build log holds only warnings #550), in one process under a 180 s kill with sanity kernels around it (`SANITY OK`, `rc=0`; `a38/b4/T742/out-80.txt`). The job's GPU was its own (0 MiB used, 0% busy at start).

**Results.** 54 pairs, 2,592,000 instances per variant: the LB calibration's weak outcome (1,1) 1,225 times; V_SELF, V_SELF_RLX and the dependent control 0. As on the B300, V_SELF's zero is compiler-ordered: the sm_80 SASS deletes the spin but predicates the self-store ahead of the `wr` store (T742).

## Job 17239383: T764 (per-lane fairness of a same-warp spin)

**Machine and run.** `<a100-node>`, A100 80GB PCIe (sm_80, 108 SMs), driver 610.57.04, job 17239383 (`a39/job-ampere-a39.sh`), November 10, 01:47:14–01:47:16 EST. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`, empty build log) from `../b300-2026-11-03/T764/test.cu` (md5 c9676c89), in one process under a 180 s kill with sanity kernels around it (`SANITY OK`, `rc=0`; `a39/b4/T764/out-80.txt`). The job's GPU was its own (0 MiB used, 0% busy at start).

**Results** (10,368 trials per variant per repetition; both repetitions identical).
- **V4 (calibration):** opened, fair in all, rescued 0, up to 236 zero reads.
- **V0 (spinner first in source):** opened in all, freed by the sibling lane in all, rescued 0, at most 1 zero read.
- **V2 (`test_wait.parity` spin on an mbarrier):** the same.
- **Unopened variants:** V1 and V3 never opened, because the writer's path ran first.
- **SASS:** every spin loop carries `YIELD`.

## Job 17239888: T770 (same-warp ping-pong per-lane fairness)

**Machine and run.** `<a100-node>`, A100 80GB PCIe (sm_80, 108 SMs), driver 610.57.04, job 17239888 (`a40/job-ampere-a40.sh`), November 10, 02:04:17–02:04:18 EST. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`; the build log holds only warning #550) from `../b300-2026-11-03/T770/test.cu` (md5 d31de720), in one process under a 180 s kill with sanity kernels around it (`SANITY OK`, `rc=0`; `a40/b4/T770/out-80.txt`). The job's GPU was its own (0 MiB used, 0% busy at start).

**Results** (3,456 trials per variant per repetition; both repetitions identical). Every same-warp ping-pong completed all 256 rounds with no abort: P0 (831 cycles per round), P1 (832) and P2, the `test_wait.parity` mbarrier ping-pong (826). The two-warp calibration also completed every trial (342 cycles per round).

## Job 17240309: T772 (initial mbarrier parity readiness table)

**Machine and run.** `<della-node>`, A100-PCIE-40GB (sm_80, 108 SMs), driver 610.57.04, job 17240309 (`a41/job-ampere-a41.sh`), November 10, 02:16:59–02:17:01 EST. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`, empty build log) from `../b300-2026-11-03/T772/test.cu` (md5 e4332b0a), in one process under a 180 s kill with sanity kernels around it (`SANITY OK`, `rc=0`; `a41/b4/T772/out-80.txt`). The job's GPU was its own.

**Results** (4,096 words per row). Fresh barriers with counts 1, 2 and 32 and no arrival, and a count-2 barrier after one arrival, answered parity 0 false and parity 1 true on every word. Completed barriers answered the reverse. On sm_80 ptxas encodes the barrier in shared memory (`STS.64` init; each query an `LDS` of the phase word and a bit test), so these answers are its software encoding's.

## Job 17241513: T778 (non-bulk cp.async gate, test-b)

**Machine and run.** `<a100-node>`, A100 80GB PCIe (sm_80, 108 SMs), driver 610.57.04, job 17241513 (`a42/job-ampere-a42.sh`), November 10, 02:45:44–02:45:48 EST. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`, empty build log) from `../b300-2026-11-03/T778/test-b.cu` (md5 fc5115a3; the proposal's `test.cu` does not compile), in one process under a 180 s kill with sanity kernels around it (`SANITY OK`, `rc=0`; `a42/b4/T778/out-b-80.txt`). The job's GPU was its own.

**Results** (1,769,472 trials per row). Q-tw-cg and Q-tw-ca (default `test_wait.parity` polling loop, then `cp.async`) were overtaken 0 times, quiet and flooded, repeat included. C0-cg was overtaken 97.4%, C0-ca 100% and Cmid 97.3%. ptxas places the `LDGSTS` after the loop's exit branch (an `LDS` of the barrier word, a compare, `@!P1 BRA`). The arms needing sm_90 printed `SKIP`.

## Job 17241932: T780 (non-bulk cp.async pending at CTA exit)

**Machine and run.** `<a100-node>`, A100 80GB PCIe (sm_80, 108 SMs), driver 610.57.04, job 17241932 (`a43/job-ampere-a43.sh`), November 10, 02:52:16–02:52:17 EST. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`, empty build log) from `../b300-2026-11-03/T780/test.cu` (md5 2fa84913), in one process under a 180 s kill with sanity kernels around it (`SANITY OK`, `rc=0`; `a43/b4/T780/out-80.txt`). The job's GPU was its own.

**Results** (648 CTAs per launch, six waves, 40 launches per mode). CTAs exiting with 4,096 16-byte `cp.async.cg` copies pending left no copy word in a successor (`foreign` 0 at every pass, from mapped-host and device sources). The calibrations fired: own copies were caught landing (262–290 M words), and mapped-host copies were still pending at 100,000 cycles (21 M of 42 M words). The successor started 309–312 k cycles after an unwaited exit's last issue, against 303–305 k after a waited one and 2.4 k with no copies, so the SM held the slot until the copies landed.

## Job 17242313: T782 (diverged-warp progress with 3, 8 and 32 mutually waiting paths)

**Machine and run.** `<della-node>`, A100-PCIE-40GB (sm_80, 108 SMs), driver 610.57.04, job 17242313 (`a44/job-ampere-a44.sh`), November 10, 03:17:48–03:17:50 EST. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`; the log holds only warning #550) from `../b300-2026-11-03/T782/test.cu` (md5 99c19c5c). One process under a 180 s kill with sanity kernels around it (`SANITY OK`, `HARNESS OK`, `rc=0`; `a44/b4/T782/out-80.txt`). The job's GPU was its own.

**Results** (108 CTAs × 8 trials per row).
- **Within 32 M cycles:** every ring completed all 64 rounds in every trial: N = 2, 3 (both orders), 8, 32 (both orders) and the cross-warp N = 8.
- **At 8 M cycles:** only the forward 32-path row was rescued, at rounds 57–58 with all roles within one round. The reversed one completed.
- **Rescue control:** the broken token was rescued in every trial with 0 rounds.

## Job 17242513: T784 (diverged-lane polling through an indexed backedge)

**Machine and run.** `<della-node>`, A100-PCIE-40GB (sm_80, 108 SMs), driver 610.57.04, job 17242513 (`a45/job-ampere-a45.sh`), November 10, 03:35:13–03:35:15 EST. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`, empty build log) from `../b300-2026-11-03/T784/test.cu` (md5 e4748610). One process under a 180 s kill with sanity kernels around it (`SANITY OK`, `HARNESS OK`, `rc=0`; `a45/b4/T784/out-80.txt`). The job's GPU was its own.

**Results** (108 CTAs × 8 trials per row).
- **Rings:** every ring, direct or polling through a `brx.idx` backedge (N = 2 and 3 same-warp, N = 3 cross-warp), completed all 64 rounds in every trial at both budgets.
- **Rescue controls:** both broken-token controls were rescued in every trial with 0 rounds.
- **SASS (sm_80):** the indexed backedge is a real `BRX` with a `YIELD` on every retry path.

## Job 17242976: T786 (many-path service inside a warp)

**Machine and run.** `<a100-node>`, A100 80GB PCIe (sm_80, 108 SMs), driver 610.57.04, job 17242976 (`a46/job-ampere-a46.sh`), November 10, 03:54:44–03:54:46 EST. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`, empty build log) from `../b300-2026-11-03/T786/test.cu` (md5 6c25876c). One process under a 180 s kill with sanity kernels around it (`SANITY OK`, `rc=0`; `a46/b4/T786/out-80.txt`). The job's GPU was its own.

**Results** (108 CTAs per launch, three repetitions per row and budget).
- **Seeded same-warp rings:** P = 2, 4, 8 and 16 completed all 128 rounds at both budgets. P = 32 completed at 128 M cycles (longest CTA 17.6 M). At 16 M it was rescued with all 32 lanes entered and turns within one of each other (116 rounds done).
- **Cross-warp controls:** completed at every P and budget.
- **Unseeded control:** rescued with 0 rounds every time.

## Job 17243182: T789 (unawaited async-copy service)

**Machine and run.** `<della-node>`, A100-PCIE-40GB (sm_80, 108 SMs), driver 610.57.04, job 17243182 (`a47/job-ampere-a47.sh`), November 10, 04:09:13–04:09:14 EST. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`, empty build log) from `../b300-2026-11-03/T789/test.cu` (md5 ffa9c96b). One process under a 180 s kill with sanity kernels around it (`SANITY OK`, `rc=0`; `a47/b4/T789/out-80.txt`). The job's GPU was its own. The bulk rows are skipped on sm_80.

**Results** (108 CTAs, 221,184 trials per row).
- **`cp.async` question row (issuer never waits):** completed every trial with 0 stalls, observer mean 1,670 cycles, the same as the reference row where the issuer waits.
- **Calibration:** stalled in all 108 CTAs.

## Job 17243311: T792 (scalar cp.async and delayed noinc signals pending at CTA exit)

**Machine and run.** `<della-node>`, A100-PCIE-40GB (sm_80, 108 SMs), driver 610.57.04, job 17243311 (`a48/job-ampere-a48.sh`), November 10, 04:17:15–04:17:17 EST. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`, empty build log) from `../b300-2026-11-03/T792/test.cu` (md5 ba9122e3). One process under a 300 s kill with sanity kernels around it (`SANITY OK`, `rc=0`; `a48/b4/T792/out-80.txt`). The job's GPU was its own.

**Results** (648 CTAs per launch, six waves).
- **Question (mode 0, unwaited exit):** 0 late predecessor words and 0 changed barrier words in all four shapes, from both sources.
- **Calibrations:** mode 5 caught own copies landing. In mode 2, mapped-host copies were still pending at 32,768 cycles (cg16 30.5 M of 42.5 M words, ca4 1.3–2.4 M of 10.6 M), and `noinc` phases were still incomplete at 100,000 cycles (2,058 of 2,592 CTAs, cg16).
- **Successor start:** after an unwaited exit it came about 214–245 k cycles (cg16, mapped) or 1.7–6.5 k (ca4) after the exit, against about 0.56 k after a waited one.

## Job 17243578: T795 (ordinary bytes after mbarrier init and inval)

**Machine and run.** `<della-node>`, A100-PCIE-40GB (sm_80, 108 SMs), driver 610.57.04, job 17243578 (`a49/job-ampere-a49.sh`), November 10, 04:28:44–04:28:45 EST. Built with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`, empty build log) from `../b300-2026-11-03/T795/test.cu` (md5 6be18f91). One process under a 180 s kill with sanity kernels around it (`SANITY OK`, `rc=0`; `a49/b4/T795/out-80.txt`). The job's GPU was its own.

**Results.**
- **Object rows:** after `mbarrier.init` and `mbarrier.inval`, all 32 lanes read `0x7fffffff3fffffff`, the constant the sm_80 `init` stores with `STS.64` (its `inval` emits no instruction), instead of their sentinel, for every seed.
- **Control rows:** 0 changed.

## Job 17251361: T849 test-b, T854 test-b and T868 (observation orders; unawaited zero-fill service)

**Machine and run.** `<a100-node>`, A100-SXM4-40GB (sm_80, 108 SMs), driver 615.71.10, job 17251361 (`a50/job-ampere-a50.sh`), November 10, 14:19:51–14:19:56 EST. Built on <b300-node> with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`): `../b300-2026-11-03/T849/test-b.cu` (md5 13278435; build log holds only an unused-variable warning), `../b300-2026-11-03/T854/test-b.cu` (md5 1d0c830f, empty log) and `../b300-2026-11-03/T868/test.cu` (md5 38722724, empty log). One process each under a 180 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `a50/b4/T*/out-*.txt`). The job's GPU was its own (0 MiB at the start).

**Results.**
- **T849 (two-barrier observation order; test-b, run-time control order):** the question rows (same=0, kinds 0–4) gave JOINT 0 of 98,304 trials each. The controls (same=1, 2) gave JOINT 29,962–31,750 (30.5–32.3%). Spans bracketed both transitions in essentially every trial. Every observer pair is open in the sm_80 SASS, so this is a calibrated null.
- **T854 (three-barrier observation cycles; test-b):** the question rows (flip −1, both orientations) gave JOINT 0 of 65,536. The six acyclic controls gave JOINT 4,270–4,881 (6.5–7.4%). On sm_80 test-b opens the question rows' query pairs, but the controls stay compiler-ordered (`../b300-2026-11-03/T854/sass-audit.txt`), so the null is uncalibrated, as filed in advance.
- **T868 (unawaited zero-source cp.async):** for source sizes 0 and 16, mode 0 (issuer never waits) and mode 1 completed 13,824 of 13,824, with stalls 0 and mismatch 0. Size 0 read zeros. Mode 2 (count two, one arrival) stalled in 108 of 108 CTAs.

## Job 17266633: T870 and T871 (ordinary-launch admission at capacity; SASS-test smoke run)

**Machine and run.** `<a100-node>`, A100-SXM4-80GB (sm_80, 108 SMs), driver 615.71.10, job 17266633 (`a51/job-ampere-a51.sh`), November 10, 18:06:22–18:06:30 EST. Built on <b300-node> with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_80,code=sm_80`, empty build logs) from `../b300-2026-11-03/T870/test.cu` (md5 c6de6516) and `../b300-2026-11-03/T871/test.cu` (md5 851a9fa9). One process each under a 180 s kill with sanity kernels around it (`SANITY OK`, `rc=0`; `a51/b4/T*/out-80.txt`). The job's GPU was its own (0 MiB at the start).

**Results.**
- **T870:**
  - Shapes smem-occ1, 2, 4, 8 (K = 108, 216, 432, 864) and thr1024 (K = 216).
  - fit-idle: 20 reps per shape, 0 timeouts. fit-hog: 40 reps, 0 timeouts, with 2,120–17,240 late starts after a foreign CTA exited (the window opened).
  - over-idle (K + 1): timed out in 3 of 3 reps per shape.
- **T871:** smoke run, C0, C1 and Q1–Q4 `no error bad=0`. Its SASS answer, sm_80 included, is in `../b300-2026-11-03/T871/`.

## Job 17267134: T873 (coherent-load price in c52's grouped gather)

**Machine and run.** As job 17266633 (`<a100-node>`), job 17267134 (`a52/`), November 10, 18:06:57–18:06:59 EST. Source `../b300-2026-11-03/T873/test.cu` (md5 17c86046); one process under a 300 s kill; `SANITY OK`, `rc=0`; the GPU was its own.

**Results.**
- In all 9 (dimension, table) rows, the coherent/NC ratio had median 0.9985–1.0015 and 90th percentile at most 1.0054, beside a null of median 0.9977–1.0015.
- The delayed control opened sensitivity in every row (10th percentile 1.10–1.24).
- all_correct 1, zero_rows_preserved 1.

## Job 17267428: T874 (non-coherent input images across events and graph kernel nodes)

**Machine and run.** As job 17266633 (`<a100-node>`), job 17267428 (`a53/`), November 10, 18:08:03–18:08:05 EST. Source `../b300-2026-11-03/T874/test.cu` (md5 100df914); one process under a 180 s kill; `SANITY OK`, `rc=0`; the GPU was its own.

**Results.**
- Modes 0, 1 and 2: 0 non-current words in 209.7 M qualified reads each; prime_wrong 0.
- Calibration (reader SM 0, writer SM 2): stale in 100% at every delay, including 262,144 and the adaptive 381,372 cycles (above the largest question gap of 119,228), with matched_window=1.

## Job 17269696: T879 (quiet-spin and one-shot gates for ordinary loads)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17269696 (`a54/`) ran on November 10 at 18:49:32–18:49:36 EST. Source `../b300-2026-11-03/T879/test.cu` (md5 3c40648b), built with CUDA 13.3 for sm_80 (SASS in `../b300-2026-11-03/T879/test-80.sass`, audited there). One process under a 180 s kill; `SANITY OK`, `rc=0`; the GPU was the job's own.

**Results.**
- LB calibration (1,1) = 782 of 1,728,000 (0.045%), with no rendezvous timeouts.
- All five question rows had 0 instances with any nonzero read, the spin rows 0 early exits, and the negative control 0.
- The zeros are compiler-ordered, as on the B300 and H200 (R167). The sm_80 SASS keeps the gate in every launched arm and if-converts `V_ONE_W` into a predicated STG. The pure weak spin is deleted.

## Job 17269863: T880 (write-to-write causality through a release/acquire link)

**Machine and run.** As job 17269696 (`<a100-node>`), job 17269863 (`a55/`), November 10, 18:50:39–18:51:38 EST. Source `../b300-2026-11-03/T880/test.cu` (md5 f44efc2f), built with CUDA 13.3 for sm_80 (SASS `../b300-2026-11-03/T880/test-80.sass`). One process through `w-test-80.sh`, which passes the README's A100 rows (`58 6:0 6:2 6:5 6:1`), under a 180 s kill; `SANITY OK`, `rc=0`; the GPU was the job's own.

**Results** (mode 6; inversions confirmed by the later strong re-read).
- Link 0 (calibration): 21 inversions in 97.2 M chained trials (2.2e-7; the README expected about 60).
- Link 2 (fences): 0 in 71.9 M. Fenced cycles per trial: T1 1,518, T2 1,467.
- Link 5 (link 0 padded to link 2's cycles): 0 in 71.0 M.
- Link 1 (`st.release`/`ld.acquire`): 0 in 82.2 M. T1 1,494, T2 727 cycles.
- No stray readings or start-barrier timeouts.
- **Decides nothing on the A100.** The delay-matched control does not fire, and the calibration's rate predicts only about 15 inversions in link 5 and 16 in link 2. The fenced links' delay alone closes this machine's window. The H200 decides (R167).

## Jobs 17272187, 17272452 and 17272551: T885, T885 test-b, T886 and T887 (warp collectives whose members run mismatched collectives)

**Machines and runs.**
- **a56:** job 17272187 on `<a100-node>`, November 10, 19:15:08–19:15:35 EST.
- **a57:** job 17272452 on `<a100-node>`, 19:22:35–19:23:03 EST.
- **a58:** job 17272551 on `<a100-node>`, 19:22:35–19:23:01 EST.
- **Common to all three.** NVIDIA A100-SXM4-80GB, driver 615.71.10. Built with CUDA 13.3 for sm_80 with `-DONLY=<row>`, one row per binary and per process, under a 30 s kill and the program's 10 s hang watchdog. `SANITY OK` before and after every row, including after each `HANG`, and every process ended `rc=0`. Each GPU was the job's own.
- **Sources.** `../../tests/T885/test.cu` (md5 75d25b66), `a57/b4/T885/test-b.cu` (md5 d2079bb6), `../../tests/T886/test.cu` (md5 8ebb3d53) and `../../tests/T887/test.cu` (md5 202da3bd). T885 test-b differs from T885 only by a `__nanosleep(100)` in lane 1's post-call spin (see the B300 record).

**Results** (864 one-warp CTAs × 5 launches = 4,320 CTA-trials per completed row).
- **Calibrations hold.**
  - The matched cross-site `shfl.sync.idx` (row 0 of T885, T885 test-b, T886 and T887) was early in all 4,320 trials, with values exchanged: lane 0 returned 96–182 cycles before lane 1's stamp.
  - The no-collective member (row 1 of T885, T885 test-b and T887) held lane 0 until lane 1 exited in all 4,320 trials, with `saw0` = 4,320.
- **T885 row 2 (mask 0x3 against lane 1's mask 0x2):** lane 0 was held until lane 1 exited in all 4,320 trials, in both builds. Lane 0's value was neither input (`other`); lane 1 read its own.
- **T885 rows 3 (shfl.idx against shfl.bfly) and 4 (vote.ballot against shfl.idx):** `HANG` in the first launch.
- **T886 rows 5 and 6** (the same mode and family mismatches, lane 1 first): `HANG` in the first launch.
- **T887 rows 7 and 8** (lane 0's mask 0x3 against lane 1's 0x7 or 0xffffffff, live members {0, 1} both times): `HANG` in the first launch.
- **Bearing.** The A100 is consistent with PTX's literal rendezvous (DSS2959 K1) for mask, mode, family and mask-value mismatches, in both arrival orders. No mismatched call completed early.

## Jobs 17274542 and 17274762: T894 and T895 (named-barrier zero counts; repeated named-barrier credits)

**Machine and runs.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17274542 (`a59/`, T894, November 10, 19:56:13–19:56:15 EST) and job 17274762 (`a60/`, T895, 19:56:49–19:56:50 EST). Built with CUDA 13.3 `-O3` for sm_80 (SASS in the B300 records' `test-80.sass`) from `../b300-2026-11-03/T894/test.cu` (md5 ee8bb346) and `../b300-2026-11-03/T895/test.cu` (md5 3d52dd2c), unchanged. One process each under a 60 s kill; `SANITY OK`, `rc=0`; the GPU was the job's own.

**Results.**
- **T894** (108 CTAs per launch, 124 launches). The no-barrier calibration read early in every trial (110,592 at 33, 48 and 64 threads; 221,184 at 80). Every question row (count omitted, runtime zero, rounded runtime count; sync and popc/and/or; three predicate patterns) had 0 errors and 0 early reads.
- **T895** (432 CTAs per row, `invalid` 0). Repeated arrivals (k = 2, 3, 4) and the tma-scale row completed with no rescue in 432 of 432 CTAs. Each extra control needed exactly one rescue in 432 of 432.
- **Bearing.** On the A100 as on the B300 and H200, a runtime count of zero is the omitted count, reductions count actual lanes, and every repeated arrival credits the barrier.

## Job 17274982: T896 (named-barrier reset of count and reduction mode)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17274982 (`a61/`) ran on November 10 at 20:01:29–20:01:32 EST. Built with CUDA 13.3 `-O3` for sm_80 (SASS `../b300-2026-11-03/T896/test-80.sass`) from `../b300-2026-11-03/T896/test.cu` (md5 685a2b4d), unchanged. One process under a 60 s kill; `SANITY OK`, `rc=0`; the GPU was the job's own.

**Results.** 216 CTAs × 32 iterations: bad_popc 0, bad_and 0, bad_or 0 and ctas 216. Barrier 1 took a fresh count and reduction mode each phase, as on the B300 and H200.

## Job 17275959: T900 (consecutive Boolean named-barrier phases)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17275959 (`a62/`) ran on November 10 at 20:22:35–20:22:36 EST. Built with CUDA 13.3 `-O3` for sm_80 (SASS `../b300-2026-11-03/T900/test-80.sass`) from `../b300-2026-11-03/T900/test.cu` (md5 2ed1ca65), unchanged. One process under a 60 s kill; `SANITY OK`, `rc=0`; the GPU was the job's own.

**Results.** 216 CTAs, 32 AND then 32 OR phases on barrier 1 at count 64: bad_and 0, bad_or 0, ctas 216. Each phase reset to its identity, as on the B300 and H200.

## Job 17277951: T903 (generic reduction atomicity across SMs and subnormal flush; bulk rows skipped)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17277951 (`a63/`) ran on November 10 at 20:54:01–20:54:03 EST. Built with CUDA 13.3 `-O3` for sm_80 (SASS `../b300-2026-11-03/T903/test-80.sass`) from `../b300-2026-11-03/T903/test.cu` (md5 a35b1617), unchanged. One process under a 60 s kill; `SANITY OK`, `rc=0`; the GPU was the job's own.

**Results** (432 CTAs, 4 per SM; 20 trials per row; every rendezvous on time). The bulk rows and the bulk subnormal row printed `skipped`, as designed.
- **The calibration fired.** `plain-rmw` lost 2,188,915 of 2,211,840 updates (elements ended at 275–301 of 27,648), and `plain-rmw-f16size` lost 68,485 of 69,120, with all 432 CTAs overlapping in every trial.
- **Every generic row was exact.** `red-u32` and `red-f32` (27,648 per element) and `red-f16` (864 per element, a CAS loop in the SASS) lost 0 updates in 20 of 20 trials, with peak overlap 432 of 432.
- **Subnormals.** `red.add.f32` and `atom.global.add.f32` flushed (element 0x00000000; the atom's returned old value 0x00000001). `atom.shared.add.f32` (a CAS loop with a non-flushing FADD) kept it (0x00000002). This is the same as on the B300.

## Job 17281136: T908 (exhaustive envelope sweep of the approximate f32 instructions)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17281136 (`a64/`) ran on November 10 at 21:32:06–21:32:08 EST. Built with CUDA 13.3 `-O3` for sm_80 (SASS `../b300-2026-11-03/T908/test-80.sass`, the same `MUFU` forms as the other builds) from `../b300-2026-11-03/T908/test.cu` (md5 bacaaa13), unchanged. One process under a 300 s kill; `SANITY OK`, `rc=0`; the GPU was the job's own.

**Results.** `inputs_total` = 7·2^32, and every instruction read `ptx_envelope=HOLDS`, with 0 over the bound, 0 special mismatches and 0 subnormal outputs from `.ftz` forms. Every bin count, worst input and worst output is bit-identical to the B300 (`../b300-2026-11-03/T908/`) and the H200: ex2 and div.full at most 2 steps, rcp 1, lg2 0.9615 of its 2^-22 bound. Sweeps took 42–71 ms each.

## Job 17281317: T909 (approximate-instruction fold sites)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17281317 (`a65/`) ran on November 10 at 21:34:20–21:34:21 EST. Built with CUDA 13.3 `-O3` for sm_80 (SASS `../b300-2026-11-03/T909/test-80.sass`: all 512 immediate sites folded, `MUFU` at run time) from `../b300-2026-11-03/T909/test.cu` (md5 b79a7073), unchanged. One process under a 60 s kill; `SANITY OK`, `rc=0`; the GPU was the job's own.

**Results.** These are the same as the B300 (`../b300-2026-11-03/T909/`), down to the printed differences: imm_ne_runtime 75, 75, 13 and 72 of 128, imm_ne_cr 0, and no inconsistent run-time copies. `one_function=REFUTED` holds for all four opcodes as compiled; the folded sites are correctly rounded and the run-time `MUFU` is 1 step low at those inputs.

## Job 17282132: T910 (empty commits in a cp.async group window)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-40GB, driver 615.71.10. Job 17282132 (`a66/`) ran on November 10 at 21:44:24–21:44:26 EST. Built with CUDA 13.3 `-O3` for sm_80 (SASS `../b300-2026-11-03/T910/test-80.sass`, the same group markers and waits as the other builds) from `../b300-2026-11-03/T910/test.cu` (md5 20795839), unchanged. One process under a 60 s kill; `SANITY OK`, `rc=0`; the GPU was the job's own.

**Results** (1,048,576 samples per mode and pass, two passes, `other` 0).
- **Question rows.** Mode 1 (one empty group, wait_group 1) and mode 2 (two empty groups, wait_group 2) were fresh in every sample.
- **Calibration.** Mode 0 (one group, wait_group 1) was old in every sample, so the window was open.
- **Delay rows.** The A100's copies finish sooner than the B300's: `nanosleep 32` left 6,024 and 7,106 old, and `nanosleep 128` left 0 and 730.
- **Controls.** Modes 3 and 5 were fresh, and modes 4 and 6 old, in every sample.
- **Reading.** The committed-ordinal rule is supported on the A100 as on the B300.

## Job 17282811: T913 (sign sweep of the approximate f32 instructions)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-40GB, driver 615.71.10. Job 17282811 (`a67/`) ran on November 10 at 21:52:53–21:52:55 EST. Built with CUDA 13.3 `-O3` for sm_80 (SASS `../b300-2026-11-03/T913/test-80.sass`, the same MUFU forms) from `../b300-2026-11-03/T913/test.cu` (md5 5c63fbd2), unchanged. One process under a 120 s kill; `SANITY OK`, `rc=0`; the GPU was the job's own.

**Results.** These are identical to the B300 (`../b300-2026-11-03/T913/`) and the H200. No wrong-signed nonzero result and no wrong-signed zero occurred for any of the seven instructions, and `judged_ex2` = 2^32 − 2^24 − 2. Zero results of ex2 and div.full occur exactly where the correctly rounded value underflows, with the exact value's sign.

## Job 17286365: T914 test-b (contraction at central-kernel shapes; row 5 skipped)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17286365 (`a68/`) ran on November 10 at 22:33:11–22:33:12 EST. Built with CUDA 13.3 `-O3` for sm_80 (SASS `../b300-2026-11-03/T914/test-b-80.sass`) from `../b300-2026-11-03/T914/test-b.cu` (md5 89a51735). That is `test.cu` with row 5 (`add.f32x2`, sm_100 or later) compiled only for sm_100+ and skipped on the host; nothing else changed. One process under a 60 s kill; `SANITY OK`, `rc=0`; the GPU was the job's own.

**Results.** Every result was inside N (`outsideN` 0, `outsideP` 0), with 3,992,368 separating elements. The choices are the same as the B300's:
- **Fused (every element):** rows 0–2 (direct `mul; add`/`sub`), row 7 (dot loop) and row 8 (`.ftz` subnormal products).
- **Separate (every element):** rows 3 and 4 (`selp`) and row 6 (C-level select).
- **Row 5** printed `skipped`.

## Job 17290824: T923 (16-bit promoted results reaching consumers), five ptxas releases

**Machine and run.** Della node `<a100-node>`, NVIDIA A100 80GB PCIe, driver 615.71.10. Job 17290824 (`a69/`) ran on November 10 at 23:39:10–23:39:17 EST. Five builds for sm_80 with `-O3` from `../b300-2026-11-03/T923/test.cu` (md5 dc0591ab), unchanged: CUDA 13.3, 13.2, 13.1, 13.0 and 12.9, newest first. SASS for these and 13.4 is in `../b300-2026-11-03/T923/test-80*.sass`. One process per build under a 120 s kill; `SANITY OK`, `rc=0`; the GPU was the job's own.

**Results.** The same split as on the B300 (`../b300-2026-11-03/T923/`).
- **13.3:** `question_not_narrow=0`, `calibration=fired`, with no control failures and no unstable result.
- **13.2, 13.1, 13.0 and 12.9:** `question_not_narrow=80`, all from row 4 (`neg.s16` → `setp.gt.s16`) at a = 0x8000.
  - Sign-extension-decisive: narrow 0, promoted 80. The promoted container +32768 compared greater than 0.
  - The sm_80 SASS shows why: these releases feed the 32-bit `IMAD.MOV -R` negate straight into `ISETP.GT`, where 13.3 and 13.4 put a `PRMT 0x9910` between them.
- **Every other question row:** narrow in all five builds. On sm_80, `max.u16` compiles to `IMNMX.U32` on operands narrowed by `LOP3 &0xffff`.

## Job 17290824: T924 (price of the cuco-insert seed-width and acq_rel claim edits)

**Machine and run.** As above, 23:39:17–23:39:29 EST. One process under a 300 s kill, built with CUDA 13.3 `-O3` for sm_80 from `a69/T924/test.cu` (md5 ef1656c1), unchanged.
- **SASS** (`a69/T924/test-80.sass`): V0 issues two plain `LDG.E`, the payload read below the empty-key branch. V1 issues one `LDG.E.64.STRONG.GPU`. V2 puts `MEMBAR.ALL.GPU; ERRBAR` before its `ATOMG.E.CAS.64.STRONG.GPU`.
- **Checks:** `checks ok (0 failed)`.

**Results** (21 paired rounds per shape; medians, with quartiles in parentheses):

| shape | V1/V0 (K1: one relaxed .b64 seed read) | V2/V0 (K3: acq_rel CAS) | V3/V0 (noise) | V0 ms/launch |
|---|---|---|---|---|
| dram-lf0.5 | 1.021 (1.010–1.042) | 1.039 (1.015–1.055) | 1.001 (0.988–1.016) | 3.82 |
| dram-lf0.9 | 1.449 (1.421–1.496) | 1.388 (1.333–1.416) | 1.006 (0.970–1.025) | 12.84 |
| l2-lf0.9 | 1.304 (1.274–1.344) | 1.340 (1.288–1.390) | 0.970 (0.958–1.000) | 0.591 |
| l2-dup | 0.748 (0.744–0.759) | 0.861 (0.856–0.875) | 1.008 (0.992–1.012) | 0.0329 |

**Reading.** On the A100, K1's edit is not free.
- **Long-chain shapes:** its price is about 45% (dram-lf0.9) and 30% (l2-lf0.9), and about 2% at dram-lf0.5. Each set of quartiles clears the noise row's.
- **Where the price comes from, an inference:** the strong `.gpu` load is served from L2. Long probe chains lose the L1 reuse of adjacent slots that V0's weak loads get, which is the README's prediction.
- **Contended duplicates (l2-dup):** V1 is 25% faster. A plausible but untested cause is fewer failed claims from stale L1 keys.
- **K3's acq_rel claim:** it costs about the same as K1 in the long-chain shapes.
- **Bias:** the proposal's bias note expects the harness to overstate each edit's share of the real kernel's time. The whole-kernel test-b (job 17292158, below) found it close on the A100 except under contention. The B300 and H200 rows are pending.

## Job 17292158: T924 test-b (K1's seed-width edit priced in the real cuco-insert kernel)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10 (CUDA 13.4 JIT). Job 17292158 (`a70/`) ran on November 10 at 23:59:14–23:59:37 EST. Two processes under 900 s kills; `SANITY OK`, `rc=0`; the GPU was the job's own.
- **The program.** `a70/T924/test-b.cu` (md5 028deb2a) was written here, at our request, from T924's README ("A whole-kernel price would patch the captured PTX ... and load it through the driver JIT").
  - It embeds `kernels/in-scope/cuco-insert.ptx` (md5 9ceaf06d) verbatim and builds each variant by replacing exact, checked lines.
  - Each variant is JIT-compiled by the driver and launched as cuco does: 128 threads, one thread per input.
  - Host code is built with CUDA 13.3 for sm_80 and linked with `-lcuda`.
- **Variants:**
  - **V0:** the unedited kernel, retargeted from `.target sm_90a` to `sm_80`. The body uses nothing newer than `redux.sync`.
  - **V1 (K1):** the key read at :96 and :495 becomes one `ld.relaxed.gpu.global.b64`, and the payload reads at :159 and :561 take its high half.
  - **V2 (K3):** `acq_rel` on the 64-bit claim CAS at :414 and :816.
  - **V3:** A/A, V0 loaded as a second module.
- **Shapes:** T924's four, each in both the insert-only and erase-aware configurations.
- **Checks:** the final tables are checked with an independent xxhash64 replica.
- **SASS:** `a70/T924/sass-audit-b.txt` and the offline `cuco-v*.sass`.

**Results** (21 paired rounds; medians, with quartiles in parentheses; `checks ok (0 failed)` in both processes; A/A medians 0.988–1.004):

| shape | config | V1/V0 (K1), process 1 / 2 | V2/V0 (K3) | V0 ms/launch |
|---|---|---|---|---|
| dram-lf0.5 | insert-only | 1.029 (1.028–1.030) / 1.032 (1.030–1.033) | 1.060 / 1.091 | 3.08 |
| dram-lf0.5 | erase-aware | 1.029 / 1.028 | 1.061 / 1.061 | 3.05 |
| dram-lf0.9 | insert-only | 1.426 (1.424–1.426) / 1.426 (1.424–1.427) | 1.488 / 1.487 | 7.80 |
| dram-lf0.9 | erase-aware | 1.365 / 1.364 | 1.421 / 1.420 | 8.23 |
| l2-lf0.9 | insert-only | 1.274 (1.259–1.292) / 1.264 (1.249–1.283) | 1.211 / 1.216 | 0.435 |
| l2-lf0.9 | erase-aware | 1.317 / 1.325 | 1.193 / 1.191 | 0.508 |
| l2-dup | insert-only | 0.817 (0.811–0.819) / 0.815 (0.807–0.821) | 1.151 / 1.147 | 0.033 |
| l2-dup | erase-aware | 0.850 / 0.849 | 1.138 / 1.143 | 0.035 |

**Reading.** In the real kernel on the A100, K1 costs about 3% at load 0.5, 36–43% at load 0.9 beyond L2, and 26–33% at load 0.9 in L2. It is 15–18% faster under contended duplicate claims. That is close to T924's harness on the same machine in the three shapes without contention (harness 1.02, 1.45 and 1.30), so there the harness did not overstate the edit's share. Under contention the harness's speedup was larger than the real kernel's (0.75 against 0.82–0.85). K3 costs 6–49%.

## Job 17293571: T930 (integer div and rem by a zero divisor)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17293571 (`a71/`) ran on November 11 at 00:16:29 EST. Built with CUDA 13.3 `-O3` for sm_80 (SASS `../b300-2026-11-03/T930/test-80.sass`, the same zero-divisor selects and constant folds as the other targets) from `../b300-2026-11-03/T930/test.cu` (md5 f0a22a98), unchanged. One process under a 60 s kill; `SANITY OK`, `rc=0`; the GPU was the job's own.

**Results.** These are identical, line for line, to the B300's (`../b300-2026-11-03/T930/`).
- `div` and `rem` by zero return all ones of the width at every type and in every variant, with `variants_agree=yes` for all 12 operations.
- `CALIBRATION OK` (660 of 660).
- MIN / −1 wraps to MIN with remainder 0 at all three signed widths.

## Job 17296877: T939 (partial source sizes in non-bulk cp.async)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100 80GB PCIe, driver 615.71.10. Job 17296877 (`a72/`) ran on November 11 at 01:18:56 EST. Built `-O3` for sm_80 under CUDA 13.3 and 12.9 from `../b300-2026-11-03/T939/test.cu` (md5 82ddc728), unchanged. The SASS is `../b300-2026-11-03/T939/test-80.sass` and `test-80-129.sass`: one zero-filling `LDGSTS` per copy, with the partial size carried in the source address's low bits, as on every other target. Two processes ran under 120 s kills; `SANITY OK`, `rc=0`; the GPU was the job's own.

**Results.** These are identical, line for line and `bytes=` dumps included, to the B300's (`../b300-2026-11-03/T939/`).
- 224 `ROW` lines with `errors=0 guard=0`, and `SUMMARY bytes=229376 errors=0`, in both builds.
- Partial runtime and immediate source sizes give PTX's prefix: the source's first n bytes, then zeros to N.

## Job 17315855: T833, T855, T945, T946, T952, T954 test-b and T955

**Machine and run.** Della node `<a100-node>`, NVIDIA A100 80GB PCIe, driver 615.71.10. Job 17315855 (`a73/`) ran on November 11 at 07:02:09–07:02:25 EST, one process per binary under 120–300 s kills, sanity before and after each, the GPU the job's alone.
- **Builds:** `-O3` for sm_80 under CUDA 13.3 (and 12.9 for T945, T946, T952 and T955), from the B300 records' sources: `T833/test.cu` and `test-b.cu`, `T855/test.cu`, `T945`, `T946`, `T952`, `T954/test-b.cu` (I0 only), `T955`. The SASS is in each B300 record (`test-80*.sass`).
- **Exit status:** every process `rc=0`, `SANITY OK`.

**Results.**
- **T833** (mbarrier word bytes, `test` and `test-b`): the post-`inval` words are FRESH1 `0x7fffffff3fffffff`, FRESH2 `0x7ffffffe3ffffffe`, PHASE1 `0xffffffff3fffffff`, PEND2 `0x7fffffff3ffffffe`, PHASE2 `0x7fffffff3fffffff`. The live reads track the state: `0x7fffffff3fffffff` after init, `0xffffffff3fffffff` after phase 0, `0x7fffffff3fffffff` after phase 1. sm_80's barrier is software state (`ATOMS.ARRIVE.64`). Timeouts 0.
- **T855** (live-word loads, native form): LIVE_LOAD `early=0 timeout=0` over 3,538,944 phases and 905,969,664 loads, DUMMY_LOAD and QUIET the same, EARLY_COMPLETE_CAL `early=230,031,360`.
- **T945** (F16-D cells): V0–V5 `3C00, 4600, 3C01, 3C00, 3C01, 3C00` in both builds. That is ampere-f16-rn 6/6, `blocks-disagreeing=0`, stray elements 0.
- **T946** (`.nc` at launch boundaries): `plain_noncurrent=0 event_noncurrent=0 same_launch_bad=0` in both builds.
- **T952** (po6):
  - Cross-SM `(1,1)` fired only in the flooded cold row: 16,417 and 16,515 (13.3), 16,602 and 16,572 (12.9) of 2,211,840. Resident and cold rows without the flood read 0.
  - Every cross-SM pair shared `smid/2`, a likely TPC pair.
  - Same-CTA and two-CTAs-on-one-SM rows read 0 in every row of 4,423,680. The `.cta` fence (a bare `MEMBAR.ALL.CTA` here) read 0 everywhere, but the fenced rows ran without the flood, where even the unfenced cross-SM rows read 0, so those zeros are uncalibrated.
- **T954 test-b:** I0 trips 2 and 4 `done=4096 err=0`. The sm_80 SASS of `test.cu` splits I1's barrier per entry, as on every target.
- **T955:** every row `done=4096 err=0` in both builds. The retry loops are deleted in the SASS.

## Job 17317556: T958 and T959

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17317556 (`a74/`) ran on November 11 at 07:43:10–07:43:14 EST, one process per binary under 120 s kills, sanity before and after each, the GPU the job's alone. Built `-O3` for sm_80 under CUDA 13.3 from the B300 records' sources, unchanged (T958 md5 002737bb, T959 c81a6177). The SASS is in each B300 record (`test-80.sass`). Every process `rc=0`, `SANITY OK`.

**Results.**
- **T958** (default build): `VALUES 33800000 33800000 | ffffffff ×4 | ffffffff ×4 | ffffffffffffffff ×2 | 0`. Contraction fused, division by zero all ones, and V7 narrow (sm_80's 13.3 SASS sign-extends the negation again before the compare, as 13.3 does on sm_103a). O1 `wrong 0 of 1,894,400`; O2 skipped (no bulk copies before sm_90); O3 `wrong lanes 0 of 64`.
- **T959:** `uniform-guard loops: wrong lanes 0 of 6400`. The sm_80 SASS keeps all four loops with one `BAR.SYNC` each.

## Job 17321632: T964 and T966

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17321632 (`a75/`) ran on November 11 at 08:53:41–08:54:20 EST, under 600 s (T964) and 120 s (T966) kills, sanity before and after each, the GPU the job's alone. Built `-O3` for sm_80 under CUDA 13.3 from the proposals' sources, unchanged (T964 md5 31f83c2c, T966 31a49fa8). The SASS is in each B300 record (`test-80.sass`). Every process `rc=0`, `SANITY OK`.

**Results.**
- **T964** (100 launches per mode, one per process): `ok=1024 timeout=0` in every launch of both modes. `max_cycles` was 915–1,194 in mode 0 and 67,241–67,575 in mode 1, the writer's longest delay (66,474 cycles) plus 770–1,100. The sm_80 SASS has a ptxas `YIELD` in lane 0's polling loop, as every build does.
- **T966** (two processes, 2,211,840 threads per partner distance): `generic_own`, `ldlocal_own`, `isspacep_local`, `control_partner` and `same_base` all equal the thread count at distances 37, 128 and 255 in both processes; every `former` and `neither` count is 0.

## Job 17331859: T969, T970, T971, T973, T974 and T975

**Machine and run.** Della node `<a100-node>`, NVIDIA A100 80GB PCIe, driver 615.71.10. Job 17331859 (`a76/`) ran on November 11 at 10:55:03–10:55:12 EST.
- **How:** one process per binary under 120–600 s kills, sanity before and after each, the GPU the job's alone. Built `-O3` for sm_80 under CUDA 13.3 from the proposals' sources.
- **T971** ran its A100 form (`test-a100.cu`: the bulk family, which needs sm_90, compiled out).
- **T973** ran its A100 form (`test-a100.cu`: row 6, `prefetch.tensormap`, compiled out) and that form's test-b (the null address passed as an argument).
- **T970** ran four processes, starting at each question row.
- **SASS** is in each B300 record (`test-80.sass`).

**Results.**
- **T969:** `bad=0` for n = 0, 4, 8, 12 and 16. Prefix copied, suffix zero-filled, tail untouched, as on the B300.
- **T970:** no fault in any question row. Q0/Q1 used a freed 64 MiB allocation and Q2/Q3 never-mapped low addresses, with src-size 0 or `ignore-src`. Every row wrote exact zeros, the calibrations were exact, and the trap row reported `cudaErrorLaunchFailure`. K2 holds on sm_80, the target c47 is compiled for.
- **T971:** the unhinted reference and policies `0`, `EVICT_NORMAL`, `EVICT_FIRST` and `EVICT_LAST` copied all 16,777,216 words correctly. The all-ones policy raised `an illegal instruction was encountered` and ended the process, as on the B300. The rows after it did not run here.
- **T973:** every row completed with no fault, in both forms: plain, generic and `prefetchu` prefetches of the unmapped range, the null forms, and the 2^20-prefetch stress row. `ld.global.L2::256B` and `cp.async.cg.L2::256B` returned `0x5a5a5a5b`. Row 6 was skipped (no `prefetch.tensormap` before sm_90). ptxas 13.3 compiles `test.cu`'s constant-null prefetch for sm_80; it crashes only for sm_90a and later.
- **T974:** A1 (L1 prefetch, relaxed) 0 stale; A3 (`ld.global.ca`, relaxed) 10,055 quiet and 9,908 flooded of 16,384; every acquire row 0. Uncalibrated for the prefetch, as on the B300. Writer and reader were on SMs 0 and 2.
- **T975:** every row 0 of 8,192, calibrations included. Uncalibrated.

## Job 17340283: T979 test-b, T980, T982, T983 and T987

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17340283 (`a77/`) ran on November 11 at 13:04:44–13:05:08 EST.
- **How:** one process per binary (T980 twice) under 300 s kills, sanity before and after each, the GPU the job's alone. Built `-O3` for sm_80 under CUDA 13.3 from the B300 records' sources: T979 as its test-b (volatile backlog and flood stores), the others `test.cu`.
- **SASS** is in each B300 record (`test-80.sass`, `test-b-80.sass`).

**Results.**
- **T979 (test-b):**
  - R3 (calibration, first and last) stale in 56,613,504–56,613,592 of 56,623,104 own-slot checks and 1,755,018,624–1,755,021,352 of 1,755,316,224 other-lane checks.
  - **R4c 15,400,924 of 1,755,316,224**, while R0, R1, R1x and R4 read 0. R2 is skipped below sm_90 (no `.relaxed` arrive).
  - As on the H200, R4's zero is credited to the rendezvous. The release cannot be separated here.
- **T980** (two processes, identical): V0 1,577.5, V1 1,569.1 (×0.9947), V2 1,563.5 (×0.9911) cycles per round. Both edits are free on the A100.
- **T982:** executing thread 64, forming 0, neither 0, shared partner 64. Thread-relative, as on the B300 and H200.
- **T983:** the f8 forms (e4m3x2, e5m2x2 and the e4m3 unpack) are compiled out below sm_89 (`ran=0`). f16x2, bf16x2, f16 and f32-from-f16 read 0 mismatches over every input, with NaN outputs 0x7fff and 0x7fffffff, and the control fired. The same as the B300.
- **T987 (test.cu):** every row early 96,000, calibrations included, about −20.5 µs. This is the `BAR.SYNC.DEFER_BLOCKING` timer artifact found on the B300 (T987 record); the A100's test-b is job 17340892.

## Job 17340892: T987 test-b

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17340892 (`a78/`) ran on November 11 at 13:11:46–13:11:50 EST, two processes under 300 s kills, sanity before and after, the GPU the job's alone. The binary is T987's test-b for sm_80 under CUDA 13.3. Its timer read follows `BAR.SYNC.DEFER_BLOCKING 0x0; LDS; ISETP; BRA`, as on the B300 (`test-b-80.sass`).

**Results** (both processes; `%globaltimer` advances in 1,024 ns steps on this A100):
- **cal-nospin:** early 96,000.
- **cal-timed:** early 5,718 and 5,687, median 0.
- **The four question rows** (acquire, relaxed, volatile, atom spin): early 0, minimum `t_pass − t_set` 0 ns in both processes.
- **Ordering:** warp 1's exit preceded warp 0's pass in every trial, and warp 0 passed 20,480 ns (median) after reaching the barrier.
- **What the timer can resolve:** an exit counted less than one timer step early would not show. The calibration straddles the boundary at this resolution.

## Job 17342268: T990 (test.cu and test-b) and T991

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17342268 (`a79/`) ran on November 11 at 13:26:08–13:26:15 EST, one process per binary under 300 s kills, sanity before and after each, the GPU the job's alone. Built `-O3` for sm_80 under CUDA 13.3 from the B300 records' sources; the SASS is in each B300 record (`test-80.sass`, `test-b-80.sass`).

**Results.**
- **T990 (test.cu):** every row early 96,000 (early by 2 µs 96,000), about −20.5 µs: the `BAR.SYNC.DEFER_BLOCKING` timer artifact (T987).
- **T990 (test-b):**
  - cal-nospin: early 96,000.
  - cal-timed: early 42,285, early by 2 µs 29,885, median 0, spread −6,144 to +4,096 ns.
  - The four question rows: early 0 and early by 2 µs 0, every diff 0 or +1,024 ns (the timer's step), 0 timeouts.
  - Held at this timer's resolution, as T987 test-b (job 17340892).
- **T991** (108 CTAs × 20,000 epochs × 5 launches = 10,800,000 epochs per row):
  - DIRECT 0 stale; CHAIN 0 stale, twice.
  - CALIB 1,645,720 and 1,647,006 stale (15%); CALIB_D 10,799,999. Aborts 0.
  - **CALIB is a real calibration here.** On sm_80 the plain arrive is `MEMBAR.ALL.CTA; ATOMS.ARRIVE.64`, and CALIB still fired, so that membar does not wait for the thread's outstanding `LDGSTS`.
  - **Coverage:** the first earlier-phase chain run on the A100, with the same result as the B300's.

## Job 17344786: T993

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17344786 (`a80/`) ran on November 11 at 14:00:24–14:00:32 EST, two processes under 300 s kills, sanity before and after each, the GPU the job's alone. The binary is T993's `test.cu` for sm_80 under CUDA 13.3 (`test-80.sass` in the B300 record).

**Results** (both processes; 54 cross-SM pairs and 108 same-SM pairs, 80 launches × 512 trials):
- **Every row:** `(1,1)` = 0 in every geometry and fence. That includes the cross-SM unfenced calibration, run first and last: `(0,1)` 278,317–569,801 and `(1,0)` 481,015–571,006 there, `(1,1)` 0.
- **Why:** as on the B300, ptxas if-converts the branch into stores predicated on `r & 1`, computed after the load returns, so the measured store follows its load's return and `(1,1)` cannot occur.
- **Placement note:** every cross-SM pair here shares an SM pair (`pairs_smid_pair_shared` 4,320 of 4,320). Void as compiled, as on the B300.

## Job 17345758: T996 test-b

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17345758 (`a81/`) ran on November 11 at 14:19:05–14:19:07 EST, two processes under 300 s kills, sanity before and after each, the GPU the job's alone. The binary is T996's `test-b.cu` (md5 8ecd0673) for sm_80 under CUDA 13.3 (`test-b-80.sass` in the B300 record).

**Results** (both processes; one launch per row, 3,519–3,702 usable cross-SM pairs per row, 32 words each):
- **Rows 0, 1 and 2:** 0 stale words in both processes. Row 0 is the per-lane-release control, row 1 lane 0's release after `bar.warp.sync`, row 2 the same without it.
- **Row 3 (calibration: the flag first, then the late stores):** 101,565 and 96,161 stale words, 82–86% of its words.
- **SASS:** as on the B300, rows 1 and 2 execute the same instructions. The 32 payload stores are one warp-wide `STG.E.STRONG.GPU`, then lanes 1–31 exit and lane 0 runs `MEMBAR.ALL.GPU; ERRBAR; STG.E.STRONG.GPU` (sm_80 has no `CGAERRBAR`). So the zero is same-warp issue order, the README's weak case, as on the B300.

## Job 17349744: T1000 and T1001

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17349744 (`a82/`) ran on November 11 at 14:58:58–14:59:04 EST, two processes per test under 300 s kills, sanity before and after each, the GPU the job's alone. The binaries are T1000's and T1001's `test.cu` (md5 ef8a35d6 and 04d43cf3) for sm_80 under CUDA 13.3 (`test-80.sass` in the B300 records).

**Results** (2,654,208 threads per row per process: 256 × 864 CTAs × 12 launches; both processes alike):
- **T1000 `same`:** 2,654,196 mismatches. Word 0 is a never-written R5 (0 in 511,488 threads) and word 1 the global thread index. The 12 matches are the launches' thread 0, where both were 0.
- **T1000 `pred`:** both stores ran in 1,350,752 and 1,350,880 threads (about 51%), neither in none.
- **T1000 `path`, `arith`, `bra`:** 0 mismatches. `path` read one stale register at both points (0x1e488000 in the first thread). sm_80 compiles `arith` from two registers (v from a stale R2, compared with the stack pointer R1), but the values never coincided (v = 0x1e488001).
- **T1000 `ctrl`** 0; **`cal`** 2,654,208 (the stack pointer 0x00fffdc0, then the thread index).
- **T1001 `copy`:** 2,654,196 mismatches, as `same`. **`copyarith`** 0 (0x1e488001 at both points); **`ctrl`** 0.
- **So the A100 agrees with the B300:** R1 refuted by `same` and `pred`, R2 by `copy`.

## Job 17350499: T1002 test-b

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17350499 (`a83/`) ran on November 11 at 15:07:24–15:07:26 EST, two processes under 300 s kills, sanity before and after each, the GPU the job's alone. The binary is T1002's `test-b.cu` (md5 94d757fb) for sm_80 under CUDA 13.3 (`test-b-80.sass` in the B300 record). Only the `cp.async` rows run; the bulk rows need sm_90.

**Results** (108 CTAs, one trial each, both processes alike):
- **Calibration** (count-two barrier, one arrival): stalled in 108 of 108.
- **Reference** (issuer waits): completed 108 of 108, mean 2,175 and 2,182 cycles.
- **QUESTION** (the issuing warp exits after 64 `cp.async` and `arrive.noinc`): completed 108 of 108, no stall, no destination mismatch, mean 1,329 and 1,327 cycles. On sm_80 too, `ARRIVES.LDGSTSBAR.64` is followed by `NOP; EXIT` with no wait. As on the B300: U plausible, A not refuted.

## Job 17351758: T1008 (T124 rerun under driver 615.71.10)

**Machine and run.** Della node `<della-node>`, NVIDIA A100-PCIE-40GB, driver 615.71.10. Job 17351758 (`a84/`) ran on November 11 at 15:33:09–15:33:38 EST, two processes under 300 s kills, sanity before and after each, the GPU the job's alone. The binary is T124's own sm_80 build (`bin-80/T124`, CUDA 13.3, the one behind the table above), copied unchanged; its `fence.acq_rel.cta` and `st.release.cta` lower to a bare `MEMBAR.ALL.CTA`. The November 5 run was on `<a100-node>`, an A100-SXM4-40GB, under 610.57.04.

**Results** (cross-SM pairs, (1,1) of 7,776,000 per row; both processes):

| row | 610.57.04 (Nov 5) | 615.71.10, run 1 | run 2 |
|---|---|---|---|
| load-buffering calibration | 3,516 | 3,660 | 3,584 |
| **`fence.acq_rel.cta`** (bare `MEMBAR.ALL.CTA`) | **3,517** | **3,513** | **3,546** |
| `st.release.cta` | 3,466 | 3,504 | 3,376 |
| `fence.acq_rel.gpu` | 0 | 0 | 0 |
| 64- / 512-cycle spin | 2,933 / 1,218 | 3,068 / 1,212 | 2,908 / 1,209 |
| store buffering (0,0) | | 3,649 | 3,612 |

**So the A100's bare `MEMBAR.ALL.CTA` did not change with the driver:** it still load-buffers at the calibration's rate, where the B300's ptxas 12.9 lowering of the same fence went from load-buffering to holding (R191, T305). The change R191 found is not shared by this A100 node under the same driver. The SKU differs from November 5's (PCIe against SXM4).

## Job 17351928: T1011 (shared-window placement, sm_80)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17351928 (`a85/`) ran on November 11 at 16:19:22–16:19:28 EST, four processes (sm_80 SASS at `.align 16` and 1024, PTX-only through the driver's JIT at both) under 300 s kills, sanity before and after each, `rc=0`, the GPU the job's alone. Binaries are the B300 record's `a80-*` builds (CUDA 13.3; md5 in `a85/b4/T1011/md5.txt`, `test.cu` md5 602fdced, the record's).

**Results** (216 CTAs per launch, three launches, dynamic sizes 0, 16, 4,096 and 102,400; no clusters on sm_80; `routeMismatch` 0 and `staticCheckBad` 0 in every row; one value per row in every build and path):

| row | window at `.align 16` | at `.align 1024` |
|---|---|---|
| K0 (no static) | 0x0 | 0x0 |
| K1, K2, K4, K5 | 0x10 | 0x400 |
| K3 (1,040 B static) | 0x410 | 0x800 |
| K6 (1,008 B static) | 0x3f0 | 0x400 |
| K7 (1,024 B static) | 0x400 | 0x400 |

**So the A100 lays out shared memory 0x400 lower than the B300:** the static block starts at 0x0 and the 1 KiB reserved region sits after the CTA's allocation (`%reserved_smem_offset_begin` = `%total_smem_size`), where the B300 puts it first. K0's window is still ≡ 0 mod 1024 (at 0x0), and the placement after statics is contiguous with the same residues (K6: 1008). Full reading in the B300 record's T1011.

## Job 17354447: T1019 test-b (async service under flood, cp.async rows)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17354447 (`a86/`) ran on November 11 at 16:50:07–16:50:09 EST, one process under a 300 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-b-80` (CUDA 13.3; md5 in `a86/b4/T1019/md5.txt`). On sm_80 only the cp.async rows run (the bulk path needs sm_90).

**Results** (108 CTAs of 16 warps; warp 0 lane 0 issues 64 `cp.async.cg` and `cp.async.mbarrier.arrive.noinc`, then exits in the question; 14 warps flood shared memory): calibration stalled 108 of 108; reference 6,912 completed (mean 6,167 cycles); **question 6,912 of 6,912 completed, 0 stalls** (mean 5,450, max 6,636). The issuer's SASS is 64 LDGSTS, ARRIVES.LDGSTSBAR.64, EXIT with no wait. Full reading in the B300 record's T1019.

## Job 17354900: T1022 (two arrive sites in one warp)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17354900 (`a87/`) ran on November 11 at 16:50:42–16:50:50 EST, five processes (cases 0 to 4) under 60 s kills, sanity before and after each, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-80` (CUDA 13.3; md5 in `a87/b4/T1022/md5.txt`); its two arrive sites stay two ATOMS.ARRIVE instructions, one in each arm of a branch. The job script keeps a stale comment line from a86's; the command is T1022's.

**Results** (592 one-warp CTAs, count-16 barrier): case 0 `(1,0)` in all 592; case 1 (one arrive of 32 lanes) `unspecified launch failure`; **cases 2, 3 and 4 `(0,1)` in all 592, no error**, as on the B300. Full reading in the B300 record's T1022.

## Job 17358196: T1033 test-b and T1035 test-b

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17358196 (`a88/`) ran on November 11 at 18:08:50–18:08:55 EST, one process per test under a 120 s kill, sanity before and after each, the GPU the job's alone. Binaries: the B300 records' `test-b-80` (CUDA 13.3; md5 in `a88/b4/*/md5.txt`, T1033's in `a89/`).

**Results.** T1033 test-b: `an illegal memory access`, `rc=1`, sanity after still OK; the inherited shared-memory size bug, fixed in test-c (job 17358347). T1035 test-b (108 SMs): rows 0, 1 and 3 read 0 bad words (3,732–3,783 cross-SM pairs); row 2, the calibration, 109,179 of 3,778 pairs' words. As on the B300 and H200, the warp reconverges before the stores and `bar.warp.sync` emits nothing (sm_80 SASS in the B300 record), so rows 1 and 3 are the same code: a null for S against P.

## Job 17358347: T1033 test-c (exited cp.async issuer and a CTA barrier)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17358347 (`a89/`) ran on November 11 at 18:13:30–18:13:31 EST, one process under a 120 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-c-80` (CUDA 13.3; md5 in `a89/b4/T1033/md5.txt`).

**Results** (108 CTAs, 442,368 sampled words per mode): calibration (live issuer raises a flag) A 268,028; barrier control (live issuer joins `bar.sync 0`) A 314,336; reference (`cp.async.wait_all`, exit) all B; **question (issuer exits, siblings pass `bar.sync 0`) all B**. As on the B300 and H200: the exited issuer's pending `cp.async` writes always landed before the siblings' overwrite, while a live issuer's barrier did not hold them.

## Job 17361476: T1038 and T1042 test-b

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-40GB, driver 615.71.10. Job 17361476 (`a90/`) ran on November 11 at 19:07:38–19:07:45 EST, one process per row or mode under a 60 s kill, sanity before and after each, `rc=0`, the GPU the job's alone. Binaries: the B300 records' `test-80` (T1038) and `test-b-80` (T1042), CUDA 13.3 (md5 in `a90/b4/*/md5.txt`).

**Results.** T1038 (432,000 trials per row): calibration and question both 0 lane-1 and 0 observer timeouts; the sm_80 question reconverges before one `ATOMS.ARRIVE.64` for both lanes, as on the B300. T1042 test-b: mode 1 `timeout=0 gate=1 done=1`; mode 0 (the unbounded question) completed, `gate=1 done=1`; mode 2 `timeout=1 gate=0`, which its source forces (fixed in test-c, job 17361775).

## Job 17361775: T1042 test-c mode 2 (bounded store-after-reconvergence question)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-40GB, driver 615.71.10. Job 17361775 (`a91/`) ran on November 11 at 19:56:48–19:56:52 EST, one process under a 60 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-c-80` (CUDA 13.3; md5 in `a91/b4/T1042/md5.txt`).

**Results.** Mode 2 `timeout=0 gate=1 done=1`: lane 0's store after the reconvergence point happened while lane 1 was still in its bounded spin, as on the B300 and H200.

## Job 17362700: T1048 (store after a divergent join)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-40GB, driver 615.71.10. Job 17362700 (`a92/`) ran on November 11 at 19:56:48–19:56:52 EST, one process under a 120 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-80` (CUDA 13.3; md5 in `a92/b4/T1048/md5.txt`).

**Results.** CAL 256/256, QUESTION_COMPLETE 256/256, QUESTION_TIMEOUT 0/256, as in every B300 build.

## Job 17363698: T1049 and test-b (CAS spins and RMWs under a storm of failing CASes)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-40GB, driver 615.71.10. Job 17363698 (`a93/`) ran on November 11 at 19:56:48–19:56:59 EST, one process per source under a 120 s kill, sanity before and after each, `rc=0`, the GPU the job's alone. Binaries: the B300 record's `test-80` and `test-b-80` (CUDA 13.3). `a93/b4/T1049/md5.txt` also lists `test-c.cu` and `test-c-80`, copied there after submission and not run: Slurm ran the script as submitted.

**Results** (108 SMs, grid 864 × 128, 1,648 storm warps needed). Every row in both runs had `timeouts=0`, `bad=0` and `lost=0`, and the M3 observer did not time out.
- **M1** (c47's CAS spin). Under `failcas`, waits averaged 6.9–8.1 ms, including the storm's ramp, and red-to-observation was at most 0.23–0.29 ms; alone, 1 µs.
- **M2** (d06's lock). Under `failcas`, waits averaged 0.48 ms (max 5.3 ms); alone, 2.7 µs.
- **M3** (an exchange). Under `failcas`, 42.7k–42.8k cycles on average (max 74k); alone, 435.
- **The controls.** test-b's per-lane `add0` storm gave the same magnitudes (M1 lat 0.23 ms, M2 0.44 ms, M3 44.5k cycles). test.cu's warp-aggregated `add0` read near `none` (8 µs, 21 µs, 1.9k cycles). The A100 showed none of the B300's millisecond tails.

## Job 17365173: T1053 (release through another CTA's relaxed RMW of a counter)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17365173 (`a94/`) ran on November 11 at 20:53:47–20:53:49 EST, one process under a 120 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-80` (CUDA 13.3; md5 in `a94/b4/T1053/md5.txt`).

**Results** (stale / eligible; 0 timeouts and 0 relay timeouts; 14,243–15,253 of 16,384 groups on three SMs):
- **Questions:** mode 1 (relaxed gpu CAS relay, acquire poll) **0 / 122,014**; mode 6 (relaxed read, then `red` relay) **0 / 54,913**.
- **Baseline and beyond-PTX row:** mode 2 (no relay) 0 / 206,369; mode 3 (cta-scope CAS relay) 0 / 120,178.
- **Calibrations:** mode 0 (relaxed poll) 1,964 / 129,589 (1.5%); mode 4 (writer unfenced, direct) 285 / 35,802 (0.8%); mode 5 (writer unfenced, through the relay) 67 / 20,216 (0.33%).

Mode 5's rate predicts about 400 stale reads in mode 1 had the relay not carried the writer's release; there were none.

## Job 17370424: T1062 (two virtual mappings of one allocation)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17370424 (`a95/`) ran on November 11 at 22:51:04–22:51:06 EST, one process under a 300 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-80` (CUDA 13.3; md5 in `a95/b4/T1062/md5.txt`).

**Results** (`aliased=1`; 108 CTAs, 4,000 trials, 8 launches; no timeouts; 432 of 432 pairs on two SMs):
- **Alias rows without `fence.proxy.alias`:** **stale in all 110,592,000 trials** in Q1 (one thread, store through VA1, reread through VA2) and in Q3 (two warps across `bar.sync`).
- **Same address and fenced:** S1, S2, Q2 and Q4 read 0.
- **Cross-SM:**
  - The calibration C1 was stale in 55,296,000 of 55,296,000.
  - S3, Q5 (acquire, alias) and Q6 read 0.

As on the B300 and H200, a store through one mapping never reached a later weak load through the other within the SM until an L1 invalidation, so the A100 refutes byte identity too. The SASS (`hardware/b300-2026-11-03/T1062/test-80.sass`) lowers `ld.global.ca` to `LDG.E.STRONG.SM` and `fence.proxy.alias` to `MEMBAR.SC.GPU` or `.SYS`, then `CCTL.IVALL`.

## Job 17377332: T1066 (the price of d06's count-race edits)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17377332 (`a96/`) ran on November 12 at 00:52:21–00:52:24 EST, one process under a 300 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-80` (CUDA 13.3; md5 in `a96/b4/T1066/md5.txt`).

**Results** (ratio to V0 of the median and of the minimum over 21 rotated rounds; the A100's event timer moves in steps of about 1 µs, 0.17% of a G = 64 launch and 0.65% of a G = 256 one):

| G | V1 (`bar.sync` after the read) | V2 (store after the barrier) | V3 (`ld.relaxed.gpu`) | V4 (null) |
|---|---|---|---|---|
| 64 (574.5 µs) | 1.0000; 0.9982 | 0.9893; 0.9911 | 1.0000; 0.9982 | 1.0000; 0.9982 |
| 256 (155.6 µs) | 1.0000; 1.0000 | 1.0000; 1.0000 | **1.0132; 1.0132** | 1.0066; 1.0066 |

V1 cost nothing at either group count. V3 read two timer steps above V0 at G = 256 (157.7 against 155.6 µs, median and minimum alike), against V4's one step. That is about 1.3%, at the resolution's edge.

## Job 17380329: T1092 (a divergent writer's in-loop stores through another lane's release)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17380329 (`a97/`) ran on November 12 at 02:45:21–02:45:24 EST, one process under a 150 s kill (the job file's comment says 300 s; the command uses 150), sanity before and after, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-80` (CUDA 13.3; md5 in `a97/b4/T1092/md5.txt`).

**Results** (stale payload words over cross-SM checks; about 36,000–38,600 checks per row and delay band, the rest same-SM pairs, excluded; no timeouts):

| row | delay 0 | delay 256 | delay 2,048 |
|---|---|---|---|
| 0, each writer releases its own flag (PTX control) | 0 | 0 | 0 |
| **1, divergent stores, warp meet, lane 0's release (question)** | **0** | **0** | **0** |
| 2, lane 0 releases before the others store (calibration), two runs | 8,261; 8,773 | 24,698; 25,495 | all; all |
| 3, as row 1 with a relaxed flag | **56** | **24** | 0 |
| 4, no second meet, lane 0 releases | 8,696 | 25,718 | all |

Unlike on the B300, the relaxed flag of row 3 leaked here (56 and 24 words) while row 1's release never did. By the proposal's reading, a clean row 1 with row 3 firing is the stronger evidence for lane 0's release carrying lanes 1–3's stores. See the B300 record.

## Job 17380599: T1097 (cross-site warp sync and one-lane GPU release)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17380599 (`a98/`) ran on November 12 at 02:53:02–02:53:05 EST, one process under a 150 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-80` (CUDA 13.3; md5 in `a98/b4/T1097/md5.txt`).

**Results** (stale payload words over 13,392 cross-SM checks per row and gap, eight rounds, no same-SM pair, no timeout): row 0 (full-mask meet, then lane 0's release) 0; row 1 (the same meet, a relaxed common flag) 84 at gap 0, 143 at 128, 133 at 512, 108 at 2,048, 0 at 8,192; row 2 (release before the meet) and row 4 (singleton masks) all stale; row 3 (each writer releases) 0. The release orders what the relaxed flag after the same meet does not. See the B300 record.

## Job 17381915: T1103 (cross-site warp publication with latency-derived controls)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17381915 (`a99/`) ran on November 12 at 03:26:39–03:26:41 EST, one process under a 150 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-80` (CUDA 13.3; md5 in `a99/b4/T1103/md5.txt`).

**Results** (stale payload words over 40,176 cross-SM checks per row, 24 rounds, no timeout): row 0 (meet, then lane 0's release) 0; row 1 (relaxed flag) 315 at no delay and 0 of 160,704 when delayed by the release's p50, p99, 2·p99 and 4·p99 spans; rows 2 and 4 all stale; row 3 0. Lane 0's rendezvous-to-flag span: p50 5,559–9,959 cycles, max 10,571. Here a delay as long as the release's own span closes the window, so the release's zero is not separated from its delay. See the B300 record.

## Job 17384531: T1108 (volatile poll liveness) and T1107 (post-exit cp.async service)

**Machine and run.** Della node `<della-node>`, NVIDIA A100-PCIE-40GB, driver 615.71.10. Job 17384531 (`a100/`) ran on November 12 at 04:41:15–04:41:17 EST, one process per test under a 150 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binaries: the B300 records' `test-80` (CUDA 13.3; md5s in `a100/b4/T110*/md5.txt`).

**T1108** (cross-SM polls of a word whose line the reader primed into L1): the weak reload read the primed stale line in 91.3% of 977,656 trials, so the window was open. The volatile poll (`ld.volatile.global`, the question) and the `ld.relaxed.gpu` control read the new value on their first try in all 750,998 and 752,695 trials: no timeout and no stale first read. The weak poll stayed stale for the whole 400,000-cycle bound in 31,203 of its 31,235 stale trials. As on the B300, this supports V1 for onesweep's poll. See the B300 record.

**T1107** (copies from a warp that exited without waiting; first = complete at the observer's first query, of 2,592): kind 0 under traffic was complete in 0 trials at delay 0, 0 at 1,024, and all at 8,192 and 50,000, with competing progress in every CTA before those queries; without traffic, 145 at delay 0 and all from 1,024. Zero-source (kind 1) and empty (kind 2) work under traffic: 0 at delay 0, 200 and 174 at 1,024, all from 8,192. Every row had seen = n, bad = 0 and drained = n, and the withheld-arrival calibration never completed early. The window opened more widely than on the B300, with the same outcome. See the B300 record.

## Job 17385070: T1110 (integer shifts and bit fields at large amounts), T1111 (FA4's mask idiom) and T1112 (f32 NaN bits)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17385070 (`a101/`) ran on November 12 at 05:00:00–05:00:04 EST, one process per test under a 150 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binaries: the B300 records' `test-80` (CUDA 13.3; md5s in `a101/b4/T111*/md5.txt`).

**Results, identical to the B300's.**
- **T1110**: 23 of 26 forms matched PTX's semantics in every case. `bfe.u64`, `bfe.s64` and `bfi.b64` mismatched in 2,794, 2,698 and 4,015 of 14,400 cases each: positions and lengths of 256 or more act as their full value, not their low byte, because of ptxas's 64-bit expansion (the B300 record has the SASS probe).
- **T1111**: FA4's chunk masks and the constant-source shifts matched PTX's clamp in all 611 limits, 0 mismatches.
- **T1112**: every NaN result was `0x7fffffff`, including `abs` and `neg`; the three-input `max.NaN` is skipped on sm_80. The amax merge kept all 32 NaN inputs.

See the B300 records.

## Job 17386732: T1117 (aux bitmask byte read-modify-write)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100 80GB PCIe, driver 615.71.10. Job 17386732 (`a102/`) ran on November 12 at 06:05:29–06:05:30 EST, one process under a 150 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-80` (CUDA 13.3; md5 in `a102/b4/T1117/md5.txt`).

**Results** (bits wrong of 6,488,064; all 1,536 neighbour pairs overlapped): W word-RMW calibration 573,849 (8.8%); Q byte-RMW, the kernel's shape, **0**; E `red.or`/`red.and` 0 at ld 264 and 0 of 6,389,760 at ld 260; E's store phase 0.114 of Q's time. As on the B300 and H200. See the B300 record.

## Job 17387665: T1122 (vector unit and overlap tearing), T1123 test-b (cooperative envreg workspace) and T1131 (envreg constancy)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17387665 (`a103/`) ran on November 12 at 06:52:12–06:52:21 EST, one process per test under a 150 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binaries: the B300 records' `test-80` (T1123: `test-b-80`; CUDA 13.3; md5s in `a103/b4/T11*/md5.txt`).

**Results.**
- **T1122**: every question row (v4, b128, generic v2, the two partial overlaps, the intra-half count) torn 0; controls tore (control 5: 752 adjacent, 2.11e9 one per line; control 6: 808 and 2.11e9).
- **T1123 test-b**: ordinary launch `%envreg1/2` 0,0; workspace `0x0000010004a00000` constant over 200 cooperative launches, `bad_pre` 0, host read of the word failed every time; two concurrent cooperative grids got distinct workspaces in all 20 overlapping pairs.
- **T1131**: all 32 `%envreg` constant and grid-wide; `%envreg1/2` 0 in the first ordinary launch, then `0x100:04a00000` (the cooperative workspace) in every later launch, ordinary ones included.

See the B300 records.

## Job 17388717: T1134 (integer-to-float conversion, all 2^32 inputs)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-40GB, driver 615.71.10. Job 17388717 (`a104/`) ran on November 12 at 07:42:10–07:42:13 EST, one process under a 150 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-80` (CUDA 13.3; md5 in `a104/b4/T1134/md5.txt`). SASS: `I2F` for the f32 form, `I2F.F16` for the f16 form.

**Results.** `cvt.rn.f32.s32` and `cvt.rn.f16.s32`: 0 mismatches in 4,294,967,296 inputs each against the nearest-even reference; truncation and unsigned controls fired; `PASS`. Identical to the B300's. See the B300 record.

## Job 17389074: T1135 (trap and failed device assert at a CTA barrier)

**Machine and run.** Della node `<della-node>`, NVIDIA A100-PCIE-40GB, driver 615.71.10. Job 17389074 (`a105/`) ran on November 12 at 07:57:48–07:57:51 EST, the GPU the job's alone. One process per variant under a 150 s kill, sanity before and after, `rc=0`, each ending with the intended `cudaErrorAssert` (variant 0) or `cudaErrorLaunchFailure` (variant 1). Binary: the B300 record's `test-80` (CUDA 13.3; md5 in `a105/b4/T1135/md5.txt`).

**Results** (27 CTAs per arm):
- **Counts.** A and AB stored AFTER 0, and Tfast and Tslow 0. Acal, ABcal, Efast and Eslow stored in all 27. CUDA printed 54 assert messages.
- **Timing.** The times are last `%globaltimer` readings, not lifetimes. The heartbeat loops' last readings came 372–379 µs (A, Acal) and 564–617 µs (Eslow) after the event, so the surviving CTAs went long stretches between readings.
- **Agreement.** The A100 agrees with the B300 in counts and in the trapping CTA stopping, but its timings decide nothing.

See the B300 record.

## Job 17389950: T1137 (concurrent float reductions to one element)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17389950 (`a106/`) ran on November 12 at 08:27:47–08:27:49 EST, one process under a 150 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-80` (CUDA 13.3; md5 in `a106/b4/T1137/md5.txt`). SASS: `RED.E.ADD.F32.FTZ.RN`, `RED.E.ADD.F16x2.RN` and `ATOMG.E.ADD.F32.FTZ.RN`, one per site.

**Results** (432 CTAs; the bulk rows are skipped on sm_80):
- **Question rows.** Every `red.f32`, `atom.f32` and `red.f16x2` row kept its absorbing initial bits in all 20 trials, at up to 884,736 contending adds per element. Every atom returned 2^24.
- **Calibrations.** The one-address reds took 26× their spread twin (2.203 vs 0.085 ms). The plain read-modify-write rows lost 2.19 M and 17.7 M updates, while `red.u32` lost none.
- **Rounding.** Round-to-nearest-even.
- **Verdict.** A sequential fold as measured. See the B300 record.

## Job 17390313: T1137 test-b (exact-sum float rows)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17390313 (`a107/`) ran on November 12 at 08:38:57–08:38:59 EST, one process under a 150 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-b-80` (CUDA 13.3; md5 in `a107/b4/T1137/md5-b.txt`).

**Results.**
- **Exact rows.** `red-f32-lanes-x`, `red-f32-lanes4-x` and `atom-f32-lanes-x` (initial value 0, totals below 2^24) lost no update: 884,736 adds per element, 221,184 for lanes4.
- **Original rows.** Every one repeated job 17389950's result.

See the B300 record.

## Job 17392276: T1139 (exact multiply-high) and T1140 (integer mul/mad slices)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17392276 (`a108/`) ran on November 12 at 09:22:31–09:22:34 EST, one process per test under a 150 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binaries: the B300 records' `test-80` (CUDA 13.3; md5s in `a108/b4/T11*/md5.txt`).

**Results, identical to the B300's.**
- **T1139.** All four `mul.hi` forms were exact on 298,625 pairs, and all 46 adapter cases were exact, with 5 quotient differences at the predicted boundaries. `RESULT PASS`.
- **T1140.** Every row had 0 mismatches on 68,911 triples, MAGIC3 was exact, and `CALIBRATION missing=0`.

See the B300 records.

## Job 17393649: T1143 (warp rendezvous carrying other lanes' pending reads through one lane's release)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17393649 (`a109/`) ran on November 12 at 10:03:21–10:03:22 EST, one process under a 150 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-80` (CUDA 13.3; md5s in `a109/b4/T1143/md5.txt`).

**Results, identical to the B300's.** CAL, WARP and CTA each read 0 late values of 253,952. The calibration never fired, so the WARP row's zero is uncalibrated. See the B300 record.

## Job 17395682: T1145 test-b (a kernel parameter read by `ld.param` and through its generic address)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-40GB, driver 615.71.10. Job 17395682 (`a110/`) ran on November 12 at 10:30:40–10:30:42 EST, one process under a 150 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-b-80` (CUDA 13.3; md5s in `a110/b4/T1145/md5.txt`). Row 2, a store into the read-only parameter, is not run (see the B300 record).

**Results, identical to the B300's.** In rows 0 and 1, every CTA's `ld.param` and generic reads returned the launch value 0x5151, and in row 1 every CTA saw the calibration word 0xC0FFEE after the acquire. The next launch read 0x5151 both ways.

## Job 17395947: T1147 test-b (pending reads carried through a warp rendezvous and one lane's release)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100 80GB PCIe, driver 615.71.10. Job 17395947 (`a111/`) ran on November 12 at 11:07:43–11:07:44 EST, one process under a 150 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-b-80` (CUDA 13.3; md5s in `a111/b4/T1147/md5.txt`).

**Results.** 54 pairs, each reader on the SM adjacent to its producer. Row 0 (the question) and row 1 (relaxed flag) read 0 late values, row 1 also at every delay. Rows 2 and 4 were late in every check, row 3 read 0, and the marker calibration (row 5) read 0, unlike the B300 and H200. On sm_80 the readers' rendezvous calls the warpsync routine, which waits on the probes' scoreboard, so rows 0 and 1 are compiler-ordered here too. See the B300 record.

## Job 17399596: T1151 (one shared predicate for `set` and `setp` on `.f32`)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17399596 (`a112/`) ran on November 12 at 11:32:41–11:32:42 EST, one process under a 150 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-80` (CUDA 13.3; md5s in `a112/b4/T1151/md5.txt`).

**Results, identical to the B300's and H200's.** Every question row of the 28 comparison kernels, and the `max.NaN`/`set.equ` replay, read 0 mismatches over 66,688 operand pairs. `seen` and `injected_bad` were 66,688 in every kernel, and the verdict was `CONSISTENT`. See the B300 record.

## Job 17402257: T1155 and its test-b (vector-width atomicity), and T1156 (lop3 truth tables)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17402257 (`a113/`) ran on November 12 at 12:24:57–12:25:06 EST, one process each under a 150 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binaries: the B300 records' `test-80` and `test-b-80` (CUDA 13.3; md5s in `a113/b4/T1155/md5.txt` and `a113/b4/T1156/md5.txt`).

**Results.**
- **T1155:**
  - The 32-byte rows were skipped (they need sm_100).
  - Every 16- and 8-byte question row read 0 torn in both sources.
  - The global 16-byte split never tore.
  - test.cu's merged shared split read 0, and test-b's tore in 639,488,608 of 5,435,817,984 reads (11.8%).
  - So the shared zeros are calibrated here and the global ones are not.
- **T1156:** 0 mismatches over 1,048,576 cases in every form.

See the B300 records.

## Job 17402747: T1158 (pending reads relayed through a second warp) and T1159 test-b (packed `lop3` dequantization)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17402747 (`a114/`) ran on November 12 at 12:34:09–12:34:12 EST, one process each under a 150 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binaries: the B300 records' `test-80` and `test-b-80` (CUDA 13.3; md5s in `a114/b4/T1158/md5.txt` and `a114/b4/T1159/md5.txt`).

**Results.**
- **T1158:** every row read 0 late of 196,608, with and without the flood, the no-meet calibration included: inconclusive, as on the B300.
- **T1159 test-b:** 0 bad results in both forms over 294,912 packed pairs.

See the B300 records.

## Job 17403278: T1163 (eight-lane butterflies after exits)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17403278 (`a115/`) ran on November 12 at 12:40:06–12:40:08 EST, one process under a 150 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-80` (CUDA 13.3; md5s in `a115/b4/T1163/md5.txt`).

**Results.** All 58 rows read `mismatch=0`, `RESULT PASS`. See the B300 record.

## Job 17403411: T1164 (shuffle source and predicate selection)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17403411 (`a116/`) ran on November 12 at 12:45:10–12:45:13 EST, one process under a 150 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-80` (CUDA 13.3; md5s in `a116/b4/T1164/md5.txt`).

**Results.** `ptx_mismatch` and `ignored_bit_mismatch` read 0 in every mode over 2,097,152 cases each, `RESULT PASS`. See the B300 record.

## Job 17407879: T1177 (bar.warp.sync composing with another warp's pending stores)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17407879 (`a117/`) ran on November 12 at 14:49:49–14:49:50 EST, one process under a 150 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-80` (CUDA 13.3; md5s in `a117/b4/T1177/md5.txt`).

**Results.** Every row read 0 stale of 1,769,472 words per round, the calibration included: inconclusive, as on the B300. See the B300 record.

## Job 17408452: T1166 (shuffles after exits, with a watchdog), T1168 (floating min/max algebra) and T1170 (shuffles through overlapping subgroups)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-40GB, driver 615.71.10. Job 17408452 (`a118/`) ran on November 12 at 15:25:27–15:25:34 EST, one process each under a 150 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binaries: the B300 records' `test-80` (CUDA 13.3; md5s in `a118/b4/<T>/md5.txt`).

**Results.**
- **T1166:** all 58 rows `mismatch=0`, `RESULT PASS`.
- **T1168:** every row available on sm_80 passed (`VERDICT PASS`), the three-input rows skipped; plain `max(x,x)` preserved every NaN payload, as elsewhere.
- **T1170:** every mode `mismatches=0`, `RESULT PASS`.

See the B300 records.

## Job 17409751: T1178 and T1181 (aligned-barrier loops with a lane-dependent retry) and T1183 (packed f16 atomics)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17409751 (`a119/`) ran on November 12 at 15:26:02–15:26:10 EST, one process each under a 150 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binaries: the B300 records' `test-80` (CUDA 13.3; md5s in `a119/b4/<T>/md5.txt`).

**Results.**
- **T1178 and T1181:** all 10 rows completed with `err=0` and exact retry counts.
- **T1183:** no unequal packed pair, while split-natural left 33.3% unequal; the controls behaved exactly.

See the B300 records.

## Job 17410503: T1191 (a warp meet carrying pending reads through another warp's GPU release)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17410503 (`a120/`) ran on November 12 at 16:09:52–16:09:58 EST, one process under a 150 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-80` (CUDA 13.3; md5s in `a120/b4/T1191/md5.txt`).

**Results.** WARP, NO_MEET, CTA_CONTROL and EARLY read 0 overwritten probes in both memory modes; in mapped memory WARP_RELAXED_FLAG fired 1,991 times of 380,928; device memory 0 everywhere. Lane 0's `.release.cta` arrive carries a `MEMBAR.ALL.CTA` on sm_80, and the relaxed row still leaked.

See the B300 record.

## Job 17411025: T1193 (exhaustive `ex2.approx` sweep) and T1194 (softmax fma residual)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17411025 (`a121/`) ran on November 12 at 16:10:59–16:11:02 EST, one process each under a 150 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binaries: the B300 records' `test-80` (CUDA 13.3; md5s in `a121/b4/<T>/md5.txt`).

**Results.**
- **T1193:** exhaustive in both forms, controls 1; the unit cut held for every input; the plain form missed the exact power only at −127; the `.ftz` form was clean.
- **T1194:** the same bits as on the B300 in every scalar field; the packed forms are absent on sm_80.

See the B300 records.

## Job 17412726: T1197 (`ex2.approx` sweep v2)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-40GB, driver 615.71.10. Job 17412726 (`a122/`) ran on November 12 at 16:26:42–16:26:44 EST, one process under a 150 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-80` (CUDA 13.3; md5s in `a122/b4/T1197/md5.txt`).

**Results.** All seven judge controls 1 and the same counts as T1193: the unit cut holds for every input; the plain form misses the exact power only at −127.

See the B300 record.

## Job 17419774: T1203 and T1204 (aligned barriers: a two-latch join; a latent post-barrier edge)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17419774 (`a123/`) ran on November 12 at 18:57:51–18:57:55 EST, one process each under a 150 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binaries: the B300 records' `test-80` (CUDA 13.3, `-O3 -std=c++17 -lineinfo` for sm_80; md5s in `a123/b4/<T>/md5.txt`; SASS in the B300 records as `test-80.sass`).

**Results.**
- **T1203:** `PASS all rows`, all 45 rows with exact per-lane counts; the sm_80 two-latch kernel is instruction-identical to its single-latch twin (class (i)).
- **T1204:** `PASS all rows`, MODE0 to MODE2 with every selector. MODE0 selector 2 counted 32,768 of 32,768, where the B300 and the H200 counted 65,536: sm_80 puts `WARPSYNC` before the barrier and keeps a per-lane counter, as the gate's SASS showed.

See the B300 records.

## Job 17420096: T1208 (an imported read through a warp rendezvous)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17420096 (`a124/`) ran on November 12 at 19:00:08–19:00:11 EST, one process under a 150 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-80` (CUDA 13.3; md5 in `a124/b4/T1208/md5.txt`).

**Results.** 54 pairs of CTAs on distinct SMs; 0 future reads in every mode (1,728 reads per row, 30 rows per mode), the relaxed-marker calibration included: inconclusive, as on the B300 and the H200.

See the B300 record.

## Job 17428260: T1227 (one converged warp's mbarrier poll: mixed answers?)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17428260 (`a125/`) ran on November 12 at 20:34:53–20:34:56 EST, one process under a 300 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-80` (CUDA 13.3, `-O3 -std=c++17 -lineinfo` for sm_80; md5 in `a125/b4/T1227/md5.txt`; SASS in the B300 record as `test-80.sass`).

**Results.** 592 CTAs, 2,048 trials, three seeds. MODE0 (converged `test_wait`) gave 0 mixed answers in 6,828,480–6,833,937 polls per seed, with the transition sampled in every one of 1,212,416 trials. The calibration (odd and even lanes polling at different times) mixed in 514,482–514,934 trials per seed. MODE1 (`try_wait`) is skipped below sm_90. On sm_80, `test_wait` lowers to one `LDS` of the barrier's phase word for the whole warp.

See the B300 record.

## Job 17484099: T1238 (ldmatrix m8n8 fragment map, loads only)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100 80GB PCIe, driver 615.71.10. Job 17484099 (`a126/`) ran on November 13 at 14:53:54–14:53:56 EST, one process under a 300 s kill, sanity before and after, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-80` (CUDA 13.3, `-O3 -std=c++17` for sm_80; md5s in `a126/b4/T1238/md5.txt`; SASS in the B300 record as `test-80.sass`).

**Results.** All six `ldmatrix.m8n8.b16` forms (x1, x2, x4, each normal and `.trans`) gave the expected value in every checked halfword: `bad` 0 and `inactive_pair_bad` 0, every applicable calibration positive. The sm_80 image has no `stmatrix`, so the six store forms were skipped (`SKIP stmatrix not in this compiled device image`); the printed `VERDICT ... CONSISTENT` covers the loads only.

See the B300 record.

## Job 17485094: T1239 (a resident foreign grid waiting for a target grid's admission)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100 80GB PCIe, driver 615.71.10. Job 17485094 (`a127/`) ran on November 13 at 15:09:52–15:09:56 EST, one process under a 300 s kill with `CUDA_MODULE_LOADING=EAGER`, sanity before and after, `rc=0`, the GPU the job's alone. Binary: the B300 record's `test-b-80` (CUDA 13.3, `-O3 -std=c++17` for sm_80; md5s in `a127/b4/T1239/md5.txt`).

**Results.** 108 SMs, 20 trials per row. `persistent-fit` (a foreign CTA on every SM holding 5/8 of its shared memory, waiting for all 108 target CTAs): calibrated in all 20 trials, 0 foreign watchdogs, 0 target timeouts. In 19 trials all 108 targets entered before the first foreign exit; in one their entry stamps tie with it at the A100's 1,024 ns timer tick. With 0 watchdogs every foreign CTA left only after the count reached 108, so every target was admitted while every foreign CTA was resident. `blocked-control` (foreign at the opt-in maximum): no target before the first foreign release, 2,160 foreign watchdogs, then all targets ran. `alone`: all complete.

See the B300 record.

## Job 17493698: T1253 (memory through overlapping two-lane warp masks)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100-SXM4-80GB, driver 615.71.10. Job 17493698 (`a128/`) ran on November 13 at 18:09:10–18:09:29 EST, one process under a 300 s kill with `CUDA_MODULE_LOADING=EAGER`, sanity before and after, `rc=0`, no hang, the GPU the job's alone. Binary: the B300 record's `test-b-80` (CUDA 13.3, `-O3 -std=c++17` for sm_80; md5s in `a128/b4/T1253/md5.txt`).

**Results.** 108 SMs × 1,024 trials × 1,024 launches = 113,246,208 reads per row: every row read 0 stale, the questions (Q) and the calibrations with the first pair missing (C) alike, at H = 1 and 2, with one warp and with four. C never fired, so the zeros decide nothing on the A100: inconclusive. On sm_80 the warp meets go through a called `WARPSYNC` helper.

See the B300 record.

## Job 17496405: T1254 (named-barrier credit order)

**Machine and run.** Della node `<a100-node>`, NVIDIA A100 80GB PCIe, driver 615.71.10. Job 17496405 (`a129/`) ran on November 13 at 18:59:33–18:59:36 EST, one process under a 300 s kill with `CUDA_MODULE_LOADING=EAGER`, sanity before and after, `rc=0`, no hang, the GPU the job's alone. Binary: the B300 record's `test-b-80` (CUDA 13.3, `-O3 -std=c++17` for sm_80; md5s in `a129/b4/T1254/md5.txt`).

**Results.** 432 CTAs × 4,000 trials × 4 launches = 6,912,000 trials per row: every row's counts identical in kind across the H200 and the A100: the two swap calibrations with a delay (W1 signals, waits 256 or 2,048 cycles, then arrives) HIT in every trial; CAL_SWAP0 (signal, then arrive at once) and its rerun never; the question rows Q_REL (`barrier.arrive` then a release store) and Q_MBAR (arrive then an mbarrier arrive) never HIT, every trial timing out in W4's rescue; NEG (W1 syncs, then signals; a HIT impossible) 0; the observer-side calibration CAL_NODEP_SWAP HIT in 44,477 trials, and Q_NODEP 0 (with W2 credited first without seeing the flag in 88,834 trials); `ambiguous` and `hit-with-W3-not-first` 0 everywhere. The question rows' zeros match FIFO crediting; with CAL_SWAP0 at 0 the window they ask about was never shown to open, so they decide nothing beyond that (inconclusive, as the pre-run check predicted). Q_NODEP's barrier waits on its flag load as compiled, so its zero is compiled-only.

See the B300 record.
