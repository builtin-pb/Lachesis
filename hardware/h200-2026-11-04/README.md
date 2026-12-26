# H200 (Hopper) runs of B300 tests, November 4, 2026

These runs use another group's allocation on Delta (`<delta-account>`), so they are kept small.

## Job 23521978, batch 1

**Machine and runs.**
- NCSA Delta node `<h200-node>`, NVIDIA H200 (sm_90a, 132 SMs, 1,980 MHz), driver 595.71.05 (`out/gpu.txt`), one GPU under Slurm. The node and times are in `provenance.txt` (`sacct`).
- Interactive job 23521978 ran the batch in 4.5 minutes. Its Slurm log is empty because every test wrote to `out/`.
- Built on the Delta login node with nvcc 13.2 (V13.2.78, NVHPC 26.5; `provenance.txt`): `nvcc -O3 -std=c++17 -gencode arch=compute_90a,code=sm_90a` (`build.sh`). The build logs are in `build/`; only T119's warned (an unused variable, and an unset `e` in host code).
- Run by `run.sh`, each test in its own process under a kill timeout. T101, T111 and T123 ran with a one-block sanity kernel around each process, and every sanity check passed.
- Sources are the as-run B300 sources in `../b300-2026-11-03/T<n>/`, unchanged (T107b is `T107/test-b.cu`, T098c `T098/test-c.cu`, and so on). T116's and T119's banners therefore still print "B300".
- T115b is `../a100-2026-11-04/T115/test-b.cu`. It was built separately, and its SASS was not kept.
- Raw output is in `out/`, the as-run SASS in `sass/`.
- No critic reviewed these runs before they ran. A fresh critic checked the claims afterwards, and this README is corrected from its review.
- A result seen on one machine is provisional.

Counts are per run. The H200 has 132 SMs to B300's 148, so instance totals differ.

| test | H200 | B300 |
|---|---|---|
| T124 load buffering: calibration / `fence.acq_rel.cta` / `st.release.cta` / `fence.acq_rel.gpu` / 64- and 512-cycle spin | 366,521 / **0** / 371,534 / 0 / 300,718 and 173,421 of 9.50M | 196,463 / 0 / 189,100 / 0 / 107,856 and 5,620 of 10.66M |
| T122 nothing / cost-matched spin / `bar.warp.sync` / `barrier.sync 1,32` / `fence.acq_rel.cta` / `shfl.sync` / `fence.acq_rel.gpu` | 175,188 / 52,669 / 171,664 / 157,396 / **0** / 169,170 / 0 of 5.28M | 57,415 / 54 / 53,101 / 58,324 / 0 / 56,442 / 0 of 5.92M |
| T117 independent store; S1–S4 | 2,617 of 21.6M; 0 each | 1,635 of 24.2M; 0 each |
| T085 FTZ bands | minimum normal in 32,768 of 32,768 each | the same |
| T101 two-site collectives | 0 wrong in all five (528 CTAs) | 0 wrong (592 CTAs) |
| T111 same-key barrier splits | all 8 complete, 0 data errors | the same |
| T107b admission beside a foreign grid | 0 violations in 9 configurations | 0 |
| T115 / T115b admission under churn | 0 / 0 in 18 configurations each (12 with foreign grids) | 0 / — |
| T116 global WAR: `.release.cta` arrive (c70's form), lane 0 late | **0 of 126.7M** | 94.3M of 142.1M (66%) |
| T116 `.relaxed.cluster` arrive | **20.4M of 84.5M (24%)** | 63.0M of 94.7M (66%) |
| T116 `.release.cluster`; arrive first without and with a pause | 0; 58.3M (92%) and 63.3M of 63.4M | 0; 69.9M and 69.5M of 71.0M |
| T118 load buffering through a remote arrive, flood, skew 0 / 256: relaxed; `.release.cta` | 0 / 46; 1 / 42 of 10.8M each | 3,303–7,653 of 12.1M |
| T118 `.release.cluster`; byte flag; plain LB control, skew 0 / 256 | 0; 0; 131 / 1,931 | 0; 0; positive |
| T119 bulk overwrite of unconsumed reads | 0 in every variant, overwrite-timing control 0 | 30 (control 7,388,251 of 7.4M) |
| T120 shared reads pending at a `.release.cta` arrive, overwritten | 6.02e9 of 1.31e10 (45.96%) | 6.8e9 of 1.47e10 (46.11%) |
| T114b DSMEM store, then the same thread's bare arrive: `.release.cta` / relaxed | **0 / 0 of 26.4M** (2 reps) | about 152,000–159,000 of 29.6M each |
| T098c L1 after a `.cta` wait: primed same sector / other sector / `.acquire.cluster` | all stale / 0 / 0 | the same pattern |
| T099b `setmaxnreg.dec` | waited only for its own warp (21,120 of 21,120 CTAs) | the same conclusion |
| T100, T102b vector shared accesses | never tore; split-store controls tore | the same |
| T123 exit with pending bulk copies (4 no-wait arms, 4 wait controls) | 0 wrong | 0 |
| T123b bulk-store window: device 0 / 2 / 5 µs; mapped host 100 µs | 92,680 (0.48%) / 66,000 / 0; 10.8M of 19.5M still late | 11.8M (54%) / 0.72M / 0; 15.5M of 21.8M late |

**SASS (as run, nvcc 13.2, sm_90a).**
- **`fence.acq_rel.cta`** is `MEMBAR.ALL.CTA` followed by a `NOP` waiting on all six scoreboards (T124 `0x1540`/`0x1550`; T122 `0x17c0`/`0x17d0`), as on sm_103a. **`st.release.cta`** is `MEMBAR.ALL.CTA; STG.E.STRONG.SM`, with the store waiting only on the `MEMBAR`'s scoreboard (T124 `0x14b0`/`0x14c0`).
- **`bar.warp.sync`** compiles to `UMOV; BRA.DIV` with nothing on the converged path (T122 `0x15c0`–`0x15d0`), so that row repeats the positive control, as on B300.
- **T101 and T111** keep per-site `WARPSYNC.COLLECTIVE` regions. T101 has 11 such regions, 10 `CALL.REL` and 9 `BRA.DIV`; the T111 variants have 4 or 5 each. The counts match B300's, unlike sm_80, so these runs are comparable to B300's.
- **T116.**
  - The `.release.cta` arrive (arms 0 and 5, `0x3520`) and the relaxed arrive (arm 1, `0x3540`) are the same bare `SYNCS.ARRIVE.TRANS64.RED.A1T0` with identical control words, issued after loads on scoreboard 5.
  - The writer's `.acquire.cta` wait (arm 0, `0x19f0`) and `.relaxed.cluster` wait (arm 1, `0x1a40`) are both a bare `SYNCS.PHASECHK.TRANS64.TRYWAIT`. Only arm 2's `.acquire.cluster` wait adds `CCTL.IVALL` (`0x1a00`/`0x1a10`). B300's SASS has the same structure.
  - So arms 0 and 1 issue the same arrive instruction. But arm 0 reaches its arrive (`0x3520`) through `@!P1 MEMBAR.ALL.CTA; MEMBAR.ALL.GPU; ERRBAR; CGAERRBAR` (`0x34d0`–`0x3500`), predicated off for it, while arm 1 branches past them to its own (`0x3540`). B300's sm_103a code has no such stretch on arm 0's path. They also differ in run order (arm 0 first) and iteration count.
- **T114b.** The data store is a generic `ST.E` (`0x0820`) followed by the bare arrives (`0x08c0` relaxed, `0x0950` `.release.cta`), the same shape as on B300.

**Licenses.**
- **CTA-scope fence and `st.release.cta`.** The H200 gives 0 for `fence.acq_rel.cta` only through the same ptxas `NOP` as B300. Its `st.release.cta` arm, a `MEMBAR.ALL.CTA` with no wait on the load, load-buffered at the calibration rate (371,534 against 366,521). So, as on B300 and the A100, the hardware `MEMBAR.ALL.CTA` does not hold an earlier load.
  - `shfl.sync` and `barrier.sync 1,32` load-buffered at the calibration rate, as on both other machines.
  - The H200's load-buffering rate in this harness is 2.1 times B300's in T124 and 3.4 times in T122.
  - The cost-matched spins leave far more of it on the H200: 30% of calibration in T122 and 47% (512 cycles) in T124, against 0.1% and 2.9% on B300. So loads stay outstanding longer on the H200, and the window is wider.
- **T116: run order and a short pre-arrive delay are ruled out (T116b, batch 3).** On the H200, c70's form showed no overtaken load in 4.06e9 words while the relaxed form showed 24%. T116b then gave 0 for arm 0 in every order and 29.4% for arm 1 in every order, and a spin of 16–256 cycles before a relaxed arrive lowered it only to 18–21%. How much delay arm 0's path adds was not measured, and loads on this machine stay outstanding long enough (about 1,400 cycles in T068b) that a few hundred cycles proves little.
  - The leading remaining difference is the code path: only arm 0 passes the predicated-off fence instructions before its arrive. The arms also differ in the writer's wait (`.acquire.cta` against `.relaxed.cluster`, at different sites) and in word count (126.72M against 84.48M). Whether a predicated-off `MEMBAR.ALL.GPU` holds earlier loads on Hopper is untested. A relaxed arrive behind the same stretch would decide it.
  - B300 overtook both forms at 66% with no such stretch, so a model may not certify c70's form from the H200's zero.
- **T118.** Load buffering through a remote arrive occurs on the H200 through both the relaxed and the `.release.cta` arrive: 89 events in 43.3M flooded trials, all but one at skew 256. Against the plain load-buffering control that is 2.4% (46 of 1,931), where B300's was about 51%. `.release.cluster` stayed at 0. The byte-flag arm's 0 is weaker on the H200: its signal issued 2,631 cycles after the load on average under flood (699 without), against 83–93 for the arrives. So the flag store left about one load latency late.
- **T114b was not reproduced** on the H200: 0 where B300 showed about 155,000 per 29.6M with the same code shape. B300's rate already varied sevenfold across harnesses of this source (T114 against T114b), and B300's positive stands as the counterexample. The same shape does fire on this machine in another harness: T045b's arm 3 (batch 4), a 32-row remote-store burst then a bare `.release.cta` arrive, was stale in all 36,960,000 iterations with conflicted rows. So T114b's zero here was a timing miss, not a Hopper difference.
- **T119 is uninformative** on the H200. Its variant 3 is an overwrite-timing control (arrive, spin 20,000 cycles, read, expect the next tile), and it read 0. So the overwrite never landed within 20,000 cycles of the arrive, and no read could race it. Why is not measured; the process's wall clock (`out/progress.txt`) gives no staging time. T120 covers the generic-overwrite half on this machine. T125 (batch 2), a different harness whose overwrite control did fire, shows that under a flood a peer's bulk overwrite reached pending local reads in 53% of tiles. It does not repeat T119: four `LDS.128` against eight, flood only, and none of T119's consumed or dead-value variants.
- **T120** matched: 45.96% of pending local reads overtaken by a generic remote overwrite after a `.release.cta` arrive, against 46.11%. The window probe (variant 4) gave 55.3% against 62.4%.
- **T123b.** The device-destination window is much shorter on the H200: 0.48% of words late at 0 µs (49 of 396 copies), against 54% on B300. It is closed by 5 µs on both. The mapped-host copy was still reading after 100 µs on both, a figure that depends on the host link. T123's device-destination arms are uninformative on both machines, as on B300.
- **Agreements:**
  - T117's dependent stores never load-buffered.
  - T085's FTZ bands.
  - T101/T111 completion with the same lowering.
  - Admission: T107b, T115 and T115b (12 of the 18 configurations have foreign grids).
  - T098c's L1 staleness.
  - T099b: `setmaxnreg.dec` is warp-local. Mode 2 reads 21,120/0/0/0 where B300's spread, but supports the same conclusion.
  - T100/T102b never tore.

**Limits.**
- One H200, one run per test.
- nvcc 13.2 rather than B300's 13.3.
- The Hopper reruns (T012, T063, T066, T079, T042b, T089, T090), T125, batch 3 and the redesigns are in job 23530636, below.

## Job 23530636, batch 2: Hopper reruns and T125

**Machine and runs.** Delta node `<h200-node>` (`out2/gpu.txt`, `provenance.txt`), one H200 assigned to the job by Slurm on a shared 8-GPU node; job 23530636 ran batches 2–4 in 7 min 43 s. No critic reviewed batches 2–4 before they ran, apart from the B300 pre-run critics of the batch 4 redesigns. A fresh critic checked this write-up against the raw outputs and SASS. Built with nvcc 13.2 (`build2.sh`, `build-rest.sh`; only T042b's and T090's logs are non-empty, with unused-variable warnings) and run by `run2.sh`, each variant in its own process under a kill timeout; every sanity check passed. Sources are the as-run B300 sources (same md5), except that T063, T066 and T079 take their host-side variant range from `-DVFIRST/-DVLAST`. Raw output `out2/`, SASS `sass2/`.

| test | H200 | B300 |
|---|---|---|
| T012 no proxy fence / fence / generic read; read before wait | 0 / 0 / 0 of 396,000 tiles; 396,000 | 0 / 0 / 0 of 444,000; 444,000 |
| T063 `.release.cta` / + proxy fence / relaxed arrive; control; window probe | 0 / 0 / 0 of 396,000; 395,604; **0** | 0 / 0 / 0 of 444,000; 443,555; 16 |
| T066 V0 `bar.sync` receipt, flood 0 / 32 / 128 | 0 / 1,584,000 / 1,584,000 stale of 1,584,000 | 0 / 1,765,162 / 1,776,000 of 1,776,000 |
| T066 V3 `st.release.cta` flag receipt, flood 0 / 32 / 128 | 0 / 0 / **301** of 1,584,000 | 0 / 0 / 0 of 1,776,000 |
| T079 six signal arms; early overwrite | 0 of 316.8M words each; 316,793,848 | 0 of 355.2M each; 355,148,878 |
| T042b mbarrier SB (00): stress 1, skew 0 / 255; stress 0, skew 0 / 255 | **3,253,635 / 3,347,922 / 4,134,789 / 7,426,804** of 27.03M (12–27%) | 254 / 3,206 / 51,442 / 45,897 of 30.31M |
| T042b flooded LB (11): mbarrier; cluster shared; global, skew 0 / 255 | 0; 0; 3,360 / 42,056 of 27.03M | 0; 0; 35,773 / 64,547 of 30.31M |
| T089 one kind (V0, V3); `arrive` with `sync` (V1, V2) | 0 errors in 337.92M checks each; hung on iteration 1 | 0 in 378.88M each; hung |
| T090 V0–V2; V3 uneven, unobserved | 0 mismatches; launch failure in 4 of 4 runs | 0; 7 of 7 |
| T125 tiles overtaken, v0 / v1 flooded | 0 / **841,326 of 1,584,000 (53%)** | 0 / 0 of 1,776,000 |
| T125 v2 consumed first; v3 arrive first; v4 control | 0; 902,316 (57%); 1,583,604 | 0; 142,556 (8.0%); 1,775,556 |

**SASS (as run, nvcc 13.2, sm_90a).**
- **T125 differs.** v0/v1's arrive is `@!P0 SYNCS.ARRIVE.TRANS64.RED.A1T0` (0x14b0), straight after the four `LDS.128` (0x1470–0x14a0), with an empty wait mask and no branch. sm_103a puts a divergent `@P0 BRA` before it (0x34f0), which B300's README said weakens its zeros. v3 has B300's shape.
- **T063 differs.** sm_90a keeps the read loop, whose `STG` at 0x0cb0 waits on the loads' scoreboard 5, and every arm arrives after the loop (relaxed 0x0da0). The relaxed arrive is not hoisted above the last reads as at sm_103a's 0x5550.
- **Same shape:** T066 V3 (`STG` of d, `MEMBAR.ALL.CTA`, the flag `STS`, the `LDS` spin, `UBLKCP.S.S` with no fence: 0x1500–0x17d0); T079 (bare `.cta` and relaxed arrives with 32 loads on scoreboard 5); T042b (SB's remote arrive, then the query with no wait, 0x0e90/0x0ea0); T089 (V1/V2's bare `WARPSYNC.ALL; BAR.ARV 0x0, 0x40`, 0x06d0/0x06e0); T090 (one `SYNCS.ARRIVE` per loop pass); T012. B300's T012, T042b and T090 SASS are `sass-audit/` rebuilds.

**Licenses.**
- **T125: a bulk copy overtook outstanding local reads on the H200.** In c70's shape as sm_90a compiles it, in a staged-ahead harness under a flood, the peer's bulk overwrite reached outstanding shared reads in 53% of tiles (841,326 of 1,584,000; 17.5% of lane-0 words), almost as often as with the arrive first; unflooded, 0. It agrees with T120 on both machines but does not repeat T119. It is not shown to be a hardware difference: B300's shape has the branch, and its window probe was 8% against 57%.
- **T066 V3: a CTA-scope release flag did not always carry the received write** (301 of 1,584,000 at flood 128, one run), with the same SASS shape as B300's binary, which read 0 of 1,776,000; at the H200's rate B300 would have shown about 337. So on the H200 the `MEMBAR.ALL.CTA` before the flag did not always drain the writer's stores. B300's fresh V3 does not carry over as a guarantee, and PTX promises none. It adds to V0's rejection of R-inherit.
- **T042b: the same weak SB outcome, 80 to 12,800 times as often** (12.0–27.5% of trials), with the same SASS shape as B300's `sass-audit/` rebuild (B300 kept no as-run SASS). The rate mostly measures the remote arrive's latency against the testers' alignment window, so it says little about reordering beyond R7, and the runs do not say which factor differs. R7 stands on both. Mbarrier and distributed-shared-memory load buffering stayed 0 where the global control fired, as on B300.
- **T063's zeros are fixed by the code** here: every arm's reads are consumed before its arrive. The five T063 SASS files are one binary (the arm is chosen at run time). The window probe's 0 says an overwrite never landed within one tile read (B300: 16).
- **Agreements with the same code:** T012; T066 V0–V2 (V1's control stale at flood 32 and 128 on both); T079; T089 (mixed-kind splits hang where ptxas emits a bare `WARPSYNC.ALL`); T090 (violating S:28897–28899 faults; in `state` 0 thread 0 reached its record in 140 and 148 of 264 blocks, its parity matching the state machine).

**Limits.**
- One run per test; nvcc 13.2 against 13.3.
- T090 ran no detector control (`diag` 4) here.

## Job 23530636, batch 3

**Machine and runs.** The same job and node. Built by `build3.sh` and run by `run3.sh` (called from `run2.sh`), each test in its own process between sanity kernels, all of which passed. Sources match the as-run B300 sources by md5. T116b (source `T116b.cu` in this folder, md5 9049ddc7) was written after batch 1 and has no B300 run. Raw output `out3/`, SASS `sass3/`.

| test | H200 | B300 |
|---|---|---|
| T116b arm 0 (`.release.cta`) alone / first / second | 0 / 0 / 0 of 126.72M lane-0 words | not run |
| T116b arm 1 (relaxed) alone / second / first | 24,825,463 / 24,816,925 / 24,823,247 of 84.48M (29.4%) | not run |
| T116b spin 16 / 32 / 64 / 128 / 256, then relaxed arrive | 20.6 / 20.6 / 20.2 / 19.4 / 18.1% of 84.48M | not run |
| T130 2+2W: none / `fence.acq_rel.cta` / `barrier.sync 1,32` / `fence.sc.gpu` | 276,024 / 279,506 / 277,789 / 0 of 10.56M | 150,395 / 134,727 / 126,373 / 0 of 11.84M |
| T130 S, same arms (last `fence.acq_rel.gpu`) | **3,384 / 3,369 / 3,421** / 0 | 8 / 5 / 7 / 0 |
| T132 calibration / clock / shfl / ld.shared / elect / `.nc` / dependent | 190,954 / 191,439 / 149,018 / 159,855 / 170,281 / 831 / 0 of 6.34M | 134,176 / 124,066 / 87,452 / 86,610 / 100,706 / 13 / 0 of 7.10M |
| T133 stressed: local relaxed / default; cluster, skew 0 / 256 | 0 / 0 of 32.44M; 4,133 / 4,122 of 8.11M | 0 / 0 of 36.4M; 206,970 / 483,468 of 9.09M |
| T133 v2 no signal, delay 0 / 250 / 500 / 1,000 | 4,265 / 196 / 8 / 0 of 16.22M | 255,311 / 97,835 / 3,802 / 14 of 18.19M |
| T131 v0–v3; control | 0 of 105.6M words each; 105,595,776 | 0 of 118.4M each; 118,357,822 |
| T128b load, then signal (14 rows); head start 0: same path / flag / relay | 0 of 70.4M each; 3,483,487 / 1 / 0 of 28.16M | 0 of 78.4M each; 20.0M / 240 / 297 of 31.36M |
| T134b own wait only, issuer 0 / 1; read right after issue | 0 / 0 of 276.8M; all unwritten | 0 of 620.6M; 99.998% |
| T135b, T136, every row | 0 of 43.25M per variant | 0 of 48.5M |
| T129c COPY / COPY_DEP; all instances valid on H200 | 8,394,848 / 0 of 21.12M words | 3,233,504 of 8.06M / 0 of 14.20M (valid only) |
| R9b BULK / STORE; COPY | 5,060,303 / 0 of 21.12M; 9,078,595 | 2,191,718 of 11.34M / 0 of 7.52M; 3,468,992 of 8.32M |

**SASS.**
- **T116b.** Arms 0 and 1 issue the same bare arrive (0x3620, 0x3640), and the spin arms reach arm 1's after a clock loop that waits on no load. But arm 0 falls through `@!P0 MEMBAR.ALL.CTA; MEMBAR.ALL.GPU; ERRBAR; CGAERRBAR` (0x35d0–0x3600), predicated off for it, which arm 1 branches past; batch 1's T116 has the same ladder (0x34d0–0x3500). On sm_103a arms 0 and 1 share one predicated arrive pair (0x1350/0x1360), with the fences on arm 2's path only.
- **T131 and T128b leave more loads unwaited than sm_103a:** T131 all 32, in word order, with the writer storing word 31 first (B300: 23, shuffled); T128b's `war<0>` all 32 (B300: 27).
- **Same shape:** T130 (`BAR.SYNC` with no wait; `MEMBAR.ALL.CTA` plus the waiting `NOP`); T132 (the `.nc` load again hoisted above the strong one); T133 (bare local arrives; the clock read does not wait on the load, so the window columns are void again); T134b; T135b; T136; T129c and R9b (the bulk operations and the plain store issue with the eight loads unwaited).

**Licenses.**
- **T116b rules out run order and a pre-arrive delay of up to 256 cycles.** Arm 0 gave 0 in all three processes and arm 1 29.4% in any order. A 256-cycle spin lowered the relaxed rate only to 18.1%, most of it the step from adding the loop; the delay arm 0's path adds was not measured. The leading remaining difference is the code path: only arm 0 passes the predicated-off fences. Whether a predicated-off `MEMBAR.ALL.GPU` holds loads on Hopper is untested; a relaxed arrive behind the same ladder would decide it. B300's c70 arm has no such ladder, so its 66% stands as the counterexample.
- **T130's S shape is informative here:** 3,384 per 10.56M, unchanged by either CTA-scope point, so a thread's two global stores reached another SM's acquiring reader out of order across them (B300's 5–8 was uninformative). 2+2W agrees.
- **T129c and R9b reproduce with every instance valid** (B300 kept 31–60%), so their rates are not over a selected slice: bulk copies and bulk stores were performed before their issuer's earlier loads returned (39.75% and 23.96% of words); the plain store on the same observer path never was.
- **T133:** the same-SM window is far narrower (196 at 250 cycles against 97,835), so the local-arrive zeros are weaker than B300's. Its plain global load-buffering control (v4) was 0 on both machines, so the window argument rests on v2.
- **T131, T128b:** zeros as on B300, in a stronger shape. The off-path routes again needed a head start, against question-row loads outstanding at most 241 cycles, so their zeros stay timing-predicted. T068b (batch 4) shows that on this machine remote loads outstanding about 1,400 cycles are overtaken by a bare arrive; T128b's question-row loads were outstanding at most 241 cycles, so its zeros are latency bounds.
- **T134b:** with rank 0 issuing, the destinations completed in one 32 ns step in 78.5% of clusters (76.9% with rank 1 issuing) and within 100 ns in 99.998% (10 of 540,672 outside), with no stale word in any bucket and no timeouts (B300's run tripped its wait budget). B300's reading holds.
- **Agreements:** T132 (the answer arms kept 78–100% of calibration); T135b and T136 (nulls with no positive control on either machine).

**Limits.** One run per test; T116b has no B300 counterpart.

## Job 23530636, batch 4: the redesigns of inconclusive B300 tests

The five redesigns that ran on B300 on November 4: T042c, T045b, T068b, T083b and T112c (`../b300-2026-11-03/<test>/`). They ran here from the same sources (md5 in `provenance.txt`), built with `build4.sh`, run by `run4.sh` (raw output `out4/`, SASS `sass4/`, build logs `build4/`, all empty).

Differences from the B300 runs:
- Shorter rows: T042c 1.5 s per paired row against 3 s; T045b 1.2 s against 2.5 s; T068b 1 s against 2 s.
- T112c ran with 6 and 1 flood warps only (B300: 6, 4, 2, 1).
- The GPU was assigned to the job alone, and no run had a late iteration or an aborted CTA, so it was not time-sliced. The B300 runs shared their GPU with another job and had both.

| test | H200 | B300 |
|---|---|---|
| T045b arm 0 (own `st.shared`, bare arrive), iterations stale: P0 / P1 / P2 / P3 | 0 of 70.0M / **42,240,000 of 42,240,000** / 15,840,000 of 15,840,000 / 126,293 of 7.92M | 0 of 39.1M / 15,174,382 of 15,175,459 / 10,375,732 of 10,380,609 / 4,907 of 1.68M |
| T045b arm 1 and arm 4 (cluster scope) | 0 under every pressure | 0 |
| T045b arm 3 (remote stores): P0 / P1 | 0 of 72.6M / 36,960,000 of 36,960,000 | 29,866,489 of 29,868,927 / 13,381,034 of 13,381,652 |
| T045b curve midpoints, P1: arrive / last row | 40 / 1,536 cycles | unreadable (plateau at 0.38–0.42) |
| T068b route 0, lane-0 late, no flood: CONF / DIV / LOCAL / FLAT | **55.2% / 51.5% / 58.3%** / 0 | 1.20% / 0.70% / 0 / 0 |
| T068b route 0, flood: CONF / DIV / LOCAL / FLAT | 53.9% / 49.8% / 27.6% / 16.5% | 47.4% / 44.0% / 17.4% / 49.1% |
| T068b route 1 (global flag): flood, FLAT / others | 2,094,472 of 506.9M / 0 | 8,144 of 110.1M / 0 |
| T068b route 3 (`.release.cluster`) | 0 in every row; loads outstanding 60 cycles after the arrive | 0; 111–141 cycles |
| T042c QS (query true): F0 / F6 | 0 of 16.1M / **17,021 of 16.1M** | 0 of 27.1M / 39,623 of 22.1M |
| T042c LB (11), seven levers; LB `try_wait`; LB-RA | 0 each (16.1M; 12.2M) | 0 each |
| T042c MIX: F1 / F6 | 1,589,740 (9.9%) / 1,061,840 (6.6%) of 16.1M | 31.7% / 7.1% |
| T042c GLB: F0 / F1 / F6; SB: F0 / F1 / F6 | 0 / 3,229 / 9,490; 2,244,902 / 9,242,217 / 679,627 of 16.1M each | 0 / 482 / 251; 3,097 / 6,219 / 221 |
| T083b CHAIN, CHAIN_RLX, UNREL, DIRECT (remote shared, global; with and without flood) | 0 each of 2.64M | 0 each |
| T083b BARE, flood: remote shared / global | 2,611,303 (98.9%) / 2,639,718 (99.99%) of 2.64M | 99.92% / 99.63% |
| T083b QUICK, no flood: remote shared / global / L1 | 0 / 0 / 20 | 0.35% / 0.27% / 9.97% |
| T112c V0 / V1 / V2 late, 6 flood warps | 99.68% / 99.69% / 100.00% of 3.96M rounds | 99.93% / 99.93% / 99.95% |
| T112c V0 / V1 / V2 late, 1 flood warp; V2 with no flood | 0 / 0 / 0; 0 | 62 / 50 / 443; 111–155 |
| T112c V3, V4 (drain before the handoff) | 0 at both flood levels | 0 |

**Detail.**
- T045b at P1: the stale rows were 26 and 29–31 (B300: 18–31). The H200's curves are clean:
  - P1: the arrive was seen in 76% of probes at 64 cycles and 100% from 128. The last row was new in 0% until 1,024 cycles and 100% at 2,048. The data lagged the arrive by about 1,500 cycles (755 ns).
  - P0: the arrive midpoint is 26 cycles; the data was already new at o = 0.
  - P2 and P3: midpoints of several thousand cycles, with data minus arrive +357 and −1,296 cycles.
- T068b:
  - Here the conflicted, divergent and local loads stayed outstanding about 1,400 cycles after the arrive in every iteration (route 0 means 1,419–1,438 cycles; CONF and DIV every iteration in the 1,024–2,047-cycle bin). On B300 that was only a 1–2% tail for CONF and DIV, and local loads returned within 63 cycles.
  - FLAT's loads returned in about 330 cycles and were never overtaken without the flood.
- T042c's curves are readable here (o50 is the query's offset from the arrive at which half the queries succeed):
  - With no lever, o50 is 35 cycles.
  - With the lever on the querier: F2 −4,074, F6 −1,096, and F1, F3, F4 and F5 within 20 cycles of no lever.
  - With the lever on the arriver: F6 +1,123, F1 +218, F5 +226, F3 and F4 within 20 cycles of no lever, and F2 unreached by +2,048.
  - Pings: 494 cycles with no lever and with F4, 10,114 with F2, 3,892 with F6.
- T112c probe mode at 1 flood warp: words not landed at NOTIFY in 259 (V0), 246 (V1) and 12,846 (V2) of 3.96M rounds, against 0 late rounds in overwrite mode.
- T083b's flooded global rows ran their full 2.64M epochs; the B300's stopped at the launch limit.

**SASS (`sass4/`, sm_90a).** The arms have the B300's shapes:
- T045b arm 0: 32 `STS`, then a bare `SYNCS.ARRIVE.TRANS64.RED.A1T0`. Arm 1 has the `MEMBAR` sequence first.
- T068b CONF route 0: 32 `LD.E`, then a bare arrive.
- T042c QS (`kern<0,7>`): `SYNCS.PHASECHK.TRANS64` (0x21b0), then `STG.E.STRONG.GPU` (0x21c0) with an empty wait mask.
- T083b: BARE's arrive follows the 8 stores at once (`probe<1,4>`, remote shared, 0x2710; `probe<2,4>`, global, 0x2340). CHAIN's (`probe<1,1>`) has `MEMBAR.ALL.CTA; MEMBAR.ALL.GPU; ERRBAR; CGAERRBAR` first (0x2710–0x2740), then its arrive (0x2750).
- T112c V0: 32 `ST.E`, then the bare local arrive (0x8e10).

**Licenses.**
- **The four B300 positives replicate where the window opens, without time-slicing.** Two B300 rows do not: T112c at one flood warp (0 against 62, 50 and 443) and T045b's arm 3 at P0 (0 against 99.99%).
  - T045b: a bare remote arrive is observed before the arriver's own earlier `st.shared` stores to its own shared memory are readable through the cluster window, with conflicted stores, in every iteration.
  - T068b: a bare remote arrive is observed and acted on before the arriver's earlier remote loads are serviced, here in about half of all lane-0 words without a flood.
  - T042c QS: mbarrier load buffering through a query and a later global store, in 0.11% of trials under the mixed lever.
  - T112c: a `.release.cta` local handoff relayed by a relaxed arrive does not order the burst, under a 6-warp flood.
  - Each `.release.cluster` or drained control stayed at 0. The licenses in the B300 READMEs, with their narrowing, carry over.
- **T042c's LB zero shows only in-order service.** With the curves readable, the F6 lever holds the query about 1,130 cycles longer and the arrive about 1,090 longer. That difference is well below the arrive's landing time (round trip 494 cycles), so LB's zero shows in-order service and separates nothing more. F2 holds the query about 4,100 cycles; how long it holds the arrive is beyond the swept range.
- **T083b repeats the B300's pattern.** The drained chain reads fresh even with no acquire, while the bare chain reads stale under the flood. So cumulative (D125) and phase-only (D123) acquire stay unseparated on both machines.
- **The machines differ in where the windows open.**
  - T068b's long-outstanding loads are the common case here (every iteration about 1,400 cycles) and a rare tail on B300. Its local conflicted loads were overtaken in 58.3% of lane-0 words without a flood here, against 0 on B300, and FLAT under the flood in 16.5% against 49.1%.
  - T045b's remote-store arm 3 is clean at P0 here but fires on B300. At P1 it fires here in every iteration, which also gives batch 1's T114b its positive control on this machine.
  - T112c's 1-warp and no-flood rows are 0 here but fire rarely on B300.
  - That these are differences in timing rather than in the ordering outcomes is likely but untested; the harnesses do not control timing across machines.

**Limits.**
- One run per row, with shorter rows than on B300, and T112c at two flood levels only.
- nvcc 13.2 against B300's 13.3; the SASS shapes match.

## Job 23553624, batch 5: T146b, T148b, T142b, T145b and T142d

**Machine and runs.**
- Delta node `<h200-node>` (`out5/gpu.txt`). The job requested one GPU of an 8-GPU node (`job-hopper5-i.sh`); whether another job shared that GPU is not recorded. Job 23553624 ran for 2 min 40 s (`provenance.txt`).
- Built with nvcc 13.2 (`build5.sh`; logs in `build5/`, holding only T142b's spurious "used before set" warning and T148b's unused-variable warnings) and run by `run5.sh`. Each test, and each T148b variant, ran in its own process under a kill timeout, between sanity kernels that all passed.
- Sources are the as-run B300 sources, by md5. The B300 results and their pre-run critics are in `../b300-2026-11-03/T142`, `T145`, `T146` and `T148`. Raw output `out5/`, SASS `sass5/`.

**T146b (write-to-write causality through a data and a control dependency, `out5/T146b.txt`): inversions on this H200, none on B300.**

| mode | chained trials (s = 1) | inversions (s = 1, final x = 1) | rate |
|---|---|---|---|
| 0 T0, T1, T2 on three SMs | 233,930,752 | **61** | 2.6e-7 |
| 1 T0 and T1 in one CTA, T2 apart | 325,890,048 | **22** | 6.8e-8 |
| 2 T1 and T2 in one CTA, T0 apart | 336,703,488 | 0 | |
| 3 T0 and T2 in one CTA, T1 apart | 323,457,024 | 0 | |
| 4 all three in one CTA | 637,181,952 | 0 | |
| 5 mode 0 + L2 stress CTAs | 142,737,408 | **12** | 8.4e-8 |
| 6 mode 0 + store flood in T0's CTA | 96,780,288 | **15,976** | 1.65e-4 |
| 7 mode 4 + store flood | 80,830,464 | 0 | |
| 8 unchained control (T2 stores without reading z) | 299,081,728 | 137,506,696 (46%) | |

- In every chained mode, every T1 read 1 and every T2 read 1 (`r!=1` and `s!=1` both 0), so every trial formed the chain. No final x was outside {1, 2}, and no start barrier timed out.
- The sm_90a SASS (`sass5/T146b.sass`) has the B300's chain:
  - T0: `STG.E.STRONG.GPU [x], 1` (0x2280).
  - T1: an `LDG.E.STRONG.GPU` poll of x (0x21a0), its `ISETP` waiting on the load's scoreboard (0x21e0), then `STG.E.STRONG.GPU [z], R5` of the loaded register (0x2220).
  - T2: a poll of z (0x2320, waited at 0x2360), `ISETP.NE R5, 1`, then `@!P0 STG.E.STRONG.GPU [x], 2` (0x2390–0x23b0).
  - So Wb issues only after T2 read z = 1, which T1 stored only after reading Wa's 1.
- Inversions appeared only where T2 ran on an SM apart from both T0 and T1 (modes 0, 1, 5, 6). With T2 sharing an SM with T1 (mode 2) or with T0 (mode 3), or all in one CTA (4, 7), there were none in 1.38e9 trials.
- The store flood in T0's CTA raised the rate about 630-fold over mode 0. Inversions fell on both halves of the `%smid` range and across them, at nearly equal rates, which is an unvalidated proxy and says nothing here.
- The counts are not independent trials. Four of the first eight recorded mode-6 inversions came from one group (instances 18710–19767, SMs 89, 104 and 129), which looks like a burst within a launch. The first eight of modes 0, 1 and 5 are spread over groups. The harness records only the first eight per mode, so their distribution over launches and SMs is unknown. T146d, in batch 6, records 64 per mode with their launches.

**T148b (late phase observation, `out5/T148b.txt`).** As on B300.
- V1 and V2 gave 0 mismatches of 2,112,000 checks, with 98,782 and 98,102 of 33,264,000 phases observed late (0.30%) and no phase-wait timeouts.
- V0 gave 0. V3, the T090 v3 calibration, failed with an unspecified launch failure, as expected and as on B300.

**T142b (proxy fence before an arrive, `out5/T142b.txt`; its header's "B300" is a hard-coded label).** The bare arrive's positive row gave 0 overwrites here (0 of 2,640,000, with and without the flood), against 105 and 96 on B300. Every other question row was also 0, and the control (arrive, spin, read) gave 2,639,736 of 2,640,000. So this harness opens no overwrite window on this H200 and says nothing about the fence here.

**T142d (fence timing, `out5/T142d.txt`).** Every row matches B300 to the cycle except one. In each row every sample gave the same value.
- With reads outstanding, the fence released the arrive at 269, 149 and 45 cycles, against reads completing at 273, 153 and 51. With nothing outstanding the fence took 32 cycles, a bare arrive 10, and `st.release.cta.shared` 14.
- The exception is the idle release store: 14 cycles here, 18 on B300.
- The sm_90a SASS has the same scoreboard shapes, checked site by site: no instruction between the reads and t1 waits on a read's scoreboard in the question kernels.

**T145b (2+2W with release stores of several scopes, `out5/T145b.txt`).**

| variant | stagger 0: (1,2) of trials | stagger 1 |
|---|---|---|
| 0 `st.relaxed.gpu` | 377,153 of 1,984,266,240 (0.019%) | 549,889 of 1,825,849,344 (0.030%) |
| 1 `st.release.cta` | 289,154 of 1,983,725,568 | 454,221 of 1,825,308,672 |
| 2 `st.release.cluster` | 0 of 1,555,513,344 | 0 of 1,425,211,392 |
| 3 `st.release.gpu` | 0 of 1,557,135,360 | 0 of 1,426,833,408 |
| 4 `st.relaxed.cta` | 255,640 of 1,982,103,552 | 392,336 of 1,823,686,656 |
| 5 `fence.acq_rel.gpu; st.relaxed.gpu` | 0 of 1,541,455,872 | 0 of 1,413,316,608 |

- The sm_90a lowering is B300's: `MEMBAR.ALL.CTA; STG.E.STRONG.SM` for `.release.cta`; `MEMBAR.ALL.GPU; ERRBAR; CGAERRBAR; STG` for `.release.cluster` and `.release.gpu`; the same plus `CCTL.IVALL` for the `.gpu` fence.
- The pattern is B300's at about 1/50 to 1/90 of its rates: `.cta` forms near the calibration, cluster and wider forms 0. The same caveat applies: the `MEMBAR.ALL.GPU`'s delay may itself close the window.

**Licenses.**
- **On this H200, a store reached through a data link and a control link from another thread's read of an earlier store to the same word was coherence-ordered before that earlier store.**
  - It happened 61 times in 2.34e8 chained trials with three SMs, and 15,976 in 9.68e7 with a store flood on the first writer's SM. It happened only when the final writer's SM was apart from both other threads' SMs.
  - The counts are not independent events. Batch 6 replicated the result, with a strong second reading of x agreeing in count.
  - All accesses were strong relaxed `.gpu` global accesses, and the SASS keeps both dependencies.
  - This is the PTX-permitted WWC+data outcome that seed S4's promise rule excludes (L673), shown on hardware: Hopper, sm_90a, nvcc 13.2.
  - B300 showed none in 2.18e9 trials (`../b300-2026-11-03/T146`).
  - A pattern consistent with these numbers is a store from a congested SM becoming visible to another SM before it takes its coherence position against a third SM's later store. The mechanism is not observed.
- T142d's result, that the proxy fence holds the next instruction until the thread's outstanding shared reads return, holds identically on this H200.
- T148b's admission of one-phase-late observation holds here too.
- T145b's pattern holds here, at lower rates.

**Limits.**
- One run, one node. Batch 6 (below) replicated it in a separate job on the same node, with a strong second reading of x agreeing.
- The `%smid` halves are an unvalidated proxy.
- T142b opened no window here.
- A fresh critic checked this section against the raw outputs, SASS and sources, looking for any artifact that could make the T146b inversions. It found none: no word collisions, no stale classification, no dropped or early store, no compiler reordering. It left one hypothesis open, a stale far-L2 copy read by the classifier, which T146d's second reading addresses. Its other corrections are applied.

## Job 23554531, batch 6: T146d, replicating batch 5's T146b inversions

**Machine and run.**
- Delta node `<h200-node>` again (`out6/gpu.txt`), in a separate job. The job requested one GPU of an 8-GPU node; which physical GPU it got, and whether another job shared it, is not recorded. Job 23554531 ran for 2 min 7 s (`provenance.txt`).
- `T146d` was built with nvcc 13.2 for sm_90a (`build6.sh`; its log `build6/T146d.build.txt` is empty; T146c, also built there, was not run) from `../b300-2026-11-03/T146/test-d.cu` (md5 92a28f23). That is T146c plus two additions:
  - after each launch's classifier, a second kernel re-reads every chained instance's x with strong `ld.relaxed.gpu` loads and counts final x = 1 again;
  - up to 64 inversions per mode are recorded, with launch, group and SMs.
- It ran modes 6, 9, 0 and 1 for 30 s each (`run6.sh`), as one process under a 200 s kill timeout, between sanity kernels that passed. Raw output `out6/T146d.txt`, SASS `sass6/T146d.sass`.
- The SASS has batch 5's chain, with the same opcodes and waits at shifted addresses. T1's poll of x is at 0x2260, waited at 0x22a0, and its store of the read value is at 0x22e0. T2's poll of z is at 0x23e0, waited at 0x2420, and its predicated store of x = 2 is at 0x2470. The second reading's x load is `LDG.E.STRONG.GPU`.

| mode | chained trials | inversions | rate | second reading (strong, later kernel) | batch 5 rate |
|---|---|---|---|---|---|
| 6 three SMs + store flood in T0's CTA | 348,733,440 | **57,966** | 1.66e-4 | 57,966 | 1.65e-4 |
| 9 T0 and T1 in one CTA, T2 apart, + flood | 284,934,144 | **16,862** | 5.9e-5 | 16,862 | (new) |
| 0 three SMs | 841,285,632 | **187** | 2.2e-7 | 187 | 2.6e-7 |
| 1 T0 and T1 in one CTA, T2 apart | 1,171,636,224 | **62** | 5.3e-8 | 62 | 6.8e-8 |

- In every mode, every T1 and every T2 read 1, so every trial formed the chain. No final x was outside {1, 2}, and no start barrier timed out.
- The recorded inversions (the first 64 per mode, or all 62 in mode 1) are spread out:
  - mode 0: 63 launches, 59 SM triples;
  - mode 1: 62 launches, 61 triples;
  - mode 9: 13 launches, 55 launch-and-group pairs, 54 triples;
  - mode 6: the first 5 launches, holding 7, 5, 23, 21 and 8, in 40 launch-and-group pairs, with at most 4 in one group. Over the whole run, mode 6 averaged 15 per launch.

**Licenses.** Batch 5's T146b result replicates on this H200 in a separate job: rates within 25% of batch 5's in modes 0, 1 and 6.
- The strong second reading in a later kernel agrees in count in every mode, so the inversions are not stale reads by the classifier.
- New in mode 9: with the store flood, T0 and T1 on one SM and T2 on another gave 16,862 inversions in 2.85e8.
- With the A100 (`../a100-2026-11-04/`, T146d: 60 in 9.27e7 under the flood), the outcome that seed S4's promise rule excludes (L673) is shown on two NVIDIA architectures. B300 showed none in 2.18e9.

**Limits.** The same node as batch 5. Strong relaxed `.gpu` accesses only, with a data link and a control link that compiles to a predicated store. A fresh critic checked this section against the raw output, SASS and provenance, and its two corrections are applied.

## Job 23494856: a repeat of batches 1 and 4

**Machine and run.**
- Delta node `<h200-node>` (`out-rep1/gpu.txt`), partition `gpuH200x8`, one GPU of an 8-GPU node. Job 23494856 ran for 3 min 30 s on November 5 (`provenance.txt`). It was submitted on November 4 and left queued.
- It ran `job-hopper.sh`, that is `run.sh 90a` over the batch 1 binaries, with one line appended to Delta's `run.sh` while the job was pending. That line runs `run4.sh` over the batch 4 binaries. Every test or variant ran in its own process under a kill timeout, with the sanity checks of `run.sh` and `run4.sh`, all of which passed.
- Outputs are in `out-rep1/` (batch 1's tests) and `out-rep4/` (batch 4's redesigns). They compare with `out/` and `out4/`.
- No critic reviewed it before it ran. It is a repeat.

**Result.** Every zero of batches 1 and 4 repeats, and every positive row fires again, though some rates moved threefold.
- No row that was zero in one run was nonzero in the other. The repeated zeros cover:
  - T124's and T122's fence rows; T117's dependent stores; T100's and T102b's vector loads (torn 0);
  - T116's question arms; T118's `.release.cluster` and flag rows; T119; T120's stale reads; T042c's load-buffering rows (weak 0 in every flood and lever row); T083b's chained rows; T111 (data errors 0).
- Positive rows that repeated at similar rates:
  - T116's detector arms;
  - T118's plain load buffering: 126 and 1,804 against 131 and 1,931;
  - T120's early reads;
  - T123b's late words: 94,288 against 92,680 at no delay;
  - T045b's curves: data minus arrive 1,496 cycles in both;
  - T068b's late rates: 58.3% and 54.9–55.2%;
  - T112c's late words: about 99.7% of rounds in both;
  - T083b's stale epochs: 100% and 98.9%; its unchained observer control gave 31 against 20 stale epochs;
  - T042c's plain-global controls: 3,481 and 9,032 against 3,229 and 9,490.
- Rates that moved more:
  - In T028's harness (T122, T124), every positive row fell about 3 to 4 times. That covers the calibrations (T124 366,521 to 109,602 per 9.5M; T122 175,188 to 48,581 per 5.28M), T124's `st.release.cta` row (371,534 to 117,143), the spin rows (T124's 64-cycle spin 300,718 to 100,303 and 512-cycle spin 173,421 to 44,350), and T122's collective rows (about 3 times). Their fence rows were 0 in both runs.
  - T045b's row-31 stale words rose from 53.8M to 93.0M, and some of its small counts moved up to 2.6 times.
  - T118's default `.release.cta` arrive gave 0 and 24 against 1 and 42.
  - In T118 without stress, the counts of loads still outstanding more than 2,000 cycles after the signal rose from about 70–110 to about 22,000–26,600 in the `.release.cluster` and flag rows. Their means moved about 3%, and their load buffering stayed 0.
  - T042c's F5 late iterations went from 28,645 to 0.
  - T122's cost-matched spin moved from 691 to 702 cycles.

**Licenses.** The zeros of batches 1 and 4, and the presence of each positive, are repeatable on this machine across jobs. The earlier licenses stand as written. The caution: absolute rates in T028's harness (T122, T124) and some tail counts changed several-fold between jobs, so they are not stable properties of the machine, and claims that rest on a rate ratio within one run are safer than claims that compare rates across runs.

**Limits.** The same node as batches 5 and 6, and possibly the same GPU (not recorded). Batches 2 and 3 were not repeated. A fresh critic compared every numeric field of every file pair. Its corrections are applied: T124's release row is positive in both runs, the 31-against-20 row is T083b's unchained control, and several positive rows moved threefold.

## Job 23566275, batch 7: H200 repeats of seed-relevant B300 tests T151–T262

**Machine and runs.**
- Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out7/gpu.txt`). The job requested one GPU of an 8-GPU node on the interactive partition (`job-hopper7-i.sh`). Job 23566275 ran on November 5 from 13:30:08 to 13:37:01 EST (`out7/progress.txt` uses Delta's CST clock).
- Each test was built with nvcc 13.2 for sm_90a (`nvcc -O3 -std=c++17 -gencode arch=compute_90a,code=sm_90a`, logs in `build7/`, holding only unused-variable warnings for T151, T170, T173, T180, T182, T251 and T255) from the as-run B300 source. T216b is built from `../b300-2026-11-03/T216/test-b.cu`. Each ran in its own process under a 150 s kill, between sanity kernels, by `run7.sh`; all 31 exited `rc=0` and every sanity passed. Raw output `out7/`, SASS `sass7/` (not demangled).
- The B300 results are in `../b300-2026-11-03/<T>/README.md`. The blocks below were drafted from the raw output, the sm_90a SASS and the B300 READMEs, and the measuring session rechecked their most consequential claims: the sm_90a `.acquire.cluster` query lowering in T159 and T251, T199's rows, and T182's, T194's and T258's counts.

**Codegen differences that matter (sm_90a against sm_103a, ptxas facts).**
- An `mbarrier` query with `.acquire.cluster` is `SYNCS.PHASECHK` followed by `@P0 CCTL.IVALL` waiting on the query's scoreboard (T251 QSAC, kern<0,10>: query 0x21b0, `CCTL.IVALL` 0x21c0, store 0x21d0), so on sm_90a every store-after-query row that relies on it is compiler-ordered. In that store-after-query shape (T159, T251) the sm_103a `CCTL.IVALL` waits on nothing, so the B300's acquire.cluster positives there have no second machine. In the load-after-query shapes of T179 and T180 the sm_103a `CCTL.IVALL` does wait on the query, as on sm_90a.
- Returning atomics on warp-uniform addresses are warp-aggregated, as on sm_80, and the broadcast `SHFL` can order a following row by waiting on the atom (T157's spin row, T258's fence rows).
- `fence.acq_rel.cta` keeps its all-scoreboard `NOP`, and `fence.acquire.cta` is that `NOP` alone, as on sm_103a.

**T159 (qs-trywait-acquire, `out7/T159.txt`): differs from B300: the acquire rows are compiler-ordered on sm_90a (their zeros say nothing), and the relaxed rows fire at about a tenth of the B300 rate.**
- H200 (B300), weak = query true, trials 26,763,264 per F6 row unless noted. test_wait relaxed F0 0 of 26,898,432 (0 of 29,401,088), F6 28,433 (302,979 of 29,552,640), repeat 29,006 (308,014); try_wait relaxed F0 0 of 26,763,264 (0 of 29,704,192), F6 28,737 (235,585 of 28,643,328), repeat 28,598 (303,835); test_wait acquire F0 0 of 26,898,432 (0 of 28,946,432), F6 0 (256,723 of 29,249,536); try_wait acquire F0 0 of 26,898,432 (0 of 29,249,536), F6 0 (291,197 of 29,552,640). GLB relaxed load F1 5,870 (67,521 of 29,249,536); GLB `ld.acquire.gpu` F1 0 (0 of 29,401,088) and F6 0 (0 of 29,704,192).
- SASS: relaxed kernels (kern<0,7> test_wait, <0,9> try_wait): query 0x21b0 (wb1), `STG.E.STRONG.GPU` 0x21c0 with an empty wait mask, live as on B300. Acquire kernels (`.acquire.cluster` in the source; kern<0,10>, <0,11>): `@P0 CCTL.IVALL` 0x21c0 waits on scoreboard 1, the query's, then `STG` 0x21d0; the weak outcome needs P0 true, so the store waits for the query: compiler-ordered. On sm_103a that `CCTL.IVALL` had an empty wait mask. GLB acquire (kern<0,12>): `LDG` 0x2070/0x20d0, `CCTL.IVALL` waiting on scoreboard 2, `STG`: ordered, as B300. GLB relaxed (kern<0,5>): `LDG` 0x2040/0x2090, `STG` 0x2080/0x20c0 unwaited.
- On this H200, as compiled by nvcc 13.2 for sm_90a, a relaxed `try_wait` query was observed returning true for an arrive the peer made after seeing the same thread's later store, 28,737 and 28,598 times under F6 (1.07e-3); the test_wait control fired at 1.06e-3 and F0 was 0 in every row. This extends T042c and the B300 `try_wait` result to a second machine. The acquire zeros cannot ask the hardware, so the B300's acquire-form positives (256,723 and 291,197) have no second machine; the GLB acquire zeros are ptxas's, as on B300.
- Harness: header says H200 (66 clusters, not 74); late-iters were 19,800 and 2,683 in two rows only (B300: 2.6M to 11.8M per row), so the schedule held far better.

**T173 (qs-trywait, `out7/T173.txt`): as on B300 in kind, at about a tenth of the rate; F2 alone also fired here.**
- H200 (B300): test_wait F0 0 of 24,330,240 (0 of 26,673,152), F2 15 (0 of 26,370,048), F6 52,084 of 48,525,312 (649,397 of 53,952,512); try_wait relaxed F0 0 (0 of 27,127,808), F2 24 (0 of 27,279,360), F6 51,882 (667,898 of 54,104,064); try_wait acquire.cta F0 0 (0 of 27,279,360), F6 52,117 (656,645 of 53,952,512). CURVE: midpoint o50 = 35 cycles = 18 ns, P(query true) 0.004 at 0 and 0.920 at 64 (B300: midpoint -6 cycles, 0.555 at 0).
- SASS: kern<0,9> (try_wait relaxed) and kern<0,10> (acquire.cta) are `TRYWAIT` 0x21b0 (wb1), `STG.E.STRONG.GPU` 0x21c0 with an empty wait mask, `SEL` waiting on scoreboard 1 after it; kern<0,7> (test_wait) is the same with `PHASECHK`. `.acquire.cta` adds nothing, as on B300. All three rows live.
- On this H200, as compiled by nvcc 13.2 for sm_90a, a single `try_wait` (relaxed or `.acquire.cta`) did not gate the thread's later store: 51,882 and 52,117 weak in 48.5M under F6, the test_wait control's rate (52,084). That rejects D228's gate "G" for these forms on a second machine. The F6 rates are equal across the three rows and F0 was 0 for all, so the lever, not the form, opens the window, as on B300; here F2 alone gave 15 to 24 in 24.3M, which B300 did not. The `acquire.cta` try_wait was not run under F2, as on B300.

**T179 (acq-query-mp, `out7/T179.txt`): extends B300: the global rows are live here and the acquire.cta rows match the relaxed window row in both spaces.**
- H200 (B300), p1_stale at lever 1, 4,325,376 trials per row (4,849,664). Global: test_wait.relaxed.cta 355,394 (0), test_wait.acquire.cta 355,383 (0), try_wait.acquire.cta 355,652 (660), test_wait.acquire.cluster 0 (0), polled 0 (0). Shared: relaxed 832,761 (2,226,631), acquire.cta 833,104 (2,227,756), try_wait.acquire.cta 832,884 (2,226,342), acquire.cluster 0 (0), polled 0 (0). Lever 0: p1_stale 0 in all ten rows; the polled rows had p1_fresh 4,325,376, as on B300. p1_fresh at lever 1: global 1,388,083, 1,388,006, 1,388,064, 1,688,601; shared 945,160, 945,170, 945,316, 1,750,162.
- SASS: global arms 0 to 2 (kern<0..2,0>): query 0x0a20 (wb0), `LDG.E.STRONG.SM` 0x0a30 with an empty wait mask; B300's global test_wait loads waited on the query's operand-read scoreboard, these do not. Shared arms (kern<0..2,1>): query 0x0a10, `LDS` 0x0a20, unwaited. acquire.cluster (kern<3,0>, <3,1>): `@P0 CCTL.IVALL` waiting on the query (0x0a30, 0x0a20) before the load: ordered, as B300. Producer: `STG.E.STRONG.SM` 0x0f10 or `STS` 0x0ed0, then a bare `SYNCS.ARRIVE` 0x0f20 or 0x0ee0, as B300.
- On this H200, as compiled by nvcc 13.2 for sm_90a, with the flood an `.acquire.cta` query (test_wait or one try_wait) was followed by an independent load of the previous value in the same share of trials as the relaxed window row: global 355,383 and 355,652 against 355,394 (20.4% of p = 1 reads), shared 833,104 and 832,884 against 832,761 (46.8% of p = 1; B300: 95%). This rejects the program-order acquire reading (D228's F1) for these forms in the same CTA, for global as well as shared, on a second machine, unless the producer's bare arrive overtakes its own store: a late store would give equal stale rates for relaxed and acquire queries. B300 excluded that by its 95% stale rate; here the rates are 20–47%, so the only producer-side control is the polled and ordered acquire.cluster rows, which were never stale (p1_fresh 1.69M and 1.75M), and those argue against a late store only for gaps longer than a query round trip.

**T180 (mbar-acquire-unretained, `out7/T180.txt`): differs from B300: no p1_OLD in any row, including the live calibration row, so this run says nothing.**
- H200 (B300), rounds 3,960,000 per row (4,440,000), p1_OLD at F0 / F1 / F2. LOCAL test_wait.acquire.cta 0 / 0 / 0 (2,522 / 52,318 / 47,271); LOCAL try_wait.acquire.cta (once) 0 / 0 / 0 (2,499 / 52,219 / 47,281); LOCAL test_wait.relaxed.cta (cal.) 0 / 0 / 0 (2,718 / 141,243 / 165,826); LOCAL `@p` control 0 / 0 / 0. All REMOTE rows 0 (B300: 10,481 at F1 and 25 at F2 in the hoisted relaxed row only). p1_new at F0 was 2,474,947, 2,475,592 and 2,474,877 in the three LOCAL rows. Timeouts 0 in every row (B300: ten rows with timeouts), elapsed 11.7 s.
- SASS: LOCAL V0, V1 and V2 are `PHASECHK`/`TRYWAIT` 0x0be0 (wb1, rb0), then `LEA` 0x0bf0 waiting on scoreboard 0 (the query's operand read, not its result), then `LDS` 0x0c00 with an empty wait mask. Unlike B300, the relaxed calibration row (V2) is not reordered here: its `LDS` follows the query, so it is a live row. REMOTE relaxed (V6) is hoisted as on B300 (`LDS` 0x0c90 before the query 0x0cc0). V3, V4, V5 and V7 are ordered by `@P1`, `CCTL.IVALL` or the fence sequence, as B300.
- On this H200, as compiled by nvcc 13.2 for sm_90a, the live calibration did not fire, so the zeros in the `.acquire.cta` rows license nothing; B300's T180 positives have no second machine from this test. T179 on the same H200 did show the effect for the same instruction pair, so the two disagree here; the cause was not examined. The `LEA` that waits on the query's operand-read scoreboard before the `LDS` is a candidate (B300's T179 global test_wait rows, whose load had such a wait, were also 0 where the window was open elsewhere), but the SASS does not show that it delays the load behind the query.

**T251 (query-acquire-then-store, `out7/T251.txt`): as on B300 for QS and QSA; differs for QSAC, whose H200 code is compiler-ordered.**
- H200 (B300), weak = query true. QS F0 0 of 53,661,696 (0 of 58,802,176), F6 57,677 of 53,526,528 (591,983 of 58,650,624); QSA F0 0 of 53,661,696 (0 of 58,953,728), F6 57,099 (624,724 of 59,559,936); QSAC F0 0 of 53,661,696 (0 of 59,711,488), F6 0 of 53,526,528 (539,186 of 58,195,968); GLB F6 30,365 (1,781 of 59,408,384); LB-RA F6 0 of 53,661,696 (0 of 59,256,832).
- SASS: QS (kern<0,7>) and QSA (kern<0,9>) are identical: `PHASECHK` 0x21b0 (wb1), `STG.E.STRONG.GPU` 0x21c0 with an empty wait mask. QSAC (kern<0,10>) has `@P0 CCTL.IVALL` 0x21c0 waiting on scoreboard 1 (the query), then `STG` 0x21d0: ordered for the weak outcome; B300's `CCTL.IVALL` waited on nothing. LB-RA's code was not decoded (control, 0 expected).
- On this H200, as compiled by nvcc 13.2 for sm_90a, a store after an `acquire.cta` query was performed before the arrival was observed, 57,099 of 53.5M against the relaxed control's 57,677, so `acquire.cta` holds nothing back here either; this gives B300's QSA result a second machine. QSAC's 0 asks nothing of the hardware, so B300's acquire.cluster result (539,186) stands alone. GLB fired (5.7e-4, 19 times the B300 rate); LB-RA stayed 0 with the lever active, but its code was not decoded, so that zero is not claimed as the hardware's. The header reads "T042c on NVIDIA H200", the harness's name, not a B300 label.

**T255 (query-acquire-store-d255, `out7/T255.txt`): as on B300, at about a tenth of the rate; F2 fired here.**
- H200 (B300): relaxed.cluster test_wait F0 0 of 16,084,992 (0 of 18,034,688), F2 8 (0 of 16,367,616), F6 17,188 (190,729 of 17,883,136); acquire.cta test_wait F0 0 (0 of 17,883,136), F2 7 (0 of 16,519,168), F6 17,314 (174,160 of 17,731,584); acquire.cta try_wait F0 0 (0 of 17,731,584), F2 9 (0 of 15,912,960), F6 17,135 (162,941 of 17,428,480). All trials 16,084,992 on H200.
- SASS: kern<0,7> (relaxed), <0,9> (acquire test_wait) and <0,10> (try_wait) are query 0x21b0 (wb1), `STG.E.STRONG.GPU` 0x21c0 with an empty wait mask: all live, as B300.
- On this H200, as compiled by nvcc 13.2 for sm_90a, one `acquire.cta` query (test_wait or try_wait) was followed by a store performed before the arrival, 17,314 and 17,135 times under F6, at the relaxed control's rate (17,188): D255's rule that an acquire-side query is an ordering step is rejected on a second machine. F0 0 for all; F2 gave 7 to 9 in 16.1M for all three, again equal to the control. Late-iters were 0 in every row (B300's F2 rows ran mostly late).

**T199 (relaxed-query-local-overwrite, `out7/T199.txt`): differs from B300: no A or Q positive (0 of 40,550,400 under the flood, 0 of 525,429,439 with the hot barrier), while the E control fired.**
- H200 (B300), p1 rCOPY of p1 total. A no lever 0 of 529,093,917 (0 of 580,588,869), flood 0 of 40,550,400 (51 of 52,436,938), hot barrier 0 of 525,429,439 (2,899 of 576,191,228). G no lever 0 of 525,306,800 (0 of 546,653,444), flood 0 of 40,280,064 (0 of 50,618,359). Q no lever 0 of 529,093,608 (0 of 588,136,252), flood 0 of 40,550,400 (45 of 52,436,945). E no lever 0 of 528,731,164 (0 of 591,734,522), flood 1,450 of 40,278,614 (139 of 51,527,538).
- SASS: A (kern<0,0>) and Q (kern<3,0>) are identical: `PHASECHK` 0x0cd0 (wb1, rb0), `IMAD.MOV` 0x0ce0 waiting on scoreboard 0 (the query's operand read), unconditional `STS` 0x0cf0 with an empty wait mask: the store does not wait for the result, as on B300. G (kern<1,0>): `@P0 IMAD.MOV` 0x0ce0 waits on the query's scoreboard 0, `@P0 STS` 0x0d00: ordered. E (kern<2,0>): `STS` 0x0ce0 before `PHASECHK` 0x0cf0.
- On this H200, as compiled by nvcc 13.2 for sm_90a, a store after a successful relaxed (or non-blocking acquire.cta) query was not observed to be performed before the copy landed. The window opens (E: 1,450 of 40,280,064 under the flood, 3.6e-5, 13 times B300's 2.7e-6); B300's A/E ratio (0.36) would have predicted about 535 A hits in 40.55M, and none occurred. E was not run with the hot barrier, so that row has no calibration. B300's reading (D225 and D227's receipt edge rejected) has no second machine here; this does not contradict it.

**T164 (war-generic-read-async-write, `out7/T164.txt`): as on B300 in kind (a bare `.release.cta` arrive is overtaken by the bulk write), about a tenth of the rate; the SASS exposes fewer loads.**
- H200 (B300), words 10,813,440,000 per rep (12,124,160,000), overtaken rep 0 / rep 1. V0 70,708,552 / 70,381,840 (897,510,480 / 897,788,696); V1 0 / 0 (0 / 0); V2 70,751,248 / 70,782,208 (897,706,880 / 897,878,792); V3 3,882,618,656 / 3,919,498,536 (5,398,162,664 / 5,404,777,152). other 0 everywhere.
- SASS: V0 (kernel<0>) issues 16 `LDS` per thread; the arrive `SYNCS.ARRIVE.A1T0` 0x0e00 has an empty wait mask, and one load is unconsumed at it (`LDS` 0x0b90, wb0, first waited at 0x0e20); the other 15 are waited by value consumers before it. B300 left three unconsumed. kernel<2> is identical to kernel<0>. V1 (kernel<1>): `MEMBAR.ALL.CTA` 0x0bc0, `FENCE.VIEW.ASYNC.S` 0x0bd0, arrive 0x0e60, with the last load consumed at 0x0e30 first: compiler-ordered, zero says nothing. V3: arrive 0x0790 before all loads.
- On this H200, as compiled by nvcc 13.2 for sm_90a, a `.release.cta` arrive (and the relaxed one, same code) performed with a generic `ld.shared` still outstanding and the bulk write landed first: 0.654% of words (V0), detector V3 35.9% (B300: 7.40%, 44.5%). Rejects model meaning 3 for this shape on a second machine. If only the one unconsumed word per thread (1 of 16) can be overtaken, about 10% of those words were; B300's three give about 39%, so the rates differ by more than the exposure alone.

**T189 (incta-read-overwrite, `out7/T189.txt`): extends B300: the bare-arrive overwrite is observed on this H200 too, which T142b did not show.**
- H200 (B300): V0 OVERWRITTEN 2,224,076,624 of 44,291,850,240 words, 5.02% (1,883,125,140 of 49,660,559,360, 3.79%); V1 0 (0); V2 0 (0); V3 11,370,247,796, 25.7% (6,957,055,344, 14.0%). other 0.
- SASS: k<0>: `LDS.128` 0x0320, 0x0350, 0x0370, 0x0380 (wb0, 2, 3, 4), `SYNCS.ARRIVE` 0x0390 with an empty wait mask; the first wait on a load is 0x03c0, after the arrive: four loads outstanding, as B300. k<1>: `MEMBAR.ALL.CTA` 0x0390, `FENCE.VIEW.ASYNC.S` 0x03a0 and arrive 0x03b0 wait only on scoreboard 5 (the membar's), not the loads', as B300. k<2>: the `LOP3` chain waits on all four loads before `STS` 0x0440 and the arrive 0x0450: compiler-ordered. k<3>: arrive 0x0340 before the reads.
- On this H200, as compiled by nvcc 13.2 for sm_90a, a thread's outstanding shared reads were overtaken by an asynchronous overwrite another warp issued after seeing its bare arrive, in 5.02% of words; this rejects the within-scope relay (D223, DSD1179) on a second machine and contradicts the B300 README's limit that the H200 showed no window (T142b gave 0 of 2,640,000 there; this shape, same CTA with a shared-to-shared copy, opens it). V1's 0 of 44.3 billion has no scoreboard wait on the loads, so the hold is the fence's in hardware, which T142d on this H200 timed (269 cycles with reads outstanding, against 32 for the fence with nothing outstanding); V2 is ptxas's.

**T216b (same-cta-read-refill, `out7/T216b.txt`): as on B300.**
- H200 (B300), tiles 10,560,000 per row (11,840,000): V0 bare arrive no flood 10,559,472 next-tile, 7,474,191,790 words (11,839,408, 8,113,216,782); flood 10,559,472, 6,398,034,807 words (11,839,334, 7,099,199,564). V1 fence.proxy.async 0 / 0 (0 / 0); V2 consumed 0 / 0 (0 / 0); V3 arrive then spin S=0, 500, 2,000, 20,000: 10,559,472 in each, in both lever states (11,839,408 each). The 528 unoverwritten tiles are exactly 132 CTAs x 4 launches; B300's flood row had 74 more than its 592, none here. Timeouts 0.
- SASS: rr<0>: 64 `LDS` 0x0820 to 0x1050; the last wait on scoreboard 0 is 0x0b40, after which 45 loads (0x0b70 to 0x1050) are issued, and `SYNCS.ARRIVE.A1T0` 0x1060 has an empty wait mask: at least 45 reads outstanding, live (B300: all 64). rr<1>: `MEMBAR.ALL.CTA` 0x1060, `FENCE.VIEW.ASYNC.S` 0x1070, arrive 0x1080 wait only on scoreboard 2 (the membar's). rr<2>: global stores of the loaded values precede the arrive 0x14e0: compiler-ordered. rr<3>: arrive 0x0850 before the loads.
- On this H200, as compiled by nvcc 13.2 for sm_90a, the bare same-CTA arrive did not keep 64 earlier generic shared reads ahead of the async-proxy refill, in 34.6% of words without and 29.6% with the flood (B300 33%, 29%); the reading of D234 is rejected on a second machine. V1's 0 rests on the fence's hardware hold (T142d on this H200), not a scoreboard wait; V2 is ptxas's.

**T161 (s-two-warp-cta-handoff, `out7/T161.txt`): differs from B300 in power: the calibration fires here (1.1e-4), so rows 2 and 3 are real positives; row 4's zero is the hardware's but not delay-matched.**
- H200 (B300), instances 15,840,000 per row (17,760,000), (1,1) weak: row 0 calibration 1,776 (9); row 1 one thread + `barrier.sync 1,32` 1,758 (13); row 2 two warps + `barrier.sync 1,64` 1,707 (10); row 3 two warps + mbarrier 1,441 (6); row 4 + `fence.acq_rel.gpu` 0 (0). (1,2): 5,635,101, 5,585,163, 6,901,001, 6,127,525, 1,726,429 (B300: 7,382,825, 7,286,988, 8,083,511, 7,380,629, 3,584,029). other 0, timed out 0 in every row (B300 row 3: 823).
- SASS (one kernel, variant at run time): reader `LDG.E.STRONG.GPU` 0x1bf0, `CCTL.IVALL` 0x1c00 waiting on its scoreboard, `@!P1 STG.E.STRONG.GPU` 0x1c40: ordered, the intended acquire. Rows 2 and 3 measure: the releasing `BAR.SYNC 0x1, 0x40` 0x1b10 or bare `SYNCS.ARRIVE` 0x1b70 follows the x store 0x19c0 with no scoreboard wait; warp 1's `BAR.SYNC 0x1, 0x40` 0x1240 or bare `TRYWAIT` 0x12f0 precedes `@!P0 STG` 0x13c0 with an empty wait mask. Row 4 adds `MEMBAR.ALL.CTA/GPU`, `ERRBAR`, `CGAERRBAR`, `CCTL.IVALL` waiting on all (0x1370 to 0x13b0), as B300.
- On this H200, as compiled by nvcc 13.2 for sm_90a, a CTA-scope handoff between two warps (barrier or `.release.cta`/`.acquire.cta` mbarrier) did not keep warp 0's store ahead of warp 1's for another SM's acquire-then-store: 1.08e-4 and 9.1e-5 per instance against 1.12e-4 calibrated. Per (1,2) instance the rows are 2.47e-4 and 2.35e-4 against 3.15e-4; no delay-matched control exists, so that lower rate is not read as ordering. This rejects D217's F1 and any meaning in which in-scope CTA synchronization orders the first store for observers on other SMs, on the machine that B300's README named as informative. Row 4 is live: no wait in warp 1 covers warp 0's x store (0x19c0), so its zero is the hardware's. At the calibration rate per (1,2) instance about 544 were expected, but that presumes the weak rate does not depend on how late y is, and it does: the barrier row alone falls from 3.15e-4 to 2.47e-4 per (1,2) instance, and the fence cuts (1,2) instances 3.3-fold. So the zero cannot separate hardware cumulativity from the delay the fence adds; no delay-matched control exists, as on B300, whose README read it as weakly informative.

**T170 (2p2w-release-first, `out7/T170.txt`): as on B300 in kind; the window is open for every release form at about 1.6%, about 0.4 of the B300 rate.**
- H200 (B300), (1,2) 2+2W per trial at stagger 0 / 1. v0 `st.relaxed.gpu` 29,793,033 of 1,869,643,776, 1.59% / 1.57% (4.00% / 3.93%); v1 `st.release.cta` 29,719,416 of 1,864,237,056, 1.59% / 1.57% (3.98% / 3.92%); v2 `st.release.gpu` 24,498,412 of 1,507,393,536, 1.63% / 1.60% (3.53% / 3.49%); v3 `atom.release.gpu.exch` 20,555,362 of 1,268,957,184, 1.62% / 1.60% (3.76% / 3.75%); v4 `fence.acq_rel.gpu` control 22,441,017 of 1,493,336,064, 1.50% / 1.47% (3.66% / 3.61%). Same-half to cross-half about 48:52 (B300 42:58). Timeouts 0, other 0.
- SASS (kernel `litmus`): the first store precedes the second `STG.E.STRONG.GPU` (0x11c0 in P's code, 0x13b0 in Q's, empty wait masks): v0 `STG` 0x1130; v1 `MEMBAR.ALL.CTA` 0x1150 and `STG.E.STRONG.SM` 0x1160; v2 `MEMBAR.ALL.GPU/ERRBAR/CGAERRBAR` 0x1180 to 0x11a0 and `STG` 0x11b0; v3 the same sequence 0x1080 to 0x10a0 and `ATOMG.E.EXCH.STRONG.GPU` 0x10b0; v4 membar sequence, `CCTL.IVALL` waiting on all 0x1100, `STG` 0x1110. Every membar precedes the first store; no row compiler-ordered, as B300.
- On this H200, as compiled by nvcc 13.2 for sm_90a, release store (`.cta`, `.gpu`) and release exchange were each observed landing after the same thread's later relaxed store, at 100% (v1), 102% and 102% of the relaxed rate; this rejects every meaning in which a release access is never performed after its thread's later accesses (D220), on a second machine. The control v4 is positive (1.50%), so the membar and `CCTL.IVALL` before both stores do not close the window here either.

**T151 (object-history-cta-point, `out7/T151.txt`): as on B300 (V1 misses, V2 to V4 zero), with a calibration about 700 times higher under P1.**
- H200 (B300), misses of 1,689,600,000 owner queries per row (1,894,400,000), P0 / P1. V0 480 / 2,506,943 (128 / 3,407); V1 `fence.acq_rel.cta` 0 / 161,307 (0 / 166); V2 `barrier.sync id,32` 0 / 0 (0 / 0); V3 cluster fence at sender 0 / 0 (0 / 0); V4 cluster fences at both 0 / 0 (0 / 0); V5 `__nanosleep(1000)` 0 / 704 (0 / 96). No hangs, no same-SM clusters.
- SASS: sender V0 (kern<0,0>): `SYNCS.ARRIVE.TRANS64.RED` 0x1270 (rb1), `ST.E.STRONG.GPU` 0x12b0; the first wait on scoreboard 1 is the `LDS` at 0x12c0, after the store. V1 (kern<1,0>): `MEMBAR.ALL.CTA` 0x1290, `NOP` waiting on all 0x12a0, `ST` 0x12b0: the wait covers the RED's operand read only, as B300. V2: `BAR.SYNC R13, 0x20` 0x12d0, no scoreboard wait. V3 and V4: membar sequence and `CCTL.IVALL` waiting on all (0x12d0 in V3). V5: `NANOSLEEP` 0x1280. Owner (kern<1,0>): arrive 0x0ce0, query 0x0d30, no wait between. Same structure as B300.
- On this H200, as compiled by nvcc 13.2 for sm_90a, V1 missed 161,307 times in 1.69e9 under the flood, so a CTA-scope fence did not give the barrier's update order across CTAs: D216's object histories are rejected on a second machine, and the rate does not rest on latency, since the 1,000 ns sleep gave 704. V1 is 6.4% of V0 (B300: 4.9%). V2's zero (no scoreboard wait) against V1's 161,307 again suggests `BAR.SYNC` drains the RED in hardware, not shown. V3's zero beside V5's 704 is consistent with a drain but delay was not matched. V0 P0 (480) is still too few to read the P0 zeros.

**T157 (lb-atomic-fence-cta, `out7/T157.txt`): as on B300 for the calibrations; the fence rows are compiler-ordered, and so is the spin row here, which differs from B300.**
- H200 (B300), (1,1) of 7,920,000 per variant (8,880,000): LB calibration 100,121 (164,828); LB+fence.cta 0 (0); AA calibration 99,901 (172,372); AA+fence.cta 0 (0); AA+fence.gpu 0 (0); AA+spin512 0 (4,818). Timed out 0 in every row (B300: 131 to 3,500). Rates 1.264% (LB) and 1.261% (AA), B300 1.86% and 1.94%.
- SASS: LB `LDG.E.STRONG.GPU` 0x1500 (wb5), `STG` 0x1510 with an empty wait mask: live. AA: leader-lane `ATOMG.E.ADD.STRONG.GPU` 0x17c0 (wb2), `STG` 0x17e0 with an empty wait mask, the `SHFL.IDX` that consumes the result 0x17f0 after it: live. LB+fence.cta: `MEMBAR.ALL.CTA` 0x14b0 then `NOP` waiting on all 0x14c0: ordered. AA+fence.cta: `SHFL.IDX` 0x1870 waits on the atomic, then `MEMBAR`/`NOP` 0x1880/0x1890: ordered. AA+fence.gpu: `SHFL` 0x1610 waits on it, `CCTL.IVALL` waiting on all 0x1650: ordered. AA+spin512: `SHFL.IDX` 0x16d0 waits on the atomic (scoreboard 2) before the clock spin 0x16e0 to 0x1740 and `STG` 0x1760: ordered by a value consumer on sm_90a; B300's spin row had no such wait.
- On this H200, as compiled by nvcc 13.2 for sm_90a, relaxed atomics load-buffer like loads (99,901 against 100,121 of 7.92M), as on B300. All four zero rows are ptxas-ordered, so none asks the hardware; AA+fence.cta still does not decide DSD1075's atomic clause, and, unlike on B300, this H200 run has no valid delay control for the atomic rows (its spin row is ordered). The A100 row remains the deciding one.

**T153 (copy-source-refresh, `out7/T153.txt`): as on B300.**
- H200 (B300), checked / stale / bad_copy / bad_prime / timeouts: overlap-source-cta-ca 2,688,000 / 2,688,000 / 0 / 0 / 0 (2,128,896 / 2,128,896); disjoint-source-cta-ca 2,544,640 / 2,544,640 / 0 / 0 / 0 (2,318,848 / 2,318,848); overlap-source-cluster-ca 2,385,408 / 0 (2,006,528 / 0); overlap-source-cta-cg 2,461,184 / 0 (1,975,296 / 0). Testers on SMs 124 and 125; other 0.
- SASS: prime `LDG.E.STRONG.SM` 0x05c0 consumed by `ISETP` 0x0630 before the READY arrive (`MEMBAR.ALL.CTA/GPU` 0x0640, `SYNCS.ARRIVE.RED` 0x0680). Writer: `STG.E.STRONG.GPU` x 0x0b50, `MEMBAR.ALL.CTA/GPU` 0x0b70/0x0b80, `FENCE.VIEW.ASYNC.S` 0x0b90, `UBLKCP.S.G` 0x0c40. FULL wait: `.cta` is a bare `TRYWAIT` 0x0740, `.cluster` adds `@P1 CCTL.IVALL` 0x0730 waiting on it. Final reads: `.ca` `LDG.E.STRONG.SM` 0x0880 after `LDS` 0x0870, `.cg` `LDG.E.STRONG.GPU` 0x0800. Same as B300.
- On this H200, as compiled by nvcc 13.2 for sm_90a, the receiver's `.ca` read of x returned the pre-write value in 2,688,000 of 2,688,000 trials after a `.cta` wait, even though the copy it had just read held the current x; the disjoint control was equally stale, and the cluster-wait and `.cg` rows were fresh in all trials. That rejects meanings forbidding a stale weak `.ca` read after a `.cta` wait (D215's per-byte closure) on a second machine; as on B300, the stale line is inferred from the controls, not probed.

**T174 (exit-remote-store, `out7/T174.txt`): same existence result as B300, but the late fraction is not a fixed 33/64.**
- H200 rows (trials, late_trials, late chunks; timeouts 0, same_sm 0 everywhere; 64 clusters per launch): RELEASE 0/22,578,752, 0/22,673,152, 0/22,620,224 (B300 0 in 5.3e7). RELAXED late in 21,514,944 of 21,514,944, 21,555,520 of 21,555,520, 21,396,224 of 21,396,224 (B300 99.99–100%). EXIT delay 0: 20,045,134 of 21,555,968 (93.0%), 1,352,328,196 chunks; delay 256: 16,791,680 of 21,680,192 (77.5%), 1,036,910,090; delay 2048: 16,150,992 of 21,534,656 (75.0%), 835,086,814. B300 EXIT was 51.6% at every delay (9,352,249 / 9,236,309 / 9,166,124).
- sm_90a SASS: as on sm_103a. The probe stores are generic `ST.E.128` with operand-read scoreboards only (last one 0x1e10), then `@!P0 EXIT` 0x1e20 with an empty wait mask and no `MEMBAR`. RELAXED is a bare `UCGABAR_ARV` 0x1e70; RELEASE is `MEMBAR.ALL.CTA` 0x1ea0, `MEMBAR.ALL.GPU` 0x1eb0, `ERRBAR`, `CGAERRBAR`, `UCGABAR_ARV` 0x1ee0. Nothing orders the EXIT arm, so the row asks the hardware.
- On this H200, as compiled by nvcc 13.2 for sm_90a, a warp that issued `st.shared::cluster` stores and exited without arriving left some probe chunk still 0 after the peer passed cluster barrier #2, in 75–93% of trials (about 52–68 of 512 chunks per late trial). That rejects "a thread's exit completes its outstanding remote stores" on a second machine, and the calibration (RELAXED 100%) and the RELEASE zero both behave as on B300. It agrees with B300 and extends it.
- Not the B300's placement effect: late trials per launch are 59.5, 49.6 and exactly 48.0 of 64 at the three delays (means from the row totals; per-launch counts are not printed), so the late share falls with delay here and was constant at 33 on B300. Whether the H200's share is a placement effect was not tested.

**T182 (lb-store-behind-dependent-effect, `out7/T182.txt`): as on B300 for the SASS and the existence of (1,1); the hoisted rows' counts are 16–33% above the calibration, where B300's matched it.**
- H200 (1,1) of 5,280,000, pairs on one SM 0, timed-out 0 in every row: LB calibration 55,586; order control 64,435; LB behind predicated weak store 72,199; behind predicated strong store 0 ((0,0) 3,686,590); behind data-dependent weak store 73,830; negative control 0 ((0,0) 3,661,416). B300 (of 5,920,000): 131,961; 131,953; 131,956; 0; 129,790; 0.
- sm_90a SASS, same shape as sm_103a. V_DATA_W: `LDG.E.STRONG.GPU` 0x1600, `STG.E.STRONG.GPU [y]` 0x1620, then the data store 0x1630 waits on scoreboard 2: reordered, asks. V_PRED_W: `LDG` 0x1690, `STG [y]` 0x16b0, `ISETP` 0x16c0 waits on the load, weak predicated store 0x16d0: reordered, asks. V_PRED_S: `ISETP` 0x1710 waits on the load before both strong stores (0x1720, 0x1730): compiler-ordered. V_DEP: `LOP3` 0x1660 waits on the load before `STG` 0x1670: compiler-ordered.
- Licenses on this H200, as compiled by nvcc 13.2 for sm_90a: ptxas puts the independent store ahead of the load-dependent effect in both measuring arms, so a PTX-level first-effect-stall rule is unsound for compiled code here too, and no run gave the hardware a dependent effect issued first. (1,1) was observed in both arms that ptxas reordered (V_PRED_W, V_DATA_W), never below the calibration; the order control stores [wr] first in program order and is not a reordering. The zeros of V_PRED_S and V_DEP are ptxas's and say nothing about hardware. Agrees with B300; the same limit applies.
- The rates differ across arms by far more than counting noise (sd about 240 on 55,586), unlike B300. Which of timing or code layout causes it was not investigated, and a higher count in a reordered arm is not a hardware-ordering result.

**T194 (rmw-order-across-drain, `out7/T194.txt`): as on B300 in every row; inversion was not observed in modes 7, 8, 9 here either.**
- H200 INVERSION counts (trials; no start timeouts, no same-SM groups, `final c != 2` 0 in every mode): 0 st f then atom 2,767,416 of 55,689,216 (B300 79,430 of 186.9M); 1 atom no K 2,761,343 (76,984); 2 atom cta 0 of 45,010,944 (0); 3 atom cluster 0 of 35,008,512 (0); 4 atom gpu 0 of 35,008,512 (0); 5 red no K 3,004,602 of 57,716,736 (80,487); 6 red cta 2,288,781 of 54,607,872 (69,738); 7 red cluster 0 of 35,143,680 (0); 8 red gpu 0 of 35,008,512 (0); 9 red sc.gpu 0 of 35,008,512 (0); 10 atom no K no flood 10,731 of 207,347,712 (193). Rates are about 5e-2 here against 4e-4 on B300 (modes 0, 1, 5, 6) and 5e-5 against 1e-6 in mode 10.
- sm_90a SASS, same structure. Modes 3 and 4 share one code: `ATOMG.E.ADD.STRONG.GPU` 0x08d0 (write scoreboard 2), `MEMBAR.ALL.GPU` 0x0900, `CCTL.IVALL` 0x0930 with wait mask 111111, flag `STG` 0x0940: compiler-ordered. Mode 2: `MEMBAR.ALL.CTA` 0x0900, `NOP` 0x0910 wait 111111, `STG` 0x0920: compiler-ordered. Modes 7 and 8 share one code: `REDG` 0x08b0 (operand-read scoreboard only), `MEMBAR.ALL.GPU` 0x08c0, `CCTL.IVALL` 0x08f0 wait 111111, `STG` 0x0900; mode 9 `MEMBAR.SC.GPU` 0x08c0, `CCTL.IVALL` 0x08f0 wait 000000. Mode 6: `MEMBAR.ALL.CTA` 0x08c0, `NOP` 0x08d0 wait 111111, `STG` 0x08e0. Modes 1 and 5: no fence, no wait; mode 0 stores the flag at 0x08c0 before the atom.
- Licenses on this H200, as compiled by nvcc 13.2 for sm_90a: unfenced and `.cta`-fenced red, and unfenced atom, were seen performed after the flag is visible: rejects a meaning forbidding it. Modes 2, 3, 4 are compiler-ordered and say nothing about hardware. Modes 7, 8, 9 are hardware's: inversion was not observed in 35,143,680, 35,008,512 and 35,008,512 trials (rule-of-three bound about 8.6e-8 each) against 4–5% without it (mode 5 5.2%, mode 6 4.2%). Mode 6's inversion (4.2%) shows the `.cta` fence does not drain. The B300 caveat stands: no delay-matched control, so the zeros may be `MEMBAR` latency.

**T205 (clc-handback-release-cost, `out7/T205.txt`): same SASS and same Part A shape as B300; the cost of `release.cluster` is smaller and bulk and generic cost the same; Part B is clean in both passes.**
- Part A medians, cycles (nothing / 64 KB bulk outstanding / 64 KB generic outstanding / bulk + wait_group 0), identical in both passes: release.cta 2 / 2 / 2 / 7 (B300 same); release.cluster 271 / 663 / 663 / 668 (B300 272 / 908 / 1,064 / 914); PTX idiom 32 / 32 / 32 / 37 (B300 32 / 32 / 33 / 37). Validity line: `release.cluster generic-minus-nothing 392 cycles (harness sees a wait); bulk drain pending 5 cycles (STORES ALREADY DONE: uninformative)`.
- sm_90a SASS in the timed window: release.cta a bare `SYNCS.ARRIVE.TRANS64.RED.A1T0` (0x0960 in the nothing case); release.cluster `MEMBAR.ALL.CTA`, `MEMBAR.ALL.GPU`, `ERRBAR`, `CGAERRBAR`, arrive (0x0960–0x09a0); idiom `MEMBAR.ALL.CTA`, `FENCE.VIEW.ASYNC.S`, arrive (0x0b10–0x0b30 in the bulk case). The bulk case starts after `UTMACMDFLUSH` and `DEPBAR.LE SB0, 0x0` (0x0ab0), so bulk stores cannot be pending: the same design limit as B300.
- Part B, ns per handoff, added by the edit over c70: 0 bytes +2.70 (+0.31%) and +2.35 (+0.27%) in the two passes (B300 +4.41, +0.46%); 4,096 per warp +140.86 (+13.62%) and +139.15 (+13.40%) (B300 +254.56, +25.39%); 16,384 +264.50 (+12.93%) and +269.59 (+13.19%) (B300 +149.06, +8.73%). The idiom adds +1.73/+1.06 at 0 bytes, −2.08/−4.27 at 4 KB, +6.50/+9.00 at 16 KB. No disturbed launch; `response_mismatches` 0; the drain reference stays under 10 ns (UNINFORMATIVE).
- Licenses on this H200, as compiled by nvcc 13.2 for sm_90a: the `MEMBAR.ALL.GPU` sequence costs 392 cycles over nothing after 64 KB of generic stores (the generic control fired; the bulk stores had already completed, so the bulk row says nothing about a bulk drain), so it pays a store-related drain; the cta-scope idiom did not wait for pending generic stores (32 versus 32). The edit's cost at 4 KB and 16 KB is 13% on H200, not below 1%; B300's 4 KB figure (25%) rested on one pass. Agrees with B300 in sign and extends it; unlike B300 the 4 KB and 16 KB points repeat across passes. No test of waiting for pending bulk writes, as on B300.

**T222 (mbarrier-token-bits, `out7/T222.txt`): as on B300, with identical counts.**
- H200 rows (threads, phases, skew: phases with >1 distinct token / max distinct / repeats of an earlier phase's token): 1, 4096, 0: 0 / 1 / 4094; 32, 1024, 0: 0 / 1 / 1022; 128, 1024, 0: 1024 / 4 / 4088; 128, 256, 2000: 256 / 4 / 0; 1024, 256, 500: 256 / 32 / 0. Summary 1,536 phases with different tokens, 9,204 repeats. All equal to B300's. Token tops are 7fff, 7ffe, 7fe0 and alternate by the top bit; with skew the low word differs per phase (phase 0 `7ffc0000e37d6a17`, phase 1 `fffc0000e37d8251`), as on B300.
- sm_90a SASS matches: one `SYNCS.ARRIVE.TRANS64.A1T0 R4, [UR4], RZ` per warp (0x0330), token stored by `STG.E.64` 0x0340, `SYNCS.PHASECHK.TRANS64.TRYWAIT` poll 0x0350. Same-warp lanes share one arrive, so only the multi-warp rows ask.
- On this H200, as compiled by nvcc 13.2 for sm_90a, arrivals of different warps into one phase returned different token bits in every phase of the multi-warp rows (4 of 4, 32 of 32 distinct): rejects a token that is a function of (object, phase) alone; second machine for B300's result, and Hopper where B300 had Blackwell. What the low-word bits encode was not determined. Header says `sm_90` (not hard-coded B300).

**T233 (mbarrier-token-two-ahead, `out7/T233.txt`): as on B300, now on Hopper.**
- H200: all 8 blocks `parity-waits-all-true=1`; block 0 prints d = 70 … 1 with `test_wait` and `try_wait` both 1 at odd d and 0 at even d, tokens `0xfffff80000000000` (odd d) and `0x7ffff80000000000` (even d), identical to B300. `SUMMARY cells=560 agree_with_phase_reading=280 agree_with_parity_reading=560 try_wait_differs_from_test_wait=0`, same as B300. Blocks 1–7 print only their header, as on B300.
- sm_90a SASS: `SYNCS.ARRIVE.TRANS64.A1T0 R4` 0x0180; each query a `SYNCS.PHASECHK.TRANS64` and a `.TRYWAIT` with only the token's high word as operand (R11 at 0x02b0/0x02c0, R17 at 0x0360/0x0370, …): the same lowering as sm_103a, so every cell asks.
- On this H200, as compiled by nvcc 13.2 for sm_90a, a stale token's `test_wait` and `try_wait` answered by the token's bit 63 against the barrier's current phase parity at every distance 1–70, and the phase reading was not supported. Agrees with B300; it answers B300's "not run on Hopper" limit. Only the high word reaches the instruction, so low-word bits remain untested, and only two token values occur.

**T212 (mma-subnormal-c-window, `out7/T212.txt`): as on B300 in every row.**
- H200: rows 0–2 (controls) all `true` 4,194,304; rows 3–7 (C = 0x1, 0x2, 0x3, 0x10, 0x007fffff) all `clip_only` 4,194,304, `true` 0, `other` 0; sample outputs equal C. Identical to B300's table.
- sm_90a SASS: `HMMA.16816.F32.BF16 R4, R8, R4, R12` (four copies, 0x0120, 0x04f0, 0x08b0, 0x0c70), operands from arguments, no ordering involved; the same instruction as on sm_103a.
- On this H200, as compiled by nvcc 13.2 for sm_90a, `mma.sync.m16n8k16` bf16 with F32 accumulate returned exactly C for subnormal C when the products (2^-148 in total) lie below the minimum-normal grid, and the controls show products survive when C is 0: the own-exponent meaning is rejected on a second machine, which now covers a Hopper and a Blackwell `mma.sync`. One bf16 value, one layout; the row-7 caveat (needs 25 bits below C's exponent) and the `tcgen05.mma` gap stand.

**T221 (fma-carrier-boundary, `out7/T221.txt`): as on B300 in all 12 rows; a ptxas fact, now for nvcc 13.2 on sm_90a.**
- H200: direct, `mul x1.0`, `min t,t`, `mul.rn x1.0`, `mul.ftz;neg.ftz;add` fused 4,096 each; explicit `.rn`, B `mul.ftz x1.0`, `add +0.0`, `add.ftz -0.0`, `max.ftz t,t`, `max t,-inf`, `cvt.f64.f32` separate 4,096 each; other 0; controls OK. Same table as B300.
- sm_90a SASS agrees row by row: fused `FFMA` at 0x0130 (and `FFMA.FTZ` for neg.ftz); separate rows `FMUL`/`FADD`, `FADD.FTZ ..,-RZ`, `FMNMX` for `max t,-inf`, `F2F.F64.F32` and `DADD` for the widening; `add +0.0` is `FFMA …, RZ` then `FADD`.
- Licenses: for this nvcc 13.2 sm_90a toolchain, no boundary row fused, and `min t,t` and `mul.rn x1.0` fused; the listed-transport lists stay rejected for those two steps. Nothing here is a hardware fact. It extends T221 to a second ptxas version and target with identical decisions.

**T171 (setmaxnreg-split-sites, `out7/T171.txt`): as on B300; the calibration fired in every CTA.**
- H200 (52,800 CTAs per mode, tag_errors 0): mode 0 common dec 56: rescued 0, warps done 0/0/0/0/52,800; mode 2 common dec 72 (calibration): rescued 52,800, done 52,800/0/0/0/0; mode 1 four role-local dec 56 (question): rescued 0, done 0/0/0/0/52,800. B300 (59,200 CTAs): 0 / 59,200 / 0 with the same warp-done vectors.
- sm_90a SASS: `run<1>` has four `USETMAXREG.DEALLOC.CTAPOOL 0x38` at 0x01f0, 0x02f0, 0x03f0, 0x04f0 on separate paths, a common rescue `DEALLOC 0x18` at 0x0730 and one `TRY_ALLOC` loop (0x0750–0x0780, 0xc8); `run<0>` `DEALLOC 0x38` 0x00e0; `run<2>` `DEALLOC 0x48` 0x00e0. The four split sites survived and the donors do not exit before the decision.
- On this H200, as compiled by nvcc 13.2 for sm_90a, four role-local decrease sites credited the pool as one common site does (0 of 52,800 rescued) while a 2,048-register shortfall rescued every CTA, so the zero is informative. This rejects site-dependent credit for this shape on a second machine. Mode 2 again completed zero warps (not three): the pool is not a simple register count on H200 either, which has the same 65,536 registers per SM; the chunk and warpgroup-atomic readings stay open. Equal-size sites only.

**T203 (setmaxnreg-split-site-return, `out7/T203.txt`): as on B300.**
- H200 (52,800 CTAs, 211,200 receivers per mode, deficit 0 in all): last receiver saw 0/1/2/3/4 donors 0/0/0/0/52,800 in modes 0, 3, 1, 2. Late donor saw the flag in 52,800 CTAs in modes 3 and 2, 0 timeouts. B300 had the same shape at 59,200 and 236,800.
- sm_90a SASS: one `TRY_ALLOC` 0xc0 loop (0x0120–0x0140) and five `USETMAXREG.DEALLOC.CTAPOOL 0x40` (0x0b30, 0x0c10, 0x0d10, 0x0df0, 0x0e80). Each is followed by its own tag store, and 0x0e80 by a role-indexed store, so it is the common site. The split sites are distinct; donors exit right after the decrease.
- On this H200, as compiled by nvcc 13.2 for sm_90a, each split-site decrease supplied one receiver in 52,800 of 52,800 CTAs, whichever site was late, with no hang or deficit; mode 3 shows the fourth receiver waited for the late donor in every CTA. Rejects site-dependent credit for this shape on a second machine. Same limits: equal sizes, donors exit after the decrease, no split-site increases.

**T257 (shfl-pending-load-store, `out7/T257.txt`): as on B300, not informative for the shuffle question; (1,1) in modes 0–3 at 1.4–2.0%, mode 4 zero is compiler-ordered.**
- H200 (1,584,000 trials per mode, timeout 0, sameSM 0): mode 0 (1,1) 31,759; 1 shuffle of lane ID 25,046; 2 shuffle of load 22,306; 3 dead shuffle 26,557; 4 shuffle plus fence 0 ((0,0) 1,566,283). B300 (1,776,000 trials): 31,361; 27,226; 31,762; 32,469; 0. A100: 2,681 (mode 0), 0 (mode 1), 0, 2,337 (mode 3), 0.
- sm_90a SASS: mode 2: `LDG.E.STRONG.GPU` 0x1590 (scoreboard 2), `STG.E.STRONG.GPU` 0x1630, then `SHFL.IDX` 0x1680 waits on scoreboard 2: the store is issued ahead of the shuffle, as on sm_103a and unlike sm_80. Mode 3: `WARPSYNC.ALL` 0x15a0 and no `SHFL` (deleted by ptxas), first wait on the load the `SEL` 0x1670 after `STG` 0x1660. Mode 1: `SHFL.IDX` of the lane ID 0x1660 after `STG` 0x1630. Mode 4: `SHFL.IDX` 0x1610 waits on scoreboard 5, `MEMBAR.ALL.GPU` 0x1620, `CCTL.IVALL` 0x1650 wait 111111, then `STG` 0x16e0: compiler-ordered.
- On this H200, as compiled by nvcc 13.2 for sm_90a, the store following the shuffle in program order was issued before it and (1,1) was observed (22,306 of 1,584,000), so D264's waiting prerequisite is unsound for ptxas-compiled programs on a second machine; it does not test whether hardware makes a `.sync` collective wait. Mode 4's zero says nothing about hardware.
- The rates differ across modes by up to 30% (mode 2 is 30% below mode 0; on B300 it was 1% above); the cause was not investigated, and only mode 0 is a clean calibration.

**T258 (lb-atom-fence-cta, `out7/T258.txt`): fence rows are compiler-ordered on sm_90a (all of them), so this run cannot answer the CTA-fence question; atom load buffering as on B300.**
- H200 (1,1) of 9,504,000 (66 pairs, 36 launches; pairs on one SM 0, timed-out 0): LB calibration 108,856; LB + `fence.acq_rel.cta` 0; atom LB calibration 119,478; atom + `fence.acq_rel.cta` 0; atom + `fence.acquire.cta` 0; atom + `fence.acq_rel.gpu` 0. B300 (of 10,656,000): 139,945; 0; 143,986; 0; 0; 0.
- sm_90a SASS: ptxas warp-aggregates the atom (`VOTEU.ANY`, `FLO`, `@P0 ATOMG`, then a `SHFL.IDX` broadcast), as on sm_80. Row 3: `@P0 ATOMG.E.ADD.STRONG.GPU` 0x1830 (write scoreboard 2), `SHFL.IDX` 0x1850 waits on scoreboard 2, `MEMBAR.ALL.CTA` 0x1860, `NOP` 0x1870 wait 111111, `STG` 0x1880: ordered. Row 4: `ATOMG` 0x1630, `NOP` 0x1650 wait 111111 (this alone is `fence.acquire.cta`), `STG` 0x1660: ordered. Row 5: `ATOMG` 0x16d0, `SHFL` 0x16f0 waits, `MEMBAR.ALL.GPU`, `CCTL.IVALL` 0x1730 wait 111111, `STG` 0x1740: ordered. Row 1: `LDG` 0x14d0, `MEMBAR.ALL.CTA` 0x14f0, `NOP` 0x1500 wait 111111, `STG` 0x1510: ordered. Live: row 0 (`LDG` 0x1540, `STG` 0x1550) and row 2 (`ATOMG` 0x17a0, `STG` 0x17c0 before the `SHFL` 0x17d0 waits).
- Licenses on this H200, as compiled by nvcc 13.2 for sm_90a: a returned relaxed atom followed by a relaxed store load-buffered across SMs (119,478, above the plain load's 108,856): rejects a meaning forbidding it for an unfenced relaxed RMW, repeating B300, T243 and T157. The zeros in rows 1, 3, 4, 5 are ptxas's and say nothing about whether a CTA fence holds an earlier atom. The A100's T258b result is untouched: nothing from the H200 bears on it. `fence.acquire.cta` is a bare waiting `NOP` on sm_90a as on sm_103a.

**T259 (warp-sync-cumulativity, `out7/T259.txt`): as on B300 and A100, not informative: the calibration never went stale.**
- H200: all five rows (WARP, SELF, BAR, RELAXED, WARP+GPU) informative 8,448,000, stale 0, fresh 8,448,000, with prime already 1, lane 0 read 0, timeouts and pairs on one SM all 0. B300: 0 stale of 9,472,000 in every row; A100: 0 of 6,912,000 in every row.
- sm_90a SASS: both `.ca` loads are `LDG.E.STRONG.SM` (0x07e0 prime, 0x0c50 second), as on sm_103a and sm_80; the observer's acquire and relaxed polls are `LDS` 0x09a0, 0x0a60, 0x0b00 with no `CCTL`; only WARP+GPU has `MEMBAR.ALL.GPU` 0x0c00 and `CCTL.IVALL` 0x0c30 before the second load. Releases: BAR `BAR.SYNC 0x2, 0x40` 0x0d20 then `MEMBAR.ALL.CTA` 0x0d80, `STS` 0x0d90; SELF `MEMBAR.ALL.CTA` 0x1040, `STS` 0x1050; WARP `WARPSYNC.ALL` 0x1070, `MEMBAR.ALL.CTA` 0x10d0, `STS` 0x10e0; RELAXED bare `STS` 0x0f90 (rows by shape).
- Nothing follows for `bar.warp.sync` cumulativity: a stale read was not observed in the calibration, so the zeros are 0 whatever the release does. A third machine with the same harness flaw (lane 0's `LDG.E.STRONG.GPU` poll of the same sector); no harness problem beyond the one already known.

**T260 (token reconstruction must retain byte positions, `out7/T260.txt`): as on B300, same answers and same confound (token low word 0).**
- H200 blocks 0 and 1: phase 0 answers (direct, rebuilt, swapped, low2, high2) `1,1,1,1,1`; phase 1 `1,1,0,0,1`; tokens `7ffff80000000000` and `fffff80000000000`; swap `00000000fffff800`, low2 0, high2 `fffff800fffff800`. All 32 blocks: `controls_failed=0`, `phase1_swap_false=32/32`, `phase1_low2_false=32/32`. Same as B300. A100 (low word 0x3fffffff, ALU lowering) gave the same answers.
- sm_90a SASS is address-for-address the B300 mapping: `SYNCS.ARRIVE.TRANS64.A1T0 R4` 0x00e0; `SYNCS.PHASECHK.TRANS64` direct R5 (0x0100), rebuilt R5 (0x0160), swapped R7 = R4 (0x0170), low2 R9 = R4 (0x0190), high2 R11 = R5 (0x01b0); phase 1 repeats at 0x02c0–0x0350. The packing is register copies, so each answer is the PHASECHK of the operand's high word. Unlike sm_80, the query is a hardware `PHASECHK`, not an ALU test.
- On this H200, as compiled by nvcc 13.2 for sm_90a, operands holding the token's bytes in other positions answered `test_wait` false after phase 1 in 32 of 32 blocks, while the direct token and exact copy answered true: D270's reading is contradicted for compiled code on a second machine with a hardware query. Because the low word is 0, swapped and low2 have zero high word, so only the high word's role is shown (high2 true was printed for blocks 0 and 1). A B300-only reading now has a second machine, with the same limit; the 32-bit operand stands.

**T261 (product packed with an unrelated half, `out7/T261.txt`): as on B300 and A100; ptxas fused through the pack and unpack.**
- H200 (4,096 lanes): direct fused 4,096 (`0xa8800000`); explicit_rn separate 4,096 (`0x00000000`); mixed_pack_unpack fused 4,096 (`0xa8800000`); other 0. Identical to B300 and A100.
- sm_90a SASS: `probe<2>` `FFMA R9, R0, R9, -R11` 0x00f0, identical to `probe<0>`; `probe<1>` `FMUL` 0x00f0, `FADD` 0x0100. No pack or unpack instruction remains.
- This is a ptxas fact (nvcc 13.2, sm_90a): D271's literal whole-value erasure is rejected for compiled code on a third target. Same limits (trivial pack with a dead half; deterministic compile).

**T262 (consumer before an independent flag, `out7/T262.txt`): as on B300, not informative: the calibration never fired.**
- H200 (66 pairs, 4 repetitions of 4,096 trials, 8,650,752 words per mode, no abort): mode 0 consumer then flag 0; mode 1 flag first (calibration) 0; mode 2 cancelled consumer 0; unexpected 0, consumer_errors 0. B300: 0, 0, 0 of 9,699,328; A100: 0, 8, 0 of 7,077,888.
- sm_90a SASS: mode 0: loads 0x03c0–0x0450 (scoreboards 2, 3, 4, shared 5), `VIADD`s wait on scoreboards 2–5 (0x04c0–0x0510) before the flag `STG` 0x05d0: compiler-ordered. Mode 1: flag `STG` 0x04b0 before any wait: live. Mode 2: `IMAD.MOV R27, 0x7` 0x0490 (consumer folded), consumer stores and flag `STG` 0x0560 before the first wait 0x0570: live. Side 1's poll `LDG.E.STRONG.GPU` 0x0210 is followed by `CCTL.IVALL` 0x0220.
- Nothing follows for the question: the calibration never returned the peer's store, so mode 2's zero means nothing, and mode 0's zero is ptxas's. Same harness flaw as B300 (no per-trial rendezvous); the A100's 8 is the only positive on any machine.

## Job 23568625, batch 8: mma.sync numerics, T263, elect.sync and T100 (the H200 matches the B300; the A100 is the odd one)

**Machine and run.**
- Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out8/gpu.txt`). Job 23568625 (`job-hopper8-i.sh`, run by `run8.sh`) ran on November 5 from 14:16:13 EST for 36 s (`out8/progress.txt` uses Delta's CST clock). It replaced job 23568311, cancelled unrun so its list could grow.
- Each test was built with nvcc 13.2 for sm_90a (`nvcc -O3 -std=c++17 -gencode arch=compute_90a,code=sm_90a`; logs in `build8/`, only T058's unused `rz16` warning) from the as-run B300 source: `T017`, `T020`, `T058zs` (`../b300-2026-11-03/T058/zero-sign.cu`), `mma-sync-edges` (`../b300-2026-11-03/session/mma-sync-edges/test.cu`), `t1`, `t1b`, `t1c` (`../b300-2026-11-03/src/t1*_mma.cu`), `T263`, `T006`, `T037`, `T071` (all cases in one process), `T100`. The mma sources are byte-identical to the copies the A100 ran. Each ran in its own process under a 150 s kill, between sanity kernels; all 12 exited `rc=0` and every sanity passed. Raw output `out8/`, SASS `sass8/`.
- Chosen with we: the A100 carve-out (`../a100-2026-11-04/`, jobs 16916676–7) found sm_80 `mma.sync` numerics unlike the B300's, and a third architecture decides whether the function differs per architecture or the A100 is the odd one.

**mma.sync numerics: identical to B300.**
- T017 and T020: every output line identical to the B300's (`T017/out.txt`, `T020/out.txt`). T017 V1, all 70 cancelling arrangements: 11,520 of 11,520 elements +0 (A100: 5,760 ±inf); V6: +0 (A100: exact 2^102).
- T058 (zero-sign.cu): `MMA_SIM_MATCHES_ALL`, 0 of 10,485,760 cells differ from MMA-Sim's Blackwell function, 38 zero-sign-only cells, as on B300 (A100: `MMA_SIM_REJECTED_FOR_MMA_SYNC`, 3,744,803 differ).
- t1, t1b, t1c (R2's probes): every line appears identically in the B300's `src/round1.out`, `round2.out` and `round3.out`; t1 returns 1·2⁻²⁵ (and 0.125·2⁻²⁵ where B300 did), where the A100 mostly returned 0.
- mma-sync-edges: `probes=28 match_mma_sim=28` (A100 20 of 28). The B300's raw output for this probe is missing (its README says all match).
- T263: all four rows identical to the B300's, including the C = 0 control's one subnormal unit (A100: 0).
- So, as compiled by nvcc 13.2 for sm_90a and ptxas 13.3 for sm_103a, the H200 and the B300 compute the same `mma.sync` function in every probe here, MMA-Sim's Blackwell function, and the A100 (sm_80) is the one that differs. R2 (`../b300-2026-11-03/README.md`) holds on Hopper and Blackwell and fails on Ampere.

**elect.sync: lowest live member, as on B300.**
- T006: 26,357,760 elections, every one the lowest lane of its mask, `VERDICT LOWEST_LANE_ALWAYS` (no notLowest, notInMask, predicate mismatch, disagreement or nondeterminism).
- T037: in 20 of 20 trials the first full-mask election chose lane 0 and, after lane 0 exited, the second chose lane 1 (one second leader, 31 lanes returning).
- T071: all 11 cases `LOWEST` (2,162,688 elections each, 4,325,376 in the divergent cases), `0 of 11 cases deviated from the lowest live member`.
- So the B300's lowest-live-member reading of `elect.sync` has a second architecture.

**T100 (shared-vector tearing): 0 torn, controls tore, as on B300.** Local `v2`/`v4` and cluster-remote `v2`/`v4` (modes 0–3): 0 torn in 16,752,244,736, 16,177,297,408, 50,407,280,640 and 30,662,809,600 reads, with no same-SM clusters. The scalar/vector controls tore: modes 4, 5 and 6 tore 12,367,659,872, 3,914,664,288 and 45,377,340,585 times. So aligned `v2.u32` and `v4.u32` shared-memory accesses, local and from a cluster peer, were not observed to tear on this H200 either.

**Limits.** One run. The mma results are deterministic, so their counts repeat one result each. The measuring session compared every mma output with the B300's files directly; no separate critic reviewed this section.

## Job 23574517, batch 9: T266–T271 and T273–T275 (new proposals that fit sm_90a)

**Machine and run.**
- Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out9/gpu.txt`). Job 23574517 (`job-hopper9-i.sh`, run by `run9.sh`) ran on November 5 from 18:53:17 EST for 1 min 55 s (`out9/progress.txt` uses Delta's CST clock).
- Each test was built with nvcc 13.2 for sm_90a from the proposal unchanged (`../b300-2026-11-03/<T>/test.cu`; logs in `build9/`, only unused-variable warnings in T273). Each ran in its own process under a 150 s kill, between sanity kernels; all nine exited `rc=0` and every sanity passed. Raw output `out9/`, SASS `sass9/`.
- The B300 results are in `../b300-2026-11-03/<T>/README.md`. The measuring session read the decisive sm_90a SASS for each test.

**T266 (zero-seeded tensor map, `out9/T266.txt`):** `mismatches=0 timeout=0`, as on B300. The zero-seeded map with every exposed tile field replaced loads the right tile on Hopper too. It was one trial of 128 elements, and its sm_90a SASS (`sass9/T266.sass`) was not read.

**T267 (pure poll before a store, `out9/T267.txt`):**
- The pure `try_wait` loop's store was never overtaken: 0 in all three P rows (231,147,353 + 229,006,119 trials reported p1, 1,611,943 + 17,031,168 + 1,590,489 reported p0).
- The P rows again report p = 0 for trials whose poll must have been true, from the same stale-predicate fault as on sm_103a (`sass9/T267.sass`: `TRYWAIT P0` 0x0ce0, `SEL ... !P1` 0x0d10).
- The isolated-acquire control Q was never overtaken here (0 in the no-lever and flood rows; on B300 Q fired 182 times under the flood and 0 with no lever), and T267 has no hot-query Q row. So P's flood and no-lever zeros have no control in this run. P's hot-query row has only a partial one: T275's isolated `try_wait` under hot queries on the same node fired 156,101 times.
- E fired (15,617,748).

**T268 (T204's dsmem-wwc-data unchanged, `out9/T268.txt`):**
- 0 inversions in every distributed-shared-memory mode: modes 0–4, 1.47e8 to 1.69e8 chains each, every chain formed.
- But the global-memory control, mode 5, also gave 0 of 123,371,520, where batches 5 and 6 found this H200's global WWC+data inversions with T146's harness. The classifier control (mode 6) worked, with 97,765,427 inversions.
- So, as the proposal says for this case, the run says nothing about modes 0–4.
- Why mode 5 is a weaker control than T146's flood mode, which inverted at 1.65e-4 on this H200 (about 2e4 expected in 1.23e8 trials; 0 observed)? A fresh critic compared the sources.
  - The flood itself is the same: one warp in T0's CTA, 32 lanes of strong `.gpu` stores to hashed words over a 2^24-word array, with the same start barrier, jitter, polling and 128-byte strides.
  - Most likely reason (inferred): placement. T204 launches with `__cluster_dims__(4)`, so T0, T1, T2 and the flood all sit in one GPC (documented CUDA behaviour). T146 launches a plain grid and reshuffles the CTA-to-group map every launch, spreading the roles across the GPU. Batch 5 found T146's inversions only with T2 apart from T0 and T1, at lower rates when T0 and T1 shared an SM.
  - Second (inferred): only 30 clusters are resident (90 role SMs), against T146's 44 groups on all 132 SMs, so there is less concurrent global traffic.
  - A mode-5 control with unclustered, shuffled placement, or T146d in the same job, would settle it.

**T269 (cross-lane store into `ldmatrix`, `out9/T269.txt`):** 0 stale and 0 other in every mode (13,516,800,000 lane checks per question-mode repetition), as on B300 and A100. As on those targets, ptxas puts a `WARPSYNC.ALL` between lane 31's last store and the `LDSM` in mode 0 (`sass9/T269.sass` 0x0800 `STS.128`, 0x0810 `WARPSYNC.ALL`, 0x0820 `LDSM`; the pair at 0x03a0/0x03c0 is mode 1's), so mode 0's zero is compiler-ordered (the B300 record's classification).

**T270 (acquire probe through a data chain, `out9/T270.txt`):**
- The control was stale in 15,319 of 9,010,590 true probes. Variants 1–3 gave 0.
- As on sm_103a, variants 1 and 2 are compiler-ordered (`sass9/T270.sass`):
  - variant 1: `TRYWAIT` 0x0b80, `@!P0 BRA` waiting on it 0x0ba0, `LDS` 0x0bb0;
  - variant 2: `TRYWAIT` 0x09d0, `SEL` waiting on it 0x09f0, the `LOP3` xor with the runtime zero 0x0a00, then a real `@!P0 BRA` (0x0a40) over the `LDS` (0x0a50); unlike sm_103a, the branch is not turned into a predicated load;
  - variant 3 (the spin loop): `TRYWAIT` 0x0ac0, `@!P0 BRA` 0x0ae0 into the retry loop, `LDS` 0x0af0, also ordered;
  - variant 0's `LDS` (0x0c30) issues before any wait, so only the control row is live.
- So M1 and M2 are not separated by hardware here either.

**T271 (remote `.release.cta` arrive, `out9/T271.txt`):** 0 of 101,376,000 overwritten reads in every variant, the control included, so it is not informative here either. The control was live: variant 0's arrive (`sass9/T271.sass` 0x1510) waits only on scoreboard 1, so ptxas did not close the window.

**T273 (load buffering past a branch around a weak store, `out9/T273.txt`):**
- (1,1) of 5,280,000: calibration 59,394, branch around one weak store 53,238, T182's reference 68,180, branch around four weak stores 70,857, value-dependent control 0.
- sm_90a if-converts and hoists the independent store as sm_103a and sm_80 do (`sass9/T273.sass`: `LDG` 0x14d0, `STG [y]` 0x14f0, `ISETP` 0x1500; the four-store form at 0x15f0–0x1620). So D285's ordinal identity is rejected for compiled code on all three architectures, for this ptxas schedule: no `BRA` survives, so no arm tests a real branch.

**T274 (named barrier before a bulk refill, `out9/T274.txt`):**
- With `bar.sync 1, 64` between the outstanding reads and the refill, next-tile data reached the reads in 10,559,472 of 10,560,000 tiles both without and with the flood. That is every tile but each CTA's first tile per repetition (528 = 132 × 4), as with the release-arrive control. The proxy fence gave 0, and the positive control fired.
- `rr<0>`'s `BAR.SYNC 0x1, 0x40` (0x0f60) carries no scoreboard wait.
- So D286's `barrierDrain` is rejected on Hopper too. The `pending` column is broken as on B300.

**T275 (peek branching past the wait, `out9/T275.txt`):**
- All 13 peek rows (K, KT, KL; flood, hot queries, no lever) gave 0 overtaken among peek-true trials, 1,549,220,582 in all. Only the hot-query and no-lever rows (1,447,031,574 trials) carry weight. Under the flood no control fired (Q 0 twice, QT 0), and the no-lever row has no isolated-query row beside it.
- The isolated `try_wait` control (QT) under hot queries was overtaken 156,101 times among 232,975,304 query-true trials. The isolated acquire (Q) gave 0 under the flood here, and E fired (166,781,332).
- The sm_90a code matches sm_103a's (`sass9/T275.sass`: peek `TRYWAIT P0` 0x0e60, retry `TRYWAIT P1` 0x0e80, store 0x0ea0, `SEL ... !P0` 0x0eb0).
- So the B300's result has a second architecture, weighed against the hot-lever control: an effect reached through a true peek's branch was not overtaken in 1.45e9 trials, while the same query without the branch was overtaken at 6.7e-4 under the same lever.

**Limits.** One run. T268's and T271's controls did not fire, and T267's Q control did not fire. The SASS claims were checked by the measuring session, and a fresh critic then checked every number and decisive SASS claim. Its corrections are applied: T270's variant addresses, the weight of T275's rows, T267's partial control, the T269 and T273 caveats, T271's live control, T274's tile count, and the T268 comparison.

## Job 23582236, batch 10: T276 (store buffering across two mbarriers of a cluster)

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out10/`). Job 23582236 (`job-hopper10-i.sh`, `run10.sh`) ran on November 5 from 20:16:39 EST for 9 s. T276 was built with nvcc 13.2 for sm_90a from the proposal unchanged (`../b300-2026-11-03/T276/test.cu`; `build10/T276.txt` is empty). It ran as one process under a 150 s kill, between sanity kernels (both passed, `rc=0`). Raw output `out10/T276.txt`, SASS `sass10/T276.sass`.

**Result.** 49,152,000 trials per arm; (rank 0 saw the peer's arrival, rank 1 saw it):
- relaxed: (0,0) **49,152,000**, every trial;
- release arrive and acquire test: (0,0) **49,097,195**, with 27,373 and 27,432 one-sided and no (1,1);
- `fence.sc.cluster` control: (0,0) **0**, with 16 and 25 one-sided and 49,151,959 (1,1).

**SASS.** As on sm_103a: in the relaxed and release-acquire arms the remote `SYNCS.ARRIVE.TRANS64.RED.A1T0` is followed directly by the local `SYNCS.PHASECHK.TRANS64` with no wait (0x0720→0x0740, 0x0760→0x0780). The control has `MEMBAR.ALL.CTA`, `MEMBAR.SC.GPU`, `ERRBAR` and `CGAERRBAR` between them (0x0740–0x0770).

**Licenses.** On this H200, as compiled by nvcc 13.2 for sm_90a: store buffering across two mbarriers of one cluster occurred in essentially every trial without `fence.sc`, and never with it. This repeats the B300's result on a second architecture. A model serializing all of a cluster's mbarriers in one history is rejected; per-object serialization and PTX's Fence-SC rule match.

**Limits.** One run. The SASS claims were checked by the measuring session.

## Job 23582832, batch 11: T278 (an addressed tensor-map acquire versus an all-map crossing)

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23582832 (`job-hopper11-i.sh`, `run11.sh`) ran on November 5 from 20:37:48 EST for 7 s. T278 was built with nvcc 13.2 for sm_90a from the proposal unchanged (`../b300-2026-11-03/T278/test.cu`; `build11/T278.txt` is empty). It ran as one process under a 150 s kill, between sanity kernels (both passed, `rc=0`). Raw output `out11/T278.txt`, SASS `sass11/T278.sass`.

**Result.** 10,000 iterations per mode, every warm-up copy read the old value:
- acquire A: current **10,000**, stale 0;
- acquire B: current 0, stale **10,000**;
- release only: current 0, stale **10,000**.

No other value and no timeout.

**SASS.** The global replace is a plain `STG.E.64` (0x0880), the release is `MEMBAR.ALL.CTA` and `MEMBAR.ALL.GPU` (0x0890–0x08a0), and the acquire is address-bearing: `UTMACCTL.IV [UR6]` and `UTMACMDFLUSH` (0x0930–0x0940). Unlike sm_103a, there is no `CCTL.E.C.LDCU.IV.DEEP` before it.

**Licenses.** On this H200, as compiled by nvcc 13.2 for sm_90a: a tensor-map acquire refreshed only the map it named, exactly as on B300. So D290's address-free crossing is rejected on a second architecture, both as an all-map crossing and as release-alone, and PTX's range-specific acquire matches.

**Limits.** One run; deterministic. The SASS claims were checked by the measuring session.

## Job 23652626, batch 12 part 1: run12's first 79 tests (T280–T382c)

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (sm_90a, 132 SMs, 1,980 MHz), driver 595.71.05 (`out12/gpu.txt`). Job 23652626 (`job-hopper12a-i.sh`: `run12.sh` with `LIST` from `list12a.txt`) ran on November 7 from 22:43:48 to 22:49:22 CST (5 min 34 s; `out12/progress.txt`). It was submitted at 21:20 CST and waited for nodes. Every test was built on the Delta login node with nvcc 13.2 (V13.2.78) for sm_90a from the source its B300 run used (`b4/<name>/test.cu`; T527 with `-lcuda`), all 236 run12 builds clean (`build12/summary.txt`, logs `build12/`, SASS `sass12/`). Each ran in its own process under a 150 s kill, with a sanity kernel before and after (`out12/<name>.txt`). Every process had both sanity checks OK and `rc=0` except T327 (`rc=1`, the launch fault B300 also hit). No critic reviewed the batch before it ran.

**How this was read.** Two helpers drafted a comparison of every output with its B300 README. This session checked every test the drafts flagged against the raw output and the sm_90a SASS, and corrected T284, T293, T299 and T319. The consolidated result is R42 (`../b300-2026-11-03/R42/`). "same" means H200 gives B300's verdict. "uninformative" means H200's calibration or positive control did not fire (or the run failed), so H decides nothing in that test.

| test | H200 against B300 | note |
|---|---|---|
| T280 | **differs** | `fence.acq_rel.cta` between the remote arrive and the own query left both-false (store buffering) in **230,028** of 1,081,344 instances (no fence 264,155), where B300 gave 0; `acq_rel.cluster`, `acq_rel.gpu` and `sc.cluster` 0 as on B300. The sm_90a SASS has B300's shape (arrive, `MEMBAR.ALL.CTA`, `NOP` waiting on all scoreboards, `PHASECHK`), so the difference is the hardware's; PTX allows the outcome under a `.cta` fence. Bears on mb3 |
| T281b | same | additive pool reproduces on H200 |
| T282 | same | v4 fires at control rate (deleted branch); SASS not checked |
| T283 | same | RESULT line: all went to lowest pending cluster; CS=4 capacity 30 here vs 33 on B300 |
| T284 | compiler-ordered on H | the live-division arms gave (1,1) 0 of 5,280,000 beside a calibration of 194,331, but on sm_90a each stores only after the division on the loaded value (`I2F`/`MUFU` waiting on the `LDG`, then the `STG`), so H decides nothing there; B300's refutation of D297 (r+2 arm 98,792) stands; the dead-division arm reproduces it (187,600) |
| T285 | same | zeros only; no positive control; SASS not checked |
| T287 | same | SASS not checked |
| T288 | same | r0 taken as the old-value outcome (B300 README does not name the field; A100-side counts not compared) |
| T289 | same | D298 refutation (unused division) reproduces; used-division zero compiler-ordered per B300, SASS not checked here |
| T290 | same | scope-sensitive Fence-SC reading matches again |
| T291 | uninformative | calibration 0 on H200 as on B300 |
| T292 | same | SASS not checked |
| T293 | adds a calibration | the global-space control fires on H (355,547 stale of 4.33M; none on B300), and the peek-then-fallback arm stays 0 in both spaces; that arm is compiler-ordered on B300, so the verdict is unchanged |
| T295 | same | as on B300 |
| T297 | same | SASS not checked |
| T298 | same | as on B300 |
| T299 | adds a calibration | the global-space calibrations fire on H (176,892 and 177,029 stale; none on B300) and every fenced arm is 0 in both spaces, as on B300 where those zeros are compiler-ordered (acquiring fences wait on every scoreboard on sm_90a too) |
| T300 | same | store rows fire and fence.acq_rel.cluster clears them; load-side zeros not separated from latency (no matched-delay arm in this build); SASS not checked |
| T301 | uninformative | positive control essentially did not fire (4,224 once of 422,400,000, vs B300 about 33,000) |
| T302 | uninformative | calibration C never fires on H200 either; consistent with B300's zeros but decides nothing in hardware |
| T303 | same | fence before query still stale on H200, fence after clears; global window large on H200 (177,056) vs 360 on B300; SASS not checked |
| T304 | same | cta cost about 1% bar and cluster multiplies the round (3.78x, 2.01x); only two read settings printed vs B300's three |
| T305 | same | D311 exclusion rejected for shared/global proxy fences again; proxy.all zero not separated from latency (no 1,024-cycle delay arm); SASS not checked |
| T306 | same | D318 form-keyed rounds rejected again |
| T307 | cost differs | `fence.acquire.cta` after each wait costs 0.11% of the stage on H (228.0 against 227.7 cycles; B300 2.1%), and 48% with a load in flight (403.1 against 273.2; B300 64%) |
| T308 | same | acquire.cta order over a later copy refuted again; SASS not checked |
| T309 | uninformative | calibration (variant 0) 0 on H200 as on B300; the template build T309t was not run |
| T310 | same | SASS not checked |
| T311 | same | single band on H200 |
| T312 | same | as on B300 |
| T314 | same | proxy fence rejection reproduces, near-total rather than a reduced rate |
| T315 | same | bulk-copy half only |
| T319 | same, larger sample | hardware-decided on H too (the `LDS` waits only on the `MEMBAR.SC.CTA`'s read scoreboard, not on the query's): `fence.sc.cta` 0 stale of 153,993 true answers and `fence.sc.cluster` 0 of 146,829 (shared), 0 of 158,972 and 243,909 (global), against 96,753 of 214,396 and 44,080 of 232,516 unfenced; delay is still not excluded |
| T320 | uninformative | control did not fire on H200 (0 vs 2,752 words on B300) |
| T321 | same | checks A, B and C each 10,240 of 10,240 CTAs and the control 10,240 of 10,240: the rank-at-bit-24 reading again |
| T322 | uninformative | calibration 0 on H200 too; the 69 in the proxy-fence row cannot be interpreted without a firing control |
| T323 | same | overestimate for 4 and 8 reproduces |
| T325 | same | nanosleep closes window, delay vs drain not separated; SASS not checked |
| T326 | same | no delay-matched arm in this build, so the same limit as B300's T326 |
| T327 | uninformative | the same fault as on B300; T327b (lane 0 only) was not run |
| T328 | same | Same plain build as B300's, so the none control is weak again (1.6% in mode 1, 0 in mode 2), but the proxy row fires in all trials and the acquire/acq_rel/gpu rows are 0. SASS checked: the acquire.cta, acq_rel.cta and gpu blocks have an all-scoreboard NOP (wait 0x3f) / CCTL.IVALL after the PHASECHK; the proxy block has MEMBAR.ALL.CTA + FENCE.VIEW.ASYNC.S with no wait on the query |
| T330b | uninformative | Calibration modes gave 0 and 2 of 540,672 (B300: 35 and 111 of 606,208), so H200 decides nothing. SASS checked: modes 1 and 2 have an all-scoreboard NOP after PHASECHK (compiler-ordered, as on B300) |
| T331 | same | 1,056 CTAs per row; forbidden 0 in every row, as on B300 (1,184 per row) |
| T334 | uninformative | Proposal build again never calibrates (x, y in one block). T334c, T334d and T334f are not in this list |
| T335 | same | V1-V0 = 9, 5, 5; V2-V4 = 218, 264, 264 (+60%, +45%, +19%); V4=V1. No bimodality on H200. SASS partly checked: ring<1> and ring<4> have the same NOP/MEMBAR structure; V2/V3 have MEMBAR.GPU + CCTL.IVALL |
| T336 | same | Identical pattern row by row. Spin rows 0 again (ptxas made the copy wait on the query on B300). SASS not checked |
| T337 | same | Row 0 weak = 0.15% of true answers; rows 2-4 are 0 although every query is true, which fits compiler-ordering as on B300 |
| T337b | same | Row 2 and 3 fire in essentially every trial (B300 99.97%); proxy fence is no gate. SASS not checked |
| T338 | same | Fires in 100% where B300 fired in 99.99%. SASS not checked |
| T339 | uninformative | Calibration (variant 0) 0 stale on H200 too |
| T339t | uninformative | Same as T339 |
| T341 | same | Zero on both; neither has a positive control |
| T342 | uninformative | No query true on H200 either |
| T343 | same | Pre-wait window open (21.6%, 20.1%), post-wait 0 |
| T344 | same | Same split as B300 |
| T345 | same | Diagonal only |
| T346 | same | Hopper is the machine this test was for; result matches. Checks A and B are ptxas address arithmetic, only C is a hardware result |
| T348 | same | Byte-for-byte the same shape as B300's T348 (first fault ends the context after V0 and V2; V1, V3, V4 not reached). The fault is the measured outcome, not a harness fault |
| T349 | same | Same 4,192,256 as B300. Weak evidence there too |
| T351 | same | Verdict reproduces (every gate except fence.acquire.cta lets the query be overtaken), but the gate-0 calibration row is 0 on H200. SASS checked: in measure<0> a `P2R R9, PR` waiting on the query's scoreboard sits before UBLKCP, so gate 0 is compiler-ordered on sm_90a; the gates 1-5 rows fire, so they carry the result themselves |
| T353 | same | Window rate lower (13.9% vs 33.7%) |
| T354 | uninformative | Calibration 0 on H200 too |
| T355b | same | Same pattern |
| T357 | same | Calibration 394 and 373 (B300 373 and 358). Spin 1,024 gave 0 (B300 4). SASS not checked |
| T358 | same | Same pattern; spin 4000 fires in 71% |
| T360 | same | Identical to the B300 and A100 histograms |
| T361 | same | All 4,224 CTAs per arm in one bank-mate bin each |
| T362 | uninformative | Untracked control 0, so the receipt arm's 0 says nothing; the tcgen05 arm cannot run on Hopper |
| T363 | uninformative | Calibration F0 is 0 again |
| T365 | uninformative | Untracked control 0 on H200 |
| T368 | same | SASS partly checked: `LDS ...[UR11+0x407c]` precedes `DEPBAR.LE SB0, 0x0` in the unrolled copies |
| T370 | same | Same shape under flood (question and calibration fire for DSMEM, global question 0 beside a firing global calibration). Without flood DSMEM stale is ~0 on H200 (588 of 13.2M once) against 2.6-2.8% on B300. SASS shows the writer unrolled with predicated variants as on B300; store-to-arrive distances not analysed |
| T371 | same | Only the bulk-copy hop arm exists on Hopper; target 0 beside a firing calibration, but completion-then-reuse already predicts that zero, as on B300. Window rates lower than B300 |
| T374 | same | Loop edit costs 57 cycles (14%) at 256, 18 (1.5%) at 1,024, none at 0; fence variant +10 as on B300. Magnitudes differ from B300 (no cost at work 0 here). SASS not checked |
| T375 | same | Calibrated, fence rows 0. The 256-cycle spin still leaks 3.4% (B300 T375 spin 256: 31 and 23). SASS not checked |
| T376 | same | Same confounded proposal build, loop/peek near 1.00 from work 64 up. SASS not checked, so whether the confound recurs on sm_90a is open |
| T382 | same | CAL calibration zero again; GLB fires only under the global-store flood |
| T382b | same | Null in the same sense as B300, uncalibrated: the non-burst control barely fires (global-store AFIRST 1 of 3.99M vs 0.044% on B300), the burst control does fire. ASYM_B is the void row |
| T382c | same | Same null and same backpressure confound; global-store control did not fire on H200 |

**Licenses.** Of 79 tests, 78 ran correctly (T327 hit the launch fault B300 also hit); 16 decided nothing on H (T291, T301, T302, T309, T320, T322, T327, T330b, T334, T339, T339t, T342, T354, T362, T363, T365); the rest reproduce B300's verdicts, except: **T280**, where a `fence.acq_rel.cta` between a remote arrive and the own query does not exclude count-one store buffering on H (21% of instances) although it did on B300, so mb3's `.cta` case is refuted on H200; T307's fence cost is smaller on H; T284's question is compiler-ordered on sm_90a; T293 and T299 calibrate in global space on H without changing their compiler-ordered verdicts; T319's hardware-decided zeros reproduce on a much larger sample; T351's gate-0 calibration is compiler-ordered on sm_90a (a `P2R` waits on the query before the `UBLKCP`), its verdict reproducing otherwise; T370's DSMEM staleness without the flood is nearly absent on H (588 once in 13.2M, B300 2.6–2.8%).

**Limits.** One run per test. SASS was checked for the flagged tests and a few others (T280, T284, T319, T328, T330b, T335 in part, T351, T368, T370); elsewhere compiler-order claims are B300's.


## Job 23656679, batch 12 part 2: run12's next 79 tests (T383–T460)

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23656679 (`job-hopper12b-i.sh`: `run12.sh` with `LIST` from `list12b.txt`) ran on November 7 from 23:15:45 to 23:20:02 CST (4 min 17 s). Builds, SASS and logs as in part 1 (`build12/`, `sass12/`, `out12/`). Every process had both sanity checks OK and `rc=0`. T388's first row hit the launch fault B300 also hit, so none of its rows ran. T433 aborted at row C48, as on the A100.

**How this was read.** As for part 1: two helpers drafted the comparison, and this session checked every flagged test against the raw output and SASS. It corrected T420d (the same as B300's run), T432 (B300's 12.9 pattern) and T401d (weak support, not separation). The consolidated result is R43.

| test | H200 against B300 | note |
|---|---|---|
| T383 | same | D347's rvSync third case is refuted on H200 too (question rows as stale as calibrations). B300 had 88.5-99.8% question vs 93.6-99.9% cal |
| T384 | same | Reference fires, all fenced zeros are compiler waits, and the no-gate row is CO on sm_90a, exactly as B300's README predicted. SASS not checked |
| T386 | same | Strata's reading is rejected on H200 (99.8% and 92.3%; B300 58% and 83%). Only test.cu runs on H200, so no release-arm or fence variants |
| T387 | same | D351's meaning of the restricted acquire is rejected; rows 0 and 1 are identical to the digit (B300: 5,180,000 of 5,920,000) |
| T388 | uninformative | The first attempted row (noise 1, variant 2, `init, fence.acq_rel.cluster, flag (control)`) failed with an unspecified launch failure; the program reset the device and every later row reported no cluster capacity, so no row produced a count. Same failure as B300's test.cu (clusters 74). rc=0 only because the program exits normally |
| T389b | adds | The B300 local-completion calibration (mode 4) never fired (0; 0); on H200 it fires (1243; 1371 of 1.48M). The question rows stay 0 but are still CO: SASS (sass12/T389b.sass) has `STG.E.STRONG.GPU` then `MEMBAR.ALL.CTA; MEMBAR.ALL.GPU; ERRBAR; CGAERRBAR` before the release `SYNCS.ARRIVE.TRANS64.RED`, so departure 3 stays undecided |
| T391 | same | Cal fires at 1.05% (B300: 313 of 3.03M). V1 is never overtaken. No spin row reaches V1's mean interval (3445) in this file, so the matched comparison is T391b's |
| T391b | adds: decided | under the proposal's mixed lever `st.release.gpu` held the pending query: 0 weak of 24,248,320 (two rows; mean interval 3,445 cycles), where interval-matched spins predict about 1,000 (S2048 904 of 3.03M in its 2,048–3,072 bin, S3072 155 of 6.06M, S4096 35 of 12.1M); B300 could not decide this lever and decided order only under the SYNCS-only lever (T391d), so qy4 now holds on H200 too |
| T391c | same | B300 S4096 was 17860 of 6.06M. H200 S4096 sits below V1's mean interval (4157.8 < 4676.5), so no comparator at or beyond it exists in this file |
| T391d | same | Order for st.release.gpu is consistent and st.release.cta holds nothing (98.7% overtaken). The margin is thinner: S4608 predicts about 26 over V1's 12.1M. S4608's mean interval is 10 cycles below V1's (4666.7 vs 4677.1) and the rows at or beyond V1 (S6144, S8192) hold 0 weak, so the strict rule is not met |
| T392 | same | Unfenced stale 27-39 per row (B300: 84-115); fenced 0. The B300 README says test-90a.sass already shows the same all-scoreboard NOP, so on H200 only the calibration rows carry information |
| T393 | uninformative | Same all-zero result as B300; the calibration did not fire. (B300 lost 1.6-3.4% of trials in S1, G1 and D to poller timeouts; H200 lost none.) |
| T394 | same | Late observation is answered correctly; no fault and no shortfall. B300 had 3,729,600 late observations per row (148 CTAs); H200 3,326,400 (132 CTAs) |
| T395 | same | The refutation reproduces: arm 2 is nonzero (12) where arms 1, 3, 4 are 0, and the calibration fires. The rates are about 10x lower for the calibration and about 1000x lower for arm 2 than on B300 |
| T396 | same | Refutation reproduces (calibration 10911, relaxed 5324). The acq_rel row is 0 on H200 and was 2-93 on B300, a rate that varied between B300 runs |
| T396b | same | Calibration fires, atom.acq_rel start 0, consumed-atom exit 0, red+fence exit 0 of 591360; B300's shortfall pattern reproduces |
| T396c | same | Same-launch witness holds: counter B is never below the window where counter A is (A below with B not = A below, B below 0). Same pattern as B300 (147804, 169795, 164595, 0) |
| T397 | same | Identical identity table to B300. The geometry is the launch path's, as the B300 README expected |
| T398 | same | sc.cta not a gate reproduces (all or nearly all early) and calibration fires. The CO rows give 0, as on B300. The skipped Q5-Q7 are expected |
| T398b | adds | The B300 clock-loop rows were CO; on sm_90a they are hardware-decided. SASS (sass12/T398b.sass, kernel measure<12>): probe `SYNCS.PHASECHK.TRANS64 ... rd=0 wr=1`, then the `CS2R SR_CLOCKLO` loop, then `UBLKCP.S.G` waiting only on scoreboard 0 (the probe's operand read), not scoreboard 1 (its result). A 1024-cycle clock loop already gives 0 early, so sc.gpu's and sc.cluster's zeros are not separated from delay. Still undecided, but the delay comparator now exists |
| T398c | adds | On B300, T1 - T0 = 2483 (mode 1) and 1496 (mode 2) cycles and every nanosleep row was 0 but waited on the probe. On sm_90a the nanosleep rows are hardware-decided: SASS (sass12/T398c.sass, measure<20>): probe `SYNCS.PHASECHK.TRANS64 ... rd=0 wr=1`, `NANOSLEEP 0x3e8`, then `UBLKCP.S.G` with wait mask scoreboard 2 only (not the probe's 1 or 0). The 1 us sleep already gives 0 early (T1 was 2860.9 and 1403.7), so the delay comparator zeros too and the sc.gpu zero is not separated from delay |
| T399 | same | Null reproduces over 3.15G reads, but the calibration is weak on H200 (0.10% in run 1, 248 reads in run 2, against B300's 46-47%), so the null is calibrated much less strongly |
| T401 | uninformative | The no-fence calibration (mode 0) is 0 early, exactly like B300 test.cu (`LDGSTS` waits for the clock read's operand). Calibration did not fire |
| T401b | same | Calibration fires (93.75%, exactly as B300's 284,160 of 303,104 = 93.75%), and the fence.sc.cta row is again 0 in this build |
| T402 | uninformative | The relaxed-store calibration is 0 again (as B300's test.cu), so nothing is decided |
| T402b | same | Global flag: order-consistent, but the delay row has only 4 weak (below the rule's 5), predicting about 8 over G4's 12.1M, versus 852 on B300. Shared-flag form: D4's interval (5552) is below DS4608's (6895), which gave 0; undecided as on B300 |
| T403 | same | Null reproduces with the calibration firing (99.93% of trials; B300 100%) |
| T404 | uninformative | Same as B300: row 0 (no fence) is 0 even with the bank-conflict pressure, so rows 1 and 2 decide nothing |
| T405 | uninformative | Even the unfenced relaxed-cluster row (11) gave 0 (B300 had 2 and 1). No calibration |
| T405b | uninformative | Flood on, still all zero; the calibrations (rows 0 and 11) are 0 where B300 had 2 and 1 |
| T409 | same | Null reproduces; calibration fires (old 62107432 of 553648128 words = 11.2%, B300 34%) |
| T401c | same | sc.cta (and the proxy fence) overtaken in every trial and sc.gpu 0 reproduce. Nanosleep rows differ numerically (later trials 29.8% and 11.8% early, first trials 100% and 57%; B300: later 100% and 61%, first about 0%) |
| T401d | adds: weak support | the pre-registered rule is met on H (the 2,000 ns `nanosleep` row's mean block time 3,847 cycles exceeds `fence.sc.gpu`'s 2,454, and the sleep row leaves 12.3% early where the fence leaves 0 of 253,440), where it failed on B300; but a sleep may last anywhere from 0 to twice its request (S:46318–46320), so a share of short sleeps can still explain the sleep row's leaks: weak support for a GPU-scope SC gate, not a separation |
| T401e | same | its rule is not met on H (the 3,000 and 4,000 ns sleeps leave only 158 and 121 early of 253,440, against about 50% on B300); `fence.sc.gpu` 0 |
| T411 | uninformative | Calibration NF is late 0 of 2640000 in all reps, as on B300 (0 of 2.96M) |
| T413 | uninformative | Rows 0 and 4 (no-fence calibrations) are 0 at both flood settings |
| T414 | uninformative | Unfenced calibration (mode 0) is 0, as on B300 (0 of 2,060,160) |
| T415 | uninformative | Unfenced calibration 0, as on B300 (0 of 485.0M) |
| T417 | same | No regression, still no calibration and no opportunity count. B300 README: sm_90a also unrolls twice with at most four queries in flight; modes 1 and 2 compile identically |
| T420 | same | Calibration fires in every trial (1081344 of 1081344; B300 1212416 of 1212416) and the fenced rows are 0. The fence is still not separated from delay: this file has no delay chains |
| T420b | same | Calibration fires and the fence row is 0, but this variant measures load to before the store, which B300 showed hides the fence's stall (T420c artifact), so nothing is separated; SASS not checked |
| T420c | same | Fence 0 at the calibration's own interval is the same clock-before-store artifact B300 documented; chains at 64-256 cycles fire, the 512+ cycle chain (mode 7) is 0; SASS not checked |
| T420d | same | fence row 0 of 1,081,344 and the 16-step chain 1,081,324 of 1,081,344 new in the same 256–512-cycle bin, exactly as B300 (1,212,416 of 1,212,416); B300 judged this undecided because the bin is coarser than the window's edge (352–384 cycles), and that holds here |
| T421 | uninformative | Calibration (mode 0) did not fire on H200 either |
| T423 | uninformative | Calibration row 0 (true=0) did not fire with or without bank pressure; the control mode 3 passed |
| T424 | adds a calibration | the unfenced row is overtaken on H (41,449 of 2,162,688 handbacks; B300 0 in every row), and `fence.proxy.async.shared::cta` (9 cycles more than the calibration), `fence.proxy.async`, `fence.acq_rel.cta` and the 1,024- and 4,096-cycle spins all give 0: the proxy fence's zero is calibrated but no spin shorter than 1,024 cycles was run, so delay is not excluded |
| T425 | uninformative | Calibration (row 0, hardware-decided per B300 README) did not fire; rows 1 and 2 are compiler-ordered on sm_90a per B300 README (not rechecked) |
| T426 | same | Identical bits to B300 and A100; refutation reproduces |
| T430 | same | Question row stale at 33% against 38% unfenced, the same refutation as B300; `.global` fence 0 but spins of 256 cycles leave 3%, as on B300 the fence's own duration is unmeasured; B300 README says sm_90a shows the same reordering (SASS not checked here) |
| T432 | same, as B300 under 12.9 | `fence.sc.cta` then the load gave 0 early, while the same fence without the load and a 500 ns sleep before the load gave 100% early: the pattern of B300's 12.9 build; B300's README explains why that cannot be credited to D365's anchor (results moved with code outside the measured block), and nothing here removes that objection |
| T433 | partly run | rows A and B complete as on B300; row C48 (`bar.sync 1, 48`) aborted the process with an illegal instruction, as on the A100, so row D never ran. It ran here because run12's list predates the hold |
| T434 | uninformative | Both calibrations (rows 0 and 4) are 0 |
| T436b | uninformative | Calibration modes 0 and 5 are 0 positives |
| T437 | same | Same pattern: the cluster fence costs ~47% only when consumers re-read L1-resident global data |
| T438 | same | Calibration fires in every trial, fences 0, same undecided state as B300; SASS not checked |
| T438b | same | Spins 512-4096 cycles are 0 as on B300, so delay is still not separated from `fence.sc.gpu` and `membar.gl`; SASS not checked |
| T439 | same | Few true answers at these delays; unfenced rows that are true are all stale, fence rows have none, as on B300 12.9 |
| T439b | same | Calibrated stale rows (540,672 of 540,672) and fence rows with 0 stale among 33,592 and 16,280 true answers, the same "fences remove the late true answers" shape; unfenced stale appears here under the sm_90a build while B300's 13.3 builds were all fresh. SASS not checked |
| T441 | same | Same size of effect (+/-1 cycle) |
| T441b | same | +1.00 cycle at short tiles, nothing at longer ones |
| T442 | same | Same mechanism and direction (`CCTL.IVALL` rows lose reader throughput; `.cta` rows free), larger loss on H200 (x0.32-0.40 vs x0.49) |
| T443 | same | Stale 0 in every arm, calibration included, as the proposal's code requires |
| T443b | adds: support | for shared `x` `fence.sc.cta` (hardware-decided) left 0 stale of 627,689 true answers, keeping 73% of the unfenced row's 857,475 (B300 about 6%), while the unfenced row was 12% stale and a 512-cycle spin still left 62 stale of 854,852 (64-cycle spin 638): support for ra5 on H for shared memory (the fence's own cost is unmeasured); global `x` stays undecided (both spins 0) |
| T444 | same | 0 regressions in 1.45M hardware-decided windows; arm 2 classification on sm_90a is per B300 README (not rechecked) |
| T445 | same | Calibrated order bins and 0 for later arrives; the [0,16) bin is much wider on H200 (65% true vs 42 of 101,223 on B300) but the >=16 bins are 0. MODE 1 is partly compiler-ordered in the unrolled proposal on B300 (4 of 8 on sm_90a); SASS not checked |
| T445b | same | Same as T445, nearly identical numbers |
| T446 | same | Two-CTA clusters fill every SM here too (66 = 132/2) and the API matches the measurement at all three sizes; capacities are hardware-specific (4-CTA: 30 on 132 SMs vs 33 on 148) |
| T448 | uninformative | Calibration (K=0) did not fire |
| T449h | same | The C2 control fires in 78% of trials while Q1-Q3 stay 0; only the asynchronous (C1) calibration is absent by design; SASS not checked |
| T451 | same | Same direction, but the delay control separates much less: GS4608 left only 4 weak (the decision rule needs at least 5), expecting about 4 per G7 run (about 8 over two) against 0; GS8192 0. B300 SASS classification (G7 hardware-decided, others compiler-ordered) is stated to hold for sm_90a; not rechecked |
| T452 | same | Readers within 0.2% and producer within 0.1% of baseline |
| T453 | same | Same: cluster fence pays 17% with an L1-resident reused load |
| T453b | same | Cluster fence x1.186 with the load, B300 x1.19 |
| T455 | uninformative | Calibration did not fire |
| T456 | uninformative | Calibration did not fire |
| T457 | same | Same pattern: streaming readers unchanged, the ring pays ~9-10 cycles at work 0 (x1.03), and L1-resident readers lose throughput |
| T458 | same | Same fixed-cost shape |
| T458b | same | Same fixed ~17 cycles; cluster-with-load cost is +84.5 to +89.6 cycles (B300 +89.2 and +126.6) |
| T460 | uninformative | Calibration did not fire |

**Licenses.** No test's verdict is contradicted on H200. Two additions are substantive: **T391b**, where `st.release.gpu` held a pending query beyond delay under the proposal's mixed lever (qy4 now holds on H200 too), and **T443b**, where `fence.sc.cta` after an acquiring query left no stale shared load in 627,689 true answers while keeping most of them (support for ra5 on H200). T401d's pre-registered rule is met on H200 but its comparator's spread leaves it weak. T424 calibrates on H200 without separating the proxy fence from delay. 20 tests decided nothing on H200 (T388, T393, T401, T402, T404, T405, T405b, T411, T413, T414, T415, T421, T423, T425, T434, T436b, T448, T455, T456, T460).

**Limits.** One run per test. SASS was checked for the flagged tests (T389b, T391b, T398b, T398c, T401d, T420d, T424, T432, T443b, and in part T384); elsewhere compiler-order claims are B300's.


## Job 23657014, batch 12 part 3: run12's last 78 tests (T461b–T557)

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23657014 (`job-hopper12c-i.sh`: `run12.sh` with `LIST` from `list12c.txt`) ran on November 7 from 23:20:45 to 23:29:21 CST (8 min 36 s). Builds, SASS and logs as in part 1. Every process had both sanity checks OK and `rc=0` except T535 (`rc=3`: its alignment probe at origin 16 faulted, as on B300).

**How this was read.** As for parts 1 and 2: two helpers drafted the comparison, and this session checked the flagged tests against the raw output and SASS. The consolidated result is R44. T536, which was queued for the H200 alone, gets its own `result.json` (`../b300-2026-11-03/T536/`).

| test | H200 against B300 | note |
|---|---|---|
| T461b | same | Identical to B300 (64,000/64,000, 64,000/64,000, 64,000/64,000, 0); V3 checksum 63,968,000 equals B300's. SASS not checked |
| T462e | same | sc.cta late true answers all stale (36, 35; B 65-66) and sc.cluster 0 with the 512-cycle spin non-zero, 2,048 zero, as on B. Row 0 is not a new calibration: sm_90a SASS (probe<0>) has the marker `ATOMG` at 0xa80 and the query `PHASECHK` at 0xab0 after it, the "query after the marker: CO" shape B marked CO (B 13.3: 182/172/160). Rep 2 shows row1 0 and spin rows 0 (thin) |
| T463c | same | Same-CTA part reproduces (2.9% vs B 1.3-1.5%, fence 0, no delay row); the remote calibration did not fire on H200 (0 vs B 75-86), so the remote rows decide nothing here. SASS not checked |
| T464f | same | Calibration fires (98.7%) and fences 0 as on B. Spin rows are 0 on H200 (B 12.9 left 92,791 at 1,024 and 811 at 2,048), so here the hold is not separated from delay. SASS not checked |
| T465c | same | Calibration 1.43% (B 0.08-9.8%), fence 0, spins 0. Words 0-3 are 0 even unfenced, as on B 13.3 (CO). SASS not checked |
| T465d | same | Calibration 2.15%, fence 0; chain 8 gives 0 here (B 13.3 also 0; B 12.9 gave 110,400) so delay is not separated on H200. Round 1143 cycles for the fence vs 821 for chain 8. SASS not checked |
| T466 | same | One-line figures match B (1.005, 1.009 vs 1.00497, 1.01065); scan cluster 1.0109 vs B 1.002 is a bit higher; all near 1%. No ordering claim |
| T467 | same | Cluster fence costs the ring nothing (x0.971, a speed-up; B x1.0011), reader throughput x0.327 (27,748,122 / 84,963,924) vs B x0.34, cta x0.998 vs B x1.02 |
| T468b | same | 10.27% overtaken with release arrive, equal to relaxed (10.27%), fence 0, same as B. SASS not checked |
| T469 | same | 97.2% unfenced, 96.9%/96.9%/96.8% behind cta fences, gpu fence 0 |
| T470c | same | Same pattern: cta/init fences 100% stale, cluster fence after the store 0, fence before 256 stores 100% stale (B 97-99%) |
| T471b | **decides** | relaxed remote arrive, local arrive, own query: both queries missed the peer's remote arrive (outcome 11) in **5,365,573** of 5,406,720 trials (skew 0) and every trial at skew 15, 34% at skew 63, 0.3% under the remote-arrive flood; release/acquire, `fence.acq_rel.cluster` and `fence.sc.cluster` arms 0. The SASS is remote `SYNCS.ARRIVE.RED`, local `SYNCS.ARRIVE`, `PHASECHK` with nothing between. Outcome 11 is impossible if each thread's local arrive and query wait for its own earlier remote arrive to land, so mb2's hold is refuted on H200 (as T556 found rarely on B300); B300 never saw the 2+2W both-miss outcome (0 of 72.7M, 50.5M in its variants), its zero not separated from delay |
| T472 | same | Same as B (every reload stale at cta scope, 0 at cluster/cg) |
| T473c | same | Outcome occurs: 2.21% plain vs 4.12% with the store (B 5.7% vs 7.6-7.9%); the store variant is above plain on both machines |
| T476 | same | Same as B |
| T477 | same | Same as B (next-tile data in every tile with a next round; fence and 2,048-cycle delay 0) |
| T334c | uninformative | Calibration did not fire on H200 either (0 of 381,216,000; CTAs 2p, 2p+1 pairing); nothing decided |
| T334d | uninformative | Calibration 0 of 95,832,000; nothing decided |
| T334f | same | Calibration fires (0.80%), fence 0, median-matched spin 590 (program's expectation 767). Same conclusion as B: the fence's zero is beyond its delay |
| T478b | same | Calibration 96.7%, cluster/gpu fences 0, cta fence 97% true (588,039) as on B. Spin rows are 0 on H200 (B left 722-938 at 2,048), so delay is not separated here. SASS not checked |
| T479 | uninformative | Calibration did not fire on H200 either (0 of 303,104, both runs) |
| T225b | **adds: decides** | lane 0 store, `bar.warp.sync`, lane 31 `fence.acq_rel.gpu` + relaxed flag: 0 stale in 1,637,016,139 checks, while lane 31 spinning the fence's p50 (581 cycles) or p99 (617) then a relaxed flag left 52 of 1,738,579,414 and 20 of 1,698,652,394 (about 19 predicted for the fence); `st.release.gpu` 0 of 1.68e9; unfenced controls fired (48,383 and 856). B300 could not separate the fence from delay; H200 does: cumulativity through `bar.warp.sync` for a GPU-scope release (br2) |
| T184b | uninformative | No window calibration on H200 either; only the detector control works (23,426,172/23,426,172). Zeros match B's |
| T381c | uninformative | Calibration 0 on H200 as on B300 and A100 |
| T471c | **decides** | the timed, interleaved form: outcome 11 in 2,703,360 of 2,703,360 trials; as T471b |
| T471d | **decides** | outcome 11 persists through 8 dependent multiply-adds between the arrives and the query (600,444 of 600,451) and closes at 16 or a 64-cycle spin: the remote arrive stays in flight far longer than on B300 |
| T471e | **decides** | a query of another barrier or a shared load between, which closed the window on B300, leave outcome 11 at 100% on H200 (675,946 of 675,946; 677,532 of 677,532) |
| T482 | same | nvcc 13.2 here, matching B's 13.2 result: acquire loads leave 97.6-99.0% answered before the copy completes. Hardware-decided (nonzero), not CO; the SASS has `LDG.E.STRONG.GPU` after the `PHASECHK` for the gpu row, not checked further |
| T483 | same | Same shape as B with somewhat smaller large-table factors (x2.35-2.69 vs x2.6-4.0) |
| T484 | uninformative | Calibration row 1 is 0 on H200 as on B (the release's `MEMBAR.ALL.GPU` keeps everything fresh), so nothing decided |
| T484b | uninformative | Same: calibration 0 (no relaxed-flag row in this variant) |
| T484c | same | Calibration fires (0.52%, 0.37%, 0.37%; B 0.02%) and question rows stay 0, as on B; delay not separated (no delay row) |
| T485 | same | Identical to B |
| R26 | same | Calibration 93.5% (B 99.998%), question 0 of 6.76e9 per row; compiler-ordered, as the B300 record (`sass12/R26.sass`: row 3's `STS.128` directly before the `LDSM`) |
| T399b | same | Question rows 0 as on B, but the calibration is thin: 0.21% once and 0 in the repeat (B 37%), and the spin-512 row is 0 (B 10-11%), so the delay controls decide nothing on H200 |
| R12e | same | Race reproduced (100% stale); both fences 0, delay of equal length (DLY 40-96) also 0, so not separated (B's IM leaks 18-23 per run, 2-3% at DLY 160-256 are absent here) |
| R12f | same | DLY 48-96 are void as on B: sm_90a SASS places `UBLKCP` at 0x930 for 48, 56, ..., 96 (before the chain) against 0xa20 (32) and 0xaa0 (40). The valid rows (32, 40) leak 53-95% at intervals under 224 while IM runs 256-384 with 0, no valid delay row there |
| R13c | uninformative | no old trial anywhere (0 of 135,168 PEER trials): the multicast landing window did not open on H200 (lags within 128 ns); B300's refutation of D332 stands |
| R13d | uninformative | no old trial in any row (1,351,680 each); B300's refutation of D332 stands |
| R14 | same | Zero everywhere on both machines, neither calibrated |
| R15 | same | AT_ONCE fires (up to 62,020 = 45.9% on H vs up to 61% on B), WAITED 0 as on B300 |
| R16b | same | Same shape: delay of 96 dependent ops (<448 cycles) closes it, every edit lasts 448-2048 cycles and gives 0, so order not separated from delay |
| R17 | same | Zero in every row, as on B300; no detector check on either |
| R18d | same | Same: reader fence 0, issuer fence 0 at 1024-1536 cycles, bare fence.acq_rel.cta returns in <128-1024 cycles and holds nothing, delays up to 128 leak and 256 closes |
| T492 | same | Calibration fires; zeros are compiler-ordered per B300 README (sm_90a SASS: CCTL.IVALL before UBLKCP; spin rows also compiled on sm_90a). SASS not re-checked |
| T493 | same | Bit-identical outcome to B300 and A100 |
| T495b | uninformative | Calibration did not fire on H200 (as on B300, which needed test-c's flood) |
| T495c | same | Calibrated; the proxy.async.global fence still lets stale copies through (2,294 = 0.155% vs B300 17-18%; atomic flood 1 vs 446): refutation reproduces at a lower rate |
| T498 | same | V1-V5 0 against firing calibration; hammock control repeats the calibration (stale 316/410) as on B300 |
| T502 | uninformative | Gate rows 1 and 2 got zero true answers (consumer delay too short), exactly as B300's test.cu; the decisive variant is T502b |
| T503 | same | Same completion; only mode 1 and M=128 run on H; no map used for a transfer |
| T504 | same | Calibration fires (0.21-0.23% vs 1.5-1.6% on B); guarded arms and hammock 0, the hammock being compiled as on B300 |
| T505 | same | At burst 48 fence 0 while chains at 960 and 2048 cycles leak 4.6% and 1.1%. At burst 16 the H window outlasts B300's (24-step chain at 384 cycles leaks 810,922 of 811,008 vs 0 on B), and the fence at 416-448 is not separated from delay there |
| T506 | same | Twelve-warp warp-mod-4 credit extends on Hopper too (264 trials per row on H vs 296 on B) |
| T507 | same | Identical numbers in shape (99.8% calibration, 0) |
| T502b | same | Exit gate 0; spin gate stale 6 and 7 on the global space, over the calibration's 3 and 3, so the hoisted load reproduces the refutation (B300 had 1 in one run); SASS hoist as documented in B300 README for sm_90a (not re-decoded) |
| T509b | same | The zero-seeded, replaced 64x128 f16 128B-swizzle map places all 8,192 elements on H200 as on B300 |
| T511 | same | Calibration fires, sc.gpu 0 but delay of 2048 also 0, so still undecided; a 512 spin leaks 54-57% on H vs 95-97% on B |
| T518 | adds | register credits are warp-mod-four on Hopper too: early donor k reached only receiver k in all 264 trials of each same-bank pair and none of the others; no-early-donation control 0 |
| T519 | same | G16, G19 weak reproduce. G18 and G15 are 0 because H's SASS is `MEMBAR.ALL.CTA; NOP` between the query's `SYNCS.PHASECHK` (sets SB0) and the `STG.E.STRONG.GPU`, the NOP's control word 0x03ffe2... having wait mask 0x3f (decoded), i.e. compiler-ordered, as in B300's 13.3/sm_90a. The G18 refutation (12.9) is not testable with this ptxas |
| T520 | same | Fence 0 against 10.9% unfenced; even a 64-step spin gives 0 on H, so not separated from delay |
| T521 | same | No regression with completion landing between the queries in about 30,000 trials per arm, as on B300 |
| T522 | same | Same zero for the SC fences with interval-bin overlap against a leaking spin (my binning of the printed bins); selection by stalls still not excluded |
| T527 | same | Correct and within -0.14% to +0.77% at p10, launches 2.4-7.4 us |
| T529 | same | sc.cta stale reproduces (7.4% of trials), refuting D382's freshness on H too. acq_rel.cta 0 is compiled: B300 README says its NOP waits on every scoreboard under sm_90a; H SASS has `MEMBAR.ALL.CTA; NOP` there (control word not decoded for this test) |
| T532 | same | All CTAs completed, every peer saw the flag |
| T534 | same | Consistent with B300's 13.2 behaviour (H built with 13.2): fenced and predicated forms 0, unfenced loop stale in about every trial (load hoisted) |
| T535 | same | rows 0–3 show absolute swizzling (ABS 0, REL all wrong at origins 128 and 384); row 4 (origin 16) faulted with a misaligned address, as on B300 (rc=3 is that row) |
| T536 | **decides** | native-update FIFO: the relaxed arm's both-miss outcome in 540,672 of 540,672 trials at skew 0 (calibration 532,788), release/acquire arm 0 in all nine rows: one thread's successive native mbarrier updates have no per-thread FIFO on Hopper, which rejects Lineage's protocol rank (mb2). No delay row, but at a 100% rate none is needed; filed with its own `result.json` |
| T542 | same | Padded layout, as on B300 |
| T543 | same | Identical |
| T545 | same | Fence 0; a 2048-cycle delay also 0 here, so T545 alone is delay-unseparated and the beyond-delay claim rests on T550, as the B300 README says |
| T547 | same | Identical to T545 pattern |
| T549 | same | Same flushes on Hopper |
| T550 | same | Beyond delay reproduces (fence 0 vs matched delay 263,736 of 264,000) |
| T552 | same | Identical bits |
| T556 | same, far higher rate | the 2+2W read from arrive tokens: LL in 5,667,851 of 50,331,648 (11.3%; B300 53 of 503M), `fence.sc.cluster` 0 |
| T557 | same | Calibrated, Q 0, but a 2048-cycle writer spin is also 0, so order is not separated from delay (spin 64/256 leak). Unfenced rate 9.2% vs 28-44% on B |

**Licenses.** On this H200:
- **One thread's relaxed local arrive and query are not held behind its own earlier relaxed remote arrive.** In the count-two 2+2W shape both queries missed the peer's remote arrive in up to 100% of trials (T471b–e, T536), and the arrive-token form gave the cycle in 11.3% (T556). This refutes mb2 on H200 as T556 did, rarely, on B300; release/acquire arrives and `fence.acq_rel.cluster` or `fence.sc.cluster` between remove it.
- **A GPU-scope release by another lane after `bar.warp.sync` publishes the first lane's store, beyond delay** (T225b; br2), and register credits are warp-mod-four on Hopper too (T518).
- No other B300 verdict is contradicted. 11 tests decided nothing on H200 (T334c, T334d, T479, T184b, T381c, T484, T484b, R13c, R13d, T495b, T502); R13's multicast window did not open here, so its B300 refutation stands on B300 alone. T495c's refutation reproduces at a much lower rate (0.155% against 17–18%).

**Limits.** One run per test. SASS was checked for the flagged tests and T462e, T482, R12f, T519 and T529; elsewhere compiler-order claims are B300's.



## Job 23657152, batch 13: T560, T560b, R45, R45b, T561

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23657152 (`job-hopper13-i.sh`, `run13.sh`) ran on November 7 from 23:57:35 to 23:57:59 CST. Each source was built with nvcc 13.2 for sm_90a from its B300 file (`T560b` is `T560/test-b.cu`, `R45b` is `R45/test-b.cu`), with empty build logs. Each ran in its own process under a 150 s kill, with a sanity kernel before and after (all `SANITY OK`, `rc=0`; `out13/`, SASS `sass13/`).

**Results.**
- **T560, T560b.** In both the proposal's reused-word form and the fresh-word form, mode 2 (`complete_tx 16`, arrive, standalone `expect_tx 16`) completed its phase at the first query in all 1,081,344 trials. Modes 0, 1 and 3 always completed, and mode 4 never did. So the standalone `expect_tx` completes the phase on H200 too. The reused-word form lost no barrier here, unlike B300's 12.9 build.
- **R45, R45b.** No barrier died in any row (17,301,504 trials per row, two repetitions), including one thread's `mbarrier.inval` then `mbarrier.init` of the same word followed by transaction-count updates. On sm_90a `mbarrier.init` is a `SYNCS.EXCH.64` through the barrier unit, not B300's `STS.64`, and in every kernel here the loop head waits on the inval's `SYNCS.CCTL.IV` scoreboard before that init (`sass13/R45*/`). So these zeros are compiler-ordered: the H200 hardware is untested for R45's race, not shown free of it.
- **T561.** Every variant gave NEW 0, the calibration included. On sm_90a nvcc 13.2 places the loaded value's first use (`ISETP`, 0x0d40, waiting on the `LDG`'s scoreboard) before the remote arrive (0x0d70, 0x0dc0), as ptxas 13.3 did on B300. So every row is compiler-ordered and H200 decides nothing here. B300's 12.9 refutation of D398's reader-drain seed stands.

## Job 23666149, batch 14: T562, T564c, T566, T567

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23666149 (`job-hopper14-i.sh`, `run14.sh`) ran on November 8 from 10:52:00 to 10:52:17 CST. Each source was built with nvcc 13.2 for sm_90a from its B300 file (`T564c` is `T564/test-c.cu`; md5 511b6a6f T562, c782965d T564c, 0854e8cf T566, 91979c86 T567), with empty build logs (`build14/`). Each ran in its own process under a 150 s kill, with a sanity kernel before and after (all `SANITY OK`, `rc=0`; `out14/out14-90a-i/`, SASS `sass14/`, demangled). T566 ran twice. In every kernel the sm_90a SASS has the B300 builds' structure: the looped arms' signals or copies follow a branch waiting on the query, the controls' do not; T564c's dead load is deleted and its live load waits on the answer; T566's rows 5 and 6 go from `DEPBAR.LE SB0` to a bare `STG.E.STRONG.GPU`.

**Results.**
- **T562.** Calibration (signal before the wait) 16,896 of 16,896 (`cp.async` arrive) and 14,168 (bulk copy); every looped row 0 of 16,896. As on B300: compiler-ordered.
- **T564c.** The query saw its own later bulk copy's completion in all 2,162,688 trials per row and mode with nothing between (Q0), an empty bulk wait (Q1) or a dead predicated load (Q2), and in none with the load's value used later (Q3). As on B300: the dead read gates nothing, the live one holds the copy as compiled.
- **T566.** Stale words of 8,448,000 per run, two processes: calibration (relaxed flag, bulk store in flight) 42,520, 31,560; 41,672, 32,324. Row 5 (`wait_group 0`, relaxed flag, acquire poll) 22,312, 22,752; 22,468, 21,732. Row 6 (relaxed poll) 28,644, 28,688; 29,596, 28,536. Rows 0 and 1 (release after or before `wait_group`) 0 in both. As on B300, and steadier (the GPU was not shared): `wait_group 0` completes the bulk store for its issuer only, and the release publishes it.
- **T567.** Control 287,262 and 287,695 of 606,208 (47%); every looped arm 0. As on B300: compiler-ordered.

## Job 23667326, batch 15: T569, T571, T573b, T575, T576, T578, T579

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23667326 (`job-hopper15-i.sh`, `run15.sh`) ran on November 8 from 12:12:08 to 12:12:27 CST. Each source was built with nvcc 13.2 for sm_90a from its B300 file (`T573b` is `T573/test-b.cu`; md5 d05e8611 T569, 3d5c0a0d T571, 6aa9c7fe T573b, a3cd4a13 T575, 0dd2d567 T576, 34e20380 T578, 76b7e89f T579), T579 at `-O2` as its proposal asks and the others at `-O3`, with empty build logs apart from T578's unused-variable warning (`build15/`). Each ran in its own process under a 150 s kill, with a sanity kernel before and after (all `SANITY OK`, `rc=0`; `out15/out15-90a-i/`, SASS `sass15/`, demangled).

**Results.**
- **T569.** Plain load buffering (mode 0) in 87 of 8,448 pair-trials; the unconditional and the guarded bulk-copy publications (modes 1, 2) never did. As on B300: mode 2 compiler-ordered, the bulk path uncalibrated.
- **T571.** Calibration (copy before the loop) 289,202 and 289,305 of 606,208 (48%); every looped arm 0. As on B300: compiler-ordered.
- **T573b.** Calibration (arrive before the loop) 4,320,675–4,335,022 of 6,600,000 (65%) in three repetitions; every looped arm 0. As on B300: compiler-ordered.
- **T575.** Completed four-CTA handback 0 changed words of 4,194,304; the early calibration 2,594,816 (62%). As on B300 (HW H too).
- **T576.** Control 287,591 and 287,993 of 606,208 (47%); arms 1–3 0; the dead re-query (arm 4) 302,574 (50%), unheld as in B300's 13.2+ builds. As on B300.
- **T578.** Of 5,280,000 instances per variant (66 pairs on distinct SMs, no timeouts), (1,1) in 192,344 (3.6%) for the plain calibration and 206,811 (3.9%) past the branch to the dead spin arm (`V_FWD`), and in none for the identical stores in both arms (`V_ARMS`) or the negative control. The SASS matches B300's: `V_FWD`'s spin is deleted and the strong store issues right after the load; `V_ARMS` keeps two predicated stores waiting on a compare of the loaded value.
- **T579.** Every `.nc` read after `griddepcontrol.wait` returned the prerequisite's write: mode 4 (old line primed, flag seen, then the wait) 0 stale of 52,400 overlapped reads, mode 0 0 of 52,269, while mode 3 (no wait) was stale in all 52,400; the generic references were clean. The binary's verdict: fresh.

## Job 23668124, batch 16: T581, T583, T580

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23668124 (`job-hopper16-i.sh`, `run16.sh`) ran on November 8 from 13:13:03 to 13:13:25 CST. Each source was built with nvcc 13.2 `-O3` for sm_90a from its B300 file (md5 2a507553 T581, f0a77e31 T583, e67ba1e6 T580), with empty build logs (`build16/`). Each ran in its own process under a 150 s kill, with a sanity kernel before and after (all `SANITY OK`, `rc=0`; `out16/out16-90a-i/`, SASS `sass16/`, demangled).

**Results.**
- **T581.** Overtaken words of 10,813,440,000 per repetition (last-issued of 675,840,000): calibration V0 833,982,040 and 827,490,216 (306,517,576 and 309,751,568, 45%); relaxed READY loop V1 0 (0); acquiring READY loop V2 46,037,840 and 46,107,672 (35,349,464 and 35,414,552, 5.2%); V3 (arrive first) 42–43% (62–63%); `other` 0 everywhere. In V2's sm_90a code the acquiring `TRYWAIT` follows all 16 `LDS`, and 8 loads, the last-issued among them, are pending at the `SYNCS.ARRIVE` (no wait on its scoreboard on the fall-through or retry path). D399's `GatedAt` gates the last load before the arrive and forbids this run, so it is refuted (HW H, as compiled), unlike the B300, where every build waits on every load. In V1 ptxas hoists the relaxed query above the loads and waits on the last-issued load before the arrive, so its zero is a compiler order.
- **T583.** The control (query, then the copy) answered true from its own later copy in 135,167 of 135,168 trials (flood 0) and 108,470 (flood 1); the query followed by `@!p exit` (Q1) and by a wait on an unrelated barrier (Q2) never did. As on B300: compiler-ordered (`@!P0 EXIT` and `@P1 BRA` wait on the query).
- **T580.** The probe saw its own later copy's completion in all 2,162,688 trials per mode in the calibration (Q0) and with one unused READY query (Q3), and in none with the READY loop (Q1) or the branch past it (Q2). As on B300: compiler-ordered (Q1's copy follows a `PLOP3` waiting on the probe where the loop rejoins).

## Job 23668888, batch 17: T587, T585 test-c, T584 test-c

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23668888 (`job-hopper17-i.sh`, `run17.sh`) ran on November 8 from 13:32:49 to 13:32:57 CST. Each source was built with nvcc 13.2 `-O3` for sm_90a from its B300 file (`T585c` is `T585/test-c.cu`, `T584c` is `T584/test-c.cu`; md5 2c63465b T587, 4be413e4 T585c, 4b3df8d1 T584c), with empty build logs (`build17/`). Each ran in its own process under a 150 s kill, with a sanity kernel before and after (all `SANITY OK`, `rc=0`; `out17/out17-90a-i/`, SASS `sass17/`, demangled).

**Results.**
- **T587.** Stale loads of 540,672 trials per run (two runs), with true peeks in brackets: calibration V0 81 (123) and 87 (136); acquiring peek with effects, then the fallback, then the load (V1) 0 (265) and 0 (246), and 0 after false peeks; the load before the fallback (V3) 367 (634) and 313 (539). V1's load follows the branch on the peek, which waits on it, as on B300: compiler-ordered. The relaxed variant (V2) differs from B300: ptxas hoists its load above the relaxed fallback loop, and it was stale after 536 of 606 and 511 of 569 true peeks and after every false one, which Latch admits for a relaxed query.
- **T585 test-c.** Of 245,760 concurrent trials (three sizes, five pressures), no trial left both destinations partly their own pattern, while 11,313 swapped and 15,948 left one destination partly own; the serial controls were exact and no word was invalid. As on B300: the race window is exercised, and the zero decides nothing between D403's body support and an element-local one. The bulk stores queued ahead of one copy delayed it by more than the 1,024-cycle sweep.
- **T584 test-c.** Every one of 10,485,760,000 copied words per run was stale, in both arms, the calibration (`wait_all` after the flag) included; no pair shared an SM. As on B300 and the A100: uncalibrated, so nothing is decided.

## Jobs 23669245 and 23669742, batches 18 and 19: T592, T593 (test.cu, test-b, test-c ×11)

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23669245 (`job-hopper18-i.sh`, `run18.sh`) ran on November 8 from 14:43:38 to 14:43:50 CST; job 23669742 (`job-hopper19-i.sh`, `run19.sh`) ran T593's test-c ten more times, 14:54:06–14:54:46 CST. Each source was built with nvcc 13.2 `-O3` for sm_90a from its B300 file (`T593b` is `T593/test-b.cu`, `T593c` is `T593/test-c.cu`; md5 8f8d2d19 T592, 8a560dd7 T593, fd7943db T593b, f27d801c T593c), with empty build logs (`build18/`). Each run was its own process under a 150 s kill, with a sanity kernel before and after (all `SANITY OK`, `rc=0`; `out18/out18-90a-i/`, `out19/out19-90a-i/`, SASS `sass18/`, demangled).

**Results.**
- **T592.** Calibration Q0 2,162,688 of 2,162,688 early in both modes; Q1–Q3 0 early with every tile from `src2`; Q4 0 early and none from `src2`. The sm_90a code keeps every gated copy behind the branch on the probe (Q4's three copies included). As on B300: compiler-ordered.
- **T593.** Two CTAs on SMs 124 and 126. test.cu and test-b: 0 load-buffered in every row (400,000 trials each). test-c (the load queued behind about 6,000 atomics on its line), eleven runs: the independent row 0 load-buffered in **14 of 8,800,000** trials (2, 2 in batch 18; 0, 1; 1, 0; 0, 0; 0, 0; 2, 0; 0, 0; 1, 0; 0, 0; 1, 2; 0, 2 in batch 19), while rows 1–3 (copy dependent on the load) and row 4 (proxy fence between load and copy) gave 0 of 4,400,000 each. Row 0's code has nothing between the `LDG.E.STRONG.GPU` and the `UBLKCP.G.S`; rows 1–3 wait on the load; row 4 has `MEMBAR.ALL.CTA`. So load buffering through a bulk asynchronous store occurs on the H200, as R9b found on the B300 with T129c's harness, and the dependent rows' zeros are compiler orders. T593's own harnesses never fired on the B300 (0 everywhere), so its lever differs between the machines, not the behavior.

## Job 23669900, batch 20: T593 test-d ×5

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23669900 (`job-hopper20-i.sh`, `run20.sh`) ran T593's test-d (`T593d`, md5 a6855020; nvcc 13.2 `-O3` for sm_90a, empty build log, `build20/`) five times on November 8, 14:58:07–14:58:32 CST, each in its own process under a 150 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out20/out20-90a-i/`, SASS `sass20/`).

**Results.** test-d doubles test-c's flood (128 atomics per lane) and its delay before the load (1,024 cycles). No row load-buffered in any run: row 0 0 of 4,000,000 (about 6 expected at test-c's rate), rows 1–4 0 of 2,000,000 each. So test-c's lever is delicate: more of the issuing SM's own atomics plausibly delay its bulk copy as well as its load. Batch 19's 14 of 8.8M stands.

## Jobs 23670310 and 23670416, batches 21 and 22: T595 (test.cu, test-b), T596 (test.cu, test-b), T598 (test.cu, test-b, test-c), T599, T600

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23670310 (`job-hopper21-i.sh`, `run21.sh`) ran T595 on November 8 at 15:50:43–15:50:45 CST; job 23670416 (`job-hopper22-i.sh`, `run22.sh`) ran the rest at 16:37:43–16:38:12 CST. Each source was built with nvcc 13.2 `-O3` for sm_90a from its B300 file (md5 9b4eebc3 T595, 6dbd58e4 T595b, 13d5e3fc T596, 4b28f3b3 T596b, a79d0c10 T598, 8cfb2d93 T598b, 06082157 T598c, 175fe99d T599, 90fcf42c T600), with empty build logs except T596's and T596b's set-but-unused warning (`build21/`, `build22/`). Each ran in its own process under a 150 s kill, with a sanity kernel before and after (all `SANITY OK`, `rc=0`; `out21/`, `out22/`, SASS `sass21/`, `sass22/`, demangled).

**Results.** Every one matches its B300 verdict.
- **T595, T595b.** 0 early answers in every mode (131,072 calibration trials each); uncalibrated.
- **T596b.** Unfenced writer (V0) stale in 98.90% of 13.5G words; FA4's fenced handoff with an acquiring (V1) or relaxed (V2) loop 0 of 6.76G each. T596 (flood deleted) 0 in every row. The sm_90a code: writer `MEMBAR.ALL.CTA; FENCE.VIEW.ASYNC.S` before its arrive in V1 and V2, the bulk store after the loop's branch on the query.
- **T598, T598b, T598c.** A completed `cp.async`'s bytes were never stale in the unfenced bulk store (0 of 13.5G per harness); test-c's same-thread `st.shared` calibration 11.50% stale.
- **T599.** `fence.sc.cta` after the ring wait costs a flat 7 cycles per round: 1.24%, 0.80%, 0.42% at 0, 256, 1,024 cycles of work (rounds of 563–1,652 cycles); `fence.acquire.cta` 0.
- **T600.** 0 token/parity regressions of 1,572,864 pairs; calibration window 1,746.

## Job 23670932, batch 23: T602 (test.cu, test-b)

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23670932 (`job-hopper23-i.sh`, `run23.sh`) ran on November 8 at 16:43:05–16:43:08 CST. Each source was built with nvcc 13.2 `-O3` for sm_90a from its B300 file (`T602b` is `T602/test-b.cu`; md5 7bae89a0 T602, 5e884221 T602b), with empty build logs (`build23/`), each in its own process under a 150 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out23/out23-90a-i/`, SASS `sass23/`).

**Results.** test.cu: 0 stale words in every variant, the no-wait calibration included (uncalibrated, as on B300). test-b (32 KiB store read back tail first): no wait 43.93% stale; `wait_group 0`, `wait_group.read 0` and spins of 1× and 2× the wait's interval 0 of 2.16G each. As on B300: never stale after the wait, not separated from delay.

## Job 23671662, batch 24: T604 (test.cu, test-b), T606, T607

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23671662 (`job-hopper24-i.sh`, `run24.sh`) ran on November 8 at 18:13:50–18:14:04 CST. Each source was built with nvcc 13.2 `-O3` for sm_90a from its B300 file (`T604b` is `T604/test-b.cu`; md5 5f6ac1e1 T604, 8213f539 T604b, 97c0fbb0 T606, 31f88392 T607), with empty build logs (`build24/`), each in its own process under a 150 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out24/out24-90a-i/`, SASS `sass24/`).

**Results.**
- **T604.** test-b (per-side delays, stress warps): load buffering r1 = s = 1 in V0 (unguarded) **122** and V1 (two reads of one word, guard deleted by ptxas) **119** of 25.6M; V2 and V3 (guards kept) 0. test.cu: 0 everywhere. So D409's gate is refuted here too, as on the A100.
- **T606.** Copy calibration 120,269 and 136,623, RMW calibration 298,363 of 606,208; arms 1–4 0, each effect after its query loop's exit branch. As on B300.
- **T607.** Calibration 100%; `bar.arrive` after the wait loop 0 of 4,325,376 at both delays; delay rows 75.6%/0 and 97.0%/53.2%. As on B300.

## Job 23672177, batch 25: T608 test-b, T609, T610, T611, T617 (test.cu, test-c), T618, T619, T621, T622 test-b

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23672177 (`job-hopper25-i.sh`, `run25.sh`) ran on November 8 at 20:01:06–20:01:42 CST. Each source was built with nvcc 13.2 `-O3` for sm_90a from its B300 file (`T608b` is `T608/test-b.cu`, `T617c` is `T617/test-c.cu`, `T622b` is `T622/test-b.cu`; md5 87973413 T608b, 5b530a25 T609, 317e0329 T610, d1dcbd0d T611, 7a25c488 T617, 6a732a5d T617c, 03d7ff4a T618, 3bc9d486 T619, 10d8397b T621, 3befbe36 T622b), with empty build logs (`build25/`), each in its own process under a 150 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out25/out25-90a-i/`, SASS `sass25/`). Consolidated in `../b300-2026-11-03/R55/`.

**Results.**
- **T610.** `fence.sc.cta` NEW in 675,840 of 675,840, as with no fence, so D420's `SCBefore` is refuted at `.cta` here too.
  - `fence.proxy.async.global` 0, with 583,788 trials shorter than the 64-step delay, which leaked 4.4%.
  - `fence.sc.gpu` 0, but in the same open ≥2,048-cycle bin as the 160-step delay, which leaked 1.07%, so it is not separated from delay.
- **T618.** Cycles per round over V0: `fence.sc.cta` −1.2 to +8; `fence.acquire.cta` +241/+503; calibration +214/+476. As on the B300.
- **T608 test-b.** Row 0 0 of 6.6M; the relaxed-relay calibration 0 (uncalibrated); row 2's `.cta` poll timed out in all 6.6M.
- **T609, T611, T619, T621, T622 test-b.** Calibrations fired (T609 32%, T611 81% of words, T619 38%, T621 26–33%, T622b 8.6% with 89% bail-outs); every question arm 0. As on the B300.
- **T617 and test-c.** 0 in every variant, the calibration included (uncalibrated), as under ptxas 13.2 and 13.3 on the B300.

## Jobs 23673816 and 23673903, batches 26 and 27: T624, T625 (test.cu, test-b)

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23673816 (`job-hopper26-i.sh`, `run26.sh`) ran on November 8 at 20:29:03–20:29:12 CST, and job 23673903 (`job-hopper27-i.sh`, `run27.sh`) at 20:33:03–20:33:10. Each source was built with nvcc 13.2 `-O3` for sm_90a from its B300 file (`T625b` is `T625/test-b.cu`; md5 db05ab11 T624, cf5d905b T625, 79b621af T625b), with empty build logs (`build26/`, `build27/`), each in its own process under a 150 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out26/out26-90a-i/`, `out27/out27-90a-i/`, SASS `sass26/`, `sass27/`). Consolidated in `../b300-2026-11-03/R56/`.

**Results.**
- **T624.** V0 (calibration), V1 and V2 0 of 540,672 each. Uncalibrated, as under ptxas 13.1–13.3 on the B300.
- **T625 test.cu.** OLD words of 393,216: mode 0 393,216; modes 1, 2 (twice) and 3 0. The in-flight calibration did not fire, as on the B300.
- **T625 test-b.** Mode 0 393,216; mode 1 393,216 (the lever keeps OLD in flight); mode 2 0 and 0; mode 3 0. As on the B300: after `wait_group 0` the relaxed handoff never let OLD win.

## Job 23674098, batch 28: T626

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23674098 (`job-hopper28-i.sh`, `run28.sh`) ran on November 8 at 20:58:55–20:59:02 CST. `T626/test.cu` (md5 036a0513) was built with nvcc 13.2 `-O3` for sm_90a, with an empty build log (`build28/`), in its own process under a 150 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out28/out28-90a-i/`, SASS `sass28/`). Consolidated in `../b300-2026-11-03/R57/`.

**Results.** T626: same-issuer bulk load then store of one stage copied a mix in 75,313 of 152,064 trials (all NEW 76,123, all OLD 628); the other-warp control mixed in 150,797. D431's moral strength for the pair is refuted here too.

## Job 23674352, batch 29: T629

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23674352 (`job-hopper29-i.sh`, `run29.sh`) ran on November 8 at 21:19:55–21:20:02 CST. `T629/test.cu` (md5 b24cff95) was built with nvcc 13.2 `-O3` for sm_90a, with an empty build log (`build29/`), in its own process under a 150 s kill with sanity kernels around it (`SANITY OK`, `rc=0`; `out29/out29-90a-i/`, SASS `sass29/`). Consolidated in `../b300-2026-11-03/R58/`.

**Results.** T629: store before the wait stale in all 32,768 slots ×3; after a relaxed or an acquiring wait loop 0 ×3. As on the B300.

## Job 23674583, batch 30: T630 (test-b, test-c), T632

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23674583 (`job-hopper30-i.sh`, `run30.sh`) ran on November 8 at 21:35:55–21:36:04 CST. Each source was built with nvcc 13.2 `-O3` for sm_90a from its B300 file (`T630b` is `T630/test-b.cu`, `T630c` is `T630/test-c.cu`; md5 1844c531 T630b, 3a0115ce T630c, 91d3d8a0 T632), with empty build logs (`build30/`), each in its own process under a 150 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out30/out30-90a-i/`, SASS `sass30/`). Consolidated in `../b300-2026-11-03/R59/`.

**Results.**
- **T630 test-b.** 0 late bulk words in both modes (uncalibrated, as on the B300).
- **T630 test-c.** MODE0 late bulk words in all 32,768 slots (21.29M words) ×3; MODE1 (`wait_group 0` then the relaxed arrive) 0 ×3. As on the B300.
- **T632.** Mode 0 false 0 of 1,081,344 with and without the flood; mode 1 all true, mode 2 all false. D430's G7 holds here too.

## Job 23674960, batch 31: T635, T636, T637

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23674960 (`job-hopper31-i.sh`, `run31.sh`) ran on November 8 at 22:06:04–22:06:13 CST. Each source was built with nvcc 13.2 `-O3` for sm_90a from its B300 file (md5 ea1ad6ca T635, a4bddfe0 T636, 856c63fd T637), with empty build logs (`build31/`), each in its own process under a 150 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out31/out31-90a-i/`, SASS `sass31/`). Consolidated in `../b300-2026-11-03/R61/`.

**Results.**
- **T635.** Modes 0 and 1 393,216 OLD; mode 2 0 and 0 (wait mean 1,308–1,317 ns, max 2,240–2,432 ns); mode 4 at the mean, twice the mean and the maximum 0; mode 3 0. Not separated from delay, as on the B300.
- **T636.** A never true, 0 of 393,216 in every mode (uncalibrated; the question rows are held as compiled).
- **T637.** Calibration 131,072 of 131,072; question 0. As on the B300.

## Job 23675246, batch 32: T639, T641 (test-b)

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23675246 (`job-hopper32-i.sh`, `run32.sh`) ran on November 8 at 22:53:59–22:54:08 CST, after waiting behind down or drained nodes. T641 was added to `run32.sh` while the job was pending. Each source was built with nvcc 13.2 `-O3` for sm_90a from its B300 file (md5 3230d3d2 T639 `test.cu`, 9f1dbf3a T641 `test-b.cu`, staged as T641b), with empty build logs (`build32/`), each in its own process under a 150 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out32/out32-90a-i/`, SASS `sass32/`). The SASS matches the B300 files' sm_90a SASS (nvcc 13.3): T639's `expect_tx` follows M1's loop exit and M3's wait in arms 1–4; every T641 poll is a load inside the loop. Consolidated in `../b300-2026-11-03/R62/`.

**Results.**
- **T639.** Calibration 38,587 and 38,693 of 606,208; arms 1–4 0 in both runs; 0 bail-outs. As on the B300.
- **T641.** 66 two-CTA clusters. Rows 0 (strong `.cluster` DSMEM poll) and 1 (weak) 0 timeouts of 1,320,000 in both runs, seen within 4,568 cycles; rows 2 and 3 (global calibrations) 127,974 of 132,000, the seen trials again exactly those with no sleep (61 per cluster). As on the B300.

## Job 23675944, batch 33: T643

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23675944 (`job-hopper33-i.sh`, `run33.sh`) ran on November 8 at 23:39:59–23:40:06 CST. It was submitted for T642, and T643, which supersedes it, replaced T642 in `run33.sh` while the job was pending. The source was built with nvcc 13.2 `-O3` for sm_90a from `../b300-2026-11-03/T643/test.cu` (md5 69c15593), with an empty build log (`build33/`), in one process under a 150 s kill with sanity kernels around it (`SANITY OK`, `rc=0`; `out33/out33-90a-i/`, SASS `sass33/`). In the SASS each row's reload follows the poll loop's exit and an `IMAD.WIDE` waiting on the zero-offset load, as on the B300. Consolidated in `../b300-2026-11-03/R63/`.

**Results.** 66 pairs, 2,162,688 informative trials per row, 0 timeouts, 0 primes that saw the write. Q0 and Q1 0 stale; CAL 2,160,416 stale (99.89%); CAL2 0 stale. As on the B300.

## Job 23676169, batch 34: T644, T645, T647, T650 (test-b)

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23676169 (`job-hopper34-i.sh`, `run34.sh`) ran on November 9 at 00:17:53–00:18:07 CST, after waiting behind down or drained nodes; T645, T647 and T650 were added to `run34.sh` while it was pending (T650 as its `test-b`, staged as T650b). Each source was built with nvcc 13.2 `-O3` for sm_90a from its B300 file (md5 1642c498 T644, 9e7affaf T645, 10dd1b6b T647, 343bb7e5 T650 `test-b.cu`), with empty build logs (`build34/`), each in its own process under a 150 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out34/out34-90a-i/`, SASS `sass34/`). In the SASS T644's producer, relay and overwrite order and T650's store placement match the B300 builds. Consolidated in `../b300-2026-11-03/R65/`.

**Results.**
- **T644.** Mode 0 (signal before the read wait) changed 7,293,024 of 8,388,608 words (86.9%); modes 1 and 2 changed 0. As on the B300.
- **T645.** Median-CTA cycles per stage, carried token → wait at the use: work 0 350.2 → 347.0 (×0.991); 128 380.1 → 379.5 (×0.998); 512 655.9 → 686.7 (×1.047); 2,048 2,214.9 → 2,243.6 (×1.013). At 512 and 2,048 cycles as on the B300; at 128 cycles the edit cost nothing here, against ×1.09–1.11 on the B300.
- **T647.** 0 weak of 4,325,376 in every row, the calibration and spin rows included (mean intervals 1,469–8,330 cycles). Uncalibrated, as on the B300.
- **T650 (`test-b`).** Copies that delivered NEW, of 270,336 per run, three runs: unqueued calibration 270,336 (every trial, unlike the B300's 0); question 0; queued calibration 270,336; queued question 0.

## Job 23676760, batch 35: T651

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23676760 (`job-hopper35-i.sh`, `run35.sh`) ran on November 9 at 00:19:53–00:20:00 CST. The source was built with nvcc 13.2 `-O3` for sm_90a from `../b300-2026-11-03/T651/test.cu` (md5 360d6716), with an empty build log (`build35/`), in one process under a 150 s kill with sanity kernels around it (`SANITY OK`, `rc=0`; `out35/out35-90a-i/`, SASS `sass35/`: three `LDS` and two `STS`, as on the B300). Consolidated in `../b300-2026-11-03/R66/`.

**Results.** 132 SMs, 2,112 CTAs of 96 KiB per launch, six launches; the calibration read back every CTA's own marker. Launch 0: 45,279,828 of 51,904,512 words carried same-launch markers (87.2%), none an earlier launch's, 1,848 CTAs saw a marker. Launches 1–5: every word nonzero, 45,279,828 same-launch and 6,622,692 earlier-launch markers, all 2,112 CTAs saw a marker. Unlike the B300, shared memory carried over between launches of the process.

## Job 23676896, batch 36: T652 (test-b), T655, T657

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23676896 (`job-hopper36-i.sh`, `run36.sh`) ran on November 9 at 01:06:29–01:06:38 CST, after waiting behind down or drained nodes; T652's `test-b` (staged as T652b) replaced T652 and T655 and T657 were added in `run36.sh` while it was pending. Each source was built with nvcc 13.2 `-O3` for sm_90a from its B300 file (md5 59f8c7a5 T652 `test-b.cu`, f795868d T655, ddb4b947 T657), with empty build logs (`build36/`), each in its own process under a 150 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out36/out36-90a-i/`, SASS `sass36/`). Consolidated in `../b300-2026-11-03/R68/`.

**Results.**
- **T652 (`test-b`).** 66 CTAs, 16,896 trials per run, six runs per mode: modes 0, 1 and 2 never answered true; mode 3 (the query delayed 20,000 cycles) answered true in 16,896 of 16,896 every run; 0 timeouts. As on the B300: the detector fires, the race window does not open.
- **T655.** Early effects of 606,208: the atom before the loop 606,208 (both runs); the bulk store before the loop 96,095 and 96,283 (15.9%); the four question arms 0. As on the B300.
- **T657.** Stale / eligible per run: relaxed loop 270,322–270,336 of 270,322–270,336 (100%); `.acquire.cluster` loop 0 of about 270,300; relaxed loop plus `fence.acquire.cluster` 0. As on the B300.

## Job 23677509, batch 37: T659

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23677509 (`job-hopper37-i.sh`, `run37.sh`) ran on November 9 at 01:11:53–01:11:58 CST. The source was built with nvcc 13.2 `-O3` for sm_90a from `../b300-2026-11-03/T659/test.cu` (md5 13114395), with an empty build log (`build37/`), in one process under a 150 s kill with sanity kernels around it (`SANITY OK`, `rc=0`; `out37/out37-90a-i/`, SASS `sass37/`). Consolidated in `../b300-2026-11-03/R69/`.

**Results.** COMPLETED 0 stale of 78,643,200 words; EARLY (calibration) 0 stale as well. Unlike the B300 (0.07–0.22% stale in EARLY), the calibration did not fire, so the H200 run is uncalibrated and says nothing about the relay.

## Job 23677556, batch 38: T660 and T663

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23677556 (`job-hopper38-i.sh`, `run38.sh`) ran on November 9 at 01:43:24–01:43:28 CST. The sources were built with nvcc 13.2 `-O3` for sm_90a from `../b300-2026-11-03/T660/test.cu` (md5 ed7cf760) and `../b300-2026-11-03/T663/test.cu` (md5 f373829d), with empty build logs (`build38/`), each in one process under a 150 s kill with sanity kernels around it (`out38/out38-90a-i/`, SASS `sass38/`). Consolidated in `../b300-2026-11-03/R70/`.

**Results.**
- **T660.** `rc=0`, 0 timeouts. True answers of 2,048 per run, two runs per flood size (32, 128, 512): modes 0, 1 and 2 gave 0 at every flood size; mode 3 (the delayed-query calibration) gave 2,048. As on the B300, the window never opened.
- **T663.** The process ended with "an illegal memory access was encountered" at its final synchronization (`rc=1`; the sanity kernels before and after were `SANITY OK`), so neither arm printed a count. The B300 runs of the same source were clean. Diagnosed in batches 39 and 40.

## Job 23678053, batch 39: T663's fault (two reruns, then `compute-sanitizer` memcheck) and T664

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23678053 (`job-hopper39-i.sh`, `run39.sh`) ran on November 9 at 02:32:27–02:32:40 CST. Built with nvcc 13.2 `-O3` for sm_90a: T663 as in batch 38; `T663d` (T663 with two launches per arm, built with `-lineinfo`, md5 f74aa7e9); `../b300-2026-11-03/T664/test.cu` (md5 3da7ec2e) and `test-b.cu` (md5 c8e5a4d6) with empty build logs (`build39/`). Each in one process with sanity kernels around it (all `SANITY OK`); 150 s kills, memcheck under 600 s (`out39/out39-90a-i/`, SASS `sass39/`). Consolidated in `../b300-2026-11-03/R72/`.

**T663.**
- **Reruns.** Both reruns ended with the same "illegal memory access" (`rc=1`), so the fault reproduces.
- **Memcheck.** It reported 2,049 errors, the first twenty all "Invalid `__global__` atomic of size 4 bytes" at `relay`+0x960, `test.cu:59`: the reader's `atom.shared::cluster.add` of the peer's tile. All were by threads 0–19 of block 9 (rank 1 of a cluster), at addresses 0x7f580000ae7c down by 4 per thread.
- **Reading the address.** The sm_90a SASS forms the peer address as the shared window's high word (`SR_SWINHI`) over the rank-0 shared offset, then a generic `ATOM.E.ADD.STRONG.GPU`. Offset 0xae7c lies inside the tile (which starts at shared offset 0x480), 0x600 bytes below thread 0's first read. That suggests these threads' first twelve reads succeeded and the peer's shared memory stopped resolving partway through the read loop.
- **Next.** Batch 40 runs each arm, with and without the flood, in its own process with a synchronization after every launch (`test-e.cu`).

**T664.** 132 SMs, grid 528. A (launch boundary): stale 0 of 3,244,032,000 `.nc` reads in both harnesses. B (same launch, reader fence): 0 of 6,144,000; the sm_90a SASS has the fence's `CCTL.IVALL` before the reread, as on sm_103a. C (`test-b.cu`, no reader fence): 6,144,000 of 6,144,000. As on the B300.

## Job 23678404, batch 40: T663's fault per arm (`test-e.cu`), T668 and its `test-c.cu`, and T672

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23678404 (`job-hopper40-i.sh`, `run40.sh`) ran on November 9 at 03:19:43–03:20:00 CST. Built with nvcc 13.2 `-O3` for sm_90a, with empty build logs (`build40/`): `../b300-2026-11-03/T663/test-e.cu` (md5 92b719d5), `../b300-2026-11-03/T668/test.cu` (md5 be00e68a) and `test-c.cu` (md5 d3f1af38), `../b300-2026-11-03/T672/test.cu` (md5 3a721cd1). Each ran in one process under a 150 s kill with sanity kernels around it, all `SANITY OK` (`out40/out40-90a-i/`, SASS `sass40/`). Consolidated in `../b300-2026-11-03/R73/`.

**Results.**
- **T663 (`test-e.cu`: one arm per process, flood on or off, a synchronization after every launch).** All four processes, COMPLETED and EARLY with the flood on and off, failed at launch 0 of 200 with "an illegal memory access was encountered" (`rc=2`). The fault needs neither the early relay nor the flood; batch 41 locates it.
- **T668.** 132 CTAs, 33,792 trials per run, four runs per row and lever (135,168). `test.cu`: the detector (M=0) gave 135,168 under both levers and every other row 0, with intervals of 34–42 cycles for M=1 and M=2. `test-c.cu`: the same at L=0. At L=1 the detector gave 131,473 (97.3%), M=1 and M=2 gave 0 at intervals of 4,780–4,860 cycles, and the delay rows 0. As on the B300, the window never opened.
- **T672.** EARLY 2,245,028,644 of 4,718,592,000 words (47.6%). NOFENCE 0. FENCED 0. The sm_90a code merges the loads into 16 `LDS.128` and waits on all of them before the arrive, so both zeros are compiled order and the run does not separate the fence from delay, as under ptxas 13.1–13.3 on the B300.

## Job 23678669, batch 41: T663's fault located (`test-f.cu`)

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23678669 (`job-hopper41-i.sh`, `run41.sh`) ran on November 9 at 03:24:08–03:24:23 CST. `../b300-2026-11-03/T663/test-f.cu` (md5 7d2dfa78) was built with nvcc 13.2 `-O3` for sm_90a, with an empty build log (`build41/`). It ran eight processes, each under a 60 s kill with sanity kernels around it, all `SANITY OK` (`out41/out41-90a-i/`, SASS `sass41/`). It is T663's COMPLETED relay with no flood, the tile size a runtime argument (4,096, 8,192 or 11,264 words), read head or tail first, by `atom.shared::cluster.add 0` or `ld.shared::cluster`. Consolidated in `../b300-2026-11-03/R74/`.

**Results.** All eight combinations ran 20 launches with no fault and 0 stale words, including T663's own shape (11,264 words, tail first, atomic reads). The same relay with T663's compile-time tile size faults at launch 0.

**Cause: an sm_90a code-generation fault in ptxas, not the hardware.** In T663's sm_90a SASS (nvcc 13.2 here; 13.3 on <b300-node> the same):
- **The address.** ptxas unrolls the compile-time reader loop by four and forms each remote address as the register pair {32-bit base, `SR_SWINHI`}. It issues three of the four atomics as `ATOM.E.ADD.STRONG.GPU [R12+0xaffc]`, `[R12+0xaf7c]` and `[R12+0xaefc]`, a 64-bit add of an immediate, with the base register starting 0xaffc below the tile's top and decreasing by 0x200 per group.
- **The wrap.** For lane t the base is 0x480 − 4t − 0x200·g. It turns negative at group 3, the 13th read: 0x480 − 0x600. The 64-bit add then carries into the high word, putting the address above the shared window.
- **Against memcheck.** This gives exactly batch 39's addresses: 0x…ae7c − 4t, high word one above the window, from the 13th read on. The PTX address `rbuf + 4i` never wraps.
- **Contrast.** `test-f.cu`'s runtime-bounded loop issues `[R12]` with no immediate and runs clean. The sm_103a code keeps its base inside the tile and adds small offsets.

The H200 therefore cannot run T663's relay as compiled: no H200 count exists for T663, and nothing about the relay is learned from the fault.

## Job 23679159, batch 42: T681

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23679159 (`job-hopper42-i.sh`, `run42.sh`) ran on November 9 at 04:42:07–04:42:15 CST. `../b300-2026-11-03/T681/test.cu` (md5 a63d919f) was built with nvcc 13.2 `-O3` for sm_90a, with an empty build log (`build42/`). It ran in one process under a 60 s kill with sanity kernels around it (`SANITY OK`, `rc=0`, every arm "no error"; `out42/out42-90a-i/`, SASS `sass42/`). Consolidated in `../b300-2026-11-03/R75/`.

**Results (stale of 1,280,000 true answers).** Arms 0 (twice), 1 and 2 (shared): 0. Arm 4 (relaxed query, global): 1,280,000. Arm 3 (`.acquire.cluster` and `fence.sc.cluster`, global): 0. As on the B300. The sm_90a code likewise moves the data load below the retry loop's exit branch.

## Job 23679369, batch 43: T683

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23679369 (`job-hopper43-i.sh`, `run43.sh`) ran on November 9 at 05:30:48–05:30:55 CST. `../b300-2026-11-03/T683/test.cu` (md5 c27bce89) was built with nvcc 13.2 `-O3` for sm_90a, with an empty build log (`build43/`), and ran in one process under a 60 s kill with sanity kernels around it (`SANITY OK`, `rc=0`; `out43/out43-90a-i/`, SASS `sass43/`). Consolidated in `../b300-2026-11-03/R76/`.

**Results.** Every cell, both flood settings and all four readers, read 0 stale of 52,428,800 words in COMPLETED and 0 in EARLY. The calibration never fired, as with T659 on the H200 (R69), so the run decides nothing. `test-b.cu`, whose calibration fired on the B300, reads tail first and would hit the sm_90a code-generation fault of R74, so it was not run here.

## Job 23679853, batch 44: T684

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23679853 (`job-hopper44-i.sh`, `run44.sh`) ran on November 9 at 06:20:02–06:20:12 CST. `../b300-2026-11-03/T684/test.cu` (md5 c2a1a777) was built with nvcc 13.2 `-O3` for sm_90a, with an empty build log (`build44/`), and ran in one process under a 60 s kill with sanity kernels around it (`SANITY OK`, `rc=0`, every launch "no error", 0 timeouts, no pair on one SM; `out44/out44-90a-i/`, SASS `sass44/`). Consolidated in `../b300-2026-11-03/R77/`.

**Results (stale words of 1,351,680,000 per repetition; 66 pairs).** Mode 0 (relaxed flag with the store in flight, calibration): 65,408, 61,632 and 56,896. Mode 1 (`wait_group 0` and `st.release.gpu`, no proxy fence): 0, 0, 0. Mode 2 (with `fence.proxy.async.global`): 0, 0, 0. `ahead` was 0 throughout. The calibration window here is about 50 to 250 times the B300's, and mode 1 was still never stale. The sm_90a SASS has the same writer and reader lowering as sm_103a.

## Job 23679984, batch 45: T685 (with its `test-b.cu`) and T686

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23679984 (`job-hopper45-i.sh`, `run45.sh`) ran on November 9 at 06:47:42–06:47:54 CST. Built with nvcc 13.2 `-O3` for sm_90a, with empty build logs (`build45/`): `../b300-2026-11-03/T685/test.cu` (md5 ae104d29) and `test-b.cu` (md5 cfcfbcf7), `../b300-2026-11-03/T686/test.cu` (md5 cacc6034). Each ran in one process under a 60 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out45/out45-90a-i/`, SASS `sass45/`). Consolidated in `../b300-2026-11-03/R78/`.

**Results.**
- **T685** (66 clusters, 6,600,000 trials per row). V0 (load before the wait): 6,600,000 stale. V1–V4: 0. With `test-b.cu`, the cluster rows with the default `.acquire.cta` wait: V6 (no fence) and V5 (`fence.sc.cta`) 6,600,000 stale each, V7 (`fence.sc.cluster`) 0. As on the B300: a `fence.sc.cta` after a `.cta` wait leaves the peer CTA's update unseen in every trial, while `fence.sc.cluster` does not.
- **T686.** EARLY (calibration) 0 changed of 4,194,304; completed 0 of 4,194,304. The calibration did not fire, as on the B300.

## Job 23680348, batch 46: T688 (with its `test-b.cu` and `test-c.cu`) and T689 (with its `test-b.cu`)

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23680348 (`job-hopper46-i.sh`, `run46.sh`) ran on November 9 at 07:35:55–07:36:06 CST. Built with nvcc 13.2 `-O3` for sm_90a, with empty build logs (`build46/`): `../b300-2026-11-03/T688/test.cu` (md5 8c790e70), `test-b.cu` and `test-c.cu`; `../b300-2026-11-03/T689/test.cu` and `test-b.cu`. Each ran in one process under a 60 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`, 0 timeouts; `out46/out46-90a-i/`, SASS `sass46/`). Consolidated in `../b300-2026-11-03/R79/`.

**SASS (`sass46/`).**
- **T688.** As on the B300: 32 `UBLKCP`, the release `MEMBAR.ALL.CTA; MEMBAR.ALL.GPU; ERRBAR; CGAERRBAR; STG.E.STRONG.GPU`, and in `test-c.cu`'s row 3 a `DEPBAR.LE` then a bare `STG.E.STRONG.GPU`.
- **T689.** Mode 1's flag has no wait on the peek's scoreboard, and mode 2's `CCTL.IVALL` waits on it.

**Results.**
- **T688** (100,663,296 words per row).
  - `test.cu`: early 0, completed 0.
  - `test-b.cu` and `test-c.cu`: the relaxed flag before the read wait changed 13,360,928 and 13,405,072 (13.3%; 959 of 6,144 copies). The read wait then a relaxed flag (`test-c.cu` row 3) changed 0. The release rows changed 0.
  - Timing: the release held the flag until 18,739 cycles after the commit, past the bulk group's completion, and 695 cycles past the read wait in the completed row. The relaxed early flag was stored 4,128 cycles after the commit. The three GPU hops took 1.50–1.56 µs.
  - As on the B300: the read wait completes the source reads, and the release waits for the bulk group.
- **T689** (65,536 trials per mode).
  - `test.cu`: the detector read stale in every true peek (262,144 words); mode 1 had 32,291 true peeks and mode 2 32,442, with 0 stale given true.
  - `test-b.cu`: mode 1 had 42,006 true and mode 2 42,225, 0 stale given true. The peek's answer flipped over delays of 704–928 cycles, a wider spread than on the B300. The boundary delays held 7,680 trials with 6,678 true peeks in mode 1, and 6,144 with 5,361 in mode 2, all 0 stale.

## Job 23680454, batch 47: T690 (with its `test-b.cu`) and T691 (with its `test-b.cu` and `test-c.cu`)

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23680454 (`job-hopper47-i.sh`, `run47.sh`) ran on November 9 at 08:23:44–08:24:01 CST. Built with nvcc 13.2 `-O3` for sm_90a, with empty build logs (`build47/`): `../b300-2026-11-03/T690/test.cu` (md5 5ed9d45e) and `test-b.cu`; `../b300-2026-11-03/T691/test.cu`, `test-b.cu` and `test-c.cu`. Each ran in one process under a 60 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out47/out47-90a-i/`, SASS `sass47/`). Consolidated in `../b300-2026-11-03/R80/`.

**SASS (`sass47/`).** T690's edit is `BAR.SYNC.DEFER_BLOCKING 0x1, 0x80` (and `0x1, 0x40` in `test-b.cu`). T691's arms lower as on the B300: C and R are a bare `LDS` then `SYNCS.ARRIVE`; L and RF have `MEMBAR.ALL.CTA; FENCE.VIEW.ASYNC.S` between; nothing waits on the load before the arrive.

**Results.**
- **T690** (132 CTAs; cycles per stage, the three repetitions within 0.5 cycle).
  - `test.cu`: E1 added 17.9–18.7 cycles: 8.9% with no work, 3.8% at 256, 2.55% at 512, 1.5% at 1,024, 0.82% at 2,048.
  - `test-b.cu`: the 128-thread edit added 14.0–15.0 cycles (5.6%, 2.6%, 1.8%, 1.1%, 0.65%). The 64-thread edit added 26.5–28.0 cycles (10.8%, 5.3%, 3.7%, 2.0%, 1.2%), more than the four-warp one in this layout.
- **T691** (66 clusters, 42,240,000 reads per launch, 0 timeouts, no cluster on one SM).
  - `test.cu`: C and L 0 stale.
  - `test-b.cu`: C and R stale in every read of every launch; L and RF 0.
  - `test-c.cu`: every arm 0.
  - As on the B300: the fence's `MEMBAR` completes the read, and a bare arrive does not.

## Job 23680883, batch 48: T695 and T698

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23680883 (`job-hopper48-i.sh`, `run48.sh`) ran on November 9 at 08:45:58–08:46:06 CST. Built with nvcc 13.2 `-O3` for sm_90a, with empty build logs (`build48/`): `../b300-2026-11-03/T695/test.cu` (md5 2cd2ebd5) and `../b300-2026-11-03/T698/test.cu`. Each ran in one process under a 60 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out48/out48-90a-i/`, SASS `sass48/`). Consolidated in `../b300-2026-11-03/R81/`.

**Results.**
- **T695** (132 blocks × 128 trials × 3 launches, 50,688 per mode). A store after the observed `complete_tx` fed the copy in 0 trials, with or without 128 KiB queued ahead. Both calibrations, the store without the wait with and without the queue, fed it in 50,688 of 50,688.
- **T698** (32 CTAs, 73,728 checks per mode, 0 timed-out CTAs).
  - Mode 0 (detector): stale in 73,282 of 73,728 true peeks.
  - Mode 1 (question): 0 stale in 66,622 true peeks.
  - Mode 2 (compiled control): 0 stale in 66,632.
  - As on the B300. The SASS keeps mode 1's flag free of any wait on the peek, and mode 2's `CCTL.IVALL` waits on it.

## Job 23681295, batch 49: T699 and T702

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23681295 (`job-hopper49-i.sh`, `run49.sh`) ran on November 9 at 09:37:30–09:37:37 CST. Built with nvcc 13.2 `-O3` for sm_90a, with empty build logs (`build49/`): `../b300-2026-11-03/T699/test.cu` (md5 75983b33) and `../b300-2026-11-03/T702/test.cu`. Each ran in one process under a 60 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out49/out49-90a-i/`, SASS `sass49/`). Consolidated in `../b300-2026-11-03/R82/`.

**Results.**
- **T699** (528 checker CTAs, 1,000 epochs per mode). Each mode read 0 stale of 2,162,688,000 `.nc` reads: the waited bulk store, the bulk store whose thread exits after its commit, and the unwaited bulk add-reduction. The same-launch calibration was stale in 4,096,000 of 4,096,000.
- **T702** (148 CTAs, 606,208 trials per launch, 0 bail-outs). BOTH was 0 in every arm. The calibration also gave 0: A's peek was true in only 189–249 trials per launch, though B saw the calibration's arrive early in about 85,000 of them. The SASS keeps both arms' arrives after the branch on the peek, as on the B300.

## Job 23682534, batch 50: T705

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23682534 (`job-hopper50-i.sh`, `run50.sh`) ran on November 9 at 10:05:59–10:06:05 CST. Built with nvcc 13.2 `-O3` for sm_90a, with an empty build log (`build50/`): `../b300-2026-11-03/T705/test.cu` (md5 94acae9b). It ran in one process under a 60 s kill with sanity kernels around it (`SANITY OK`, `rc=0`; `out50/out50-90a-i/`, SASS `sass50/`). Consolidated in `../b300-2026-11-03/R83/`.

**Results.** 132 CTAs × 2^17 trials × 32 lanes = 553,648,128 reads per launch, three launches per mode.
- Mode 0 (waiter's acquiring wait, a named barrier behind its exit, the peer's plain `ld.shared`): waiter 0 and peer 0 stale in every launch.
- Mode 1 (the peer reads after a pre-wait flag; calibration): the peer was stale in 553,648,128 of 553,648,128 in every launch.

As on the B300.

## Job 23682863, batch 51: T706, T707 and T708

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23682863 (`job-hopper51-i.sh`, `run51.sh`) ran on November 9 at 10:57:15–10:57:26 CST. Built with nvcc 13.2 `-O3` for sm_90a, with empty build logs (`build51/`): `../b300-2026-11-03/T706/test.cu` (md5 6052aec4), `../b300-2026-11-03/T707/test.cu` and `../b300-2026-11-03/T708/test.cu`. Each ran in one process under a 60 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out51/out51-90a-i/`, SASS `sass51/`). Consolidated in `../b300-2026-11-03/R84/`.

**Results.**
- **T706** (132 CTAs × 2^17 trials × 32 lanes = 553,648,128 reads per launch, three launches per mode). Mode 0 (a default `mbarrier.arrive` publishing thread-stored words, the waiter's acquiring loop, `bar.sync 1, 64` behind its exit, the peer's plain `ld.shared`): waiter 0 and peer 0 stale in every launch. Mode 1 (the peer reads after a pre-wait flag; calibration): the peer was stale in 256, 412 and 404 reads per launch. The calibration fires, but rarely, against 35–81% of reads on the B300. As on the B300, the producer's arrive is a bare `SYNCS.ARRIVE.TRANS64.A1T0` and the kernel has no `MEMBAR`.
- **T707** (132 CTAs × 1,024 trials × 256 words × 32 launches = 1,107,296,256 words per mode and work level). Modes 0–2 (the acquiring loop then `bar.sync`, a relaxed loop then `bar.sync`, the acquiring loop then `bar.arrive`) read 0 stale at work 0 and 2,048. The calibrations read stale in 987.3–997.1 M words: mode 3 (discarded peek) 996,044,848 and 987,343,408, and mode 4 (no wait) 997,119,112 and 987,472,912. `other` and `broken_ctas` were 0.
- **T708** (16 two-CTA clusters, 6,488,064 words per mode; 0 prime errors; 64-bit `mapa` base). The relay before the copy's issue left 73,792 stale, and the relay after issue but before completion 73,680. After completion, both the relaxed `.cta` relay and the cluster relay left 0. The in-flight calibration fired, so this is as weak as on the B300.

As on the B300.

## Job 23683764, batch 52: T709, T714 and T715

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23683764 (`job-hopper52-i.sh`, `run52.sh`) ran on November 9 at 11:48:48–11:48:58 CST. Built with nvcc 13.2 `-O3` for sm_90a, with empty build logs (`build52/`): `../b300-2026-11-03/T709/test.cu` (md5 ff9052c7), `../b300-2026-11-03/T714/test.cu` and `../b300-2026-11-03/T715/test.cu`. Each ran in one process under a 60 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out52/out52-90a-i/`, SASS `sass52/`). Consolidated in `../b300-2026-11-03/R87/`.

**Results.**
- **T709** (132 CTAs × 256 trials, two launches per row: 67,584 trials per row and lever). Every row except the calibration was 0 true: the release-flag question, the relaxed flag, and the relaxed rows delayed by 1,024, 8,192 and 16,384 cycles (measured query-to-store up to 21,765 cycles under the flood). The calibration (mode 0) was true in 67,584 of 67,584 at lever 0 and 67,575 at lever 1. As on the B300, no row opened the window. The SASS keeps the query's `SYNCS.PHASECHK.TRANS64` before the flag's `STS` (behind `MEMBAR.ALL.CTA` in mode 1), and the `SEL` after it.
- **T714** (528 checker CTAs, 64 epochs: 138,412,032 `.nc` reads per mode). The waited bulk store, the unwaited bulk store and the unwaited bulk add-reduction, each behind 128 KiB of queued bulk stores, read 0 stale. The same-launch calibration was stale in 262,144 of 262,144.
- **T715** (four one-CTA launches). Every row (96 × 80 and 128 × 144; origins (0, 0) and (64, 32)) had 0 tile mismatches and 0 store mismatches.

As on the B300.

## Job 23684369, batch 53: T718, T719, T720 and T721

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23684369 (`job-hopper53-i.sh`, `run53.sh`) ran on November 9 at 13:04:04–13:04:18 CST. Built with nvcc 13.2 `-O3` for sm_90a, with empty build logs (`build53/`): `../b300-2026-11-03/T718/test.cu` (md5 0e660cf7), `T719`, `T720` and `T721`. Each ran in one process under a 60 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out53/out53-90a-i/`, SASS `sass53/`). Consolidated in `../b300-2026-11-03/R88/`.

**Results.**
- **T718** (132 SMs; 24 launches per row; no missing records, no overrun). Two-CTA clusters (capacity 66) reached a maximum overlap of 66 with followers holding, and 120 with followers exiting early (24 of 24 launches over capacity). Four-CTA clusters (capacity 30) reached 30 and 100.
  - In the recorded early-exit maps (`T718-mapan.txt`), new clusters were placed on a still-held cluster's freed follower SM 421 times (two-CTA) and 469 times (four-CTA), never on its rank-0 SM.
  - Unlike the B300, two-CTA clusters here are not tied to SM pairs: their members sit 1–109 SMs apart.
- **T719** (66 CTA pairs, 4,096 trials, three repetitions). The question and the baseline had 0 early stores of 262,144 per repetition. The calibration was early in 262,142–262,144.
- **T720** (132 CTAs; 211,200,000 lane-trials per row and launch).
  - R1 (relaxed `test_wait`, `fence.sc.cta`, load): 0 stale of 110.3–110.4 M true answers per launch.
  - R3 (acquiring): 0.
  - R2 (relaxed loop): 0.
  - R0 (calibration): 877,600–902,720 stale per launch. ptxas here hoists R0's load above its query, which strengthens the calibration.
  - R1's and R3's loads wait on the `MEMBAR.SC.CTA`, not on the query.
- **T721** (132 CTAs × 64 barriers, three repetitions). The question was never true (0 of 8,448 per launch, with and without flood). The setup check was true in every trial.

As on the B300, except T718's placement profile: two-CTA clusters gain from early exit here.

## Job 23686107, batch 54: T722 and its `test-b`

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23686107 (`job-hopper54-i.sh`, `run54.sh`) ran on November 9 at 13:37:18–13:37:41 CST. Built with nvcc 13.2 `-O3` for sm_90a, with empty build logs (`build54/`): `../b300-2026-11-03/T722/test.cu` (md5 c3601147) and its `test-b.cu` (staged as `T722b`, md5 ef5f2f6a). Each ran in one process with sanity kernels around it, `test` under a 60 s kill and `test-b` under 120 s (all `SANITY OK`, `rc=0`; `out54/out54-90a-i/`, SASS `sass54/`). Consolidated in `../b300-2026-11-03/R89/`.

**Results** (132 CTAs, 10,560,000 tiles per row; timeouts and `other-bad` 0).
- **Row 4 (lane relay, the question):** 0 tiles with refill data, with and without the flood, in both binaries.
- **Calibrations.** Row 3 (arrive only) had refill data in 10,559,472, and row 2 (early read) in 10,559,472. Row 5 (consumer's proxy fence) had 0.
- **`test-b`.**
  - The relay's latency was 1,532 cycles mean without flood and 1,621 with it. In row 5 it was 537–548.
  - Row 6 (row 3 with a producer delay D) had refill data in practically every tile at D = 128–1,024 (1,024 with flood: 10,431,147), and in none at D = 2,048 and 4,096.

As on the B300: the relay's latency closes the window, so no order is separated.

## Job 23686699, batch 55: T723's `test-b`

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23686699 (`job-hopper55-i.sh`, `run55.sh`) ran on November 9 at 13:41:10–13:41:21 CST. Built with nvcc 13.2 `-O3` for sm_90a, with an empty build log (`build55/`): `../b300-2026-11-03/T723/test-b.cu` (staged as `T723b`, md5 23fb14a9; the proposal's `test.cu` does not compile). It ran in one process under a 60 s kill with sanity kernels around it (`SANITY OK`, `rc=0`; `out55/out55-90a-i/`, SASS `sass55/`). Consolidated in `../b300-2026-11-03/R90/`.

**Results** (132 CTAs, 10,560,000 tiles per row; timeouts and `other-bad` 0).
- **Row 7 (anchored lane relay, the question) and row 8 (the relay without the fence):** 0 tiles with refill data, with and without the flood. Relay latency from lane 0's wait exit: row 7 1,526 / 1,620 cycles mean, row 8 1,459 / 855.
- **Calibrations.** Row 3 (arrive only) 10,559,472 with and without the flood; row 6 at D = 256 10,559,472, at D = 1,024 10,559,472 / 10,431,982.

## Job 23687075, batch 56: T723's `test-c`

**Machine and run.** As batch 55; job 23687075 (`job-hopper56-i.sh`, `run56.sh`), 13:50:58–13:51:11 CST. `../b300-2026-11-03/T723/test-c.cu` (staged as `T723c`, md5 8a26693b), empty build log (`build56/`), one process, 60 s kill, `SANITY OK`, `rc=0` (`out56/`, `sass56/`). Consolidated in `../b300-2026-11-03/R91/`.

**Results** (10,560,000 tiles per row; no flood / flood).
- **Rows 7, 8 and 9 (relaxed lane relay, no `MEMBAR`):** 0 / 0 each.
- **Row 10 (wait, `fence.acq_rel.cta`, issue; no relay):** 10,559,472 / 10,559,472.
- **Row 6:** D = 1,024 10,559,472 / 10,431,770; D = 1,536, 1,792 and 2,048 0.
- **Latency from lane 0's wait exit.** Row 7 1,554 / 1,607 cycles mean; row 8 1,603 / 1,681; row 9 529 / 545, practically every tile under 1,024; row 10's fence path 570 / 517.

## Job 23687450, batch 57: T724 and T723's `test-d`

**Machine and run.** As batch 55; job 23687450 (`job-hopper57-i.sh`, `run57.sh`), 13:58:42–13:58:58 CST. `../b300-2026-11-03/T724/test.cu` (md5 d75b011a) and `../b300-2026-11-03/T723/test-d.cu` (staged as `T723d`, md5 f47a5f41), empty build logs (`build57/`), one process each, 60 s kills, `SANITY OK`, `rc=0` (`out57/`, `sass57/`). Consolidated in `../b300-2026-11-03/R92/`.

**Results.**
- **T724** (66 clusters, 5,280,000 trials per mode): 0 misses in every mode, the calibration C3 included, so the run cannot see a late arrive.
- **T723 `test-d`** (10,560,000 tiles per row; no flood / flood): rows 11 and 12 (anchored and relaxed relays from a separate issuer warp) and rows 7 and 9 had 0 / 0; row 10 had 10,559,472 / 10,559,472. From the consumer's arrive to the issue: row 6 at D = 1,024 took 1,278 / 1,257 cycles mean (10,559,321 / 10,342,043 tiles with refill data), at 1,280 1,514 / 1,500 (5,659,408 / 145,139), at 1,536 1,788 / 1,788 (0 / 0); row 10 746 / 694; the relays 1,815–2,587, every tile at or above 1,536.

## Job 23687646, batch 58: T723's `test-e`

**Machine and run.** As batch 55; job 23687646 (`job-hopper58-i.sh`, `run58.sh`), 14:02:54–14:03:08 CST. `../b300-2026-11-03/T723/test-e.cu` (staged as `T723e`, md5 7b2c13c0), empty build log (`build58/`), one process, 60 s kill, `SANITY OK`, `rc=0` (`out58/`, `sass58/`). Consolidated in `../b300-2026-11-03/R93/`.

**Results** (no flood / flood). Rows 13 and 14 (anchored and relaxed relays through a global flag, from a separate issuer warp) and row 11 had 0 / 0; row 10 10,559,472 / 10,559,472. From the consumer's arrive to the issue: row 13 2,042 / 1,911 cycles mean, row 14 1,872 / 1,836, row 11 2,193 / 2,018, every relay tile at or above 1,536; row 6 as in batch 57 (D = 1,024: 10,559,340 / 10,350,416; 1,280: 5,654,275 / 149,887; 1,536: 0 / 0).

## Job 23687818, batch 59: T724's `test-b`

**Machine and run.** As batch 55; job 23687818 (`job-hopper59-i.sh`, `run59.sh`), 14:05:35–14:05:41 CST. `../b300-2026-11-03/T724/test-b.cu` (staged as `T724b`, md5 9f2fc5df), empty build log (`build59/`), one process, 60 s kill, `SANITY OK`, `rc=0` (`out59/`, `sass59/`). Consolidated in `../b300-2026-11-03/R94/`.

**Results** (5,280,000 trials per mode). Q0–Q5 and C3 0 misses; C6 and C7 (relaxed arrive, then relaxed flag, no release; C7 behind 16 remote stores) 0; C8 (release flag, spin 128, arrive) 2,944,796; C9 (spin 512) and C10 (spin 2,048) 5,280,000. The reader sees an arrive that lands about 128 cycles late, and with no release the arrive still never fell behind the flag.

## Job 23688561, batch 60: T601 and T605

**Machine and run.** As batch 55; job 23688561 (`job-hopper60-i.sh`, `run60.sh`), November 9, 14:34:25–14:34:33 CST. `../b300-2026-11-03/T601/test.cu` (md5 8f644b41) and `../b300-2026-11-03/T605/test.cu` (md5 f5443fb6), unchanged, empty build logs (`build60/`), one process each under a 60 s kill, `SANITY OK`, `rc=0` (`out60/`, `sass60/`). Consolidated in `../b300-2026-11-03/R95/`.

**Results.**
- **T601** (132 SMs, 1 resident CTA per SM, 200 launches of 4,224 CTAs): mode 0 (copies pending at exit) 0 foreign and 0 other words; mode 1 (waited) 0 / 0. Copy latency min 2,176, p10 2,676, median 3,768 cycles. Of 818,400 same-SM successor pairs, the earliest started 2,350 cycles after its predecessor's issue; 0 under the latency minimum, 294,111 under its p10, 603,015 under its median.
- **T605** (29,600 CTAs per launch, 10 launches per variant and delay): 0 foreign words in all four rows (4,850,848,000 words each).

## Job 23688656, batch 61: T601's `test-b`

**Machine and run.** As batch 55; job 23688656 (`job-hopper61-i.sh`, `run61.sh`), 14:37:05–14:37:12 CST. `../b300-2026-11-03/T601/test-b.cu` (staged as `T601b`, md5 c4d4c216), empty build log (`build61/`), one process, 60 s kill, `SANITY OK`, `rc=0` (`out61/`, `sass61/`). Consolidated in `../b300-2026-11-03/R96/`.

**Results.** Foreign words 0 in every mode. Same-SM successor gaps (818,400 pairs per mode): with no copies (mode 2) min 294, p10 314, median 360, p90 399 cycles; with ten copies pending (mode 0) min 2,353, p10 2,481, median 2,878, p90 4,993. The copy latency's minimum was 2,176. A successor is admitted only after its predecessor's pending copies land.

## Job 23689471, batch 62: T726, T727, T728 and T729

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23689471 (`job-hopper62-i.sh`, `run62.sh`) ran on November 9 at 16:05:56–16:06:12 CST. Built with nvcc 13.2 `-O3` for sm_90a: `../b300-2026-11-03/T726/test.cu` (md5 ad8ab8c8), `T727/test.cu` (205f6243; an unused-variable warning), `T728/test.cu` and `T729/test.cu`, unchanged (`build62/`). One process each under a 120 s kill with sanity kernels around it (`SANITY OK`, `rc=0`; `out62/out62-90a-i/`, SASS `sass62/`). Consolidated in `../b300-2026-11-03/R97/`.

**Results.**
- **T727** (264 CTAs, 1,351,680,000 words per line): V0 (no fence) 99.17–99.18% stale; V1 (issuer fence after the wait loop's exit branch) 0; **V2 (the fence between the acquiring query and the exit branch) 5.01%**; V3 15.77–15.78%; V4 (writer fence) 0; V5 (`fence.sc.cta`) 83.91–83.92%; V6 0.87%. In SASS, V2's fence does not wait on the query, as on the B300.
- **T728** (17,301,504 trials per line): mode 0 never complete, mode 1 always, mode 2 always code 2, modes 3–5 never; identical to the B300.
- **T729**: 0 dead and 0 corrupt in every row, the calibration included. Every row's code waits on the inval here, row 0 included, so no row is hardware-decided.
- **T726** (2,162,688 trials per line): Q0 100% early, Q1–Q5 0, both stress modes; every copy in Q1–Q5 waits on the probe in SASS.

## Job 23689940, batch 63: T730 and T727's `test-b`

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23689940 (`job-hopper63-i.sh`, `run63.sh`) ran on November 9 at 16:31:04–16:31:18 CST. Built with nvcc 13.2 `-O3` for sm_90a: `../b300-2026-11-03/T730/test.cu` (md5 cf6163c3, unchanged) and `../b300-2026-11-03/T727/test-b.cu` (staged as `T727b`, md5 b69ff0c3) (`build63/`). One process each under a 120 s kill with sanity kernels around it (`SANITY OK`, `rc=0`; `out63/out63-90a-i/`, SASS `sass63/`). Consolidated in `../b300-2026-11-03/R98/`.

**Results.**
- **T727 `test-b`** (1,351,680,000 words per line): V7 (the issuer fence between the acquiring query and the exit branch, predicated on the answer) 0 stale in both repetitions, while V2 (the same fence unpredicated) gave 4.96–4.97% in the same process; V1 and V4 0; V0 99.17–99.18%. In SASS, V7's fence sits behind a branch that waits on the query, and V2's waits on nothing.
- **T730** (168,960,000 lane-trials per row): R0–R4 0 stale; R5 (store-and-release producer) 0.71%. A bulk-filled phase opened no window.

## Job 23692519, batch 64: T731, T733 and T732

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23692519 (`job-hopper64-i.sh`, `run64.sh`) ran on November 9 at 19:37:20–19:37:36 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build logs (`build64/`): `../b300-2026-11-03/T731/test.cu` (md5 ad28f8ca), `T733/test.cu` and `T732/test.cu`, unchanged. One process each under a 120 s kill with sanity kernels around it (`SANITY OK`, `rc=0`; `out64/out64-90a-i/`, SASS `sass64/`). The job's GPU was its own, so T732's timing is on an otherwise idle H200. Consolidated in `../b300-2026-11-03/R99/`.

**Results.**
- **T731** (66 clusters, 6,600,000 trials per variant): V0 (no acquiring query) 6,599,934 stale; V1–V4 0. Each acquiring query is compiled with `CCTL.IVALL`, the dead one included.
- **T733** (with the flood): no fence 104,943 stale of 857,270 true answers; `fence.sc.cta` 0 of 627,676; `.cluster` 0 of 514,655; `.gpu` 0 of 514,841; `.sys` 0 of 523,420; 512-cycle spin 60 of 855,137; 4,096-cycle spin 0 of 1,300,663.
- **T732** (price of the coherent-load edit): CO/NC median ratios 0.9992–1.0002 in all six configurations, every 90% interval within 0.9987–1.0007 and overlapping its null interval; both arms correct.

## Job 23693184, batch 65: T734 and its `test-c`

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23693184 (`job-hopper65-i.sh`, `run65.sh`) ran on November 9 at 20:23:25–20:23:49 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build logs (`build65/`): `../b300-2026-11-03/T734/test.cu` (md5 fb8b2866, unchanged) and its `test-c.cu` (staged as `T734c`, md5 684d0237). `test` ran, then `test-c` once per mode (2, 1, 0) and delay (0, 256, 2,048), each in its own process under a 90 s kill with sanity kernels around it (all `SANITY OK`; `out65/out65-90a-i/`, SASS `sass65/`). Consolidated in `../b300-2026-11-03/R100/`.

**Results.**
- **`test`:** its first row (mode 1, delay 0) completed 32 launches clean (0 changed scan words, 7,968 same-SM successor windows); the next row faulted (CUDA error 719, unspecified launch failure).
- **`test-c`:** mode 0 (destination exits with stores pending) faulted at the first launch at every delay. Modes 1 and 2 completed 32 launches at every delay with 0 changed scan words, 0 pending, 0 timeouts and 7,968 same-SM successor windows each.

## Job 23697984, batch 66: T740, T741 and T742

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23697984 (`job-hopper66-i.sh`, `run66.sh`) ran on November 9 at 22:31:56–22:32:34 CST. Built with nvcc 13.2 `-O3` for sm_90a (`build66/`): `../b300-2026-11-03/T740/test.cu` (md5 6905265b, empty log), `T741/test.cu` (md5 13adb487, warning #177 only) and `T742/test.cu` (md5 b6d021fb, warnings #550 only), all unchanged. T740 and T741 ran in two processes each under a 120 s kill, T742 in one under a 180 s kill, with sanity kernels around each (all `SANITY OK`, `rc=0`; `out66/out66-90a-i/`, SASS `sass66/`). Consolidated in `../b300-2026-11-03/R101/`.

**Results.**
- **T740:** 66 clusters, relays SYNC, TX and CPA. CHAIN and CHAIN_RLX read 0 stale through every relay on both routes (2.1–2.6 M epochs per row and process); BARE 75.37–99.99% stale; LATE 100%; DIRECT 0; no aborted cluster. As on the B300, the producer's `.release.cluster` drain decides it, not the chain.
- **T741:** WAIT and EARLY, `.cg` and `.ca`, 0 overwrites of 262,144 words in every launch: the calibration never fired.
- **T742:** load buffering fired 123,265 times in 3,168,000; V_SELF, V_SELF_RLX and the dependent control 0. The 13.2 SASS predicates the self-store ahead of the `wr` store, as on the other machines.

## Job 23698671, batch 67: T744 and T745

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23698671 (`job-hopper67-i.sh`, `run67.sh`) ran on November 9 at 22:32:58–22:33:48 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build logs (`build67/`): `../b300-2026-11-03/T744/test.cu` (md5 a8bd5bac) and `T745/test.cu` (md5 cb9c143e), both unchanged. T744 ran in two processes, T745 in one, each under a 120 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out67/out67-90a-i/`, SASS `sass67/`). Consolidated in `../b300-2026-11-03/R102/`.

**Results.**
- **T744:** V0 (nothing between), V1 (`st.global` between) and V2 (`st.shared` between) read stale in 540,672 of 540,672 trials in every launch; V3 (relaxed arrive between) and V4 (`fence.acquire.cta`) 0. The 13.2 SASS hoists the `LDS` above the first `TRYWAIT` in V0–V2 and keeps it after the arrive in V3, as on the B300.
- **T745:** 15 eight-CTA clusters per launch, every cluster on 8 distinct SMs. Controls: `CTL_skip` 330 of 330, `CTL_dup` 600 of 600 (`needed_n_minus_1` 600). Main modes: `A_cta_default` 71.2 M rounds, `B_mixed_scopes` 66.0 M, `C_mixed_tx` 63.1 M (5.4×10^11 bytes), 2.05×10^11 participant updates in all, with 0 stuck, early or drifted phases, 0 slow or late rounds; `verdict=HW0`.

## Job 23698873, batch 68: T747's `test-b` and T748

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23698873 (`job-hopper68-i.sh`, `run68.sh`) ran on November 9 at 22:45:07–22:45:10 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build logs (`build68/`): T747's `test-b.cu` (staged as `T747b`, md5 4ac6291b; the proposal with CUDA 13's clock-rate attribute, since `cudaDeviceProp::clockRate` no longer exists) and `../b300-2026-11-03/T748/test.cu` (md5 b076afa1, unchanged). One process each under a 120 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out68/out68-90a-i/`, SASS `sass68/`). Consolidated in `../b300-2026-11-03/R103/`.

**Results.**
- **T747:** 792 CTAs, 660 same-SM successor pairs per row. Exiting with tensor-store source reads pending (mode 0) gave 0 bad words to device and to mapped host in all three repetitions; the live-overwrite calibration fired at every delay to mapped host (21.6–22.7 M marker words per launch, 198,000 cycles included) and at 0 and 2,048 cycles to device. After mode 0 the successor entered the SM 9,460–9,740 cycles (device) or 0.97–0.98 M cycles (mapped host) after the predecessor's issue, as after mode 1's explicit read wait, against 354–362 cycles with no copies.
- **T748:** 0 regressions in all 7 modes (131,072 pairs each), with 166–316 forward windows per mode.

## Job 23699025, batch 69: T749 and T750

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23699025 (`job-hopper69-i.sh`, `run69.sh`) ran on November 9 at 22:52:55–22:53:05 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build logs (`build69/`): `../b300-2026-11-03/T749/test.cu` (md5 da55e83d) and `T750/test.cu` (md5 49d06996), both unchanged. One process each under a 120 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out69/out69-90a-i/`, SASS `sass69/`). Consolidated in `../b300-2026-11-03/R104/`.

**Results** (66 two-CTA clusters; 0 timeouts, 0 clusters on one SM).
- **T749:** late words, lane 0 / other lanes: own-lane copy 15.4% / 15.4%; `bar.sync` junction (question) 26.8% / 26.8%; issuer cluster fence 0; reader cluster fence 0; 600-cycle spin 9.4% / 9.4%; copy-first detector 99.9%.
- **T750:** own-lane copy 15.4%; junction 13.6%; issuer fence 0 (fence 3,452–3,580 cycles); spins 2,000 / 8,000 / 32,000 cycles 0.41% / 0 / 0; reader fence 0.

## Job 23699423, batch 70: T751

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23699423 (`job-hopper70-i.sh`, `run70.sh`) ran on November 9 at 23:00:43–23:00:46 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build70/`): `../b300-2026-11-03/T751/test.cu` (md5 c6781fbd, unchanged). Two processes, each under a 120 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out70/out70-90a-i/`, SASS `sass70/`). The job's GPU was its own (0 MiB used at the start of each process). Consolidated in `../b300-2026-11-03/R105/`.

**Results** (event-timed whole launches, 21 measured rotations per variant, every word checked: `bad=0` in all 168 launches).
- **One wave (132 CTAs):** without the final `wait_group.read 0` min / p10 / median 13.38–13.57 / 13.54–13.60 / 13.79–13.86 µs; with it 13.57 / 13.70 / 13.79–13.82 µs. The differences (at most 0.2 µs) are at the event timer's resolution, so no percentage bound is drawn.
- **Six waves (792 CTAs):** without 53.41–53.47 / 53.47–53.63 / 54.02–54.08 µs; with 53.02–53.31 / 53.50–53.63 / 54.05–54.21 µs; drained/base ratios 0.993–1.003 (min, p10, median).

## Job 23699814, batch 71: T752 and its `test-b`

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23699814 (`job-hopper71-i.sh`, `run71.sh`) ran on November 9 at 23:23:47–23:24:05 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build logs (`build71/`): `../b300-2026-11-03/T752/test.cu` (md5 ca675bb5, unchanged) and its `test-b.cu` (staged as `T752b`, md5 92e9631c: spin arms of 2,000 and 8,000 cycles). Two processes each under a 120 s kill with sanity kernels around them (all `SANITY OK`, `rc=0`; `out71/out71-90a-i/`, SASS `sass71/`). Consolidated in `../b300-2026-11-03/R106/`.

**Results** (lane-0 late words; 0 timeouts, 0 clusters on one SM, 0 late words in closed trials). Own-lane copy 15.0%; junction 37.0–38.5%; issuer fence 0 (fence 4,259–4,437 cycles, 81–84% of trials open); reader fence 0; spin 2,000 17.5%; spin 8,000 0 (13% open).

## Job 23700362, batch 72: T752's `test-c`

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23700362 (`job-hopper72-i.sh`, `run72.sh`) ran on November 9 at 23:26:06–23:26:23 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build72/`): T752's `test-c.cu` (staged as `T752c`, md5 981db423: spins of 3,000, 4,400 and 5,500 cycles). Three processes under a 120 s kill with sanity kernels around them (all `SANITY OK`, `rc=0`; `out72/out72-90a-i/`, SASS `sass72/`). Consolidated in `../b300-2026-11-03/R106/`.

**Results** (lane-0 late words of 126.72 M per process). Issuer fence (4,581–4,937 cycles): 0 in all three. Spin 3,000: 7.34–7.48%. Spin 4,400: 0.14–0.24% (177,041–302,990). Spin 5,500: 0.0048–0.0065% (6,028–8,290). Own-lane copy 15.0%; junction 36.9–37.0%; reader fence 0. A spin longer than the fence still lets loads through; the fence does not.

## Job 23700761, batch 73: T755

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23700761 (`job-hopper73-i.sh`, `run73.sh`) ran on November 9 at 23:37:33–23:37:35 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build73/`): `../b300-2026-11-03/T755/test.cu` (md5 79986ea0, unchanged). Two processes, each under a 120 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out73/out73-90a-i/`, SASS `sass73/`). The job's GPU was its own. Consolidated in `../b300-2026-11-03/R107/`.

**Results** (786,432 pairs per mode per process). Regressions: 0 in every mode of both processes. Windows (phase completed between the queries): token test → parity test 889, 854; parity test → token test 867, 852; parity test → token `try_wait` 862, 873. In SASS both `SYNCS.PHASECHK.TRANS64` queries issue back to back, and both predicates are materialized after the second.

## Job 23701350, batch 74: T758

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23701350 (`job-hopper74-i.sh`, `run74.sh`) ran on November 9 at 23:56:58–23:57:01 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build74/`): `../b300-2026-11-03/T758/test.cu` (md5 370a934c, unchanged). Two processes, each under a 120 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out74/out74-90a-i/`, SASS `sass74/`). The job's GPU was its own. Consolidated in `../b300-2026-11-03/R108/`.

**Results** (8,192 trials per mode per process; 0 timeouts). The parity-1 question after a consumed parity-0 success answered true 0 times. The parity-0 detector answered true 8,192 times, and every trial sampled phase 0 incomplete first. In SASS the question is a distinct, retained `SYNCS.PHASECHK.TRANS64` with phase register `1 << 31`, on the success path.

## Job 23701726, batch 75: T760

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23701726 (`job-hopper75-i.sh`, `run75.sh`) ran on November 10 at 00:17:58–00:18:01 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build75/`): `../b300-2026-11-03/T760/test.cu` (md5 c4d28dd9, unchanged). Two processes, each under a 120 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`, `DONE`; `out75/out75-90a-i/`, SASS `sass75/`). The job's GPU was its own. Consolidated in `../b300-2026-11-03/R109/`.

**Results** (792-CTA grids of two-CTA clusters, 66 active clusters, three repetitions per row).
- **Hazard rows:** `foreign` = 0 in every mode 0 and mode 4 launch, unswizzled and 128B-swizzled. Mode 2 at about 100 µs to mapped host marked 19.3–19.7 M words; mode 6 counted 19.3–19.7 M foreign words. 0 `zero` and 0 `misplaced` everywhere.
- **Successor-gap medians:** device mode 0 9,164–9,716, mode 1 9,444–9,608, mode 3 456–471 cycles; mapped host mode 0 774–796 k, mode 1 779–806 k.
- **Follower SMs (`pred_rank1`), modes 4 and 5:** medians 777–788 k and 759–806 k; minima 63–193 k while rank 0 held for 396,000 cycles.

## Job 23702277, batch 76: T764

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23702277 (`job-hopper76-i.sh`, `run76.sh`) ran on November 10 at 00:46:49–00:46:54 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build76/`): `../b300-2026-11-03/T764/test.cu` (md5 c9676c89, unchanged). Two processes, each under a 120 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out76/out76-90a-i/`, SASS `sass76/`). The job's GPU was its own. Consolidated in `../b300-2026-11-03/R110/`.

**Results** (12,672 trials per variant per repetition; identical in both processes and repetitions).
- **V4 (writer in another warp):** opened, fair in all, rescued 0, up to 236 zero reads.
- **V0 (same-warp spinner first in source):** opened in all, freed by the sibling lane's value in all, rescued 0, at most 1 zero read.
- **Unopened variants:** V1, V2 (mbarrier) and V3 (31 spinners) never opened, because the writer's path ran first.
- **SASS:** every spin loop carries `YIELD`.

## Job 23702371, batch 77: T766

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23702371 (`job-hopper77-i.sh`, `run77.sh`) ran on November 10 at 00:51:30–00:51:32 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build77/`): `../b300-2026-11-03/T766/test.cu` (md5 422ae732, unchanged). Two processes, each under a 120 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out77/out77-90a-i/`, SASS `sass77/`). The job's GPU was its own. Consolidated in `../b300-2026-11-03/R111/`.

**Results** (stale loads of 2,560,000 trials per mode, identical in both processes).
- **Every mode was 0:** copy relay (mean 1,090 cycles to read), fenced copy relay (1,532), spin of 0–2,048 cycles (1,249) and relaxed-arrive relay (824).
- **Reading:** inconclusive. The spin calibration never opened a window.

## Job 23702503, batch 79: T768

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23702503 (`job-hopper79-i.sh`, `run79.sh`) ran on November 10 at 00:58:12–00:58:15 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build79/`): `../b300-2026-11-03/T768/test.cu` (md5 84fe589e, unchanged). Two processes, each under a 60 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`, `DONE`; `out79/out79-90a-i/`, SASS `sass79/`). The job's GPU was its own. Consolidated in `../b300-2026-11-03/R112/`.

**Results** (132 SMs, 128 registers per thread, two CTAs per SM; identical in both processes).
- **Cross-CTA early service:** `cross_all` = 0 in both the 200 µs and 600 µs windows.
- **Controls:** positive (own-CTA donor) 132 of 132 and negative 132 of 132, with every row valid. Register credit from `setmaxnreg` stayed within the CTA.

## Jobs 23702477 and 23702539, batches 78 and 80: T767

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05, nvcc 13.2 `-O3` for sm_90a, empty build logs (`build78/`, `build80/`).
- **Batch 78** (job 23702477, `run78.sh`, November 10, 00:56:11–00:56:20 CST) ran `../b300-2026-11-03/T767/test.cu` (md5 cc9eeb41) and its `test-c.cu` (staged as `T767c`, md5 e2f9e0d2), two processes each. Every process stopped at mode 0 with `an illegal instruction was encountered`: the `shared::cta` to `shared::cluster` bulk copy runs in a launch with no cluster.
- **Batch 80** (job 23702539, `run80.sh`, 01:00:36–01:00:39 CST) ran `test-d.cu` (staged as `T767d`, md5 43261487; one-CTA clusters), two processes, all `SANITY OK` and `rc=0` (`out80/out80-90a-i/`, SASS `sass80/`). A first submission of batch 80 (job 23702527) ran an empty script by my error and executed nothing.
- The jobs' GPU was their own. Consolidated in `../b300-2026-11-03/R113/`.

**Results (`test-d`)** (stale of 2,560,000 trials per mode, both processes).
- **All relayed modes were 0:** copy relay (reads at 1,024–2,047 cycles), fenced copy relay, and the flag calibration (relaxed message passing, reads at 2,048–3,071).
- **Spin calibration:** about 100% stale at 0–1,024 cycles and 0 from 2,048. It is inconclusive: the flag calibration never opened a window.

## Jobs 23702624 and 23702699, batch 81: T770 and T771

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05, nvcc 13.2 `-O3` for sm_90a (`build81/`): `../b300-2026-11-03/T770/test.cu` (md5 d31de720; build log holds only warning #550) and `T771/test.cu` (md5 2ce7a6d3; empty log). Each ran in two processes under 120 s kills with sanity kernels around them (all `SANITY OK`, `rc=0`; `out81/out81-90a-i/`, SASS `sass81/`). The jobs' GPU was their own. Consolidated in `../b300-2026-11-03/R114/`.
- **Job 23702624** (`run81.sh` as first written, November 10, 01:06:33–01:06:35 CST) ran T770 twice.
- **Job 23702699.** I then cancelled what I took for a pending job, extended `run81.sh` to T771 and T769, and resubmitted it as job 23702699. It started at 01:06:50 and wrote into the same folder: T770 twice (01:06:54–01:06:55, overwriting job 23702624's outputs) and T771 twice (01:06:56–01:06:57). I cancelled it at 01:07:04 during T769, whose partial output is discarded; T769 ran cleanly as batch 82.
- **The filed T770 and T771 outputs are job 23702699's.** `progress.txt` records both jobs.

**Results.**
- **T770:** every same-warp ping-pong (P0, P1 and the mbarrier P2) completed all 256 rounds in all 4,224 trials per variant per repetition, with no abort (896, 893 and 298 cycles per round). The two-warp calibration completed too (529).
- **T771:** regression 0 of 131,072 pairs in every one of 14 rows; window01 107–150 per row.

## Job 23702928, batch 82: T772 and T769

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23702928 (`job-hopper82-i.sh`, `run82.sh`) ran on November 10 at 01:24:10–01:25:01 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build logs (`build82/`): `../b300-2026-11-03/T772/test.cu` (md5 e4332b0a) and `T769/test.cu` (md5 c156f249). Two processes each under 120 s kills with sanity kernels around them (all `SANITY OK`, `rc=0`; `out82/out82-90a-i/`, SASS `sass82/`). The job's GPU was its own. A first batch-82 submission (job 23702719), still pending, was cancelled to add T772 and never ran. Consolidated in `../b300-2026-11-03/R115/`.

**Results.**
- **T772:** on all 4,096 fresh words per row, parity 0 answered false and parity 1 true with no arrival (counts 1, 2, 32) and after one of two arrivals; completed barriers answered the reverse; `expect_tx 0` behaved as an arrive.
- **T769:** undecided (no window) in every mode. Q was overtaken 0 times among 57 M true answers, and C0 and C3 were never overtaken among true answers. C4 (unfenced consumer) fired 5,037 times in mode 2; C1 was 0.

## Job 23703461, batch 83: T775, T777 and T778's `test-b`

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23703461 (`job-hopper83-i.sh`, `run83.sh`) ran on November 10 at 01:47:58–01:48:07 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build logs (`build83/`):
- `../b300-2026-11-03/T775/test.cu` (md5 0d3a7101);
- `T777/test.cu` (md5 99219eef);
- T778's `test-b.cu` (staged as `T778b`, md5 fc5115a3).

Two processes each under 120 s kills with sanity kernels around them (all `SANITY OK`, `rc=0`; `out83/out83-90a-i/`, SASS `sass83/`). The job's GPU was its own. Two earlier batch-83 submissions (jobs 23703183 and 23703254) were cancelled while pending, to add tests, and never ran. Consolidated in `../b300-2026-11-03/R116/`.

**Results.**
- **T775 (spelling and lowering check):** all four arms completed all 303,104 rounds with every read as expected. A bare arrive with a default wait took 602 cycles per round, a `.release.cluster` arrive 855, an `.acquire.cluster` wait 608, and both 862.
- **T777 (full bulk-store write wait before exit):** the full wait against the read wait was 1.006, 1.001 and 1.000 at 16, 64 and 192 KiB per CTA. The 2,000-cycle calibration read 2.06, 1.42 and 1.14 against 2.02, 1.41 and 1.16 expected. Successor-gap medians were equal for no wait, read wait and full wait (937/949/964, 2,824/2,880/2,871, 9,325/9,298/9,315 cycles); `bad` 0.
- **T778 `test-b`:** every question arm was overtaken 0 times of 2,162,688, quiet and flooded. C0-cg was overtaken 96.0–96.8%, Cmid 95.6–96.0% (first query exited 100%), C1 48.9–68.1% and C0-ca 100%. The `LDGSTS` follows the loop's exit branch in every question arm.

## Job 23703604, batch 84: T780

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23703604 (`job-hopper84-i.sh`, `run84.sh`) ran on November 10 at 01:52:16–01:52:24 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build84/`): `../b300-2026-11-03/T780/test.cu` (md5 2fa84913, unchanged). Two processes, each under a 120 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out84/out84-90a-i/`, SASS `sass84/`). The job's GPU was its own. Consolidated in `../b300-2026-11-03/R117/`.

**Results** (792 CTAs per launch, six waves, 40 launches per mode).
- **Question:** CTAs exiting with 4,096 `cp.async.cg` copies pending left no copy word in a successor (`foreign` 0 at every pass, mapped host and device).
- **Calibrations:** own copies were caught landing (275–335 M words), and mapped-host copies were still pending at 100,000 cycles (24 M of 52 M words).
- **Successor start after last issue, p50:** 266–286 k cycles (unwaited) against 249–252 k (waited) and 1.2 k (no copies). The SM held the slot until the copies landed.

## Job 23703718, batch 85: T781

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23703718 (`job-hopper85-i.sh`, `run85.sh`) ran on November 10 at 01:58:38–01:58:45 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build85/`): `../b300-2026-11-03/T781/test.cu` (md5 edb163ad, unchanged). Two processes, each under a 60 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out85/out85-90a-i/`, SASS `sass85/`). The job's GPU was its own. Consolidated in `../b300-2026-11-03/R118/`.

**Results** (64 two-CTA clusters, 200 launches per arm).
- **COMPLETED** (bulk fill relayed by a relaxed `.cta` remote arrive after CTA0's observed completion): 0 stale words of 144,179,200 in both processes.
- **EARLY** (calibration): 379,520 and 381,128 stale words.
- **No fault.** T663's sm_90a fault came from its unrolled compile-time reader. The rolled runtime-bound reader here forms each address as {R0, `SR_SWINHI`}.

## Job 23704209, batch 86: T782

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23704209 (`job-hopper86-i.sh`, `run86.sh`) ran on November 10 at 02:17:39–02:17:47 CST. Built with nvcc 13.2 `-O3` for sm_90a; the build log holds only warning #550 (`build86/`). Source: `../b300-2026-11-03/T782/test.cu` (md5 99c19c5c, unchanged). Two processes, each under a 60 s kill with sanity kernels around it (all `SANITY OK`, `HARNESS OK`, `rc=0`; `out86/out86-90a-i/`, SASS `sass86/`). The job's GPU was its own. Consolidated in `../b300-2026-11-03/R119/`.

**Results** (132 CTAs × 8 trials per row; identical in both processes).
- **Within 32 M cycles:** every ring completed all 64 rounds in every trial: N = 2, 3 (both orders), 8, 32 (both orders) and the cross-warp N = 8.
- **At 8 M cycles:** only the 32-path rows were rescued, at rounds 57–58 (forward) and 60–61 (reversed), with all roles within one round.
- **Rescue control:** the broken token was rescued in every trial with 0 rounds.
- **SASS:** instruction for instruction the 13.3 sm_90a build's. There are N distinct `YIELD`-bearing wait loops in one `BSSY B0` region, with no join inside the rounds.

## Job 23704686, batch 87: T784

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23704686 (`job-hopper87-i.sh`, `run87.sh`) ran on November 10 at 02:36:51–02:37:00 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build87/`): `../b300-2026-11-03/T784/test.cu` (md5 e4748610, unchanged). Two processes, each under a 60 s kill with sanity kernels around it (all `SANITY OK`, `HARNESS OK`, `rc=0`; `out87/out87-90a-i/`, SASS `sass87/`). The job's GPU was its own. Consolidated in `../b300-2026-11-03/R120/`.

**Results** (132 CTAs × 8 trials per row; identical in both processes).
- **Rings:** every ring, direct or polling through a `brx.idx` backedge (N = 2 and 3 same-warp, N = 3 cross-warp), completed all 64 rounds in every trial at both budgets.
- **Rescue controls:** both broken-token controls were rescued in every trial with 0 rounds.
- **SASS:** instruction for instruction the 13.3 sm_90a build's. The indexed backedge is a real `BRX`, but every retry path carries a `YIELD`.

## Job 23704721, batch 88: T785

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23704721 (`job-hopper88-i.sh`, `run88.sh`) ran on November 10 at 02:37:25–02:37:32 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build88/`): `../b300-2026-11-03/T785/test.cu` (md5 857e331a, unchanged). Two processes, each under a 200 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`, "no error" for every arm; `out88/out88-90a-i/`, SASS `sass88/`). The job's GPU was its own. Consolidated in `../b300-2026-11-03/R121/`.

**Results** (overtaken words of 227,328,000 per run).
- **The idiom (arm 3):** restricted proxy release, then a `.relaxed.cluster` arrive: 0 in all four runs.
- **T465's fence (arm 1):** 0.
- **Calibrations in the same processes:** 580,120–4,187,424 with the default arrive (arm 0), and 588,832–1,213,320 with the `.relaxed.cluster` arrive alone (arm 4).
- **SASS:** arms 1 and 3 share the window `MEMBAR.ALL.CTA; FENCE.VIEW.ASYNC.S` before the arrive. It waits on the first of the eight `LDS.128` only.

## Job 23705100, batch 89: T786

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23705100 (`job-hopper89-i.sh`, `run89.sh`) ran on November 10 at 02:54:28–02:54:36 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build89/`): `../b300-2026-11-03/T786/test.cu` (md5 6c25876c, unchanged). Two processes, each under a 120 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out89/out89-90a-i/`, SASS `sass89/`). The job's GPU was its own. Consolidated in `../b300-2026-11-03/R122/`.

**Results** (132 CTAs per launch, three repetitions per row and budget, both processes alike).
- **Seeded same-warp rings:** P = 2, 4, 8 and 16 completed all 128 rounds at both budgets. P = 32 completed at 128 M cycles (longest CTA 18.0 M). At 16 M it was rescued with all 32 lanes entered and turns within one of each other (113 rounds done).
- **Cross-warp controls:** completed at every P and budget.
- **Unseeded control:** rescued with 0 rounds every time.
- **SASS:** instruction for instruction the 13.3 sm_90a build's, with P distinct `YIELD`-bearing loops in one region.

## Job 23705196, batch 90: T787

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23705196 (`job-hopper90-i.sh`, `run90.sh`) ran on November 10 at 03:01:18–03:01:29 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build90/`): `../b300-2026-11-03/T787/test.cu` (md5 ffde7580, unchanged). Two processes, each under a 60 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`, "no error" in every mode; `out90/out90-90a-i/`, SASS `sass90/`). The job's GPU was its own. Consolidated in `../b300-2026-11-03/R123/`.

**Results** (10,813,440 trials per mode and process).
- **Calibration (arrive first):** completed phase 0 in every trial.
- **Question modes:** 0 in all four (c70's local `expect_tx` then cluster-window arrive, with and without flood; both local; cluster `expect_tx` then local arrive with peer flood).
- **Window calibration (cross-barrier path reorder):** 0.
- **SASS:** the c70 pair is `SYNCS.ARRIVE.TRANS64.RED.A0TR` then `RED.A1T0`, back to back.

## Job 23705276, batch 91: T788

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23705276 (`job-hopper91-i.sh`, `run91.sh`) ran on November 10 at 03:05:56–03:06:09 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build91/`): `../b300-2026-11-03/T788/test.cu` (md5 966221df, unchanged). Two processes, each under a 60 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`, "no error" in every mode; `out91/out91-90a-i/`, SASS `sass91/`). The job's GPU was its own. Consolidated in `../b300-2026-11-03/R124/`.

**Results** (10,813,440 trials per mode and process).
- **Calibration (arrive first):** completed phase 0 in every trial.
- **Question modes:** 0 in all four (c70's spelling, a relaxed cluster-window arrive with and without flood, a relaxed local arrive).
- **Window calibration (cross-barrier reorder, with rendezvous):** 0.
- **SASS:** in no row does the arrive wait on the `expect_tx`'s scoreboard.

## Job 23705313, batch 92: T789

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23705313 (`job-hopper92-i.sh`, `run92.sh`) ran on November 10 at 03:09:19–03:09:27 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build92/`): `../b300-2026-11-03/T789/test.cu` (md5 ffa9c96b, unchanged). Two processes, each under a 120 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out92/out92-90a-i/`, SASS `sass92/`). The job's GPU was its own. Consolidated in `../b300-2026-11-03/R125/`.

**Results** (132 CTAs, 270,336 trials per row).
- **Question rows (issuer never waits):** both completed every trial with 0 stalls. Observer means were 601 cycles (bulk) and 1,568 (`cp.async`), against 603 and 1,570 when the issuer waits.
- **Calibrations:** both stalled in all 132 CTAs.
- **SASS:** no wait between each question row's issue and its flag loop.

## Job 23705429, batch 93: T791

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23705429 (`job-hopper93-i.sh`, `run93.sh`) ran on November 10 at 03:16:15–03:16:29 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build93/`): `../b300-2026-11-03/T791/test.cu` (md5 d63a0d1a, unchanged). Two processes, each under a 60 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`, "no error" in every mode; `out93/out93-90a-i/`, SASS `sass93/`). The job's GPU was its own. Consolidated in `../b300-2026-11-03/R126/`.

**Results** (10,813,440 trials per mode and process, every mode under a remote flood from the peer CTA).
- **Calibration (arrive first):** completed phase 0 in every trial.
- **Question (c70's local `expect_tx` then cluster-window arrive):** 0.
- **`RED`–`RED` and local–`RED` window calibrations:** 0.

## Job 23705452, batch 94: T792

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23705452 (`job-hopper94-i.sh`, `run94.sh`) ran on November 10 at 03:17:38–03:17:45 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build94/`): `../b300-2026-11-03/T792/test.cu` (md5 ba9122e3, unchanged). Two processes, each under a 240 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out94/out94-90a-i/`, SASS `sass94/`). The job's GPU was its own. Consolidated in `../b300-2026-11-03/R127/`.

**Results** (792 CTAs per launch, six waves).
- **Question (mode 0, unwaited exit):** 0 late predecessor words and 0 changed barrier words in all four shapes (cg16 and ca4, each with and without `noinc`), from both sources.
- **Calibrations:** mode 5 caught own copies landing. In mode 2, mapped-host copies were still pending at 32,768 cycles (cg16 about 46 M of 52 M words, ca4 about 2.9 M of 13 M), and `noinc` phases were still incomplete at 100,000 cycles (2,934 of 3,168 CTAs, cg16).
- **Successor start:** after an unwaited exit it came about 242–253 k cycles (cg16, mapped) or 4–5 k (ca4) after the exit, against about 0.4–0.6 k after a waited one.

## Job 23705529, batch 95: T794

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23705529 (`job-hopper95-i.sh`, `run95.sh`) ran on November 10 at 03:26:13–03:26:20 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build95/`): `../b300-2026-11-03/T794/test.cu` (md5 1ba8fd0f, unchanged). Two processes, each under a 120 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out95/out95-90a-i/`, SASS `sass95/`). The job's GPU was its own. Consolidated in `../b300-2026-11-03/R128/`.

**Results** (792 CTAs per launch, six waves).
- **Question (mode 0, unwaited exit with bulk `add.u32` reductions pending):** every output word was the issuer's own stamp (`bad` 0, `foreign` 0).
- **Calibrations:** the target reduction's source reads were still pending at 8,192 cycles (9.72 M of 9.73 M words read the live overwrite), while an ordinary successor stamps its storage about 2.1 k cycles after issue.
- **Successor start:** after an unwaited exit it came about 22.6 k cycles after issue, as after a read or full wait, against 0.34 k with nothing pending.

## Job 23705558, batch 96: T795

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23705558 (`job-hopper96-i.sh`, `run96.sh`) ran on November 10 at 03:28:29–03:28:36 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build96/`): `../b300-2026-11-03/T795/test.cu` (md5 6be18f91, unchanged). Two processes, each under a 60 s kill with sanity kernels around it (all `SANITY OK`, `rc=0`; `out96/out96-90a-i/`, SASS `sass96/`). The job's GPU was its own. Consolidated in `../b300-2026-11-03/R129/`.

**Results.**
- **Object rows:** after `mbarrier.init` and `mbarrier.inval`, all 32 lanes read `0x7ffff800001ffffe` instead of their sentinel, for every seed.
- **Control rows:** 0 changed.
- **SASS:** `init` lowers to `SYNCS.EXCH.64` and `inval` to `SYNCS.CCTL.IV`.

## Job 23706518, batch 97: T796, T799 and T803

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23706518 (`job-hopper97-i.sh`, `run97.sh`) ran on November 10 at 04:30:57–04:31:10 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build logs (`build97/`), each `test.cu` unchanged:
- `../b300-2026-11-03/T796/test.cu` (md5 62cb381e);
- `../b300-2026-11-03/T799/test.cu` (md5 2c76d183);
- `../b300-2026-11-03/T803/test.cu` (md5 43c51f8b).

Two processes each under 120 s kills with sanity kernels around them (all `SANITY OK`, `rc=0`; `out97/out97-90a-i/`, SASS `sass97/`). The job's GPU was its own. Two earlier batch-97 submissions (jobs 23706064 and 23706321) were cancelled while pending, to add T799 and T803, and never ran. Consolidated in `../b300-2026-11-03/R130/`.

**Results** (both processes alike).
- **T796:** every same-word question row (modes 0, 1, 2, 5 and 6, quiet and flooded) completed phase 0 in 0 of 1,081,344 trials. Modes 3 and 4 completed every trial. The cross-word meter (mode 7) was both true in 122,026–122,328 of 540,672 pairs quiet and 202,429–202,662 flooded. `CROSS_WORD` both-miss: 536,952–537,012 (`reverse=0`) and 538,880 (`reverse=1`).
- **T799:** the expect-then-complete rows (modes 3, 8, 9 and 10, quiet and flooded) completed phase 0 in 0 of 405,504 pairs. The complete-then-expect rows and mode 7 were all true, and mode 6 none. The cross-word meter (mode 5) was both true in all 405,504 pairs quiet and 349,012–352,685 flooded.
- **T803:** mode 0 (one lane's `expect_tx`, then 32 arrives) completed phase 0 in 0 of 202,752 pairs, quiet and flooded. Modes 1 and 3 were all true, and mode 2 none. The cross-word meter (mode 4) was both true in all 202,752 pairs quiet and 88,908–89,651 flooded.
- **SASS:** each kernel's actor sequence matches nvcc 13.3's sm_90a build instruction for instruction:
  - `expect_tx` is `SYNCS.ARRIVE.TRANS64.RED.A0TR`;
  - `complete_tx` is `RED.A0TX`;
  - a local arrive is `A1T0`;
  - an own-window or peer arrive is `RED.A1T0`.

## Job 23707075, batch 98: T804, T808, T809 and T810

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23707075 (`job-hopper98-i.sh`, `run98.sh`) ran on November 10 at 05:29:22–05:30:48 CST. Built with nvcc 13.2 `-O3` for sm_90a (`build98/`), each `test.cu` unchanged:
- `../b300-2026-11-03/T804/test.cu` (md5 c656ee3e), empty build log;
- `../b300-2026-11-03/T808/test.cu` (md5 e59c2b63), whose log holds only the unused-variable warning #550;
- `../b300-2026-11-03/T809/test.cu` (md5 52c5769b), likewise;
- `../b300-2026-11-03/T810/test.cu` (md5 a06758ec), empty build log.

Two processes each under 120 s kills (T810: 180 s) with sanity kernels around them (all `SANITY OK`, `rc=0`; `out98/out98-90a-i/`, SASS `sass98/`). The job's GPU was its own. Three earlier batch-98 submissions (jobs 23706795, 23706924 and 23706973) were cancelled while pending, to add T808, T809 and T810, and never ran. Consolidated in `../b300-2026-11-03/R131/`.

**Results** (both processes alike).
- **T804:** one bulk reduction per executing lane, plain and tensor: `ops/execution` 1, 32, 7 and 32 for one lane, 32 uniform lanes, 7 lanes and 32 guarded lanes. Per-element minimum equalled maximum in every row.
- **T808:** no question row's two observers ever saw the two completions in opposite orders (`JOINT` 0 of 786,432 in rows 0, 2, 3, 5, 6 and 8). The calibration rows' `JOINT` was 117,783–117,839 (local), 210,982–211,067 (remote), 786,431 (mixed) and 183,118–183,173 (remote, flooded).
- **T809:** `JOINT` 0 of 524,288 in every question row and gap bin. The calibration rows read 234,790–234,804, 233,578–233,598, 390,756–390,760 and 224,944–224,958, filling bins 0–3.
- **T810:** D (multicast `complete_tx`) and F (`red.async` `complete_tx`) are calibrated nulls:
  - D: 6.2×10^10 barrier updates, 6.8×10^9 multicast copies;
  - F: 6.7×10^10 updates, 7.4×10^9 reductions;
  - stuck, early, mismatch, peer and reduction checks all 0, and `CTL_dup`, `CTL_skip_D` and `CTL_skip_F` fired in every trial;
  - E (`tcgen05.commit`) is skipped on sm_90a.
- **SASS:** each kernel matches nvcc 13.3's sm_90a build in its count of update and query instructions (`UBLKRED`, `UTMAREDG`, `UBLKCP.S.G.MULTICAST`, `STAS`, `REDAS`, `SYNCS.PHASECHK`), differing only in scheduling. In T808 and T809 each observer's second `SYNCS.PHASECHK` waits on nothing from the first, as on every B300 build.

## Job 23708133, batch 99: T815 without its question arm

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23708133 (`job-hopper99-i.sh`, `run99.sh`) ran on November 10 at 06:08:42–06:08:50 CST. Source: `../b300-2026-11-03/T815/test.cu` (md5 9d0d9fea, unchanged).
- **The question arm would not build.** nvcc 13.2's ptxas rejects the question arm's fence, `fence.proxy.async::generic.release.sync_restrict::shared::cluster::read.cluster` (PTX ISA 9.4): "Unknown modifier '.sync_restrict::shared::cluster::read'" (`build99/T815/build-90a-rejected.txt`). CUDA 13.3's ptxas, tried on the Della login node, rejects it the same way.
- **The build that ran:** as the proposal directs, the source was rebuilt with `-DNO_READ_FORM` (`test-90a-noread`, empty log), so arm 5 prints `skipped`.

Two processes under 120 s kills with sanity kernels around them (`SANITY OK`, `rc=0`; `out99/out99-90a-i/`, SASS `sass99/`). The job's GPU was its own.

**Results** (227,328,000 words per arm run; two processes, two runs of arms 0 and 8 each).
- **Arm 0** (no fence): overtaken in 778,884–968,500 words (0.34–0.43%).
- **Arm 3** (`shared::cta` restricted proxy release) and **arm 6** (restricted thread release): 0.
- **Arm 8** (40-cycle spin, no fence): 0. So the fence arms' zeros are not separated from delay here.
- **SASS:**
  - arms 3 and 6 both lower to `MEMBAR.ALL.CTA; FENCE.VIEW.ASYNC.S`, whose `FENCE.VIEW.ASYNC.S` waits on the first of the eight `LDS.128` only;
  - arm 8's spin-loop back-branch waits on the last four;
  - arm 0's arrive waits on none.

## Job 23708162, batch 100: T816

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23708162 (`job-hopper100-i.sh`, `run100.sh`) ran on November 10 at 06:10:17–06:10:25 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build100/`): `../b300-2026-11-03/T816/test.cu` (md5 266dde82, unchanged). Two processes under 120 s kills with sanity kernels around them (all `SANITY OK`, `rc=0`; `out100/out100-90a-i/`, SASS `sass100/`). The job's GPU was its own.

**Results** (227,328,000 words per arm run; four runs of arms 0, 3 and 8 in all).
- **Arm 0** (no fence after the barrier): 1,152,788–2,815,212 overtaken (0.5–1.2%).
- **Arm 8** (40-cycle spin by warp 0): 21,604–252,656.
- **Arm 3** (warp 0's `shared::cta` restricted proxy release after the barrier): **0** in all four runs.
- **Arm 7** (the reading warp's own release): 0.
- **Arm 1** (warp 0's unrestricted `fence.proxy.async.shared::cta`): 0.
- **SASS:**
  - in arms 0, 1, 3 and 8 the reading warp's `BAR.SYNC 0x1, 0x40` waits on no load scoreboard, so the loads are pending at the barrier;
  - warp 0's fence in arms 1 and 3 is `MEMBAR.ALL.CTA; FENCE.VIEW.ASYNC.S`;
  - in arm 7 the reader's own fence waits on its first `LDS.128`.

## Job 23708271, batch 101: T818

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23708271 (`job-hopper101-i.sh`, `run101.sh`) ran on November 10 at 06:14:51–06:15:11 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build101/`): `../b300-2026-11-03/T818/test.cu` (md5 f8a6cfa0, unchanged). Two processes under 180 s kills with sanity kernels around them (all `SANITY OK`, `rc=0`; `out101/out101-90a-i/`, SASS `sass101/`). The job's GPU was its own. Consolidated in `../b300-2026-11-03/R134/`.

**Results** (346,030,080 words per row; delay 0 and 512; `broken_ctas` 0 everywhere).
- **Mode 0** (the barrier completes before the copies land): 592,432–761,032 wrong words (0.17–0.22%).
- **Every other mode read 0:** the question rows 1, 9 and 10, c92's fenced placement 2, the generic-fill contrast 7, its fenced form 8, and the delay ladder 11 and 12. Since the contrast never read a stale word, the window was not open.

## Job 23708313, batch 102: T818's `test-b`

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23708313 (`job-hopper102-i.sh`, `run102.sh`) ran on November 10 at 06:17:24–06:17:45 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build102/`): `../b300-2026-11-03/T818/test-b.cu` (md5 33c94c49). This session's variant adds six shared-store flood warps, as the proposal directs when the contrast row does not open; the flood stores are kept in SASS. Two processes under 180 s kills with sanity kernels around them (all `SANITY OK`, `rc=0`; `out102/out102-90a-i/`, SASS `sass102/`). The job's GPU was its own. Consolidated in `../b300-2026-11-03/R135/`.

**Results** (346,030,080 words per row; `broken_ctas` 0).
- **Mode 0:** 42,584–173,656 wrong words.
- **Every other mode read 0,** the contrast (mode 7) included, so the flood did not open the window either.
- **SASS:**
  - mode 7's producers are `LDG.E.128`, `STS.128`, then a `SYNCS.ARRIVE` with no wait;
  - the question modes' producers are `LDGSTS.E.BYPASS.128`, `SYNCS.ARRIVE.TRANS64.RED.A0T1`, `ARRIVES.LDGSTSBAR.64.TRANSCNT`, then the arrive;
  - the issuer goes from its `TRYWAIT` to `UBLKCP.G.S` with no `FENCE.VIEW.ASYNC.S`, except in modes 2 and 8 (`MEMBAR.ALL.CTA; FENCE.VIEW.ASYNC.S`).

## Job 23708410, batch 103: T819

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23708410 (`job-hopper103-i.sh`, `run103.sh`) ran on November 10 at 06:26:51–06:27:13 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build103/`): `../b300-2026-11-03/T819/test.cu` (md5 7e19d6b0, unchanged; T818 with a two-warp volatile shared-store flood and two added rows). Two processes under 180 s kills with sanity kernels around them (all `SANITY OK`, `rc=0`; `out103/out103-90a-i/`, SASS `sass103/`). The job's GPU was its own. Consolidated in `../b300-2026-11-03/R136/`.

**Results** (346,030,080 words per row; delay 0 and 512; `broken_ctas` 0).
- **Mode 0:** 47,760–106,144 wrong words.
- **Every other row read 0,** in both halves:
  - the question rows 1, 9 and 10;
  - the fenced rows 2 and 8;
  - the generic contrast 7 and the delay ladder 11 and 12;
  - the mixed row 13 (`cp.async` half and `st.shared` half both 0);
  - the arrive-as-fence probe 14.
- **What follows:** as in batches 101 and 102, the generic window did not open on the H200, so the `cp.async` zeros decide nothing.

## Job 23709183, batch 104: T823

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23709183 (`job-hopper104-i.sh`, `run104.sh`) ran on November 10 at 07:07:48–07:08:10 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build104/`): `../b300-2026-11-03/T823/test.cu` (md5 728bca92, unchanged). Two processes under 180 s kills with sanity kernels around them (all `SANITY OK`, `rc=0`; `out104/out104-90a-i/`, demangled SASS `sass104/`, audited in `../b300-2026-11-03/T823/sass-audit.txt`). The job's GPU was its own. Consolidated in `../b300-2026-11-03/R137/`.

**Scale and validity.** 30 four-CTA clusters (60 pairs), 40 rounds in 7.6–7.7 s, 4,915,200 trials and 20,132,659,200 S1 words per row per process. No discards, timeouts or neither-words in any row. Pairing `adj` put all 2,400 pairs on one TPC (`same_tpc_pairs=2400/2400`); `split` put none on one TPC (0/2400).

**Results, S1 old words (process 1 / process 2).**

| row | adj | split |
|---|---|---|
| Q (`.release.cta` gate) | 0 / 0 | 0 / 0 |
| Q2 (`.relaxed.cluster` gate) | 0 / 0 | 0 / 0 |
| C (calibration: c1 does not wait) | 0 / 0 | 25,692,408 / 25,496,624 (462,807 / 458,871 trials, 9.4%; at most 664 / 800 per trial) |
| C2 (detector: neither consumer waits) | 9,418,678,184 / 9,419,671,720 (46.8%) | 9,806,865,680 / 9,803,419,256 (48.7%) |
| L (C plus stamps) | 0 / 0 | 23,036,904 / 22,983,680 (416,801 / 415,508 trials, 8.5%) |

- **S0** (P's own stage, fill 1 observed in P before the refill): 0 in Q, Q2, C and L, both pairings; C2 9.42–9.99 G.
- **L's stamps** (`%globaltimer`, 32 ns steps; the two processes agree to within 0.1%):
  - adj: fill 1 was still incomplete in R at the refill's issue in 1,531,056 of 4,915,200 trials (31%), all within 255 ns; fill 1's completion in R trailed c0's arrive in P by under 256 ns; FB completed 160 ns or more after FA in every trial.
  - split: fill 1 was still incomplete in R at the refill's issue in 4,450,125 trials (90.5%), 256–1,023 ns in 41% and up to 4,095 ns in 9; fill 1's completion in R trailed c0's arrive in P by 256–1,023 ns in 66% of trials; FB completed at least 32 ns after FA in every trial, so the margin never went negative, yet 8.5% of trials had old words.
- **What follows.** In the split pairing Q and Q2 are a calibrated null: with c1's wait on fill 1 in R before its remote arrive, no old word in 9,830,400 trials per row, where C, the same flow without that wait, left old words in 9.4% of trials. In the adj pairing C stayed at 0 (weak there). The old words in L-split with no negative completion margin show that the window is per chunk: some of fill 2's bytes reach R before fill 1's last bytes while FA still completes before FB. The proposal expected the H200's C rows at 0 (R13's lags within 128 ns); the split pairing opened the window here.

## Job 23709609, batch 105: T825

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23709609 (`job-hopper105-i.sh`, `run105.sh`) ran on November 10 at 07:34:27–07:34:37 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build105/`): `../b300-2026-11-03/T825/test.cu` (md5 6c1ddce5, unchanged). Two processes under 120 s kills with sanity kernels around them (all `SANITY OK`, `rc=0`; `out105/out105-90a-i/`, demangled SASS `sass105/`, audited in `../b300-2026-11-03/T825/sass-audit.txt`): `./test 4096 4` (138,412,032 word-trials per row) and `./test 16384 4` (553,648,128). The job's GPU was its own.

**Results** (process 1 / process 2, fraction of word-trials; `w1` is warp 1's read inside the delay window, or, in SELFI and SELFN, warp 0's own reload; `w0` is warp 0's read after the second `bar.sync`).

| mode | w1 | w0 |
|---|---|---|
| CTRL (no object) | 0 / 0 | 0 / 0 |
| CAL (no wait; watch the live word) | 32.5% / 32.5% | 67.0% / 66.9% |
| INVAL (wait, `inval`, reuse) | 0 / 0 | 0 / 0 |
| NOINV (wait, reuse, no `inval`) | 21.5% / 21.4% | 28.5% / 28.4% |
| SELFI (own wait, `inval`, reuse) | 0 / 0 | 0 / 0 |
| SELFN (own wait, reuse, no `inval`) | 13.2% / 13.3% | 52.5% / 52.4% |

- **By delay** (process 2; 0, 32, 128, 512, 2,048, 8,192 cycles): CAL's `w1` 1.1, 9.7, 11.0, 39.4, 66.4, 67.5%; NOINV's 4.8, 10.7, 27.8, 28.5, 28.4, 28.5% (from 512 cycles equal to its `w0`); SELFN's 0.6, 1.6, 4.6, 12.5, 22.7, 37.7%.
- **The offending value** was `0xfffff800001ffffe` in CAL, NOINV and SELFN, in both processes: a barrier encoding, not a sentinel or a torn mix.
- **What follows.** The word's bytes do show the barrier's asynchronous completion (CAL `w0` 67%), and the detector sees such writes land up to 8,192 cycles after the `bar.sync`. With PTX's procedure (wait, `inval`, then reuse) no object write ever landed on the reused word (INVAL and SELFI: 0 of 692,060,160 word-trials each). Without `inval`, the barrier encoding was written over the sentinel after the observed completion in 28% of word-trials (NOINV, within 512 cycles of the store) and 52% (SELFN): `inval` is load-bearing on the H200.

## Job 23710101, batch 106: T828

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23710101 (`job-hopper106-i.sh`, `run106.sh`) ran on November 10 at 07:53:17–07:53:28 CST. Built with nvcc 13.2 `-O3` for sm_90a (`build106/`: one warning, an unused arrive state, `#550-D`): `../b300-2026-11-03/T828/test.cu` (md5 7e371f8f, unchanged). Two processes under 120 s kills with sanity kernels around them (all `SANITY OK`, `rc=0`; `out106/out106-90a-i/`, demangled SASS `sass106/`, audited in `../b300-2026-11-03/T828/sass-audit.txt`). 264 CTAs (two per SM), 8,000 trials of 256 words per CTA; each row ran twice per process (540,672,000 words each). The job's GPU was its own.

**Results** (all four repetitions of each row; no timed-out CTA, no error).
- **V0** (`st.shared`, release arrive, no fence; run first and last): 428,939,984–429,307,680 stale words per repetition, **79.4%**.
- **0 stale everywhere else:**
  - the question rows V3 (c92's producer), V4 (`.noinc`) and V5 (`wait_all`, then arrive), V3 again at the end;
  - the generic-reader controls V6 and V12;
  - the fenced rows V1 (writer fence) and V7 (issuer fence);
  - the delay ladder V8, V9 and V10 (V0 with a 256-, 1,024- or 4,096-cycle spin before the arrive);
  - V11.
- **V11's mean `cp.async` issue-to-landing lag:** 462.2 and 464.3 cycles.
- **What follows:** the generic-store window to the bulk store is wide open at no delay but closes within 256 cycles of the stores. The `cp.async` copies take about 463 cycles to land. Every ladder row at or above that lag reads 0, so by the proposal's own rule the `cp.async` zeros are uninformative here: completion arriving later than the window explains them.

## Job 23710190, batch 107: T828's `test-b`

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23710190 (`job-hopper107-i.sh`, `run107.sh`) ran on November 10 at 07:57:18–07:57:30 CST. Built with nvcc 13.2 `-O3` for sm_90a (`build107/`, the same unused-variable warning): `../b300-2026-11-03/T828/test-b.cu` (md5 d060ec02). This is the hardware session's variant, written because batch 106's ladder started above the window. It adds V13–V15 (V0 with a 32-, 64- or 128-cycle spin) and V16. V16 is V3's writer; its issuer polls eight spread stage words with `ld.volatile.shared` and FULL with `test_wait`, and records the cycles from all eight words holding the trial's value to the phase's completion. Two processes under 120 s kills with sanity kernels around them (all `SANITY OK`, `rc=0`; `out107/out107-90a-i/`, SASS `sass107/`, audited in `../b300-2026-11-03/T828/sass-audit.txt`). The job's GPU was its own.

**Results** (540,672,000 words per repetition; no timed-out CTA, no error).
- **V0:** 428,191,912–428,467,720 stale per repetition (79.2%).
- **V13 (32-cycle spin):** 2,296–3,792 stale per repetition (5.6 × 10⁻⁶).
- **0 stale:** V14 and V15 (64 and 128 cycles), V8–V10, every `cp.async` row (V3, V4, V5, V16), the controls V6 and V12, and the fenced rows V1 and V7.
- **V11's lag:** 453.0–454.3 cycles.
- **V16** (16,896,000 trials, completion minus the eight words' landing, as the issuer sees them):
  - 73.86% at 64–127 cycles (mean 88);
  - 0.14% at 128–255;
  - none at 256 or more;
  - 26.01% negative, mean −964 cycles. These are trials where the data landed while that poll iteration's loads were in flight, so the barrier was seen first; the loop's iteration under the flood takes about that long.
- **What follows:** the generic-store window to the bulk store is about 32 cycles wide: open at no delay, five orders of magnitude smaller at 32 cycles, closed by 64. A `cp.async` phase completes within the probe's resolution, about 90–130 cycles, of its data becoming visible. The probe cannot resolve whether that lag is under 32 cycles, so the `cp.async` zeros still do not separate a completion crossing from delay.

## Job 23710591, batch 108: T830

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23710591 (`job-hopper108-i.sh`, `run108.sh`) ran on November 10 at 08:17:35–08:17:46 CST. Built with nvcc 13.2 `-O3` for sm_90a (`build108/`, the unused-variable warning): `../b300-2026-11-03/T830/test.cu` (md5 4a0a3e81, unchanged). Two processes under 120 s kills with sanity kernels around them (all `SANITY OK`, `rc=0`; `out108/out108-90a-i/`, SASS `sass108/`, audited in `../b300-2026-11-03/T830/sass-audit.txt`). 540,672,000 words per repetition, two repetitions per row per process. The job's GPU was its own.

**Results** (no timed-out CTA, no error).
- **W0** (`st.shared`, release arrive, no fence; first and last): 428,985,128–429,272,600 stale per repetition (79.4%).
- **0 stale** in every other row:
  - W1 (c92's guard: `.cg` 16 B, src-size 16 on odd trials, 0 on even), twice;
  - W2 (`.ca` 4 B) and W3 (`.ca` 8 B);
  - W4 (W1 with `.noinc` only);
  - the generic-reader control W5;
  - the delay row W6 (W0 with a 1,024-cycle spin).
- **What follows:** the same reading as batch 107. The generic window to the bulk store is about 32 cycles wide here, so these `cp.async` zeros do not separate a completion crossing from delay.

## Job 23710640, batch 109: T833

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23710640 (`job-hopper109-i.sh`, `run109.sh`) ran on November 10 at 08:21:25–08:21:31 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build109/`): `../b300-2026-11-03/T833/test.cu` (md5 0d7dbe73, unchanged). Two processes under 120 s kills with sanity kernels around them (all `SANITY OK`, `rc=0`; `out109/out109-90a-i/`, SASS `sass109/`, audited in `../b300-2026-11-03/T833/sass-audit.txt`). Each row: 3 seeds × 50 launches × 32 lanes = 4,800 word-trials. The job's GPU was its own.

**Results** (both processes identical; no timeouts).

| row | final value of the word (all 4,800) |
|---|---|
| CTRL | its sentinel, 4,800 of 4,800 |
| FRESH1 (`init 1; inval`) | `0x7ffff800001ffffe` (T795's) |
| FRESH2 (`init 2; inval`) | `0x7ffff000001ffffc` |
| PHASE1 (`init 1; arrive; wait; inval`) | `0xfffff800001ffffe` |
| PEND2 (`init 2; arrive; inval`) | `0x7ffff800001ffffc` |
| PHASE2 (`init 1`, two phases, `inval`) | `0x7ffff800001ffffe` |
| LIVE (`init 1`, three live reads, two phases, `inval`) | `0x7ffff800001ffffe` |

- **LIVE's three live reads** (after `init`, after phase 0, after phase 1) printed each lane's pre-init sentinel among their first eight histogram values: all 50 reads of each of lanes 0–7 for seed 0. The program counts no sentinel hits for live reads, and its histogram keeps eight values, so the other 4,400 per read are confirmed by batch 111's `test-b`.
- **What follows:** after `inval`, the bytes encode the object's state. The phase bit is the top bit (PHASE1 against FRESH1 and PHASE2). The pending count sits in the upper word: one arrival moves `0x7ffff000` to `0x7ffff800` (PEND2 against FRESH2). So the bytes are not a fixed encoding written at `init`. While the barrier is live, an ordinary load of the word does not see that state: it reads what was there before `init`.

## Job 23710647, batch 110: T834

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23710647 (`job-hopper110-i.sh`, `run110.sh`) ran on November 10 at 08:22:36–08:22:43 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build110/`): `../b300-2026-11-03/T834/test.cu` (md5 188ab81a, unchanged). Two processes under 120 s kills with sanity kernels around them (all `SANITY OK`, `rc=0`; `out110/out110-90a-i/`, SASS `sass110/`). `blocks_per_SM=1` (232,448-byte opt-in, 230,400 bytes used); 2,703,360 victim word-trials per row and victim spin. The job's GPU was its own.

**Results.**
- **0 lost everywhere,** in both processes:
  - every victim count (the next CTA's first store to the word, spin 0, 2,048 or 8,192 cycles, reread), in all seven rows;
  - every same-CTA count of SAME_TX and SAME_NAT (a store after the observed phase, an 8,192-cycle spin, a reread).
- **What follows:** the calibration did not fire. The same-CTA store after an observed phase was never overwritten here, unlike R138's NOINV (28–52%). So the EXIT rows' zeros decide nothing about write-backs at CTA exit. R138's harness had 64 more barriers per CTA (its flood warps' own) and two CTAs per SM; this one has 32 barriers per SM. With batch 109, a likely reading is that a live barrier's state is held outside its bytes and written back only on eviction or `inval`, which barrier pressure supplies.

## Job 23710657, batch 111: T833's `test-b`

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23710657 (`job-hopper111-i.sh`, `run111.sh`) ran on November 10 at 08:23:58–08:24:04 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build111/`): `../b300-2026-11-03/T833/test-b.cu` (md5 579333a9). It is the hardware session's host-only variant: it counts LIVE's live reads against each lane's sentinel and against the encodings. The probe kernel's SASS is identical to batch 109's. Two processes (all `SANITY OK`, `rc=0`; `out111/out111-90a-i/`). The job's GPU was its own.

**Results** (both processes identical; no timeouts).
- **LIVE's live reads:** after `init`, after phase 0 and after phase 1, each 4,800 of 4,800 equal to the lane's pre-init sentinel, and 0 equal to either encoding.
- **LIVE's final value:** `0x7ffff800001ffffe` in 4,800 of 4,800.
- **Every other row's final value:** as in batch 109; FRESH1 and PHASE2 equal `0x7ffff800001ffffe` in all 4,800, the other rows in none.
- **What follows:** on the H200 a live barrier's bytes never showed its state at any of the three points. The state reaches the bytes only through `inval` (or a later write-back, R138).

## Job 23710701, batch 112: T834's `test-b`

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23710701 (`job-hopper112-i.sh`, `run112.sh`) ran on November 10 at 08:27:33–08:27:42 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build112/`): `../b300-2026-11-03/T834/test-b.cu` (md5 8c5d3450). It is the hardware session's variant, written because batch 110's same-CTA calibration was silent: 256 threads per CTA, with warps 1–7 (224 lanes) each cycling a flood barrier of their own outside W through 64 rounds of `arrive.expect_tx`, a 256-byte bulk copy and a bounded wait, then `inval`, from the CTA's start. Two processes under 120 s kills (all `SANITY OK`, `rc=0`; `out112/out112-90a-i/`, SASS `sass112/`). `blocks_per_SM=1`; no flood timeouts. The job's GPU was its own.

**Results** (2,703,360 word-trials per line, both processes alike).
- **SAME_TX at victim spin 8,192:** the same-CTA store after the observed phase lost 2 of 2,703,360 in each process, overwritten by `0xfffff800001ffffe` (the one-phase encoding).
- **0 everywhere else:**
  - SAME_TX at spins 0 and 2,048, and SAME_NAT;
  - every victim count in every row, including EXIT_TX and EXIT_NAT (8.1 M victim words per row per process), INVAL and CTRL.
- **What follows:** barrier pressure made the same-CTA write-back appear, but at about 7 × 10⁻⁷, far below R138's 28–52%. Against that rate the EXIT rows' zeros are a weak null. The SAME rows here re-initialize a word whose predecessor CTA left its barrier live, while R138's harness re-initialized a live barrier's word within one CTA every trial. The near-absence here is consistent with CTA exit retiring a live barrier's state, but this calibration is too weak to show it.

## Job 23711267, batch 113: T836 and T837, each with the hardware session's `test-b`

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23711267 (`job-hopper113-i.sh`, `run113.sh`) ran on November 10 at 09:20:38–09:20:59 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build logs (`build113/`):
- `../b300-2026-11-03/T836/test.cu` (md5 94dfa0b6) and its `test-b.cu` (md5 90f0d147: the reload's address depends on the anchor read);
- `../b300-2026-11-03/T837/test.cu` (md5 54e5c9af) and its `test-b.cu` (md5 6b5869e6: row 3's stores volatile and its G read dependent on S).

Both `test-b`s exist because ptxas reordered the question rows' weak accesses (`../b300-2026-11-03/T836/sass-audit.txt`, `../T837/sass-audit.txt`). One process of each `test.cu`, two of each `test-b`, under 180 s kills (all `SANITY OK`, `rc=0`; `out113/out113-90a-i/`, SASS `sass113/`). The job's GPU was its own.

**T836** (74 clusters, 5,920,000 handoffs per row; no timeouts; staleS 0 in every row).

| row | test.cu stale | test-b stale (two processes) |
|---|---|---|
| 0 `fence.acquire.cta` | 5,179,976 | 5,179,979 / 5,179,983 |
| 1 restricted acquire | 5,179,982 | 5,179,984 / 5,179,979 |
| 2 `fence.acquire.cluster` | 0 | 0 / 0 |
| 3 restricted acquire, anchor read, reload (question) | 5,179,975 (anchor read after the reload, void) | 5,179,986 / 5,179,984 |
| 4 `fence.acquire.cta`, anchor read, reload | 5,179,976 | 5,179,985 / 5,179,986 |

**T837** (66 clusters, 6,600,000 handoffs per line). Flood 0 opened neither window: G 9 stale, S 0. Floods 1 and 2, all three processes alike except row 3:

| row | staleG flood 1 | staleG flood 2 | staleS flood 1 | staleS flood 2 |
|---|---|---|---|---|
| 0 G, no fence, relaxed | 99.4% | 88.2–88.8% | | |
| 1 G, restricted thread release | 45.5–45.7% | 78.1–78.4% | | |
| 2 G, restricted proxy release | 45.6–46.4% | 91.2–91.3% | | |
| 3 G+S anchored (test.cu, reordered, void) | 87.6% | 92.8% | 0 | 0 |
| 3 G+S anchored (test-b) | 0 / 0 | 0 / 0 | 0 | 0 |
| 4 G, default arrive | 0 | 0 | | |
| 5 S, no fence, relaxed | | | 100% | 96.4–96.9% |
| 6 S, restricted thread release | | | 0 | 0 |
| 7 S, restricted proxy release | | | 0 | 0 |
| 8 S, `fence.acq_rel.cta` | | | 93.9–94.5% | 81.0–82.2% |
| 9 S, `fence.acq_rel.cluster` | | | 0 | 0 |

- **What follows for T836:** reading an in-domain word after the restricted acquire, even when it shows the new value, never made the later global reload fresh. Stale stayed at T387's 87.5% for both the restricted acquire and `fence.acquire.cta`.
- **What follows for T837:** the restricted thread and proxy releases publish the writer's own shared store through a relaxed cluster arrive, and `fence.acq_rel.cta` does not. Row 3's `test-b` zero changed the store kind and the reader together; batch 114 (`test-c`) separates them.

## Job 23711309, batch 114: T837's `test-c`

**Run.** Job 23711309 (`run114.sh`), November 10, 09:23:53–09:24:06 CST, two processes of `../b300-2026-11-03/T837/test-c.cu` (md5 9e097069). Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05; nvcc 13.2 `-O3` for sm_90a, empty build log; 66 two-CTA clusters, 6,600,000 handoffs per line; all `SANITY OK`, `rc=0`; the job's GPU was its own. It is test-b plus two controls for row 3's zero: v10 (G stored by `st.volatile`, restricted thread release, no anchor) and v11 (row 3's anchored volatile stores, no fence).

**Results** (floods 1 / 2, two processes).
- Row 3 (anchored, restricted release): 0 / 0.
- v10: G 45.4–46.1% / 76.3–77.4% stale, as row 1, so the store kind does not explain row 3's zero.
- v11: G 99.2% stale and S 94.3% / 98.2% stale, so the anchor alone does not.
- Flood 0: 0 throughout.

## Job 23711363, batch 115: T837's `test-d`

**Run.** Job 23711363 (`run115.sh`), 09:26:35–09:26:49 CST, two processes of `test-d.cu` (md5 64610a38). Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05; nvcc 13.2 `-O3` for sm_90a, empty build log; 66 two-CTA clusters, 6,600,000 handoffs per line; all `SANITY OK`, `rc=0`; the job's GPU was its own. It adds v12: row 1's writer (plain G, restricted release) with the reader first reading rank 1's never-written `smem[1]` through the cluster window, then G with the same address dependency. That is row 3's read delay without an observed in-domain store.

**Results** (floods 1 / 2). v12: 279 and 243 / 0 stale (about 4 × 10⁻⁵ in flood 1, against row 1's 45%). Row 3: 0 / 0. The read's delay closes most of the window.

## Job 23711450, batch 116: T837's `test-e`

**Run.** Job 23711450 (`run116.sh`), 09:28:46–09:29:05 CST, three processes of `test-e.cu` (md5 b3c87163). Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05; nvcc 13.2 `-O3` for sm_90a, empty build log; 66 two-CTA clusters, 6,600,000 handoffs per line; all `SANITY OK`, `rc=0`; the job's GPU was its own. It adds v13: v12 with G stored by `st.volatile`, row 3's store kind.

**Results** (flood 1). v13: 525, 457, 233 stale (6.1 × 10⁻⁵); v12: 340, 472, 317; row 3: 0, 0, 0. Flood 2: 0 throughout.

## Job 23711473, batch 117: T840

**Run.** Job 23711473 (`run117.sh`), 09:29:51–09:30:04 CST, two processes of `../b300-2026-11-03/T840/test.cu` (md5 35bdba26, unchanged; it supersedes T837). Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05; nvcc 13.2 `-O3` for sm_90a, empty build log; 66 two-CTA clusters, 6,600,000 handoffs per line; all `SANITY OK`, `rc=0`; the job's GPU was its own. Its SASS audit is `../b300-2026-11-03/T840/sass-audit.txt`: G before S in program order; the restricted thread release is `MEMBAR.ALL.CTA` + `FENCE.VIEW.ASYNC.S`.

**Results** (floods 1 / 2, two processes; flood 0 opened nothing: row 0 G 9, every other line 0).

| row | stale |
|---|---|
| 0 G, none | G 99.41% / 88.8–89.1% |
| 1 G then S, none | G 99.84% / 99.35–99.46% |
| 2 G then S, restricted thread release (question b) | G 81.99–82.40% / 87.41–87.62% |
| 3 G then Sx, restricted thread release (question b) | G 90.37–91.35% / 6.03–8.16% |
| 4 G then S, restricted proxy release | G 91.70–92.30% / 90.89–91.20% |
| 5 G then S, `fence.acq_rel.cluster` | 0 / 0 |
| 6 Sx, none | S 89.68–89.70% / 72.72–73.11% |
| 7 Sx, restricted thread release (question a) | 0 / 0 |
| 8 S, none | S 99.98% / 96.34–96.52% |
| 9 S, restricted thread release (question a) | 0 / 0 |
| 10 Sx, `fence.acq_rel.cluster` | 0 / 0 |
| 11 G, default arrive | 0 / 0 |

- **Question (b):** an in-domain store after the global store, behind the restricted thread release, did not order the global store for a reader that reads only the global word.
- **Question (a):** the restricted thread release published the writer's own shared store, by `st.shared` or through its own cluster window, in every handoff, where unfenced the store was stale in 73–100%.

## Job 23711518, batch 118: T837's `test-f`

**Run.** Job 23711518 (`run118.sh`), 09:31:28–09:31:48 CST, three processes of `test-f.cu` (md5 23e469da). Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05; nvcc 13.2 `-O3` for sm_90a, empty build log; 66 two-CTA clusters, 6,600,000 handoffs per line; all `SANITY OK`, `rc=0`; the job's GPU was its own. It adds v14, row 3's exact writer work (volatile G, then a volatile store to an unrelated shared word T, then the restricted release) with v12's reader (the never-written word, then G).

**Results** (flood 1). v14: 1,352, 495, 537 stale (1.2 × 10⁻⁴); v13: 492, 187, 869; row 3: 0, 0, 0. Flood 2: 0 throughout.

**What follows, over batches 113–118.** Row 3 (the reader observes S, written after G behind the restricted release, then reads G) read 0 stale G in 79.2 M flood-1 handoffs over twelve processes. With the read delay and the writer's work matched, the unobserved control leaves about 10⁻⁴. Batch 117's row 2 shows that without that observation G is stale in 82–88%.

## Job 23712002, batch 119: T844

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23712002 (`job-hopper119-i.sh`, `run119.sh`) ran on November 10 at 10:05:39–10:06:07 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build119/`): `../b300-2026-11-03/T844/test.cu` (md5 454e7c59, unchanged). Four processes under 180 s kills (all `SANITY OK`, `rc=0`; `out119/out119-90a-i/`, SASS `sass119/`, audited in `../b300-2026-11-03/T844/sass-audit.txt`):
- `./test 32 300` twice: one CTA per SM, grid 2,112;
- `./test 32 300 2` twice: two CTAs per SM, grid 4,224.

The job's GPU was its own.

**Results** (both processes of each residency alike; no timeouts).
- **Victims:** 0 lost in every mode. That is 20,275,200 per mode and process at one CTA per SM, and 40,550,400 at two.
- **CTRL, INVAL_TL (mode 3), PRELIVE (4), INVAL (5):** 0 lost in every trial bin, `t=0` included, at both residencies.
- **NOINV (1)** and **SELFN (2)**, losses by trial bin (`t=0` / `t=1` / `t>=2`; the overwriting value is always `0xfffff800001ffffe`):

| | one CTA per SM | two CTAs per SM |
|---|---|---|
| NOINV, warp 1's reload | 50.0% / 50.0% / 49.9% | 13.3% / 12.3% / 12.5% |
| NOINV, warp 0's later read | 99.9% / 99.9% / 99.9% | 24.8–24.9% / 23.1–23.2% / 23.5% |
| SELFN, warp 0's own reload | 0 / 0 / 2 of 608 M | 11.3% / 12.0% / 11.6% |
| SELFN, the later read | 99.97% / 99.97% / 99.97% | 40.6–40.7% / 41.7% / 42.6% |

**What follows.**
- A barrier left live (no `inval`) in this CTA has its state written back over a later store in most word-trials, with or without a re-init: `t=0` is a word's first life in its CTA and loses as much as later trials.
- Nothing a predecessor CTA left live ever reached its successor's bytes. No victim was lost in 364,953,600 first accesses after predecessors that exited with `W` live, and no legal successor (mode 3, `t=0`) was either.

## Job 23712126, batch 120: T845

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23712126 (`job-hopper120-i.sh`, `run120.sh`) ran on November 10 at 10:11:36–10:11:48 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build120/`): `../b300-2026-11-03/T845/test.cu` (md5 273bc848, unchanged). Two processes of `./test 64 600` under 180 s kills (all `SANITY OK`, `rc=0`; `out120/out120-90a-i/`, SASS `sass120/`, audited in `../b300-2026-11-03/T845/sass-audit.txt`). Grid 264 (two CTAs per SM), 64 trials per CTA: 324,403,200 word-trials per row and process. The job's GPU was its own.

**Results** (both processes alike; no `dead1`, no flood timeouts).
- **Rows 0 SELF_NONE, 1 SELF_FENCE, 2 XWARP_BAR, 3 PTL, 5 FRESH:** `stale` 0 and `dead` 0 in both transaction orders. Data lost 0 and late 0 in every delay bin.
- **Row 4 NOINV_RE** (life 2 re-initializes the live word, no `inval`):
  - `stale` 0 and `dead` 0;
  - `pre_true` 324,403,200 of 324,403,200 (life 1's live barrier answered parity 0 true before the re-init, so the detector reads a completed phase);
  - data lost 1.9% at delay 0 and 32.3% at 256–8,192 cycles; late 32.3–32.4%; overwriting value `0xfffff800001ffffe`.
- **What follows:** re-initialization after `inval` gave a fresh object with no write-back, in all four separator forms (same lane, behind a proxy fence, another warp after `bar.sync`, per-tile-lifetimes' sequence). A live re-init was fresh as an object, but the old life's state was still written over the reused word. No lost-update control fires on the H200: row 0's `dead` is 0, its init waiting on the inval as the SASS shows.

## Job 23712924, batch 121: T846

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23712924 (`job-hopper121-i.sh`, `run121.sh`) ran on November 10 at 10:36:02–10:36:10 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build121/`): `../b300-2026-11-03/T846/test.cu` (md5 d75df647, unchanged). Two processes of `./test` under 180 s kills (all `SANITY OK`, `rc=0`; `out121/out121-90a-i/`, SASS `sass121/`, audited in `../b300-2026-11-03/T846/sass-audit.txt`). Grid 132 (one CTA per SM), 256 rounds of one 16 KiB tensor store per arm, three repetitions. The job's GPU was its own.

**SASS** (this build). `put<0>` (every lane, as c70) has 256 `UTMASTG.3D`, one per round, with no `ELECT` / `BRA.U.ANY` loop; `put<1>` (lane 0) 32 under a uniform predicate in a loop; `put<2>` (`elect.sync`) 256 unpredicated (ptxas drops the elect predicate); `put<3>` (every lane twice) 64, two per loop round. It is the same lowering as my own 13.2 build in the gate.

**Results** (both processes alike).
- `bad_words` 0 in every arm, repetition and process.
- `cycles_per_round` means: arm 0 (every lane) 855.5–858.4; arm 1 (lane 0) 855.9–858.0; arm 2 (`elect.sync`) 856.2–857.5; arm 3 (every lane twice) 1,712.4–1,716.2. Maxima 1,103–1,113 in arms 0–2, 2,211–2,222 in arm 3.
- **What follows:** a whole-warp tensor store costs on the H200 what a one-lane store costs (arms 0, 1 and 2 within 0.3%), while the positive control, two stores per encounter, doubles the round (2.00×). So the harness resolves one extra issue, and the one-lane edit changes neither the issue count nor its latency here, as the SASS predicts.

## Job 23713593, batch 122: T848

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23713593 (`job-hopper122-i.sh`, `run122.sh`) ran on November 10 at 10:51:14–10:51:57 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build122/`): `../b300-2026-11-03/T848/test.cu` (md5 3070326c, unchanged). Two processes of `./test` under 120 s kills (all `SANITY OK`, `rc=0`, 40 rounds, no discarded launch, no timeout, 17.8 s each; `out122/out122-90a-i/`, SASS `sass122/`, audited in `../b300-2026-11-03/T848/sass-audit.txt`). 30 four-CTA clusters, 60 pairs; adjacent pairs were on one TPC by smid (2,400 of 2,400), split pairs never. 4,915,200 trials per row and process. The job's GPU was its own.

**Results** (both processes alike; S1 is the peer R's stage, S0 the producer P's).
- **Q and Q2, adjacent and split:** S1 and S0 old 0 and neither 0, and the rescan after 16,384 cycles 0, in every row and process. Q2's binary is identical to Q's (SASS audit), so it is a replicate.
- **C-adj:** 0 everywhere. **C-split:** S1 old in 2,016,953 and 2,020,000 trials (41.0–41.1%), 213.3–213.8 M words (1.06%), at most 1,104–1,184 words in one trial; S0 0.
- **C2:** old in every trial on both destinations: adjacent S1 67.0–67.1% of words, S0 67.0–67.2%; split S1 63.9–64.0%, S0 67.4%.
- **L-split** (C's flow with stamps): S1 old in 36.4–36.5% of trials; L-adj 0.
- **Rescan, every firing row:** every old word was still old 16,384 cycles later (persistent = late old; resolved 0, appeared 0, neither 0).
- **Stamps (L):** at the refill's issue, fill 1 had not yet completed in R in 42.4–42.5% of adjacent trials and 94.0% of split trials. Fill 2 completed in R after fill 1 in all but one trial (minimum margin 192–288 ns adjacent; −128 and 32 ns split).
- **What follows:** when the peer's consumer observed its own copy's completion before its handback, the refill never landed under fill 1 (Q and Q2: 0 in 9,830,400 trials per row and pairing over the two processes). When it did not (C-split, C2), fill 1's bytes ended on top of the refill and stayed there, a persistent write inversion. On one TPC the inversion needed both consumers to skip the wait (C2): C-adj was quiet although the refill was issued before fill 1 completed in R in 42% of trials.

## Job 23713881, batch 123: T849, T850, T852, T854, T855, T856

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23713881 (`job-hopper123-i.sh`, `run123.sh`) ran on November 10 at 10:58:50–10:59:25 CST. Built with nvcc 13.2 `-O3` for sm_90a (`build123/`; T849 and T854 logs hold only front-end warnings #550 and #186). Sources, unchanged: `../b300-2026-11-03/T849/test.cu`, `T850/test.cu`, `T852/test.cu`, `T854/test.cu`, `T855/test.cu`, `T856/test.cu`. Two processes of each under 120 s kills (all `SANITY OK`, `rc=0`; `out123/out123-90a-i/`, SASS `sass123/`, audited in each test's `sass-audit.txt`). The job's GPU was its own; both processes of every test agree to within a few counts.

**T849, CTA-local observation order of two barriers** (98,304 trials per row and process). In every question row (kinds 0–5: fresh count one, count two with four writers, reused phases 8 and 9, cp.async noinc, bulk complete_tx), JOINT was 0. Marginals were 44.2–45.0%. Every same-order control fired, with JOINT 44.0–44.9%, and both spans bracketed both transitions in 100% of trials. The relaxed rows are bit-identical binaries to the acquiring ones and gave the same counts.

**T854, three-barrier cycles** (65,536 trials per row and process). The question JOINT was 0 in both orientations. Question marginals were 43.5–48.4%, question pairwise catches 11.9–14.4%, and all six acyclic controls fired at 12.0–13.7%. Spans were 100%. Relaxed rows are replicates, as in T849.

**T850 and T852, cp.async completion to an unfenced bulk store** (2,640,000 trials per row and launch, three launches).
- T850: ST stale 52.3–61.4%; EARLY exactly 50.00% in every launch; STF, STC, CP, CPW and CPC 0; other 0.
- T852: ST, STL, STR and EARLY stale in 100% of trials in every launch; STF, STC, CP, CPW and CPC 0; other 0. STR is ST's binary.

**T855, live-word loads.** In both forms (native, TX), LIVE_LOAD gave early 0 and timeout 0 over 4,325,376 phases and 1,107,296,256 live loads. DUMMY_LOAD and QUIET gave 0. EARLY_COMPLETE_CAL fired 281,149,440 times, exactly 65 per phase. The checksums XOR to 0 because the 132 CTAs compute identical values; the README leaves the checksum unconstrained.

**T856, cross-warp invalidation** (8,650,752 trials per row, delay and process). OTHER_INVAL, OWNER_INVAL and DATA_CTRL lost 0 at delays 0, 512, 2,048 and 8,192. NO_INVAL lost the sentinel to `0xfffff800001ffffe`: first_lost 9,337–57,245 (0.11–0.66%) and later_lost 51,971–57,311 (0.60–0.66%). No timeouts.

## Job 23714275, batch 124: T857, T859

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23714275 (`job-hopper124-i.sh`, `run124.sh`) ran on November 10 at 11:09:09–11:09:38 CST. Built with nvcc 13.2 `-O3` for sm_90a (`build124/`; logs hold only front-end warning #550). Sources, unchanged: `../b300-2026-11-03/T857/test.cu` (md5 84102e1e) and `T859/test.cu`. Two processes of each under 120 s kills (all `SANITY OK`, `rc=0`, `no error` on every launch; `out124/out124-90a-i/`, SASS `sass124/`, audited in each test's `sass-audit.txt`). 264 CTAs (two per SM), 20,000 trials of 256 words per CTA: 1,351,680,000 words and 5,280,000 trials per repetition, three repetitions per ARM. The job's GPU was its own.

**Results** (both tests and processes alike).
- **ARM 0 CAL** (st.shared, release arrive, no fence), in its first and last runs: stale 99.81–99.83% of words, in 99.990–99.998% of trials (118–511 fresh trials per repetition).
- **ARMs 1–3:** stale 0 in every repetition and process. T857: C92 (cp.async + cp.async.mbarrier.arrive + arrive), NOINC (.noinc only), CA (cp.async.ca). T859: C92 and NOINC with zero-fill on even trials, and ZFONLY (zero-fill trials only).
- **ARMs 4–5** (issuer fence): 0.
- **What follows:** a non-bulk cp.async's shared write, fetched or zero-filled, completed through its mbarrier (with or without the thread's arrive), was never missed by another thread's unfenced bulk store: 0 of 8.1 G words per arm over the two processes. In the same binary, generic stores handed over the same way were missed in 99.8% of words.

## Job 23714408, batch 125: T860

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23714408 (`job-hopper125-i.sh`, `run125.sh`) ran on November 10 at 11:27:02–11:27:20 CST. Built with nvcc 13.2 `-O3` for sm_90a (`build125/`; the log holds only front-end warning #550): `../b300-2026-11-03/T860/test.cu` (md5 e681f8a7, unchanged). Two processes under 120 s kills (all `SANITY OK`, `rc=0`, `no error` on every launch; `out125/out125-90a-i/`, SASS `sass125/`, audited in `../b300-2026-11-03/T860/sass-audit.txt`). The geometry is T857's: 1,351,680,000 words per repetition, three repetitions per ARM. The job's GPU was its own.

**Results** (both processes alike).
- **ARM 0 CAL**, in its first and last runs: stale 99.82–99.84% of words, in 99.995–99.998% of trials.
- **ARM 1 C92:** 0.
- **ARM 2 DRAINARR** (dummy cp.async to scratch, 2,048-cycle spin, st.shared of the stage, cp.async.mbarrier.arrive, release arrive): 0.
- **ARM 3 DRAINWAIT** (as ARM 2 with cp.async.wait_all in place of the async arrive): 0.
- **ARMs 4–5** (issuer fence): 0.
- **What follows:** generic stores written exactly as CAL's, but followed by a cp.async completion mechanism (the async arrive or wait_all on unrelated, already-landed copies) before the release arrive, were never missed by the unfenced bulk store: 0 of 8.1 G words per arm over both processes. Without that mechanism they were missed in 99.8%.

## Job 23715379, batch 126: T861

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23715379 (`job-hopper126-i.sh`, `run126.sh`) ran on November 10 at 11:28:07–11:28:53 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build126/`): `../b300-2026-11-03/T861/test.cu` (md5 6862c978, unchanged; T848 with an unbounded wait loop). Two processes under 120 s kills (all `SANITY OK`, `rc=0`, 40 rounds, no discarded launch, no timeout, 19.9 s each; `out126/out126-90a-i/`, SASS `sass126/`, audited in `../b300-2026-11-03/T861/sass-audit.txt`). The geometry is T848's: 30 clusters, 60 pairs, adjacent pairs on one TPC in 2,400 of 2,400, split pairs in none, 4,915,200 trials per row and process. The job's GPU was its own.

**Results** (both processes alike).
- **Q and Q2, adjacent and split:** S1 and S0 old 0, neither 0, rescan 0.
- **C-adj and L-adj:** 0. **C-split:** S1 old in 51.2% of trials (265.8–265.9 M words, 1.32%); S0 0.
- **L-split:** S1 old in 27.0% of trials.
- **C2:** old in every trial on both destinations. Adjacent S1 67.9% of words, split S1 65.6–65.7%, split S0 66.6%.
- **Rescan, every firing row:** every old word persisted (resolved 0, appeared 0).
- **Stamps:** at the refill's issue, fill 1 had not completed in R in 26.0% of adjacent and 88.4–88.6% of split trials. Fill 2 completed after fill 1 in all but one trial (minimum margin 192–288 ns adjacent; −128 and 32 ns split).
- **What follows:** T848's batch-122 outcome repeats with the quiet loop. Q is never old once each destination observes its own fill-1 completion before the handback; C-split's inversion is somewhat more frequent here (51% against 41%).

## Job 23715724, batch 127: T862

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23715724 (`job-hopper127-i.sh`, `run127.sh`) ran on November 10 at 11:42:14–11:42:37 CST. Built with nvcc 13.2 `-O3` for sm_90a (`build127/`; the log holds only front-end warning #550): `../b300-2026-11-03/T862/test.cu` (md5 5813e031, unchanged). Two processes under 120 s kills (all `SANITY OK`, `rc=0`, `no error` on every launch; `out127/out127-90a-i/`, SASS `sass127/`, audited in `../b300-2026-11-03/T862/sass-audit.txt`). The geometry is T857's (1,351,680,000 words and 5,280,000 trials per repetition, three repetitions per ARM). Every trial is binned by D = issuer's clock after its wait − writer's clock after its last stage store. The job's GPU was its own.

**Results over both processes** (stale words, and trials / stale words per D bin in cycles):
- **CAL** (first and last runs): 28.7% of words, 83.2% of trials. D 32–63: 61.5 M trials, 4.54 G stale words. D 64–127: 1.87 M, 112.8 M. (The clock read and its store slow CAL against T860's 99.8%.)
- **SPIN64:** D 128–255: 17.1 M trials, 464,210 stale words; D 256–511: 14.6 M, 0.
- **SPIN128:** D 128–255: 1.89 M, 442; D ≥ 256: 0.
- **SPIN256:** 0, all at D ≥ 256.
- **SPINRND:** D 128–255: 3.52 M, 152,736; D ≥ 256: 0.
- **DRAINARR:** 0 in every bin (D 128–255: 1,912 trials; 256–511: 6.65 M; 512–1,023: 25.0 M).
- **DRAINWAIT:** 0 in every bin (D 128–255: 183,920 trials; 256–511: 29.6 M; 512–1,023: 1.85 M).
- **MEMBAR** (`fence.acq_rel.cta` before the arrive, a diagnostic): D 64–127: 2.53 M trials, 26.9 M stale words; D 128–255: 13.0 M, 10.9 M; D ≥ 256: 0.
- **CALFENCE:** 0.
- **What follows:** with no async step, stale words fall off with D and vanish by D ≥ 256. Both cp.async completion steps were never stale, including in the 128–255 bin where SPIN64, SPINRND and MEMBAR were. At equal D, a `fence.acq_rel.cta` (MEMBAR.ALL.CTA) left 0.84 stale words per trial, against 0.027 for a plain spin.

## Job 23715870, batch 128: T863

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23715870 (`job-hopper128-i.sh`, `run128.sh`) ran on November 10 at 11:54:45–11:54:52 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build128/`), from `../b300-2026-11-03/T863/test-b.cu` (md5 5f310a30). That is the proposal with its header clock read through `cudaDevAttrClockRate`, because CUDA 13 removed `cudaDeviceProp::clockRate` and `test.cu` does not compile. (An earlier submission, job 23715845, was cancelled before it ran, when the first build failed.) Two processes under 240 s kills (all `SANITY OK`, `rc=0`; `out128/out128-90a-i/`, SASS `sass128/`: `UBLKCP` in every template instance). Grid 264, two CTAs per SM, 64 victims per CTA, three launches per row: 50,688 victims per row and process. The globaltimer step is 32 ns, the clock 1.98 GHz. The job's GPU was its own.

**Results** (both processes alike; victim latency in cycles).
- **16 KiB victim, no flood:** p50 1,074–1,076, p99 1,788–1,789, max 3,439–3,868.
- **16 KiB victim, flood 1 (8 KiB copies, 12 in flight per CTA):** p50 10,231–10,261, p99 17,625–17,692, max 24,494–25,895; flood 4,799–4,842 GB/s.
- **16 KiB victim, flood 2 (2 KiB copies, four times the requests):** p50 10,182–10,276, p99 17,400–17,405, max 23,614–25,244; flood 4,758–4,780 GB/s.
- **256-byte victim:** no flood p50 332–333, p99 1,166–1,181; flood 1 p50 2,868–2,951, p99 11,944–11,957, max 18,684–19,103; flood 5,046–5,059 GB/s.
- **Every row:** completed 50,688 of 50,688, timeouts_20ms 0, late 0, never 0, stuck 0.
- **What follows:** the flood saturated the H200's copy path at about its memory bandwidth and raised victim latency 9–10× (p50 and p99). Yet every victim was serviced within 26,000 cycles (13 µs), about 1/1,500 of the 20 ms deadline.

## Job 23716110, batch 129: T864

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23716110 (`job-hopper129-i.sh`, `run129.sh`) ran on November 10 at 12:17:04–12:17:32 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build129/`): `../b300-2026-11-03/T864/test.cu` (md5 4225017c, unchanged). Two processes under 120 s kills (all `SANITY OK`, `rc=0`; `out129/out129-90a-i/`, SASS `sass129/`, audited in `../b300-2026-11-03/T864/sass-audit.txt`). 66 two-CTA clusters, 20,000 epochs per launch, two launches per row: 2,640,000 epochs per row and process. No aborted cluster; no same-SM cluster. The job's GPU was its own.

**Results** (epochs with a stale word; both processes alike).
- **RDSM route** (payload in the peer CTA's shared memory), SYNC and TX relays: DIRECT, CHAIN, CHAIN_RLX, CHAIN_SPIN and BARE all 0 of 2,640,000; LATE 100%.
- **GLB route** (global payload):
  - DIRECT, CHAIN, CHAIN_RLX and CHAIN_SPIN: 0 of 2,640,000.
  - BARE: 33.9% (SYNC) and 10.1–10.2% (TX).
  - LATE: 99.91–99.94%.
- **The test's verdict line, every relay and route:** UNCALIBRATED (CHAIN_RLX 0).
- **SASS (13.2):** DIRECT, CHAIN and CHAIN_RLX are bit-identical in both routes (and BARE too on RDSM). P's local `.release.cta` arrive is a bare `SYNCS.ARRIVE.TRANS64.A1T0` after the payload stores, with no fence, and the acquire and relaxed waits compile alike. GLB BARE differs only in placement: ptxas schedules the relaxed arrive above the last payload `STG`s (SYNC: arrive at 0x22f0, stores at 0x2320–0x2350; TX: 0x2420 against 0x2450–0x2480).
- **What follows:** with the stores in program order before a fence-free local arrive, no relaxed reader in the same CTA ever read a stale remote-shared or global word: 0 of 10.6 M epochs per route over the four identical rows. The meter shows P's stores still unacknowledged at C's read in 99% of logged epochs. The only stale reads came where ptxas itself moved the arrive above the stores (GLB BARE), and LATE's deliberate inversion.

## Job 23716493, batch 130: T865

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23716493 (`job-hopper130-i.sh`, `run130.sh`) ran on November 10 at 12:27:57–12:28:07 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build130/`): `../b300-2026-11-03/T865/test.cu` (md5 a6e3d6e5, unchanged). Two processes under 120 s kills (all `SANITY OK`, `rc=0`; `out130/out130-90a-i/`, SASS `sass130/`, audited in `../b300-2026-11-03/T865/sass-audit.txt`). 132 CTAs in 66 two-CTA clusters, 64 trials per CTA in modes 0 and 1. The job's GPU was its own.

**Results** (both processes alike; completions are per destination and operation).
- **Mode 0 (the question: the issuer never waits):** complete 8,448 (Q = 1), 33,792 (Q = 4) and 135,168 (Q = 16), all of them. Stalls 0, mismatch 0, marker_timeout 0. False polls after the issue marker 126–144, 9,147–9,365 and 114–190. Longest single poll 744–1,505 cycles.
- **Mode 1 (reference, issuer waits):** all completed, stalls 0, mismatch 0.
- **Mode 2 (calibration, count two with one arrival):** stalls 132 of 132 CTAs in every Q, complete 0, mismatch 0.
- **What follows:** a finite queue of up to 16 bulk multicasts, whose issuer never waited, reached both destinations and signalled each destination's own barrier, every time. The calibration shows the observer reports a stall when completion is impossible.

## Job 23716835, batch 131: T868

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23716835 (`job-hopper131-i.sh`, `run131.sh`) ran on November 10 at 12:40:27–12:40:36 CST. Built with nvcc 13.2 `-O3` for sm_90a, empty build log (`build131/`): `../b300-2026-11-03/T868/test.cu` (md5 38722724, unchanged). Two processes under 120 s kills (both `SANITY OK`, `rc=0`; `out131/out131-90a-i/`, SASS `sass131/`, audited in `../b300-2026-11-03/T868/sass-audit.txt`). 132 CTAs, 128 trials per CTA; each trial's 64 `cp.async.cg` copies (16 B each, run-time source size 0 or 16) end in one `cp.async.mbarrier.arrive.noinc` on a count-one barrier.

**Results** (both processes alike, for source size 0 and for source size 16).
- **Mode 0 (the question: the issuer never waits):** complete 16,896 of 16,896, stalls 0, mismatch 0. With source size 0 every one of the 1,024 destination bytes read 0 over its 0xffffffff initialization; with size 16 each read 0x5a5a5a5a. Longest observation 1,189–1,680 cycles.
- **Mode 1 (reference, issuer waits):** complete 16,896, stalls 0, mismatch 0.
- **Mode 2 (calibration, count two with one arrival):** stalls 132 of 132 CTAs, complete 0, in both source sizes.
- **What follows:** a zero-source `cp.async` writes its zero-filled destination and its tracked arrival is serviced while the issuer never waits, as the 16-byte copy is.

## Job 23726921, batch 132: T870, T873, T874

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23726921 (`job-hopper132-i.sh`, `run132.sh`) ran on November 10 at 16:53:54–16:54:22 CST, with the GPU to itself (0 MiB at the start). Built with nvcc 13.2 `-O3` for sm_90a, empty build logs (`build132/`): `../b300-2026-11-03/T870/test.cu` (md5 c6de6516), `../b300-2026-11-03/T873/test.cu` (md5 17c86046) and `../b300-2026-11-03/T874/test.cu` (md5 100df914), all unchanged. Two processes each under 120 s kills (T873: 300 s); all `SANITY OK`, `rc=0` (`out132/out132-90a-i/`, SASS `sass132/`).

**Results** (both processes alike).
- **T870 (fit-peer-capacity).**
  - Shapes smem-occ1, 2, 4, 8 (K = 132, 264, 528, 1,056) and thr1024 (K = 264).
  - fit-idle: 20 reps per shape and process, 0 timeouts. fit-hog: 40 reps, 0 timeouts, with 2,640–21,120 late starts after a foreign CTA exited (the window opened).
  - over-idle (K + 1): timed out in 3 of 3 reps per shape, so the API's K is the H200's capacity.
- **T873 (coherent-load price in c52's grouped gather).**
  - In all 9 (dimension, table) rows of both processes, the coherent/NC ratio had median 0.9994–1.0021 and 90th percentile at most 1.0055, beside a null of median 0.9981–1.0038.
  - The delayed control opened sensitivity in every row (10th percentile 1.11–1.32).
  - all_correct 1, zero_rows_preserved 1.
- **T874 (non-coherent images across events and graph nodes).**
  - Modes 0, 1 and 2: 0 non-current words in 260.0 M qualified reads per mode and process; prime_wrong 0.
  - Calibration: stale in 100% at every delay, including the adaptive one (434,444 and 435,323 cycles, above the largest question gap of 173,179), with matched_window=1.

## Job 23727454, batch 133: T875, T877

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23727454 (`job-hopper133-i.sh`, `run133.sh`) ran on November 10 at 17:05:50–17:06:01 CST, with the GPU to itself. Built with nvcc 13.2 `-O3` for sm_90a, empty build logs (`build133/`): `../b300-2026-11-03/T875/test.cu` (md5 9db7a1a5) and `../b300-2026-11-03/T877/test.cu` (md5 5aae1ee7), unchanged. Two processes each under 120 s kills (T877: 300 s); all `SANITY OK`, `rc=0` (`out133/out133-90a-i/`, SASS `sass133/`).

**Results** (both processes alike).
- **T875 (cluster-count-fragment).**
  - Cluster size 2: K = 66 clusters, grid 262. Size 4: K = 30, grid 154.
  - FULL (calibration): 0 of 5 reps admitted a probe while the K clusters held, per size and process.
  - FRAG: young resident 52–65 (size 2) and 26–30 (size 4). Every rep with Y < K (50 of 50 for size 2; 47–48 of 50 for size 4) had a probe, so STUCK_below_K is 0. Longest probe latency 1.3 µs.
- **T877 (coherent index-load price in the captured bulk scatter).**
  - In all 5 configurations of both processes, the coherent/NC ratio had median 0.9992–1.0016 and 90th percentile at most 1.0044, beside a null of median 0.9989–1.0007.
  - The delayed control opened sensitivity in every row (10th percentile 1.11–1.92).
  - all_correct 1, zero_rows_preserved 1.

## Job 23734114, batch 134: T879, T880, T881

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (CUDA 13020). Job 23734114 (`job-hopper134-i.sh`, `run134.sh`) ran on November 10 at 17:54:37–17:56:50 CST, with the GPU to itself (0 MiB at the start). Built with nvcc 13.2 `-O3` for sm_90a (`build134/`; T881 adds `-lcuda`): `../b300-2026-11-03/T879/test.cu` (md5 3c40648b; warning #550 only), `../b300-2026-11-03/T880/test.cu` (md5 f44efc2f) and `../../tests/T881/test.cu` (md5 c6cf03eb), all unchanged. T879 and T880: two processes each under 120 s kills. T881: three timing processes, then `--emit-cubin 0..3`. All `SANITY OK`, `rc=0` (`out134/out134-90a-i/`, SASS and decoded JIT images in `sass134/`).

**Results.**
- **T879 (quiet-spin gate).**
  - LB calibration (1,1) = 75,183 and 69,658 of 2,112,000 (3.56% and 3.30%).
  - All five question rows had 0 instances with any nonzero read in both processes. The spin rows had 0 early exits, the negative control 0, and there were no rendezvous timeouts.
  - The SASS (13.2, sm_90a) matches the 13.3 sm_90a audit: the pure weak spin is deleted and its store ungated; the relaxed and volatile spins keep the gate; `V_SPIN_W`'s load is hoisted; `V_ONE_W` is a predicated STG.
- **T880 (write-to-write causality through a release/acquire link), mode 6.** Totals over two processes, inversions counted only when the later strong re-read agrees (it agreed every time):
  - link 0 (calibration): 11,560 inversions in 131.7 M chained trials (8.8e-5);
  - link 1 (`st.release`/`ld.acquire`): 0 in 107.1 M;
  - link 2 (fences): 0 in 89.6 M;
  - link 5 (link 0 padded to link 2's cycles, T1 1,860 and T2 1,813): 11 in 87.5 M (1.3e-7), so the delay alone leaves a small window;
  - link 3 (release only): 0 in 109.3 M;
  - link 4 (acquire only): 9,856 in 130.5 M (7.6e-5, the calibration's rate).
  - At link 5's rate, link 1 would expect about 13.5 inversions and link 2 about 11.3; both read 0.
- **T880, mode 9.** Link 0 inverted 1,407 times in 113.8 M (1.2e-5), but link 5 read 0 in 63.7 M, so mode 9's question zeros (link 1: 0 in 75.2 M; link 2: 0 in 64.3 M) decide nothing.
- **T880 SASS.** The store under test is `@!P0 STG` on the poll's compare with s == 1, after the link-2 fence, with no clock wait, as on the B300.
- **T881 (the barrier before tma-scale's stmatrix).**
  - Every arm checked exactly at grids 132, 528 and 2,112 (0 mismatches).
  - The timing logs' image fingerprints equal the dumped cubins': arms 0 and 1 8,480 bytes, fnv64 56b68be220bc1a8b; arm 2 8,480 bytes, 5bc0177820e14d86; arm 3 14,624 bytes, ccd5dc6e00f5e9e9.
  - Batches were 64 launches, the program's cap, not about 1 ms.
  - Arm 3 (the timer control) was slower than the bases at every grid in all three processes: p10 +4.5% to +10.8%.
  - The A/A band was p10 −0.16% to +0.65% and min −0.34% to +0.70%.
  - Arm 2 against the mean of the bases was p10 −0.41% to +0.65% and min −0.36% to +0.93%. It was about +0.5% at grid 132, negative at grid 528 and +0.1% to +0.9% at grid 2,112.
  - The JIT images (sm_90, decoded in `sass134/`) unroll the four-pass loop. In arm 2 the barrier becomes one NOP per pass and the code is rescheduled (20 registers against 21). Arm 3 becomes 256 NOPs with no loop. No warp-sync or barrier instruction is added.

## Job 23736528, batch 135: T882

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23736528 (`job-hopper135-i.sh`, `run135.sh`) ran on November 10 at 18:11:26–18:11:40 CST, with the GPU to itself (0 MiB at the start). Built with nvcc 13.2 `-O3` for sm_90a (`build135/`, warning #550 only) from `../../tests/T882/test.cu` (md5 c382c12a), unchanged. Two processes under 120 s kills; both `SANITY OK`, `rc=0`, with no scratch mismatches (`out135/out135-90a-i/`, SASS `sass135/`).

**Results** (both processes alike; 540,672 trials per arm and repetition).
- CAL: 99.98% of trials had a stale word, all at writer-to-issue delays D of 90–93 cycles.
- SPINRND (pure delay, D 209–560): 2.4% of trials stale. All were at D 209–267, where 10.2% of its trials were stale, and that fraction varies by exact cycle from 0% to 70%.
- NONEMPTYARR, NONEMPTYWAIT, EMPTYWAIT, EMPTYARR, PREWAITARR and PREWAITWAIT: 0 stale words. Their D: NONEMPTY 534–626, EMPTY 294–553, PREWAIT 640–716 (1st to 99th percentiles).
- MEMBAR (D 420–615): 0 stale. PROXYFENCE (D 90–152): 0 stale.
- The README's exposure test (exact cycles with at least 200 control trials, 10 stale and 0.5%, and 200 question trials) admits no cycle for any question arm, with SPINRND, CAL or MEMBAR as the control, so the nulls are weak.
- With the 200-trial floor dropped, 89 question-arm trials fell on cycles where SPINRND was stale (55 EMPTYARR, 19 PREWAITARR, 12 EMPTYWAIT, 3 PREWAITWAIT). About 49 stale were expected at SPINRND's per-cycle rates; none were stale. This is suggestive only, given the contention selection the README warns of.
- SASS (13.2 sm_90a): every arm lowers as on the B300. The empty `wait_all` is LDGDEPBAR + DEPBAR and the empty arrive is ARRIVES.LDGSTSBAR. No proxy fence appears in an unfenced reader.

## Job 23736901, batch 136: T885, T885 test-b, T886, T887, T888, T890, T892

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23736901 (`job-hopper136-i.sh`, `run136.sh`) ran on November 10 at 18:35:48–18:38:04 CST, with the GPU to itself. Built with nvcc 13.2 for sm_90a, with empty build logs (`build136/`).
- **Collectives.** `-O3` with `-DONLY=<row>`, one row per binary and per process, 30 s kills. Sources: `../../tests/T885/test.cu` (md5 75d25b66), `build136/T885/test-b.cu` (md5 d2079bb6), `../../tests/T886/test.cu` (md5 8ebb3d53) and `../../tests/T887/test.cu` (md5 202da3bd).
- **PDL.** `-O2`: `../../tests/T888/test.cu`, `../../tests/T890/test.cu` and `../../tests/T892/test.cu`, two processes each.
- **Status.** All `SANITY OK` and `rc=0`, including after each `HANG` (`out136/out136-90a-i/`, SASS `sass136/`).

**Results.**
- **Collectives** (660 CTAs × 8 = 5,280 CTA-trials per completed row).
  - **Original harness (T885, T887): the calibration fails.** The matched row 0 was held in all 5,280 trials, with values exchanged and lag ≈ 400,240 cycles. Lane 1's post-call spin keeps the warp, as on the B300.
  - **T885 test-b** (lane 1's spin sleeps): row 0 early in all 5,280 (lag 157–199 cycles, values exchanged). Row 1 held in all 5,280 (saw0 0). Row 2 (mask 0x3 against 0x2) held in all 5,280, with lane 0's value neither input.
  - **T886 row 0** (lane 1 first): early in all 5,280, with values exchanged.
  - **Hangs:** T885 rows 3 and 4, T886 rows 5 and 6, and T887 rows 7 and 8 all printed `HANG` in the first launch.
  - **SASS:** each collective stays a separate instruction at its own site. The matched and mask rows have `BRA.DIV`, with `WARPSYNC.COLLECTIVE` on the mask register before `SHFL.IDX`. The mode and family rows have a plain `WARPSYNC` on the mask register before each `SHFL.IDX`, `SHFL.BFLY` and `VOTE.ANY`.
- **T888 and T890 (PDL pending at exit)** match the B300 halves.
  - L042: the prerequisite read the dependent's pre-wait store in 51,072 of 51,072 reads.
  - The red rows were never short (uncalibrated).
  - T890's bulk calibration was short in all 51,072 overlapped trials, while the decisive and matched-spin rows were clean. The prerequisite's `wait_group.read 0` is `DEPBAR.LE SB0, 0x0` before `EXIT` here too.
  - Plain launch and no-trigger start: 0 of 51,200 short.
- **T892 (price of serializing a PDL dependent).** 132 SMs, prerequisite occupancy 2 CTAs/SM, 1,980 cycles/µs measured.
  - **Graph set** (one CUDA graph, 46 of 48 rows distinct). With the trigger at the prerequisite's start, PDL saved 0.28–0.44 µs per pair: 1.9–3.4% at 5 µs forwards with one wave, 1.0–1.9% with two; 1.0–1.3% at 20 µs with one wave, 0.5–0.7% with two; 0.1–0.4% at 80 µs. Without a trigger, PDL cost 0.07–0.12 µs per pair (−0.03% to −1.2%).
  - **Stream set** (all 48 rows distinct and GPU-bound): PDL saved 0.87–1.24 µs per pair, 0.4–9.4% (4.2–9.4% at 5 µs with one wave, 0.4–1.2% at 80 µs).
  - The two processes agree within 0.3 µs in every row.

## Job 23737933, batch 137: T893 test-b, T893 test-c, T894

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23737933 (`job-hopper137-i.sh`, `run137.sh`) ran on November 10 at 18:55:19–18:55:33 CST, with the GPU to itself. Built with nvcc 13.2 for sm_90a, with empty build logs (`build137/`): `build137/T893/test-b.cu` (md5 35b47766; the bulk-pending-at-exit rows held), `build137/T893/test-c.cu` (md5 2a3b1b65; test-b plus rows 10 and 11), both at `-O2`, and `../../tests/T894/test.cu` (md5 ee8bb346) at `-O3`. Two processes each, all `SANITY OK` and `rc=0` (`out137/out137-90a-i/`, SASS `sass137/`).

**Results.**
- **T893 (51,200 dependent trials per row, 51,072 overlapped).**
  - Red calibration (row 0): short in 1,495–1,698 trials per process. The decisive wait row (1) and the delay-matched spin (2) were 0 (weak-covered); the wait took about 530 cycles.
  - Weak reference, plain launch (row 8) and no-trigger read-at-start (row 9): 0 short.
  - test-c rows 10 (no trigger, wait, then read) and 11 (matched spin): 0 short (uncalibrated, since row 9 did not fire).
  - Unlike the B300, where row 9 was short in 88–95% of trials, a dependent started by its prerequisite's completion saw every reduction on the H200.
- **T894 (132 CTAs per launch, 124 launches).** The no-barrier calibration fired (135,168 early reads at 33, 48 and 64 threads; 270,336 at 80). Every question row (count omitted, runtime zero, runtime rounded count; sync and popc/and/or reductions; three predicate patterns) had 0 errors and 0 early reads in both processes.

## Job 23738215, batch 138: T895

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23738215 (`job-hopper138-i.sh`, `run138.sh`) ran on November 10 at 18:56:56–18:57:03 CST, with the GPU to itself. Built with nvcc 13.2 `-O3` for sm_90a (`build138/`, empty log) from `../../tests/T895/test.cu` (md5 3d52dd2c), unchanged. Two processes under 60 s kills, both `SANITY OK` and `rc=0` (`out138/out138-90a-i/`, SASS `sass138/`).

**Results** (528 CTAs per row, both processes alike, `invalid` 0).
- One warp's k repeated `barrier.arrive` (k = 2, 3, 4) plus the waiter's sync at count 32(k+1) completed with no rescue (bucket 0) in 528 of 528 CTAs. So did k = 1 and the tma-scale row (four arrivals, then a second sync by warp 1).
- Each extra control needed exactly one rescue (bucket 1 in 528 of 528).

## Job 23738348, batch 139: T896

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23738348 (`job-hopper139-i.sh`, `run139.sh`) ran on November 10 at 19:01:16–19:01:25 CST, with the GPU to itself. Built with nvcc 13.2 `-O3` for sm_90a (`build139/`, empty log) from `../../tests/T896/test.cu` (md5 685a2b4d), unchanged. Two processes under 60 s kills, both `SANITY OK` and `rc=0` (`out139/out139-90a-i/`, SASS `sass139/`).

**Results.** 264 CTAs of 96 threads × 32 iterations, both processes alike. bad_popc 0, bad_and 0, bad_or 0 and ctas 264, across the popc (96), sync (64, two warps), AND (96) and OR (96) phases of barrier 1. The SASS has four distinct barrier-1 instructions with register counts and the full-CTA gate after the subset phase.

## Job 23738417, batch 140: T897

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23738417 (`job-hopper140-i.sh`, `run140.sh`) ran on November 10 at 19:11:34–19:11:42 CST, with the GPU to itself. Built with nvcc 13.2 `-O3` for sm_90a (`build140/`, empty log) from `../../tests/T897/test.cu` (md5 fa9e8d80), unchanged. Two processes under 120 s kills, both `SANITY OK` and `rc=0` (`out140/out140-90a-i/`, SASS `sass140/`).

**Results** (264 CTAs × 64 trials × 8 launches = 135,168 trials per row and round; two rounds per process; every row with 0 timeouts, 0 bad payloads and 0 phase errors).
- Mode 0 (bulk copy, delay, arrive, query, then expect): at delays of 512 and 4,096 cycles the first query read phase 0 incomplete in 135,168 of 135,168 trials, and the expectation then completed phase 0. At delays 0 and 64 every first query read complete.
- Mode 1 (native `complete_tx` first): negative in every trial. Mode 2 (copy after completion): true in every trial. Mode 3 (baseline): completed. Mode 4 (`expect_tx 0`): true in every trial.

## Job 23738715, batch 141: T899, T900

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23738715 (`job-hopper141-i.sh`, `run141.sh`) ran on November 10 at 19:18:37–19:18:48 CST, with the GPU to itself. Built with nvcc 13.2 `-O3` for sm_90a (`build141/`, empty logs) from `../../tests/T899/test.cu` (md5 1a2021f6) and `../../tests/T900/test.cu` (md5 2ed1ca65), unchanged. Two processes each, all `SANITY OK` and `rc=0` (`out141/out141-90a-i/`, SASS `sass141/`).

**Results.**
- **T899** (132 CTAs × 16 trials × 8 launches = 16,896 trials per row and round; two rounds per process; 0 timeouts, phase errors or bad payloads). Mode 0 (copy, expect 8192, warp arrive, query): first query true in 0 of 16,896. Mode 1 (expect 0 before the arrival, 8192 after): true in 16,896 of 16,896. Modes 2 and 3: true in every trial.
- **T900** (264 CTAs of 64 threads, 32 AND then 32 OR phases on barrier 1 at count 64): bad_and 0, bad_or 0, ctas 264 in both processes. AND phases alternated false and true, and OR phases true and false, all correct.

## Job 23739331, batch 142: T902, T903, T904, T905, T906, T907

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23739331 (`job-hopper142-i.sh`, `run142.sh`) ran on November 10 at 20:07:56–20:08:22 CST, with the GPU to itself (0 MiB at the start).
- **Builds.** nvcc 13.2 `-O3` for sm_90a (`build142/`, empty logs) from `../../tests/T90x/test.cu`, unchanged: T902 md5 5f8d5d44, T903 a35b1617, T904 b64701c8, T906 1f8efb7a and T907 f0da4008.
- **T905 exception.** nvcc 13.2 rejects T905's `.noftz` f32 forms (`build142/T905/build-90a-nvcc13.2.txt`). T905 (md5 b3de8343) ran as a CUDA 13.4.2 sm_90a binary built on Della (`build142/T905/build-test-134-90a.txt`; SASS `sass142/T905-test-134-90a.sass`). It reported runtime and driver versions consistent with minor-version compatibility under the 13.2 driver.
- **Processes.** Two each (one for T905), all `SANITY OK` and `rc=0` (`out142/out142-90a-i/`, SASS `sass142/`).

**Results.**
- **T902** (132 one-CTA clusters × 8 trials × 8 launches = 8,448 trials per row and round; two rounds per process; 0 timeouts, phase errors or bad payloads). Mode 0 (four copies, expect 16384, own-window warp arrive, query): first query true in 0 of 8,448. Mode 1 (runtime expect 0 before the arrival, 16384 after): true in 1,774–1,834 of 8,448, so all four signals were pending at the arrival in about a fifth of trials. Modes 2 and 3: true in every trial. The SASS has the own-window `UPRMT … 0x654` and `SYNCS.ARRIVE.TRANS64.RED.A1T0` route.
- **T903** (528 CTAs, 4 per SM, × 64 reps; f16 rows 512 × 2; 20 trials per row; every rendezvous on time).
  - The plain controls lost 2,681,727 and 2,682,004 of 2,703,360 updates, and 81,231 and 81,237 of 81,920.
  - Every bulk, generic and mixed row lost 0. Peak overlap was 528 of 528 (f16 510–512 of 512).
  - Subnormals: bulk `.add.f32` kept (0x00000002), `red` and `atom.global` `.add.f32` flushed (0x00000000; old value 0x00000001), and `atom.shared` kept (0x00000002).
- **T904** (132 SMs, grid 1,056; 7 samples of 10 launches; medians per launch).
  - The edit is free. B/A was 0.993, 0.987 and 0.997 (first process) and 0.996, 0.985 and 0.995 (second) at 64, 4,096 and 65,536 destination rows. C/A was 0.983–0.997, and D/A 0.978–0.991.
  - Medians: A 0.0430 ms (dense), 0.0356–0.0357 ms (middle) and 0.0530–0.0533 ms (sparse).
  - `mismatched` and `zero` were 0 in every cell of both processes, including A at about 1,024 concurrent bulk reductions per destination row.
- **T905** (13.4 binary). `red` and `atom` `.global.add.noftz.f32` and bulk `.add.noftz.f32` kept the subnormal (0x00000002; atom old value 0x00000001). The plain `red.add.f32` control flushed it (0x00000000).
- **T906** (132 CTAs, 256 launches per row, 2,162,688 trials per row and mode). Q0's one-shot query saw its own later copy in 2,162,688 of 2,162,688 in both modes. Q1–Q4 had early_true 0 in both modes and both processes. Unlike the B300, every row ran 256 launches within its 3 s budget.
- **T907** (132 CTAs × 4 classes; trials 132 per class and row; `bad` 0 and no INCONCLUSIVE row in either process).
  - In every old216/early_dec64 row (masks 15, 0, 3 and 12; windows 200 µs, 1 ms and 5 ms), `old_early` was 0 and `young_early` 132 in every class. young192 took the 64 free credits while the advertised old216 request waited. The old200 near-shortage rows read the same.
  - Controls: the affordable-old control (early_dec32) gave `old_early` 132 and `young_early` 0. The equal-demand control (old192) gave `old_early` 132 and `young_early` 0, exactly one finishing early.

## Job 23739965, batch 143: T5000 (collaborator test) and its test-b

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23739965 (`job-hopper143-i.sh`, `run143.sh`) ran on November 10 at 20:19:19–20:19:29 CST, with the GPU to itself. Built with nvcc 13.2 `-O3` for sm_90a (`build143/`, empty logs):
- `../../tests/T5000/test.cu` (md5 0bd5a198), unchanged; one process.
- `../b300-2026-11-03/T5000/test-b.cu` (md5 17967ee6), which reports and clears the occupancy query's error and retries it with the grid size set; device code unchanged. Two processes. All `SANITY OK` (`out143/out143-90a-i/`, SASS `sass143/`, 15 `MEMBAR.ALL.GPU` as in the B300 builds).

**Results.**
- **test.cu.** It stopped at the first launch check: `cluster misconfiguration at line 403`, `rc=1`, after falling back to 132/4 = 33 clusters. This is the same harness fault as on the B300.
- **test-b** (both processes `rc=0`, identical counts).
  - The query as written failed (`clusters=0`); with the grid size set it returned 30 clusters (384,000 trials per row, 0 timeouts). distinct_03, cross_tpc_03 and distinct_023 were 30/30.
  - ROW0 (detector) read 305 and 322 stale (0.08%). ROW4 (relay detector) read 0.
  - ROW1, ROW2a (562-cycle spin), ROW2b (1,615-cycle spin) and ROW5 (calibrations) read 0, and so did ROW3 and ROW6 (questions; ROW3 source-side mean 549 cycles).
  - The flag-path detector fired, but neither the relay detector nor any calibration did.

## Job 23740579, batch 144: T908

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23740579 (`job-hopper144-i.sh`, `run144.sh`) ran on November 10 at 20:33:57–20:34:04 CST, with the GPU to itself. Built with nvcc 13.2 `-O3` for sm_90a (`build144/`, empty log) from `../../tests/T908/test.cu` (md5 bacaaa13), unchanged. Two processes, `SANITY OK` and `rc=0` (`out144/out144-90a-i/`, SASS `sass144/`, the same `MUFU` forms as the B300 audit).

**Results.** In both processes (identical output) `inputs_total` = 7·2^32, and every instruction read `ptx_envelope=HOLDS`: 0 over the bound, 0 special mismatches, 0 subnormal outputs from `.ftz` forms. Every bin count, worst input and worst output is bit-identical to the B300 (`../b300-2026-11-03/T908/`) and the A100 (`../a100-2026-11-04/a64/`).

## Job 23740673, batch 145: T909, T910, T911 (test-b), T912, T913

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23740673 (`job-hopper145-i.sh`, `run145.sh`) ran on November 10 at 21:07:00–21:07:27 CST, with the GPU to itself.
- **Builds.** nvcc 13.2 `-O3` for sm_90a (`build145/`, empty logs), unchanged: T909 md5 b79a7073, T910 20795839, T912 6694c65e and T913 5c63fbd2.
- **T911.** Its question rows are held under the rule that only PTX-defined programs are tested: the early donor's `setmaxnreg.dec` runs at a different site from its warpgroup peers'. In their place ran `../b300-2026-11-03/T911/test-b.cu` (md5 b9b0f8f6), in which no CTA has an early donor.
- **Processes.** Two each, all `SANITY OK` and `rc=0` (`out145/out145-90a-i/`, SASS `sass145/`).

**Results.**
- **T909.** Both processes: imm_ne_runtime 75, 75, 13 and 72 of 128 (ex2.approx.ftz, ex2.approx, rcp.approx.ftz, lg2.approx.ftz), imm_ne_cr 0, no inconsistent run-time copies. `one_function=REFUTED` for all four, as on the B300 and A100. The SASS folds all 512 immediate sites (no MUFU in `imm`).
- **T910.**
  - Question rows: modes 1 and 2 were fresh in 1,048,576 of 1,048,576 in both passes of both processes.
  - Calibrations: mode 0 was old in every sample, and mode 7 (`nanosleep 32`) too. Mode 8 (`nanosleep 128`) left only 32 to 12,600 old, since the H200's copies mostly finish within that sleep.
  - Controls: modes 3 and 5 fresh, modes 4 and 6 old.
- **T911 test-b** (264 probe CTAs per row, 50 rows per process). Every row with a filler had all 264 probes co-resident with a filler CTA (12,672 per process), and `nonrotational` was 0 in every row of both processes. The no-early control served nothing before the sample in 13,200 of 13,200; there were no timeouts and no watchdog.
- **T912.**
  - Question rows: modes 1 and 2 left all 16,777,216 words OLD in three passes of both processes.
  - Calibration: mode 0 let the overwrite reach the later copies (929,920 to 986,388 words NEW; the tails of copies 5–7 NEW in all 512 CTAs), as did the delayed calibrations.
  - Control: `.read 0` all OLD.
- **T913.** No wrong-signed result or zero for any of the seven instructions. The counts are identical to the B300 and A100, including `judged_ex2` = 2^32 − 2^24 − 2.

## Job 23742681, batch 146: T914 test-b

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23742681 (`job-hopper146-i.sh`, `run146.sh`) ran on November 10 at 21:33:01–21:33:10 CST, with the GPU to itself.
- **Build.** nvcc 13.2 `-O3` for sm_90a (`build146/`; the only warning is an unused host function) from `../b300-2026-11-03/T914/test-b.cu` (md5 89a51735). That is `test.cu` with row 5 (`add.f32x2`, which ptxas rejects below sm_100) compiled only for sm_100+ and skipped on the host.
- **Processes.** Two, `SANITY OK` and `rc=0`, with identical output (`out146/out146-90a-i/`, SASS `sass146/`).

**Results.** These are identical to the A100 (`../a100-2026-11-04/a68/`), with every result inside N (`outsideN` 0, `outsideP` 0):
- **Fused (U==F for every element):** rows 0–2, 7 and 8.
- **Separate (U==S for every element):** rows 3, 4 and 6.
- **Row 5** skipped.
- **Agreement with the B300.** The choices per row are the same as on the B300 (`../b300-2026-11-03/T914/`).

## Job 23742709, batch 147: T915

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23742709 (`job-hopper147-i.sh`, `run147.sh`) ran on November 10 at 21:39:31–21:40:00 CST, with the GPU to itself. Built with nvcc 13.2 `-O3` for sm_90a (`build147/`, empty log) from `../../tests/T915/test.cu` (md5 431ad217), unchanged. Two processes, `SANITY OK` and `rc=0` (`out147/out147-90a-i/`, SASS `sass147/`).

**Results** (66 two-CTA clusters; 2,504,832 epochs per row in both processes; no aborted, time-cut or same-SM clusters).
- **Question rows.** DIRECT_X, CHAIN_X, CHAIN_CTA and CHAIN_RLX_X read 0 stale in every row.
- **Detector.** LATE_X read 100% (GLB flooded 99.997%).
- **Controls.**
  - BARE_X: 0 without the flood. Flooded: 1,508,633 and 1,511,088 (60%) on DSM, and 2,502,205 and 2,502,194 (99.9%) on GLB.
  - RLX_H: 0 in every row of both processes, including the flooded GLB rows, where W's stores were still unacknowledged at C's read in 91% of metered epochs.
- **Harness verdicts.** Flooded rows: "WINDOW OPEN WITHOUT A RELEASE ONLY". Unflooded: "WINDOW CLOSED".
- **SASS (13.2).** The same shapes as the B300 builds: the DSM RLX_H kernel is identical to CHAIN_CTA's, and on GLB the relaxed H arrive is hoisted above all eight payload stores.

## Job 23743076, batch 148: T917, T916, T919

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23743076 (`job-hopper148-i.sh`, `run148.sh`) ran on November 10 at 22:05:32–22:05:46 CST, with the GPU to itself. Built with nvcc 13.2 `-O3` for sm_90a (`build148/`, empty logs) from `../../tests/T9xx/test.cu`, unchanged: T916 md5 bb690c0a, T917 2538ba0f, T919 34188bda. Two processes each, `SANITY OK` and `rc=0` (`out148/out148-90a-i/`, SASS `sass148/`). The tensor tests ran only their unpaired form on Hopper, as designed.

**Results.**
- **T917** (16 four-CTA clusters, 2,048 trials per row, 99 rows per process; `neither` 0, no timeouts, `FINISHED`).
  - Mode 1 (question) read 0 A words at ranks 0 and 2 (67,584 trials each per process), and mode 0 read 0.
  - Mode 2 (overlap calibration) caught A persisting in 35,563 and 34,524 trials at rank 0 and 53,478 and 53,686 at rank 2, all through the late rescan.
- **T916** (2^18 threads × 256 iterations; 15 interleaved launches per variant).
  - Bits: E2 (`fma.rn(acc, corr, mul.rn(p, v))`) was bit-identical to U in both `l` and `acc` in both processes. E1 differed in 220,288 `acc` words (`l` identical). S differed in 2,496 `l` and 45,056 `acc` words, so the inputs separate the forms.
  - Time ratios to U (medians): E2 0.9989 and 1.0016, E1 0.9914 and 0.9903, S 1.0727 and 1.0728.
- **T919** (16 clusters, 2,048 trials per row, 99 rows per process; `neither` 0, no timeouts, `FINISHED`). Mode 1 (question) and mode 0 read 0 new source words at ranks 0 and 2. Mode 2 (early overwrite before EMPTY) put B into all four tail words in every trial at both ranks (67,584 of 67,584).

## Job 23744895, batch 149: T920 and its test-b, T922, T923, T924

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23744895 (`job-hopper149-i.sh`, `run149.sh`) ran on November 10 at 22:49:25–22:50:03 CST, with the GPU to itself.
- **Builds** (`build149/`): nvcc 13.2 `-O3` for sm_90a, from `../../tests/T9xx/test.cu` unchanged, plus T920's `test-b.cu` (`../b300-2026-11-03/T920/test-b.cu`).
  - md5: T920 8bbbc8b0, T920 test-b 8ad2f030, T922 580ceeb6, T923 dc0591ab, T924 ef1656c1.
  - The only warnings are T920's unused `lane`.
- **Processes:** two each, `SANITY OK` and `rc=0` (`out149/`).
- **SASS** (`sass149/`), as on the B300:
  - **T920:** the target `SYNCS.ARRIVE.TRANS64.RED` precedes the flag store. Mode 0 puts `MEMBAR.ALL.CTA; MEMBAR.ALL.GPU; ERRBAR; CGAERRBAR` between them. The query follows the poll exit.
  - **T922:** the question's B `PHASECHK` follows F's back-branch.
  - **T923:** row 4's `ISETP.GT` reads the 32-bit negation directly; ptxas 13.2 adds no `PRMT 0x9910` there.
  - **T924:** V0 issues two `LDG.E`, V1 one `LDG.E.64.STRONG.GPU`, and V2 puts a `MEMBAR.ALL.GPU` before its CAS.

**Results.**
- **T920 and test-b** (32 two-CTA clusters, then 32 four-CTA clusters with the receiver at rank 2; 131,072 trials per row): `missing=0` in every row of both processes, the no-sync calibration (mode 1) included. Inconclusive, as on the B300.
- **T922** (132 CTAs × 256 trials × 32 launches = 1,081,344 per row): the early-query calibration read B false in every trial at delays 128, 1,024 and 8,192. The question read B true in every trial, but the query is compiler-ordered after F's loop exit (CO).
- **T923:** `question_not_narrow=80` in both processes, all from row 4 (`neg.s16` → `setp.gt.s16`) at a = 0x8000, promoted under the sign-extension convention. Every other question row was narrow; calibration fired. This is the same as the B300's and A100's 13.2 builds.
- **T924** (21 paired rounds per shape; medians, with quartiles in parentheses; `checks ok`):

| shape | V1/V0 (K1) | V2/V0 (K3) | V3/V0 (noise) |
|---|---|---|---|
| dram-lf0.5 | 1.115 (1.079–1.142); 1.126 (1.111–1.148) | 1.142; 1.150 | 0.991; 1.004 |
| dram-lf0.9 | 1.273 (1.218–1.321); 1.291 (1.251–1.354) | 1.206; 1.251 | 0.975; 1.034 |
| l2-lf0.9 | 1.605 (1.533–1.650); 1.550 (1.466–1.698) | 1.673; 1.585 | 1.005; 1.021 |
| l2-dup | 1.202 (1.192–1.211); 1.203 (1.192–1.218) | 1.408; 1.407 | 1.002; 0.999 |

**Reading.**
- **T924:** on the H200 K1's seed-width edit costs 11–60% in this harness in every shape, contended duplicates included. That differs from the A100, where l2-dup ran 25% faster. The L2-resident long-chain shape is the most expensive, consistent with the strong `.gpu` read losing L1 reuse. K3 costs about the same as K1, and more under contention. The proposal expected the harness to overstate each edit's share of the whole kernel's time; on the H200 the whole-kernel run (batch 151, R184) confirmed that in every shape.
- **T923:** confirms on a third machine that ptxas 13.2 lets the promoted `neg.s16` result reach a signed compare.

## Job 23748079, batch 150: T926

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23748079 (`job-hopper150-i.sh`, `run150.sh`) ran on November 10 at 22:53:13–22:53:21 CST, with the GPU to itself.
- **Build** (`build150/`): nvcc 13.2 `-O3` for sm_90a, from `../../tests/T926/test.cu` (md5 324e4f97), unchanged. The only warnings are "pointless comparison" for the Delay=0 instantiations.
- **Processes:** two, `SANITY OK` and `rc=0` (`out150/`).
- **SASS** (`sass150/`): every kernel's sequence of copies and mbarrier operations is identical to the B300 builds' (`../b300-2026-11-03/T926/sass-audit.txt`).

**Results** (132 CTAs × 32 barriers × 8 launches = 33,792 trials per row; 28 rows per process; `timeouts` 0, `bad_payload` 0, `bad_phase` 0 and `done` 33,792 in every row of both processes).
- **The window:** in mode 0 with uniform N ≥ 2 at delays 512 and 4,096, the two-early-signal witness `residual_after16` fired in 33,792 of 33,792 trials. With N = 8 at delay 0 it fired in 25,633 and 25,639 trials.
- **N = 1 at those delays:** always split.
- **Controls:** the native, after-phase and expect-first controls behaved as on the B300.

**Reading.** As on the B300, several early real bulk signals are each subtracted from the current phase's signed counter and drain exactly.

## Job 23749347, batch 151: T924 test-b (K1's seed-width edit priced in the real cuco-insert kernel)

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (CUDA 13.2 JIT). Job 23749347 (`job-hopper151-i.sh`, `run151.sh`) ran on November 10 at 22:59:44–23:00:08 CST, with the GPU to itself.
- **Build** (`build151/`, empty log): host code built with nvcc 13.2 `-O3` for sm_90a from `../a100-2026-11-04/a70/T924/test-b.cu` (md5 028deb2a), linked against the toolkit's `libcuda` stub; at run time it loads the system `libcuda.so.1`.
- **Processes:** two, `SANITY OK` and `rc=0` (`out151/`).
- **The program** (described with the A100 run, job 17292158) embeds the captured `cuco-insert.ptx`, patches exact lines into V0 (unedited, retargeted to sm_80), V1 (K1), V2 (K3) and V3 (A/A), and JIT-compiles each with the driver.
- **JIT report.** The driver compiled each variant for sm_90a with 32 registers, a 24-byte stack frame, no spills and 48 bytes of shared memory. The second process's JIT log is empty, which is consistent with the driver's JIT cache.

**Results** (21 paired rounds; medians, with quartiles in parentheses; `checks ok (0 failed)` in both processes; A/A medians 0.989–1.007):

| shape | config | V1/V0 (K1), process 1 / 2 | V2/V0 (K3) | V0 ms/launch |
|---|---|---|---|---|
| dram-lf0.5 | insert-only | 0.968 (0.967–0.971) / 0.968 (0.963–0.971) | 1.064 / 1.063 | 1.27 |
| dram-lf0.5 | erase-aware | 0.972 / 0.970 | 1.084 / 1.081 | 1.26 |
| dram-lf0.9 | insert-only | 1.097 (1.095–1.100) / 1.098 (1.096–1.100) | 1.282 / 1.284 | 3.29 |
| dram-lf0.9 | erase-aware | 1.086 / 1.084 | 1.236 / 1.234 | 3.77 |
| l2-lf0.9 | insert-only | 1.346 (1.335–1.362) / 1.351 (1.333–1.359) | 1.306 / 1.314 | 0.254 |
| l2-lf0.9 | erase-aware | 1.268 / 1.276 | 1.214 / 1.213 | 0.332 |
| l2-dup | insert-only | 1.043 (1.039–1.048) / 1.045 (1.040–1.049) | 1.295 / 1.312 | 0.016 |
| l2-dup | erase-aware | 1.035 / 1.037 | 1.237 / 1.236 | 0.019 |

**Reading.**
- **K1's cost on the H200, in the real kernel:** about 9–10% at load 0.9 beyond L2, 27–35% at load 0.9 in L2 and 4% under contention. At load 0.5 it is 3% faster.
- **Compared with T924's harness:** these are below the harness's 11–60% on this machine in every shape, the L2-resident long-chain shape included (harness 1.55–1.61 against 1.27–1.35). On this GPU the harness overstated the edit's share throughout.
- **K3:** costs 6–31%.

## Job 23749820, batch 152: T927, T928, T929

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23749820 (`job-hopper152-i.sh`, `run152.sh`) ran on November 10 at 23:04:37–23:04:50 CST, with the GPU to itself.
- **Builds** (`build152/`): nvcc 13.2 `-O3` for sm_90a, from `../../tests/T92x/test.cu` unchanged.
  - md5: T927 eb4df0e0, T928 b6644b80, T929 79e80f11.
  - The only warnings are "pointless comparison of unsigned integer with zero" (T928 and T929).
- **Processes:** two each, `SANITY OK` and `rc=0` (`out152/`).
- **SASS** (`sass152/`), as on the B300:
  - **T927:** lane 0's stores in a branch region closed by `BSYNC B1` and `BSYNC B0` before the copy's per-lane `LDS` / `WARPSYNC.ALL` / `ATOMG.E.EXCH`.
  - **T928:** one `UTMALDG.2D` per kernel with the full-box credit, and the dump made of `LDS.U16` after the wait.
  - **T929:** the same ordering of TMA issues, queries and expectations as the B300 builds.

**Results.**
- **T927** (264 blocks × 8 probe warps × 10,000 iterations, three repetitions per mode):
  - Modes 0 and 2 had 0 stale cross-lane words of 147,736,867 checks per repetition, and 0 stale lane-0 words.
  - Mode 1 had 0.
  - The mode 3 calibration was stale in 639.7–640.0 million of 654,720,000 checks.
  - As on the B300, this is a calibrated null that is compiler-ordered: the warp reconverges before the copy.
- **T928:** every padding canary survived in both processes (`gap_changed` 0 of 126,976 gap words; the 8 `gap_zero` words were canaries initially 0). `logical_bad` 0, `guard_changed` 0. The detector row reported `gap_changed=1`.
- **T929** (132 CTAs × 32 × 8 = 33,792 trials per row): `timeouts`, `bad_payload` and `bad_phase` 0 in all 16 rows of both processes. With two 16-byte TMA copies, the two-early-signal witness fired in 33,792 of 33,792 trials at delays 512 and 4,096.

**Reading.** All three match the B300:
- **T927:** B is supported only as compiled.
- **T928:** zero padding is refuted, and E's frame claim holds on the tested tuples.
- **T929:** the signed per-phase counter covers early tensor-copy signals.

## Job 23751987, batch 153: the collaborator tests T5000, T5005, T5007 (test-b) and T5008, then T930, T931 and its test-b, T932, T933, T937, T939

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23751987 (`job-hopper153-i.sh`, `run153.sh`) ran on November 11 at 02:29:25–02:30:18 CST, with the GPU to itself (0 MiB at the start). It had been pending since November 10, 23:16, behind reserved nodes.
- **Builds** (`build153/`): nvcc 13.2 `-O3` for sm_90a.
  - md5: T5000 32ccaec8, T5005 29bf728b, T5007 test-b fc7b56b2, T5008 7163ad95 (a collaborator's tests, PR #2; T5007 as its test-b with an exit cluster barrier); T930 f0a22a98, T931 30fcaf8d and its test-b 88b43f67, T932 f3f6f850, T933 055b1a7e, T937 65e968eb, T939 82ddc728. All are the B300 records' sources.
  - The only warning is T931's unused `base` (both sources).
- **Processes:** two each, `SANITY OK` and `rc=0` (`out153/`).
- **SASS** (`sass153/`), as in the B300 records' sm_90a SASS:
  - **T5000:** ROW6b's warp 1 issues the `UBLKCP.S.S` straight after its s0 poll, with no `S2UR` between. ROW6a and ROW6b have no GPU-scope fence on a trial path.
  - **T5005:** Q1 and Q2 add one `MEMBAR.ALL.GPU` and one `CCTL.IVALL` to the init and barrier fences, and Q3 adds none.
  - **T5007 test-b:** no fence between any question row's wait and its bulk copy. F1 has `MEMBAR.ALL.CTA; FENCE.VIEW.ASYNC.S`.
  - **T5008:** Q1A, Q1B and Q1C are instruction-for-instruction identical to F1. In Q2 (and F2), the copy's `LDS` follows lane 31's `STS.64` after `BSYNC`.
  - **T931:** test-b's modes 0 and 2 reconverge (`BSYNC`, `WARPSYNC.ALL`) before the copy's `LDS` in this 13.2 sm_90a build.
  - **T937:** T's peek follows its B wait's loop-exit branch.
  - **T939:** each kernel has one `LDGSTS`, then `DEPBAR.LE`, then the readback.

**Results.**
- **T5000** (30 four-CTA clusters, ranks 0 and 3 on distinct TPCs in 30/30; 245,760 trials per row):
  - ROW6b (bulk-hop relay) read stale 58 and 52 times, while ROW5's calibration read 0 in both processes. The positive needs no calibration.
  - ROW6a (arrive-hop relay) read 0.
  - ROW3 (rel/acq.cluster flag) read 0, with ROW0 and ROW1 at 100%, but the matched and wide spins also read 0.
- **T5005** (30 clusters; 245,760 trials per row; the same in both processes):
  - Q1 (global flag) read 0, with C1 at 65% and its matched spin S1 still stale 7,970 and 8,085 times.
  - Q2 (DSMEM flag) read 0, with C2 at 2.1%, but its spin S2 read 0.
  - Q3 (three-SM relaxed relay) read 0, with its calibration C3 also 0.
- **T5007 test-b** (30 clusters; 30,720 trials per row):
  - Q1 and Q1R had 0 bad words of 125,829,120, while C1 was bad in every trial.
  - The WAR calibration C2 read 0, so Q2 and Q2C read 0 uncalibrated.
- **T5008** (132 CTAs, 66 cross-TPC pairs):
  - Q1A–Q1C read 0 stale of 405,504, while C1 was stale in every trial.
  - Q2 read 0 stale of 811,008, while C2 was stale 195,006 and 197,051 times. D2 and F2 behaved.
- **T930:** identical, line for line, to the B300's and the A100's. `div` and `rem` by zero give all ones of the width with `variants_agree=yes`, and `CALIBRATION OK` (660 of 660).
- **T931 and test-b** (264 blocks × 8 probe warps × 10,000 iterations, three repetitions):
  - Modes 0, 1 and 2 had 0 stale words (654,720,000 cross-lane and 21,120,000 lane-0 checks per repetition) in both sources.
  - The calibration (mode 3) was stale in 639.7–640.1 million of 654,720,000.
- **T932:** the 13 rows are identical to the B300's. Every all-OOB box completed on the full credit and zero-filled, the sparse row's gaps kept their canaries, the guards were intact, and the detector fired. `DONE harness_failures=0`.
- **T933** (16 two-CTA clusters, pairs on adjacent SMs; 16,777,216 words per mode and pass, three passes):
  - Mode 0, the early-GO calibration, changed about 2.67 million words, in 1,024 of 1,024 trials.
  - Modes 1 (completed narrow GO) and 2 (cluster-scoped GO) changed 0.
- **T937** (132 blocks; 105,600,000 trials per row): row Q had 0 "not yet" peeks, while row K's calibration saw "not yet" in 44.5 million (42.1%).
- **T939:** 224 `ROW` lines and 229,376 bytes, identical to the B300's and the A100's with `bytes=` dumps included. `SUMMARY errors=0`.

## Job 23785573, batch 154: the collaborator tests T5009, T5010 (test-b) and T5012

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23785573 (`job-hopper154-i.sh`, `run154.sh`) ran on November 11 at 04:15:52–04:16:08 CST, with the GPU to itself.
- **Builds** (`build154/`, empty logs): nvcc 13.2 `-O3` for sm_90a. md5: T5009 3581fe22, T5010 test-b 75919256 (its Part 2 detector waits for `ack >= tag`; the B300 record explains the fix), T5012 eae29b0e. All are the B300 records' sources (a collaborator's tests, PR #2).
- **Processes:** two each, `SANITY OK` and `rc=0` (`out154/`). T5012's CLC part prints `SKIPPED` on Hopper, as designed.
- **SASS** (`sass154/`), as in the B300 records' sm_90a SASS:
  - **T5009:** Q1 adds one `MEMBAR.ALL.GPU` to the calibration rows' fences, and Q2 adds one too.
  - **T5010:** Q1B's query of B follows `BAR.SYNC 0x1, 0x40`, with no branch on F in warp 1.
  - **T5012:** 16 `UBLKCP.S.G.MULTICAST` and 12 `UTMALDG.1D.MULTICAST`.

**Results.**
- **T5009** (30 four-CTA clusters, cross-TPC in 30/30):
  - Q1 (`.gpu` release/acquire flag) read 0 of 122,880 in both processes, with C1 at 95%, but the matched spin S1 also read 0.
  - Part B: C2 read 0 in process 1, so Q2 is uncalibrated there. In process 2 C2 read 189 of 125,829,120, and Q2 read 0, but S2 also read 0.
  - R2 (`fence.acq_rel.cta`) read 0 in both processes.
- **T5010 test-b** (30 clusters; 122,880 trials per row):
  - D1 and D2 detectors 100%. Q1A 0.
  - C1 read 0 in both processes, so Q1B (0) is uncalibrated here. C2 read 0, so Q2 (0) is uncalibrated too.
  - Q3 (`cause` into the state-modifying arrive) read 0 with C3 at 99.2%, but S3 read 0.
- **T5012** (66 two-CTA clusters; 33,792 trials per row): every Part 1–2 row had `to=0 badP=0 badPh=0`. The calibrations read `CAL PASS`, the controls `CONTROL OK`, and Q1A–Q1C and Q2A–Q2B read `COUNTER HELD`, with a residual of 33,792 of 33,792 after one `expect_tx 16`, in both processes.

## Job 23793635, batch 155: the collaborator test T5015

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23793635 (`job-hopper155-i.sh`, `run155.sh`) ran on November 11 at 05:01:30–05:01:37 CST, with the GPU to itself.
- **Build** (`build155/`, empty log): nvcc 13.2 `-O3` for sm_90a. md5 a2e266d1, the B300 record's source (a collaborator's test, PR #2).
- **Processes:** two, `SANITY OK` and `rc=0` (`out155/`).
- **SASS** (`sass155/`), as in the B300 record's sm_90a SASS: 23 `UBLKCP`. In the question rows rank 3's `UBLKCP.G.S` is followed by `DEPBAR.LE SB0, 0x0`, the arrive, rank 0's `TRYWAIT` and `UBLKCP.S.S`, with no `FENCE.VIEW.ASYNC.S`; the release/acquire rows add only `MEMBAR` and `CCTL`. The calibrations use `DEPBAR.LE SB0, 0x1`.

**Results** (30 four-CTA clusters, rank 0 and rank 3 on distinct TPCs in 30/30; 23,040 trials and 23,592,960 tail words per row; 0 timeouts; the same in both processes):
- **Control and detector:** F2 (proxy fences) read 0 bad. D0 (overwrite before the store) read 23,040 of 23,040 trials bad.
- **Calibrations:** C2A and C2B (`wait_group.read 1`) read 23,040 of 23,040 trials bad.
- **Questions:** Q2_1GRP, Q2C_1GRP, Q2_2GRP and Q2C_2GRP (`wait_group.read 0`, no proxy fence) read 0 of 23,040: `ORDER HELD`.

## Job 23795113, batch 156: T941 test-b, T945, T946, T949, T952, T953, T954 test-b and T955

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23795113 (`job-hopper156-i.sh`, `run156.sh`) ran on November 11 at 06:06:31–06:07:21 CST, with the GPU to itself.
- **Builds** (`build156/`): nvcc 13.2 `-O3` for sm_90a. The logs are empty except T953's unused-variable warnings. md5s are in `build156/md5.txt`, each the B300 record's source: T941 as its test-b (rows C, R, M gated on `mapa`) and T954 as its test-b (I0 only). T954's `test.cu` was also compiled, compile only, for its SASS.
- **Processes:** two each (T953 three), `SANITY OK` and `rc=0` (`out156/`).
- **SASS** (`sass156/`), as in the B300 records' sm_90a SASS:
  - **T952:** `fence.acq_rel.cta` is `MEMBAR.ALL.CTA; NOP` (compiler-ordered).
  - **T954:** `test.cu` splits I1's barrier per entry (`BAR.SYNC` at 0x01b0 and 0x0280).
  - **T955:** its retry loops are deleted.
  - **T949:** the zero-size `UBLKCP` is retained.

**Results.**
- **T941** (14 cluster shapes, 34,560 CTAs per process): every shape consistent with `(rank << 24) | offset`, gate 0, and an ordinary launch has rank field 0.
- **T945:** V0–V5 read `3C00, 4600, 3C01, 3C01, 3C01, 3C01`, the one-pass Blackwell function 6/6, with `blocks-disagreeing=0`.
- **T946:** `plain_noncurrent=0 event_noncurrent=0 same_launch_bad=0`.
- **T949:** modes 0–2 first 256, second 256, failures 0; mode 3 first 0, second 0.
- **T952:**
  - Cross-SM unfenced `(1,1)`: 3,431 / 2,433 resident, 28,847 / 28,893 cold, 55,504 / 56,755 flooded (process 2: 3,427 / 1,909, 27,925 / 28,390, 56,097 / 55,058).
  - Every fenced row, every same-CTA row and every two-CTAs-on-one-SM row read 0.
- **T953:** D1 245,760 of 245,760; C2 4,988 / 5,023 / 5,100. C3 and Q3 read 0 in all three processes (as R186), so Q4, Q5 and Q6 (0) are uncalibrated here.
- **T954:** I0 trips 2 and 4: `done=4096 err=0`.
- **T955:** every row `done=4096 err=0`.

## Job 23796557, batch 157: T958, T959 and T961

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23796557 (`job-hopper157-i.sh`, `run157.sh`) ran on November 11 at 06:42:49–06:43:01 CST, with the GPU to itself.
- **Builds** (`build157/`, empty logs): nvcc 13.2 `-O3` for sm_90a. md5s are in `build157/md5.txt`, each the B300 record's source.
- **Processes:** two each, `SANITY OK` and `rc=0` (`out157/`).
- **SASS** (`sass157/`):
  - **T958:** V7's compare follows one `PRMT …, 0x9910` (promoted, unlike 13.3's narrowing), V1/V2 one `FFMA`, and the bulk wait's `DEPBAR` present.
  - **T959:** four loops, one `BAR.SYNC` each, none unrolled.
  - **T961:** the question issuer has no wait between its copy and its acknowledgement poll.

**Results.**
- **T958:** `VALUES 33800000 33800000 | ffffffff ×4 | ffffffff ×4 | ffffffffffffffff ×2 | 1`. Contraction fused; division by zero all ones; V7 promoted. O1 `wrong 0 of 1,894,400`, O2 `0 of 4,000`, O3 `0 of 64`.
- **T959:** `wrong lanes 0 of 6400`.
- **T961** (132 CTAs, 2,112 trials per row):
  - Question (mode0/flood1): timeout 0, 2,112 of 2,112 trials exposed, 18,565–18,722 flood completions inside the windows.
  - Reference (mode1/flood1): timeout 0.
  - Calibration (mode2/flood1): timeout 2,112 and recovered 2,112.
  - `stuck` and `bad` 0 everywhere.

## Job 23797744, batch 158: T964, T966, T968–T971, T973 test-b, T974–T978 (T977 also test-c), T979 test-b, T980, T982, T983, T985, T986, T987, T988 test-b and T989 test-b

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23797744 (`job-hopper158-i.sh`, `run158.sh`) ran on November 11 at 12:04:42–12:07:26 CST, with the GPU to itself.
- **Builds** (`build158/`): nvcc 13.2 `-O3` for sm_90a. md5s are in `build158/md5.txt`, each identical to the B300 record's source.
  - **Warnings:** T968's unused-variable warning, and T979's and T980's set-but-unused `s`.
  - **T973:** `test.cu` hits ptxas's C7907 internal error on sm_90a (as on the B300 with 13.1 and later), so only its test-b ran.
  - **Run as written:** T971 ran `test.cu` (test-b was not built here). T987 ran `test.cu`; its test-b is in batch 159.
- **Processes:** one each (T964 100 launches; T966 and T968 two), `SANITY OK`. Every `rc=0` except T971's, which stops at its all-ones fault (`out158/`).
- **SASS** (`sass158/`), as in the B300 records' sm_103a SASS:
  - **T977:** the writer's `UBLKCP.G.S`/`UTMACMDFLUSH`/`DEPBAR.LE SB0, 0x0`, then `BAR.SYNC 0x1, 0x40`; warp 1's release is `MEMBAR.ALL.CTA; MEMBAR.ALL.GPU; ERRBAR; CGAERRBAR; STG.E.STRONG.GPU`; test-c's Er row stores right after `BAR.SYNC` with no membar.
  - **T979:** R1 and R2 identical.
  - **T980:** V0 `WARPSYNC.ALL; ELECT; arrive`, V1 `BAR.SYNC Rn, 0x20; arrive`, V2 one all-lane arrive.
  - **T985 WAIT0:** `UBLKRED; UTMACMDFLUSH; DEPBAR.LE; CCTL.IVALL; arrive`.
  - **T986 INC:** `SYNCS.ARRIVE.TRANS64.RED.A0T1; ARRIVES.LDGSTSBAR.64.TRANSCNT; relay arrive`.
  - **T987:** `BAR.SYNC.DEFER_BLOCKING` then `CS2R` of the timer, the shape whose reading is wrong.

**Results.**
- **T964:** 100 launches, mode 0 and mode 1 `ok=1024 timeout=0` in all (mode 1 at most 67,505 cycles). The B300's reading holds: the loop has a YIELD, so the question cannot be posed.
- **T966:** both processes, all three shifts: `generic_own` and `ldlocal_own` 2,703,360 of 2,703,360, `former` and `neither` 0, control 2,703,360.
- **T968:** bulk-copy-hop target `W0_over_W1_words=0` in every launch of both processes, against 341–404 million in its calibration. The tcgen05 arms are skipped (no tcgen05).
- **T969:** `n = 0, 4, 8, 12, 16` all `bad=0`.
- **T970:** all four start rows: live, freed and low-unmapped empty-source copies never faulted and wrote what was expected. The trap row gave `cudaErrorLaunchFailure`.
- **T971 (test.cu):** no hint, 0, EVICT_NORMAL, EVICT_FIRST and EVICT_LAST matched; the all-ones policy trapped (illegal instruction), as on the B300; the later rows did not run.
- **T973 (test-b):** prefetch.tensormap of an unmapped address faulted (illegal memory access). Every plain prefetch form (L2, L1, evict_last, generic, prefetchu, null) completed, as did the last-mapped-word controls and the 2^20-prefetch stress.
- **T974:** quiet and flood: A1 (L1 prefetch calibration) 0 and A3 (early `ld.ca`) 10,755 / 10,550 of 16,384. The question B1 and every acquire row read 0. Inconclusive, as on the B300.
- **T975:** every row 0, calibrations included. Inconclusive, as on the B300.
- **T976:** C0 and C1 4,096 of 8,192 stale, N0, P1 and P2 0. The acquire always won, as on the B300.
- **T977:** F 790 / 6,625 and G 5,998, while E, Eb, D, A, B and C read 0.
  - **test-c:** Er (warp-1 relaxed flag after the same `bar.sync`, no membar) read 5,873 and 5,805; F 850 / 6,722 and G 5,860; E and the rest 0.
  - **Unlike the B300:** here the barrier does not close the window. Warp 1's release membar does: it drains (or waits out) warp 0's in-flight bulk store. A, B and C stay uncalibrated.
- **T978:** modes 1–3 0 of 135,168; modes 0 and 4 135,168 of 135,168; drain timeouts 0.
- **T979 (test-b):** R3 69,206,016 / 2,145,386,496 of the same (all stale). R0, R1, R1x, R2 and R4 0. **R4c 2,145,314,886 of 2,145,386,496**: here lane 0's early arrive does run ahead of the others' late stores, so R4's zero credits the rendezvous. R2 equals R1, so the release is still not credited.
- **T980:** V0 1,465.58, V1 1,487.79 (+22.2, ×1.0152), V2 1,463.82 (×0.9988) cycles per round, all five repetitions alike. On the H200 edit e1 costs 1.5%; e2 is free.
- **T982:** executing thread 64, forming 0, neither 0, shared partner 64.
- **T983:** identical to the B300: 0 mismatches on all seven forms; NaN outputs 0x7f, 0x7fff, 0x7fffffff; control fired.
- **T985:** NOWAIT, READ0 and WAIT0 each 20,275,200 held, 0 after; FENCED 15,949,824 held. The calibrations did not fire. Inconclusive.
- **T986:** CAL, INC, NOINC2, INC-2 and CAL-2 all 0 stale of 54,067,200. The calibration never fired on the H200: the copies always landed before the relay round trip, so INC's zero is uncalibrated here.
- **T987 (test.cu):** every row early 96,000, calibrations included: the `BAR.SYNC.DEFER_BLOCKING` timer artifact found on the B300. test-b runs in batch 159.
- **T988 (test-b):** `n=0 result=1`, `n=1 result=2`.
- **T989 (test-b):** mode 0 early 0 of 528, mode 1 417 of 528.

## Job 23803186, batch 159: T987 test-b, T990 (test.cu and test-b) and T991

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23803186 (`job-hopper159-i.sh`, `run159.sh`) ran on November 11 at 12:54:01–12:54:17 CST, with the GPU to itself.
- **Builds** (`build159/`): nvcc 13.2 `-O3` for sm_90a, md5s in `build159/md5.txt`, each the B300 record's source. Only T991's log is non-empty (an unused-variable warning).
- **Processes:** T987 test-b twice, the others once, `SANITY OK` and `rc=0` (`out159/`).
- **SASS** (`sass159/`):
  - **T987 and T990 test-b:** the timer read follows `BAR.SYNC.DEFER_BLOCKING 0x0; LDS; ISETP; BRA`.
  - **T990 test.cu:** `CS2R` right after the barrier.
  - **T991 CALIB:** the plain arrive is `SYNCS.ARRIVE.TRANS64.A1T0` with no membar or wait on the 8 `LDGSTS`.

**Results.**
- **T987 (test-b, two processes):** the four question rows early 0 of 96,000 (minimum `t_pass − t_set` 416–448 ns); warp 1's exit before warp 0's pass in every trial; cal-nospin early 96,000.
  - **cal-timed read early 0 here** (minimum +32 ns, median +256 ns). Without T990's jitter, this machine's setter always left the rendezvous first, so T987's delay-matched calibration does not straddle zero on the H200. T990 supplies that calibration.
- **T990 (test.cu):** every row early 96,000 (the timer artifact).
- **T990 (test-b):**
  - cal-nospin: early 96,000.
  - cal-timed: early 47,159, early by 2 µs 23,011, median +64 ns.
  - The four question rows: early 0 and early by 2 µs 0 (minimum 384–416 ns), 0 timeouts.
  - Held, with a calibration straddling zero.
- **T991** (132 CTAs, 13,200,000 epochs per row): DIRECT 0; CHAIN 0, twice; CALIB 8,708,691 and 8,710,201 stale (66%); CALIB_D 13,200,000. Aborts 0. The same reading as the B300 and A100.

## Job 23803886, batch 160: T5021, T993, T995 test-b, T996 test-b, T1000, T1001, T999, T1002 test-b, T1011 (four builds), T1017 test-b, T1018 test-b, T1019 test-b and T1022

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23803886 (`job-hopper160-i.sh`, `run160.sh`) ran on November 11 at 15:55:51–15:56:29 CST, with the GPU to itself.
- **Builds** (`build160/`): nvcc 13.2 `-O3` for sm_90a (T1011's JIT builds as compute_90a PTX), each the B300 record's source, md5s in `build160/md5.txt`; every build log empty.
- **Processes:** one each (T1022 one per case, under 60 s kills), `SANITY OK` before and after and `rc=0` in all (`out160/`).
- **SASS** (`sass160/`): T993's sm_90a code is the B300's if-converted shape (the relaxed load, `LOP3.LUT` of its low bit, the predicated gate stores, then the measured store); T1022's two arrive sites stay two predicated `SYNCS.ARRIVE`; the others as their B300 records describe.

**Results** (full readings in each B300 record's H200 paragraph).
- **T5021** (test.cu, 1,689,600 words per row): Q1–Q3 0; F0 0; waited relaxed-flag rows leaked (C1 16,378, C1B 50,280, C6 16,268; C2 at a 2K spin 11,786, C3 at 6K 191, C3B at 12K 0); the no-wait release calibrations C4 and C5 read 0, so the harness calls Q uncalibrated here.
- **T993:** (1,1) 0 in every row and geometry, the calibration too (compiler-ordered, as on the B300).
- **T995 (test-b):** every mode fresh 32,768 of 32,768, the no-wait calibration too (inconclusive).
- **T996 (test-b):** rows 0–2 0 stale; the late-store calibration 117,904.
- **T1000:** `same` mismatched in 3,244,020 of 3,244,032 threads, `pred` ran both stores in 1,622,048, `path`/`arith`/`bra`/`ctrl` 0. **T1001:** `copy` mismatched in 3,244,020, `copyarith` and `ctrl` 0.
- **T999:** arms 0–4 bad_words 0 in all three repetitions; arm 3's round takes about twice the others' cycles (1,709–1,719 against 856–865); arm 4 (`guard127`) equals arm 0 within noise, where the B300 pays +3.1% (T999's record).
- **T1002 (test-b):** bulk and cp.async questions 132 of 132 completed with the issuer exited; calibrations stalled 132 of 132.
- **T1011** (SASS and JIT, `.align 16` and 1024, with and without two-CTA clusters): identical to the B300 in every row (reserved region first; K0's window 0x400; K6 residue 1008; `.align 1024` aligns all).
- **T1017 (test-b):** question and `.cluster` control 0 stale of 324,403,200 words; both calibrations stale in all 28,800 rounds.
- **T1018 (test-b):** calibration and barrier control all B; reference and **question all A** (108,134,400 words per mode, 26,400 CTA-launches).
- **T1019 (test-b):** bulk and cp.async questions 8,448 of 8,448 completed; calibrations stalled 132 of 132.
- **T1022:** cases 2–4 `(0,1)` in all 592 CTAs, case 0 `(1,0)`, case 1 `unspecified launch failure`.

## Job 23813866, batch 161: T1023 and T1024

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23813866 (`job-hopper161-i.sh`, `run161.sh`) ran on November 11 at 15:57:51–15:58:01 CST, with the GPU to itself.
- **Builds** (`build161/`): nvcc 13.2 `-O3` for sm_90a, each the proposal's `test.cu` unchanged (md5s in `build161/md5.txt`). T1023's log has one warning (`tmem` declared but never referenced: its Tensor Memory path is compiled out on sm_90a); T1024's is empty.
- **Processes:** one each, `SANITY OK` and `rc=0` (`out161/`); SASS in `sass161/`.

**Results.**
- **T1023** (132 CTAs × 1,024 trials × 15,360 tail words per launch; first hop a plain arrive, no tcgen05): every target row 0 W0 words over W1 in all four repetitions (depth 1, depth-4 mixed, depth-4 rendezvous), while every calibration fired: depth 1 495,208,560–574,462,080, depth-4 mixed 317,087,920–321,310,000, depth-4 rendezvous 315,341,680–318,164,496, back-to-back 640,661,672–669,804,224 (of 2,076,180,480 per launch). other 0, timeouts 0.
- **T1024:** every RED row clean: the no-trigger read-before-wait calibration (row 9) read 0 short counters of 8,192, so the H200 shows no in-flight window here (`VERDICT red uncalibrated`, `no-trigger-wait uncalibrated`); plain launch complete; WEAK reference clean. As T893's H200 run (R170) found, the RED queue drains before a dependent started by completion can read.

## Job 23814563, batch 162: T1026

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23814563 (`job-hopper162-i.sh`, `run162.sh`) ran on November 11 at 16:19:01–16:19:15 CST, with the GPU to itself. nvcc 13.2 `-O3` for sm_90a, the proposal's `test.cu` unchanged (`build162/md5.txt`), build log empty; one process, `./test 200`, `SANITY OK`, `rc=0` (`out162/`); SASS in `sass162/`.

**Results.** Fenced and unfenced alike: 52,800 dependent CTAs, all started while every primary was resident, none before the last trigger; no control CTA re-read a stale line (0 of 26,200), so no dependent sat on a control-stale SM; every pre- and post-wait read clean. No L1 window opened: inconclusive, as on the B300.

## Job 23814625, batch 163: T5021 test-b

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23814625 (`job-hopper163-i.sh`, `run163.sh`) ran on November 11 at 16:25:01–16:25:10 CST, with the GPU to itself. nvcc 13.2 `-O3` for sm_90a, the B300 record's `test-b.cu` (md5 e5b3cdc6, `build163/md5.txt`), build log empty; one process, `SANITY OK`, `rc=0` (`out163/`); SASS in `sass163/`.

**Results** (1,689,600 words per row): Q1–Q3 0 and F0 0; the delay-matched C7 (wait, 2,048-cycle spin, relaxed flag) leaked 1,362 words (generic reader) and C7B 3,588 (bulk reader); C3 at a 6K spin still leaked 235; C4 and C5 (no-wait release) 0 as in batch 160. The release's zero is not explained by its delay on the H200 either.

## Job 23814920, batch 164: T1028 and T1030

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23814920 (`job-hopper164-i.sh`, `run164.sh`) ran on November 11 at 16:41:05–16:41:11 CST, with the GPU to itself. nvcc 13.2 `-O3` for sm_90a, the proposals' `test.cu` unchanged (`build164/md5.txt`), build logs empty. One process per test under a 300 s kill, `SANITY OK` before and after, `rc=0` (`out164/`); SASS in `sass164/`.

**T1028** (8,650,752 trials per row, 528 one-CTA clusters): no early effect. OP 0–5 read 0 leaks at spins 0, 1,024 and 8,192; the earliest effect came 122 (store) to 508 (post-cluster-barrier arrive) cycles after `t_a`. OP 2 never missed. The calibrations leaked in every trial at 1,024 and 8,192 (OP 7 at 1,024: 8,650,721); at spin 0 OP 6 leaked 171 times and OP 7 never. SASS: warp 1's operation follows `BAR.SYNC.DEFER_BLOCKING 0x5, 0x40` with nothing that waits between. `barrier.cluster.wait` lowers to a launch-time branch on `c[0x0][0x140]`, taking `UCGABAR_WAIT; CCTL.IVALL` as a cluster launch, before OP 5's arrive. Same as the B300.

**T1030** (`./test 500`, 132 primaries, 264 dependents): inconclusive, as on the B300. The unfenced calibration had 130,738 eligible dependent CTAs (33,468,928 words) and no stale word, so no L1 window opened and the fenced question's zero (131,000 eligible CTAs) supports nothing. `stale_after_all` 0 in both groups; 131 primaries timed out in one unfenced repetition. SASS: the primer's `LDG.E.STRONG.SM` loads, then `MEMBAR.ALL.GPU` and its release store, with no `CCTL` on its path; the writer acquires each flag (`CCTL.IVALL`), then 256 `STG.E.STRONG.GPU`, then (fenced only) `MEMBAR.ALL.GPU`, then `PREEXIT`; the dependent's loads precede its acknowledgement and `ACQBULK`.

## Job 23815281, batch 165: T1034, T1033 test-b, T1035 test-b and T1036

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23815281 (`job-hopper165-i.sh`, `run165.sh`) ran on November 11 at 17:07:05–17:07:14 CST, with the GPU to itself. nvcc 13.2 `-O3` for sm_90a (`build165/md5.txt`): T1034 and T1036 as proposed, T1033 and T1035 as the B300 records' `test-b.cu`. Build logs are empty except T1036's narrowing warning. One process per test under a 300 s kill, `SANITY OK` before and after (`out165/`); SASS in `sass165/`.

**T1034** (30 four-CTA clusters, 245,760 trials per row): held at every depth. D1, D2 and D3 Q read 0 bad trials; every calibration (C_L0, C_L4, C_L16, C_L64) overwrote every word of every trial first; FEN and SANITY 0, lost 0. SASS: the question arrive follows `DEPBAR.LE SB0, 0x0`, and `wait_group.read 0` and `wait_group 0` lower to the same wait. Each relay's poll loop exits straight to its arrive or `UBLKCP.S.S`.

**T1033 test-b**: `CUDA error ... an illegal memory access` on its first row, `rc=1`, sanity after still OK. The launch reserved 1,024 bytes of shared scratch where the flood copies write 4,096 (a size bug inherited from the proposal), fixed in test-c (batch 166).

**T1035 test-b**: rows 0, 1 and 3 read 0 bad words (3,923–3,934 cross-SM pairs); row 2, the calibration, 126,830 of 4,066 pairs' words. As on the B300, the warp reconverges before the stores and `bar.warp.sync` emits nothing, so rows 1 and 3 are the same code: a null for S against P.

**T1036** (132 CTAs, 67,584 sampled words per mode): calibration (live issuer joins `bar.sync 0`) all B; reference (`wait_group.read 0`, exit) all A; question (issuer exits) all A. SASS: `UTMASTG.3D`, `UTMACMDFLUSH`, then `EXIT` directly in the question.

## Job 23815308, batch 166: T1033 test-c

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23815308 (`job-hopper166-i.sh`, `run166.sh`) ran on November 11 at 17:10:06–17:10:07 CST, with the GPU to itself. nvcc 13.2 `-O3` for sm_90a, the B300 record's `test-c.cu` (md5 b1f74730, `build166/md5.txt`), build log empty; one process, `SANITY OK` before and after, `rc=0` (`out166/`); SASS in `sass166/`.

**Results** (540,672 sampled words per mode): calibration (live issuer raises a flag) A 453,512, B 87,160; barrier control (live issuer joins `bar.sync 0`) A 496,164, B 44,508; reference (`cp.async.wait_all`, exit) all B; question (issuer exits, siblings pass `bar.sync 0`) all B. As on the B300: a live warp's barrier never held its pending `cp.async` writes, an exited one always did.

## Job 23816460, batch 167: T1038, T1039, T1040 test-b, T1042 test-b and T1045 test-b

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23816460 (`job-hopper167-i.sh`, `run167.sh`) ran on November 11 at 18:08:31–18:09:21 CST, with the GPU to itself. nvcc 13.2 for sm_90a: T1038 and T1039 as proposed (`-O3`), T1040 and T1042 as the B300 records' `test-b.cu` (`-O3`), T1045 as its `test-b.cu` at `-O2` (`build167/md5.txt`). Build logs hold only unused-variable warnings. One process per row or mode under 60–240 s kills, `SANITY OK` before and after, `rc=0` (`out167/`); SASS in `sass167/`.

**T1038** (528,000 trials per row): calibration and question both 0 lane-1 and 0 observer timeouts. The question reconverges (`BSSY`/`BSYNC`) before one arrive for both lanes, as on the B300, and still never hung.

**T1039**: QS `try_wait` (default hint) weak in 13,058 of 12,165,120 trials under the mixed flood, 0 without a lever; QS `test_wait` 17,379 of 16.1 M under the flood, 0 without; the SB and GLB calibrations fire. The query is `SYNCS.PHASECHK.TRANS64.TRYWAIT` and the store after it has an empty wait mask.

**T1040 test-b**: every mode and kind read new 8,388,608 of 8,388,608, the in-flight calibration (mode 0) included; `wait_group 0` took about 25 ns. Uncalibrated, as on the B300.

**T1042 test-b**: mode 1 (calibration) `timeout=0 gate=1 done=1`; mode 0 (the unbounded question) completed, `gate=1 done=1`; mode 2 `timeout=1 gate=0`, which its source forces (mode 2 never writes the gate; fixed in test-c, batch 168).

**T1045 test-b** (256 launches per mode): mode 0 aggregate 0x10, mode 1 0x20, mode 2 0x40: every mode's observer saw the common effect, with no timeout bit.

## Job 23816485, batch 168: T1042 test-c

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23816485 (`job-hopper168-i.sh`, `run168.sh`) ran on November 11 at 18:16:06–18:16:08 CST, with the GPU to itself. nvcc 13.2 `-O3` for sm_90a, the B300 record's `test-c.cu` (md5 20b03c75, `build168/md5.txt`), build log empty; one process (mode 2) under a 60 s kill, `SANITY OK` before and after, `rc=0` (`out168/`); SASS in `sass168/`.

**Result.** Mode 2, the bounded form of the question with its gate store restored: `timeout=0 gate=1 done=1`, as on the B300. The store after the reconvergence point was not held behind the spinning sibling.

## Job 23816918, batch 169: T1046 test-b, T1047 test-b, T1048, T1049 and test-b

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23816918 (`job-hopper169-i.sh`, `run169.sh`) ran on November 11 at 19:06:27–19:06:47 CST, with the GPU to itself. Builds: nvcc 13.2 for sm_90a of the B300 records' sources (md5 in `build169/md5.txt`): T1046 test-b at `-O2`, the rest at `-O3`. Build logs are empty except T1047's unused-variable warning. One process per test under the B300 kills (300, 180, 120, 120 and 120 s), `SANITY OK` before and after, `rc=0` (`out169/`); SASS in `sass169/` (T1049's built by the batch-170 script). run169.sh was extended before the job started to add T1049.

**SASS.**
- **T1046:** a 64-way unrolled `REDG.E.ADD.STRONG.GPU` loop after `PREEXIT`, no `MEMBAR` before `EXIT`, and `ACQBULK` for the wait.
- **T1047:** `ARRIVES.LDGSTSBAR`, `UBLKCP` and `SYNCS.PHASECHK`, as on the B300.
- **T1048:** each lane's arm is enclosed in `BSSY`/`BSYNC`.
- **T1049:** test.cu's `add0` storm is warp-aggregated (leader `ATOMG.ADD`, `SHFL.IDX`); test-b's is per-lane, as on sm_103a.

**Results.**
- **T1046 test-b** (128 dependent CTAs × 256 epochs): CAL short in 32,640 of 32,768, **WAIT short in 0**, SPIN (same delay, no wait) short in 4,713. The wait covered the prerequisite's in-flight REDs beyond delay, as on the B300.
- **T1047 test-b** (132 CTAs × 20,000 epochs × 5 launches = 13.2 M epochs per row): DIRECT_A and DIRECT_B 0 stale. **RCHAIN_A and RCHAIN_B 0 stale, each twice**. RCALIB_A 5.45 M stale and RCALIB_B 5.53 M (both runs). No aborts. Consistent with cumulative publication, as on the B300.
- **T1048:** CAL 256/256, QUESTION_COMPLETE 256/256, QUESTION_TIMEOUT 0/256.
- **T1049** (grid 1,056 × 128). Every row of both runs had `timeouts=0`, `bad=0` and `lost=0`.
  - M1 under `failcas`: red-to-observation 0.19–0.20 ms (alone 1 µs), waits 7.0 ms including the ramp.
  - M2 under `failcas`: 0.64 ms mean (max 11.5 ms).
  - M3 exchange under `failcas`: 46k cycles mean (max 161k).
  - test-b's per-lane `add0` matched `failcas`; test.cu's aggregated `add0` read near `none`.
  - The M3 observer timed out 8/8 under both test-b storms and test.cu's `failcas`, the same harness bound as on the B300: test-c (batch 170) shortens the chain.

## Job 23818224, batch 170: T1049 test-c, T1050 test-b

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23818224 (`job-hopper170-i.sh`, `run170.sh`) ran on November 11 at 19:11:19–19:11:42 CST, with the GPU to itself. Builds: nvcc 13.2 `-O3` for sm_90a of the B300 records' `T1049/test-c.cu` and `T1050/test-b.cu` (md5 in `build170/md5.txt`), build logs empty. One process per test or mode (T1049 under a 120 s kill, T1050 under 180 s), `SANITY OK` before and after, `rc=0` (`out170/`); SASS in `sass170/`.

**SASS.** In T1050 test-b the target issuer runs `SYNCS.ARRIVE.TRANS64` (the `expect_tx` arrive) and `UBLKCP.S.G`. Outside mode 1 it then goes straight to `WARPSYNC.COLLECTIVE` and `EXIT`, with no `PHASECHK`, `DEPBAR` or fence. The flood warps' copies complete on their own barriers.

**Results.**
- **T1049 test-c** (512-exchange chain). Every row had `timeouts=0`, `bad=0` and `lost=0`, and the M3 observer did not time out: it saw the chain's last value in 48 ms under either storm. Under `failcas`, exchanges took 160k cycles (max 160.4k); M1's red-to-observation was 0.22 ms and M2's lock wait 0.63 ms mean (max 18.3 ms).
- **T1050 test-b** (the B300 record's variant; test.cu does not build; 148 CTAs × 1,000 launches per mode, observer's first query 50,000 cycles after the CTA rendezvous):
  - **Mode 0 (question, issuer exits at once):** first query true in **148,000 of 148,000**, with 0 mismatches and no late or never-completed copy.
  - **Mode 1 (issuer waits, then exits):** issue-to-completion averaged 1,997 cycles. In 156 of 148,000 it took longer than the delay (up to 1.0M cycles), and those first queries were false.
  - **Mode 2 (calibration, count two, one arrival):** completed in 0 of 148,000 within the observer's 2^24-cycle window. After the observer supplied the missing arrival, every phase completed before the CTA left.
  - No flood copy timed out.

## Job 23818435, batch 171: T1051 test-h (exits before CTA and cluster barriers, no Tensor Memory)

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23818435 (`job-hopper171-i.sh`, `run171.sh`) ran on November 11 at 19:49:48–19:50:08 CST, with the GPU to itself. Build: nvcc 13.2 `-O3 -DNO_TCGEN05` for sm_90a of the B300 record's `T1051/test-h.cu` (md5 cfabae2c, `build171/`; the log holds only an unused-variable warning for `tmem`). Ten processes (rows 0–9) under 30 s kills, `SANITY OK` before and after, `rc=0` (`out171/`). SASS in `sass171/`: no `UTCATOMSWS` or `UVIRTCOUNT`.

**Results.** Every row COMPLETED, 132 of 132 CTAs at stage 8 within the first poll. That includes all ten of T1051's shapes:
- a warp's exit before `barrier.cluster` after 3, 1 or 0 phases, with and without a survivor spin, and with three warps;
- `bar.sync 0` after the exit;
- a counted `bar.sync 1, n` after the exit.

With no Tensor Memory (Hopper has none), the H200 ignores the exited warp at both barrier kinds, as PTX says and as the B300 does without an allocation.

## Job 23819236, batch 172: T1052 and T1053

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23819236 (`job-hopper172-i.sh`, `run172.sh`) ran on November 11 at 19:53:03–19:53:46 CST, with the GPU to itself. Builds: nvcc 13.2 `-O3` for sm_90a of the B300 records' sources (md5 in `build172/md5.txt`). T1052's build log is empty; T1053's holds its mode-6 dead-loop warning. One process each under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out172/`); SASS in `sass172/`.

**Results.**
- **T1052** (T382's harness; 66 two-CTA clusters):
  - CAL (relaxed query, then unconditional remote arrive) never both-true: 0 of 97.1 M trials over three floods.
  - GLB fired only under the global-store flood (1,526 of 17.4 M), as on the B300.
  - ONCE and LOOP were all both-false; LIVE succeeded in 100%.
- **T1053** (stale / eligible):
  - Questions: mode 1 **0 / 346,763**; mode 6 **0 / 261,033**.
  - Baseline and the cta-scope relay: mode 2 0 / 558,989; mode 3 0 / 345,729.
  - Calibrations: mode 0 585 / 375,059; mode 4 950 / 96,406; mode 5 287 / 59,814 (0.48%, predicting about 1,660 in mode 1).
  - No timeouts.

## Job 23819505, batch 173: T1054 test-b (multicast completion at one destination)

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23819505 (`job-hopper173-i.sh`, `run173.sh`) ran on November 11 at 20:20:09–20:20:15 CST, with the GPU to itself. Build: nvcc 13.2 `-O3` for sm_90a of the B300 record's `T1054/test-b.cu` (md5 f4d22b18, `build173/`; empty log). The proposal's `test.cu` does not build. One process under a 120 s kill, `SANITY OK` before and after, `rc=0` (`out173/`); SASS in `sass173/`, with `UBLKCP.S.G.MULTICAST` for the multicast.

**Results** (24 three-CTA clusters, 8 rounds, 30 launches: 94,371,840 destination words checked per arm; 0 timeouts and 0 bad primes in every arm):
- **Calibrations:**
  - the relay sent before the multicast: **7,007,096 stale words**, in 5,760 of 5,760 rounds;
  - the relay sent right after the issue: 7,031,264, in 5,760 rounds.
- **The question** (CTA 1 waits for its own destination's completion, then sends CTA 2 a relaxed relay): **407,928 stale words in 2,926 rounds**.
- **The release control** (the same relay with `.release.cluster`): 39,240 stale words in 484 rounds.

CTA 2 read its destination's old contents after CTA 1 had observed the multicast's completion at its own destination and relayed that, so on the H200 a destination's completion did not order the other destination's writes.

## Job 23820969, batch 174: T1062 and T1063

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23820969 (`job-hopper174-i.sh`, `run174.sh`) ran on November 11 at 21:49:02–21:49:10 CST, with the GPU to itself. Builds: nvcc 13.2 `-O3` for sm_90a of the B300 records' sources (md5 in `build174/md5.txt`; empty logs). One process each, T1062 under a 300 s kill and T1063 under 120 s, `SANITY OK` before and after (`out174/`). SASS is in `sass174/`.

**Results.**
- **T1062** (two virtual mappings of one allocation; `aliased=1`; 132 CTAs, 4,000 trials, 8 launches; `rc=0`, no timeouts, 528 of 528 pairs on two SMs):
  - Without `fence.proxy.alias`, the alias rows were **stale in all 135,168,000 trials**: Q1 (one thread, store through VA1, reread through VA2) and Q3 (two warps across `bar.sync`).
  - S1 and S2 (one address) read 0. So did Q2 and Q4, with the fence.
  - Cross-SM: the calibration C1 was stale in 67,584,000 of 67,584,000. S3, Q5 (acquire, alias) and Q6 read 0.
  - The SASS is as on the B300: `ld.global.ca` lowers to `LDG.E.STRONG.SM`; `fence.proxy.alias` to `MEMBAR.SC.GPU` or `.SYS`, then `CCTL.IVALL`; the acquire adds `CCTL.IVALL` in the poll loop.
  - So the H200 refutes byte identity as the B300 does.
- **T1063** (the proposal's `test.cu`): `CUDA error ...: an illegal memory access was encountered` at the first synchronize, `rc=1`, `SANITY OK` after. The cause is the same as on the B300: the flood re-prime loop's bound is `FLOOD * FB` with `FB` in bytes, so it writes 128 KiB past its 32 KiB region. test-b, with that bound alone fixed, is batch 175.

## Job 23821180, batch 175: T1063 test-b (multicast relay skew)

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23821180 (`job-hopper175-i.sh`, `run175.sh`) ran on November 11 at 21:51:44–21:51:51 CST, with the GPU to itself. Build: nvcc 13.2 `-O3` for sm_90a of the B300 record's `T1063/test-b.cu` (md5 03c8fe89, `build175/`; empty log). It is the proposal's source with the flood re-prime bound alone fixed. One process under a 120 s kill, `SANITY OK` before and after, `rc=0` (`out175/`). SASS is in `sass175/`: CTA 2's four flood copies precede the cluster barrier before the multicast, the question relay follows CTA 1's wait loop, and CTA 2's loads follow its relay wait and `MEMBAR.SC.CTA`.

**Results** (32 three-CTA clusters, 8 rounds, 32 launches: 67,108,864 destination words checked per arm; 0 timeouts and 0 bad primes in every arm):
- **Calibrations:** the relay sent before the multicast read 3,283,880 stale words, and the relay sent right after the issue 3,279,904. Each was stale in 8,192 of 8,192 rounds.
- **The question** (CTA 1's completed `.cta` relay): **0 stale words**.
- **The release control:** 0.

T1054's harness, with a larger flood issued concurrently with a larger multicast, found 407,928 stale words in the question arm on this machine (batch 173). This harness's zero does not reopen that result (see the B300 record).

## Job 23823576, batch 176: T1073, T1066 and T1069

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23823576 (`job-hopper176-i.sh`, `run176.sh`) ran on November 12 at 00:22:59–00:23:09 CST, with the GPU to itself. Builds: nvcc 13.2 `-O3` for sm_90a of the B300 records' sources (md5 in `build176/md5.txt`). The logs are empty but T1073's, which holds warning 550-D (unused arrive state tokens). One process each, `SANITY OK` before and after (`out176/`). SASS is in `sass176/`.

**Results.**
- **T1073** (`.cta` fence before a bulk issue; 66 clusters, 8,192 trials, 8 launches; `rc=0`): stale 0 of 4,325,376 in every row, the no-fence calibration included. No window, as on the B300. The writer's remote store and the observer's remote load leave one SM for one peer.
- **T1066** (d06 count-edit price; `rc=0`): every variant within about 0.6% of V0 at both group counts, with V4 (V0 again) at 1.0007 and 1.0000.

| G | V1 (`bar.sync` after the read) | V2 (store after the barrier) | V3 (`ld.relaxed.gpu`) | V4 (null) |
|---|---|---|---|---|
| 64 (median ratio; min ratio) | 0.9997; 1.0051 | 0.9996; 1.0050 | 1.0011; 1.0058 | 1.0007; 1.0034 |
| 256 | 1.0038; 0.9988 | 0.9997; 1.0024 | 1.0036; 1.0033 | 1.0000; 0.9967 |

- **T1069** (zero-seeded tensor maps against `cuTensorMapEncodeTiled`), identical to the B300:
  - **Rows 1–6:** the device map differed from the host map only in words 16 and 18. Word 16 holds the box's byte count (256, 2,048, 4,096, 1,024, 512); word 18 is another size-derived field. `tensormap.replace` sets neither. The L2-promotion row also differed in word 2, its calibration. Every load delivered the same bytes through both maps.
  - **The u32 5D row:** `an illegal instruction was encountered`, `rc=1`. On the B300, compute-sanitizer placed that fault at the load through the host-encoded map, and the 4D row faults the same way (see the B300 record).

## Job 23824150, batch 177: T1083 and T1084

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23824150 (`job-hopper177-i.sh`, `run177.sh`) ran on November 12 at 00:33:17–00:33:26 CST, with the GPU to itself. Builds: nvcc 13.2 `-O3` for sm_90a of the B300 records' sources (md5 in `build177/md5.txt`; empty logs). One process each under a 300 s kill, `SANITY OK` before and after, `rc=0` (`out177/`). SASS is in `sass177/`: in both tests the payload stores precede the fence and the issue, and the observer's loads follow its wait.

**Results.**
- **T1083** (`.cta` fence before an asynchronous issue, observer in the issuer's CTA; 66 clusters, 512 rounds, 4 launches): stale 0 of 34,603,008 in rows 0–5 of every data and issue form, the unfenced row 0 included. The reversed-order calibration (row 6) read 50.0% (peer-shared `noinc`), 100% (peer-shared bulk copy), 50.0% (peer-shared reference), 55.2%, 95.9% and 75.0% (global). As on the B300, the order held without the fence.
- **T1084** (release fence before a bulk reduction flag, generic `ld.acquire.gpu` observer in the peer CTA; 66 clusters, 256 rounds, 4 launches; no timeouts): row 0 (no fence) 139,619 stale of 17,301,504 (0.81%), sixty to ninety times the B300's rate; rows 1–2 (`fence.release.gpu`, `fence.acq_rel.gpu`) 0; row 3 (`fence.acq_rel.cta`, `MEMBAR.ALL.CTA` with a waiting `NOP`) 0, where the B300 leaked; the 2,048- and 16,384-cycle spins 0; the calibration (reduction first) 100%.

## Job 23824211, batch 178: T1084 test-b

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23824211 (`job-hopper178-i.sh`, `run178.sh`) ran on November 12 at 00:48:28–00:48:34 CST, with the GPU to itself. Build: nvcc 13.2 `-O3` for sm_90a of the B300 record's `T1084/test-b.cu` (md5 327edb72, `build178/`; empty log): the proposal's source with spins of 128, 256, 512 and 1,024 cycles added and a `clock64` bracket around each row's step. One process under a 300 s kill, `SANITY OK` before and after, `rc=0` (`out178/`). SASS is in `sass178/`: the payload stores precede the step and the reduction, the clock reads bracket the step, and the observer's poll is followed by `CCTL.IVALL` and its loads.

**Results** (66 clusters, 256 rounds, 4 launches; stale of 17,301,504, mean step cycles; no timeouts). Row 0 (no fence) 711 (462); row 3 (`fence.acq_rel.cta`) 180 (466); rows 1–2 (`fence.release.gpu`, `fence.acq_rel.gpu`) 0 (1,619 and 1,714); every spin 0: 128 (498), 256 (630), 512 (881), 1,024 (1,396), 2,048 (2,417), 16,384 (16,741); the calibration 100%. Here even a 128-cycle spin closes the window, so the fences' zeros are not separated from delay, unlike on the B300. The issuer's 256 stores take about 43,000 cycles to issue.

## Job 23824317, batch 179: T1085, T1086 and T1086 test-b

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23824317 (`job-hopper179-i.sh`, `run179.sh`) ran on November 12 at 01:07:26–01:13:14 CST, with the GPU to itself. Builds: nvcc 13.2 `-O3` for sm_90a of the B300 records' sources (md5 in `build179/md5.txt`; empty logs). One process each (T1085 and T1086 under a 120 s kill, T1086 test-b under 400 s), `SANITY OK` before and after, `rc=0` (`out179/`). SASS is in `sass179/`, the same sequences as on the B300: `DEPBAR.LE SB0, 0x0` for both `wait_group.read 0` and `wait_group 0` (the latter adding `CCTL.IVALL`), the fenced row's `FENCE.VIEW.ASYNC.G; MEMBAR.ALL.CTA; MEMBAR.ALL.GPU; ERRBAR; CGAERRBAR` before its arrive, and in T1086 the peer's `STG.E.128` before its release acknowledgement. In T1085 the peer's relaxed acknowledgement precedes its store, as on the B300.

**Results** (66 clusters; no torn, `other` or timed-out trial).
- **T1085** (one 16-byte reduction behind 8 or 32 16 KiB reductions to other addresses): `NOWAIT` `after` in every trial (1,419,264 of 1,419,264 at H8; 371,712 of 371,712 at H32); `READ0-H8` 0 of 1,317,888; `WAIT0` 0 of 1,317,888 (H8) and 0 of 354,816 (H32); `FENCED-H8` 0 of 1,165,824. As on the B300: a calibrated null.
- **T1086** (64 or 256 reductions to the measured 16 bytes): `NOWAIT` 0 of 5,068,800 (H63) and 0 of 3,041,280 (H255), so neither depth's window opened. `READ0`, `WAIT0` and `FENCED` 0 too, and in test-b `WAIT0` 0 of 46,362,624 and `FENCED` 0 of 35,278,848. Uncalibrated: on the H200 the same-address backlog always drained before the relayed store, even with no wait, so its zero decides nothing.

## Job 23824591, batch 180: T1087, T1089 test-c and T1090 test-b

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23824591 (`job-hopper180-i.sh`, `run180.sh`) ran on November 12 at 01:34:32–01:35:25 CST, with the GPU to itself. Builds: nvcc 13.2 `-O3` for sm_90a of the B300 records' sources (md5 in `build180/md5.txt`). The logs are empty but T1090 test-b's, which holds warning 550-D for its two unused arrive states. One process each under a 120 s kill, `SANITY OK` before and after, `rc=0` (`out180/`). SASS is in `sass180/`, the same sequences as on the B300. An earlier submission of this batch (job 23824573), carrying T1089 test-b, was cancelled before it started once test-b faulted on the B300; its files are set aside.

**Results.**
- **T1087** (a lone 16-byte bulk reduction, wait, relaxed relay, peer store; 15 flood warps): `after` 0 in every row, `NOWAIT` and `READ0` included (10,137,600 trials each; all six rows ran within the budget). Uncalibrated, as on the B300.
- **T1089 test-c** (global bulk stores, `wait_group 0`, then warp 1's `st.release.gpu`; 66 pairs): stale 0 of 2,534,400 in every row, the in-flight calibration included. Inconclusive, as on the B300.
- **T1090 test-b** (a bulk fill observed at its home barrier, then a relaxed relay to a generic overwrite on another SM): the calibration (relay at the fill's issue) lost 24,936 of 1,107,296,256 words, in 42 of 1,081,344 trials. The question (relaxed wait on FULL, relaxed relay) and the PTX control lost none, and `other` was 0. The window opened far less often than on the B300 (40–73% of trials there), but it opened, and the question never lost a word.

## Job 23824873, batch 181: T1092 and T1093

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23824873 (`job-hopper181-i.sh`, `run181.sh`) ran on November 12 at 01:49:09–01:49:17 CST, with the GPU to itself. Builds: nvcc 13.2 `-O3` for sm_90a of the B300 records' sources (md5 in `build181/md5.txt`; empty logs). One process each under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out181/`). SASS is in `sass181/`, the same orders as on the B300.

**Results.**
- **T1092** (four writer lanes; lane 0 releases a common flag after a warp meet; 101,376 cross-SM checks per row and delay band, no same-SM pair, no timeout): row 1 (the question) 0 stale in every band; row 0 (each writer releases) 0; row 3 (a relaxed common flag) 0; row 2 (lane 0 releases before the others store) 37,604 and 37,417 at delay 0, 78,094 and 77,449 at 256, all at 2,048; row 4 (no second meet) 38,814, 75,103 and all. As on the B300: the meet orders the handoff, and the release qualifier is not needed for it here.
- **T1093** (an exit-gated one-shot query of the thread's own bulk copy): `true` 0 of 168,960 in every row, the ungated calibrations included. Uninformative, as on the B300.

## Job 23825090, batch 182: T1097

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23825090 (`job-hopper182-i.sh`, `run182.sh`) ran on November 12 at 01:53:30–01:53:35 CST, with the GPU to itself. Build: nvcc 13.2 `-O3` for sm_90a of the B300 record's `T1097/test.cu` (md5 in `build182/md5.txt`; empty log). One process under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out182/`). SASS is in `sass182/`: both warp-sync sites survive as divergence tests with a `WARPSYNC.COLLECTIVE` path, the writers' 65 stores stay in their branch, and lane 0's release follows its sync.

**Results** (stale payload words over 16,368 cross-SM checks per row and gap, eight rounds; 1,024 same-SM checks excluded; no timeout): row 0 (meet, then lane 0's release) 0; row 1 (the same meet, a relaxed flag) 819 at gap 0, 686 at 128, 731 at 512, 621 at 2,048, 0 at 8,192; rows 2 and 4 all stale; row 3 0.

## Job 23825177, batch 183: T1100

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23825177 (`job-hopper183-i.sh`, `run183.sh`) ran on November 12 at 02:19:30–02:20:20 CST, with the GPU to itself. Build: nvcc 13.2 `-O3` for sm_90a of the B300 record's `T1100/test.cu` (md5 in `build183/md5.txt`; empty log). One process under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out183/`). SASS is in `sass183/`, the B300's sequences: no GPU-scope membar in any question row.

**Results** (132 CTAs; `after` of trials, no torn or `other`): `NOWAIT_SELF` 0 of 10,644,480; `WAIT0_SELF` 0 of 10,036,224 (mean wait 10,262 cycles); `SPIN_SELF` 0 of 10,036,224; `WAIT0PF_SELF` 0 of 9,056,256; `NOWAIT_BAR` 0 of 10,779,648; `WAIT0_BAR` 0 of 10,678,272. Uncalibrated, as on the B300: no store from the issuing SM ever overtook the backlog.

## Job 23825411, batch 184: T1101, T1102 test-b and T1103

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23825411 (`job-hopper184-i.sh`, `run184.sh`) ran on November 12 at 02:29:48–02:30:43 CST, with the GPU to itself. Builds: nvcc 13.2 `-O3` for sm_90a of the B300 records' sources (md5 in `build184/md5.txt`; empty logs). One process each under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out184/`). SASS is in `sass184/`, the B300's sequences.

**Results.**
- **T1101** (bulk store published through a release exchange; stale of 1,894,400 words per row): F0 0; Q1–Q3 0; the no-wait release-exchange controls C4 and C5 0, so the window never opened for them and the zero is inconclusive here (T5021's store version behaved the same on the H200). C0, C1, C2 and C6 fired (C6, wait then relaxed signal, 16,190).
- **T1102 test-b** (same-bytes bulk-reduce backlog, the issuer's own access after the wait): every row 0, the spin calibrations included (6.4–7.6 M trials per row); the wait's p50 9,990 cycles, max 48,306. Uninformative.
- **T1103** (cross-site warp sync, latency-derived delays; 49,104 cross-SM checks per row): row 0 (release) 0; row 1 (relaxed) 2,184 at no delay and 64 of 196,416 when delayed by the release's span quantiles, at achieved delays from about the release's p50 up to just under its maximum, never beyond; rows 2 and 4 all stale, row 3 0. The release's span: p50 6,102–8,681 cycles, max 10,466.

## Job 23826136, batch 185: T1108, T1104, T1105, T1107 and T1106

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23826136 (`job-hopper185-i.sh`, `run185.sh`) ran on November 12 at 03:48:22–03:48:35 CST, with the GPU to itself. Builds: nvcc 13.2 `-O3` for sm_90a of the B300 records' sources, unchanged (md5 in `build185/md5.txt`; empty logs). One process each under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out185/`). SASS is in `sass185/`, the B300's sequences: the volatile poll's `MEMBAR.SC.CTA; LDG.E.STRONG.SYS` per iteration; `fence.sc.cluster` identical to `fence.sc.gpu`; `EXIT` right after every target `ARRIVES`; the same `USETMAXREG` immediates.

**Results.**
- **T1108** (volatile poll liveness): the weak reload read stale in 96.5% of 1,472,269 trials; the volatile poll (question) and the `.relaxed.gpu` control read the new value on their first try in all 1,217,325 and 1,219,743 trials; the weak poll timed out in 32,196 of its 32,218 stale trials. Supports V1 here too.
- **T1104** (SB past `fence.sc.cluster`): NONE fired in 6 of 786,432 global pairs and none in shared; every other row 0. No window, inconclusive, as on the B300.
- **T1105** (three-thread SB across scopes): no all-zero in any row and `r1_zero` 0 everywhere, so no window, inconclusive. T2 missed T0's `x` far more often than on the B300: 109,418 trials with no fence, 33,130 with `fence.acq_rel.cta` and 36,090 with `fence.sc.cta` (0 with delays or `fence.sc.gpu`).
- **T1107** (cp.async after the issuer's exit; of 3,168): kind 0 under traffic complete at the first query in 0 trials at delay 0 and all from delay 1,024, where 2,020 CTAs already had competing progress (all CTAs from 8,192); without traffic 2,320 at delay 0. Kinds 1 and 2 complete at every first query. Every row seen = n, bad = 0, drained = n; the calibration never completed early.
- **T1106** (register credit split; 9,504 trials per variant): every split row exactly one return, the unsplit controls one, the shortage none, the full budget two, `bad` 0.

## Job 23826452, batch 186: T1110, T1111 and T1112

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23826452 (`job-hopper186-i.sh`, `run186.sh`) ran on November 12 at 04:14:55–04:15:05 CST, with the GPU to itself. Builds: nvcc 13.2 `-O3` for sm_90a of the B300 records' sources, unchanged (md5 in `build186/md5.txt`; empty logs). One process each under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out186/`). SASS is in `sass186/`: the B300's lowerings (the 32-bit bit fields' `PRMT` low-byte step and `SGXT`/`BMSK`, the 64-bit ones' `SHF.L.U64.HI` expansion; `SHF` with register amounts for FA4's masks; `FMNMX.NAN`, `FADD |a|` and a folded `MOV 0x7fffffff`).

**Results, identical to the B300's and the A100's.**
- **T1110**: 23 of 26 forms matched PTX in every case; `bfe.u64`, `bfe.s64` and `bfi.b64` mismatched in 2,794, 2,698 and 4,015 of 14,400 cases each, where a position or length of 256 or more acts as its full value instead of PTX's `& 0xff`.
- **T1111**: 0 mismatches against PTX's clamp in all 611 limits and every form.
- **T1112**: every NaN result `0x7fffffff`, including `abs`, `neg` and the folded rows; the three-input row is skipped on sm_90a; the amax merge kept all 32 NaN inputs.

## Job 23826746, batch 187: T1116

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23826746 (`job-hopper187-i.sh`, `run187.sh`) ran on November 12 at 05:01:34–05:01:41 CST, with the GPU to itself. Build: nvcc 13.2 `-O3` for sm_90a of the B300 record's `T1116/test.cu` (md5 in `build187/md5.txt`; empty log). One process under a 200 s kill, `SANITY OK` before and after, `rc=0` (`out187/`). SASS is in `sass187/`: the consumer's 64 measured reads per lane are `LD.E` through the cluster window, its `BAR.SYNC 0x1, 0x40` waits on none of them, and `fence.proxy.async.shared::cta` is `MEMBAR.ALL.CTA; FENCE.VIEW.ASYNC.S` before the reader's barrier (V1) and before each producer `UBLKCP` (V6).

**Results** (tiles with next-tile words of 264,000): V0 bare 263,736; V6 issuer fence (mean 355 cycles) **0**; V5 matched delay 356 cycles 263,736; V5 1,024 cycles 25,685; V1 reader fence **0**; V2 detection 263,736. The fence orders the CTA's own reads through the cluster window beyond delay, as on the B300.

## Job 23826870, batch 188: T1117

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23826870 (`job-hopper188-i.sh`, `run188.sh`) ran on November 12 at 05:05:22–05:05:28 CST, with the GPU to itself. Build: nvcc 13.2 `-O3` for sm_90a of the B300 record's `T1117/test.cu` (md5 in `build188/md5.txt`; empty log). One process under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out188/`). SASS is in `sass188/`: one `LDG.E.U8` and `STG.E.U8` per bit in the kernel-shape loop, `LDG.E`/`STG.E` in the calibration, `REDG.E.OR`/`REDG.E.AND` in the edit.

**Results** (bits wrong of 6,488,064; all 1,536 neighbour pairs overlapped): W word-RMW calibration 576,684 (8.9%); Q byte-RMW, the kernel's shape, **0**; E `red.or`/`red.and` 0 at ld 264 and 0 of 6,389,760 at ld 260. E's store phase took 0.096 of Q's time.

## Job 23827195, batch 189: T1128 and T1129

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23827195 (`job-hopper189-i.sh`, `run189.sh`) ran on November 12 at 05:42:42–05:42:49 CST, with the GPU to itself. Builds: nvcc 13.2 `-O3` for sm_90a of the B300 records' sources, unchanged (md5 in `build189/md5.txt`; empty logs). One process each under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out189/`). SASS is in `sass189/`: T1128's remote store, arrive, row fence (none; `MEMBAR.ALL.CTA`; `MEMBAR.ALL.CTA; MEMBAR.ALL.GPU; ERRBAR`) and `UBLKCP`; T1129's query, then the copy unconditionally (calibration) or behind a branch on the answer (question).

**Results.**
- **T1128** (`.cta` release before an async issue, own-CTA observer): stale 0 of 405,504 in every row, the no-fence calibration included. Inconclusive, as on the B300.
- **T1129** (exit-gated one-shot `try_wait`): both ungated calibrations true in 50,688 of 50,688 queries; both exit-gated rows true in 0; `payload_bad` 0. The quiet-wait gate holds, calibrated, as on the B300.

## Job 23827233, batch 190: T1120, T1122, T1123 test-b, T1125 and T1131

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23827233 (`job-hopper190-i.sh`, `run190.sh`) ran on November 12 at 06:00:02–06:00:37 CST, with the GPU to itself. Builds: nvcc 13.2 `-O3` for sm_90a of the B300 records' sources (T1123 its test-b; md5 in `build190/md5.txt`; empty logs). One process per test, and one per row for T1120 and T1125, each under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out190/`). SASS is in `sass190/`.

**Results.**
- **T1120** (aligned rank-4/5 tensor boxes, nine rows): every row exact through both maps; maps differ only in words 16 and 18, as on the B300.
- **T1122** (vector tearing): every question row torn 0; controls tore (control 5: 18,784 adjacent, 4.36e9 one per line; control 6: 768 and 4.33e9). Supports U on the H200's global memory, F-memory-6's missing machine.
- **T1123 test-b** (cooperative envreg workspace): ordinary launch 0,0; workspace `0x00007fc056c00000` constant over 200 launches, `bad_pre` 0; two concurrent cooperative grids got distinct workspaces in all 20 overlapping pairs.
- **T1125** (f16 rank-4/5 load/store roundtrip, four rows): every row exact, loads and stores.
- **T1131** (envreg constancy): all 32 registers constant and grid-wide; `%envreg1/2` 0 in the first ordinary launch, the cooperative workspace in every launch after the first cooperative one.

## Job 23827357, batch 191: T1132 and T1133

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23827357 (`job-hopper191-i.sh`, `run191.sh`) ran on November 12 at 06:27:09–06:27:53 CST, with the GPU to itself. T1133 was added to `run191.sh` while the job was pending. Builds: nvcc 13.2 `-O3` for sm_90a of the B300 records' sources, unchanged (md5 in `build191/md5.txt`). T1132's log has warning 550-D (an unused variable); T1133's is empty. One process each under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out191/`). SASS is in `sass191/`: the same producer sequences as on the B300, except that sm_90a predicates T1132's elected release sequence on the `ELECT` predicate, and lays out T1133's B4c loop for lanes 1–31 before lane 0's copy path.

**Results.**
- **T1132** (cluster-scope release arrive after `bar.warp.sync`, 264 CTAs in clusters of 2): Q0, Q1, Q1x and Q4 stale 0 of 536,346,624 other-lane checks each. Q4c fired in both instances (8,735 and 9,879), Q2 leaked (1,537 of 17,301,504 slot-0 and 22,606 other-lane checks), and Q3 went about 32% stale. Unlike the B300, Q4c's own slot 0 was almost never stale (0 and 1). Q1 is calibrated by Q2; test.cu's Q4 is not calibrated for its own timing (its loop stored `t` from iteration 0), which the test-b in batch 192 fixes. See the B300 record.
- **T1133** (bulk copy after `bar.warp.sync`, 264 CTAs): B0, B1 and B4 stale 0 of 138,412,032 lane-0 and 4,290,772,992 other-lane words. B2, B3 and B4c were stale in every word. B1 is calibrated by B2; test.cu's B4 is not calibrated for its own timing, which the test-b in batch 192 fixes. See the B300 record.

## Job 23828389, batch 192: T1132 and T1133 test-b and test-c, T1134 and T1135

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23828389 (`job-hopper192-i.sh`, `run192.sh`) ran on November 12 at 07:11:36–07:13:15 CST, with the GPU to itself. T1134, T1135 and the test-c's were added to `run192.sh` while the job was pending. Builds: nvcc 13.2 `-O3` for sm_90a of the B300 records' sources (md5 in `build192/md5.txt`; T1132's logs have warning 550-D, an unused variable, the rest are empty). One process each under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out192/`), except T1135's processes, which end with the intended `cudaErrorAssert` and `cudaErrorLaunchFailure`. SASS is in `sass192/`.

**Results.**
- **T1132** test-b and test-c (cluster release arrive after `bar.warp.sync`, the late stores at the loop end, aligned in test-c): Q0, Q1, Q1x, Q4 and the relaxed-arrive Q4r read 0 of 536,346,624 other-lane checks in both. Q4c went 36% and 79% stale, and Q2 leaked (22,966 and 23,722). Q4r's zero means the release is not separated from issue order in the diverged shape here.
- **T1133** test-b and test-c (bulk copy after `bar.warp.sync`): B0, B1 and B4 read 0. The fence-less B4n missed 54,405,288 and 44,823,828 of 4,290,772,992 other-lane words (none of lane 0's), and B2, B3 and B4c every word. Calibrated.
- **T1134** (int-to-float, all 2^32 inputs): 0 mismatches in both forms, controls fired, `PASS`.
- **T1135** (trap and assert):
  - Assert: A stored AFTER in 0 of 33 CTAs, while its CTAs heartbeated 133–178 µs past the assert. Acal stored in 33, and the Acal CTAs ran to 200 µs.
  - Barrier past an assert: AB stored 0, against ABcal 33 at 2.2–2.3 µs.
  - Trap: Tfast and Tslow stored 0, against Efast 33 at 1.8–1.95 µs and Eslow 33 at 202–203 µs. But the trapping CTAs' heartbeats ended at 0.9–1.9 µs, before the exit calibration's release, so the trap barrier rows are inconclusive here.

See the B300 records.

## Job 23828886, batch 193: T1137

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23828886 (`job-hopper193-i.sh`, `run193.sh`) ran on November 12 at 07:27:51–07:27:58 CST, with the GPU to itself. Build: nvcc 13.2 `-O3` for sm_90a of the B300 record's source, unchanged (md5 in `build193/md5.txt`; empty log). One process under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out193/`). SASS is in `sass193/`.

**Results.** T1137 (concurrent float reductions to one element, 528 CTAs):
- **Question rows.** Every row kept its absorbing initial bits in all 20 trials: `red.f32` (t0, lanes, lanes4), `atom.f32` (all returns 2^24), `red.f16x2` and both bulk `.add.f32` rows. That is up to 1,081,344 contending adds per element.
- **Calibrations.**
  - The one-address `red-f32-lanes` took 46× the time of the spread twin (1.903 vs 0.041 ms).
  - The plain read-modify-write rows lost 2.68 M and 21.6 M updates, while `red.u32` lost none.
  - The rounding rows show round-to-nearest-even.
- **Verdict.** A sequential fold as measured, as on the B300 and A100. See the B300 record.

## Job 23829010, batch 194: T1137 test-b

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23829010 (`job-hopper194-i.sh`, `run194.sh`) ran on November 12 at 07:38:42–07:38:50 CST, with the GPU to itself. Build: nvcc 13.2 `-O3` for sm_90a of the B300 record's `test-b.cu` (md5 in `build194/md5.txt`; empty log). One process under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out194/`). SASS is in `sass194/`.

**Results.** T1137 test-b adds exact-sum twins of the lanes rows (initial value 0, totals below 2^24), the float path's completeness calibration.
- **Exact rows.** `red-f32-lanes-x`, `red-f32-lanes4-x` and `atom-f32-lanes-x` lost no update: 1,081,344 adds per element, 270,336 for lanes4.
- **Original rows.** Every one repeated batch 193's result.
- **The integer calibration.** ptxas warp-aggregates `red-u32-lanes` (one leader red per warp), so its zero is not a completeness calibration. See the B300 record.

## Job 23829145, batch 195: T1138

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23829145 (`job-hopper195-i.sh`, `run195.sh`) ran on November 12 at 08:00:22–08:00:29 CST, with the GPU to itself. Build: nvcc 13.2 `-O3` for sm_90a of the B300 record's source, unchanged (md5 in `build195/md5.txt`; empty log). One process under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out195/`). SASS is in `sass195/`: one `UBLKRED.G.S.ADD.F32.RN` and one `UTMACMDFLUSH` per issue.

**Results.** T1138 (bulk `.add.f32` reductions queueing on one block, 528 CTAs):
- **Question rows.** `bulk-t0`, `bulk-w4` and `bulk-spread` kept their absorbing 2^24 in all 20 trials.
- **Exact rows.** The exact-sum twins ended at exactly 33,792 and 135,168.
- **Serialization.** Net of the empty launch, the one block took 36.7× its spread twin (0.0587 vs 0.0016 ms), and four issuers 4.03× one (a fixed drain rate).
- **Verdict.** A sequential fold while the block serialized (the depth pending at once is not measured), as on the B300. See the B300 record.

## Job 23829507, batch 196: T1139 and T1140

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200 (132 SMs), driver 595.71.05. Job 23829507 (`job-hopper196-i.sh`, `run196.sh`) ran on November 12 at 08:35:04–08:35:11 CST, with the GPU to itself. Builds: nvcc 13.2 `-O3` for sm_90a of the B300 records' sources, unchanged (md5 in `build196/md5.txt`; only warnings 550-D for unused intermediates). One process each under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out196/`). SASS is in `sass196/`.

**Results.**
- **T1139** (exact `mul.hi` and the c70/c47/c92 reciprocal-division adapters): all four `mul.hi` forms exact on 298,625 pairs, and all 46 adapter cases exact, with the same 5 quotient differences as on the B300. `RESULT PASS`.
- **T1140** (16 `mul`/`mad` forms and the divide-by-3 sequence): 0 mismatches on 68,911 triples in every row, MAGIC3 exact, `CALIBRATION missing=0`. Identical to the B300's and A100's.

## Job 23829846, batch 197: T1143

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23829846 (`job-hopper197-i.sh`, `run197.sh`) ran on November 12 at 08:54:39–08:54:41 CST, with the GPU to itself. Build: nvcc 13.2 `-O3` for sm_90a of the B300 record's source, unchanged (md5 in `build197/md5.txt`; empty build log). One process under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out197/`). SASS is in `sass197/`.

**Results.**
- **T1143** (a warp rendezvous carrying other lanes' pending reads through one lane's GPU release): CAL, WARP and CTA each read 0 late values of 253,952, as on the B300 and A100. The calibration never fired. In the SASS, as on the other machines, the converged WARP path is a `BRA.DIV` alone and lane 0's `MEMBAR.ALL.GPU` waits on no load scoreboard.

## Job 23830365, batch 198: T1144 and its test-b

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23830365 (`job-hopper198-i.sh`, `run198.sh`) ran on November 12 at 09:19:04–09:19:09 CST, with the GPU to itself. Builds: nvcc 13.2 `-O3` for sm_90a of the B300 record's `test.cu` and `test-b.cu`, unchanged (md5 in `build198/md5.txt`; warning 550-D only, an unused arrive state). One process each under a 150 s kill, `SANITY OK` before and after (`out198/`). SASS is in `sass198/`.

**Results.**
- **T1144** (mbarrier count extremes): every row with operands at most 2^20 − 1 (K1–K3, Q1–Q7) had 0 mismatches of 1,056, and Q8 (`expect_tx` of 2M − 1) failed the launch, rc=1, as on the B300. Q8 and Q9 were later refused as undefined (their operand is outside the tx-count's range); their faults are recorded only.
- **T1144 test-b** (Q8 removed): the same zeros, and Q9 (`complete_tx` of 2M − 1, refused likewise) failed the launch, rc=1, as on the B300. Sanity passed after both faults.

## Job 23830707, batch 199: T1145 test-b and T1147 test-b

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23830707 (`job-hopper199-i.sh`, `run199.sh`) ran on November 12 at 09:39:42–09:39:45 CST, with the GPU to itself. Builds: nvcc 13.2 `-O3` for sm_90a of the B300 records' `test-b.cu` sources, unchanged (md5 in `build199/md5.txt`; empty build logs). One process each under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out199/`). SASS is in `sass199/`.

**Results.**
- **T1145 test-b** (a kernel parameter read by `ld.param` and through its generic address; the store row refused): in rows 0 and 1, every CTA read the launch value both ways, and in row 1 every CTA saw the calibration word after the acquire. The next launch read the launch value. As on the B300 and A100.
- **T1147 test-b** (pending reads carried through a warp rendezvous and one lane's release; 66 pairs): row 0 read 0 late values of 1,047,552 and row 1 (relaxed flag) 0 at every delay. Rows 2 and 4 were late in every check, row 3 read 0, and the marker calibration (row 5) was late in 435. The sm_90a SASS drains the probe loads at the readers' divergent rendezvous, as on the B300, so rows 0 and 1 are compiler-ordered.

## Job 23831752, batch 200: T1150

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23831752 (`job-hopper200-i.sh`, `run200.sh`) ran on November 12 at 10:23:34–10:23:36 CST, with the GPU to itself. Build: nvcc 13.2 `-O3` for sm_90a of the B300 record's `test.cu`, unchanged (md5 in `build200/md5.txt`; empty build log). One process under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out200/`). SASS is in `sass200/`.

**Results.**
- **T1150** (fill retirement through 1 to 8 relaxed cross-CTA relays; 33 four-CTA clusters):
  - Every question row read 0 old words of 12,976,128.
  - The calibration fired at depths 1, 2 and 4 without the flood and at every depth with it (28,056 old words at depth 8).
  - `otherWords` was 0 everywhere.
  - The SASS meets the record's audit in all 16 kernels.


## Job 23832002, batch 201: T1151

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23832002 (`out201/job-hopper201-i.sh`, `out201/run201.sh`) ran on November 12 at 10:41:26–10:41:28 CST, with the GPU to itself. Build: nvcc 13.2 `-O3` for sm_90a of the B300 record's `test.cu`, unchanged (md5 in `build201/md5.txt`; empty build log). One process under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out201/`). SASS is in `sass201/`.

**Results.**
- **T1151** (one shared predicate for `set` and `setp` on `.f32`):
  - Every question row of the 28 comparison kernels, and the `max.NaN`/`set.equ` replay, read 0 mismatches over 66,688 operand pairs.
  - `seen` and `injected_bad` were 66,688 in every kernel.
  - The verdict was `CONSISTENT`, as on the B300 and A100.
  - The SASS meets the record's audit: conditions, `.FTZ` and operands in all 28 kernels, and `FMNMX.NAN` then `FSETP.EQU` in the replay.


## Job 23832633, batch 202: T1153

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23832633 (`out202/job-hopper202-i.sh`, `out202/run202.sh`) ran on November 12 at 11:25:53–11:25:55 CST, with the GPU to itself. Build: nvcc 13.2 `-O3` for sm_90a of the B300 record's `test.cu`, unchanged (md5 in `build202/md5.txt`; empty build log). One process under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out202/`). SASS is in `sass202/`.

**Results.**
- **T1153** (how far T267's `try_wait` retry-predicate miscompile reaches):
  - LOOP_POST and LOOP_PRED read r = 0 in all 1,107,296,256 trials, though PTX gives r = 1.
  - PEEK, LOOP_IN and TEST_PEEK read r = 1 in every trial.
  - In the SASS, the post-loop code reads the retry's P0 through guarded `SEL`s. P0 was last written false by the `mbarrier.init` waterfall. The fast `TRYWAIT` writes P1.
  - The proposal's `audit.py` flags this sm_90a form, unlike the B300's. See the B300 record.


## Job 23832784, batch 203: T1155 (and its test-b) and T1156

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05. Job 23832784 (`out203/job-hopper203-i.sh`, `out203/run203.sh`) ran on November 12 at 11:50:50–11:50:58 CST, with the GPU to itself. Builds: nvcc 13.2 `-O3` for sm_90a of the B300 records' `test.cu` and T1155's `test-b.cu` (md5s in `build203/md5.txt`; empty build logs). One process each under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out203/`). SASS is in `sass203/`.

**Results.**
- **T1155** (vector-width atomicity):
  - The 32-byte rows were skipped (they need sm_100).
  - Every 16- and 8-byte question row read 0 torn, global and shared, in both sources.
  - The global 16-byte split never tore.
  - test.cu's shared split was merged by ptxas into one `STS.128` and read 0. test-b's two `STS.64` tore in 498,629,728 of 6,643,777,536 reads (7.5%).
  - So the shared zeros are calibrated here and the global ones are not.
- **T1156** (lop3 truth tables): 0 mismatches over 1,048,576 cases in every form, the controls as on the B300, and every LUT a separate `LOP3` in the SASS.

## Job 23833274, batch 204: T1158, T1159 test-b, T1160, T1161, T1163 and T1164

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out204/sacct.txt`). Job 23833274 (`out204/job-hopper204-i.sh`, `out204/run204.sh`) ran on November 12 at 12:09:15–12:10:15 CST, with the GPU to itself. Builds: nvcc 13.2 `-O3` for sm_90a of the B300 records' `test.cu`, and T1159's `test-b.cu` (md5s in `build204/md5.txt`; the build logs are empty but T1160's, which holds only the unused-variable warning 550-D). One process each under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out204/`). SASS is in `sass204/`.

**Results.**
- **T1158** (other lanes' pending reads relayed through a second warp): every row read 0 late of 196,608, with and without the flood, the no-meet calibration included, so the run is inconclusive here as on the B300.
- **T1159 test-b** (packed `lop3` dequantization): 0 bad results in both forms over 294,912 packed pairs.
- **T1160** (`cp.async` arrive-on coverage through a relaxed relay): every arrive-on row read 0 stale of 13,200,000 epochs, and CALIB was stale in 13,199,798 and 13,199,853 (99.998% and 99.999%), aborts 0.
- **T1161** (bulk reductions before a release/acquire cluster relay): neither calibration fired (NOWAIT 0 and WAIT0 0 of 5,068,800 trials; RELACQ 0 of 4,139,520), so this machine's rows decide nothing.
- **T1163** (eight-lane butterflies after exits): every one of the 58 rows read `mismatch=0`, `RESULT PASS`.
- **T1164** (shuffle source and predicate selection): `ptx_mismatch` and `ignored_bit_mismatch` 0 in every mode over 2,097,152 cases each, `RESULT PASS`.

See the B300 records.

## Job 23835673, batch 205: T1173 and T1177

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out205/sacct.txt`). Job 23835673 (`out205/job-hopper205-i.sh`, `out205/run205.sh`) ran on November 12 at 14:03:38–14:03:41 CST, with the GPU to itself. Builds: nvcc 13.2 `-O3` for sm_90a of the B300 records' `test.cu` (md5s in `build205/md5.txt`; empty build logs). One process each under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out205/`). SASS is in `sass205/`.

**Results.**
- **T1173** (can two CTAs of one cluster share an SM): no cluster of 2, 4 or 8 had two CTAs on one SM (16,896, 8,448 and 4,224 clusters per row, each hold), `smid_changed` 0; the calibration spread its CTAs evenly (32 per SM over the launch, by construction) and its adjacent pairs never shared an SM, so, as on the B300, nothing shows sharing was possible.
- **T1177** (bar.warp.sync with another warp's pending stores): every row read 0 stale of 2,162,688 words per round, the calibration included: inconclusive, as on the B300.

See the B300 records.

## Job 23836911, batch 206: T1166, T1168, T1169 and T1170

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out206/sacct.txt`). Job 23836911 (`out206/job-hopper206-i.sh`, `out206/run206.sh`) ran on November 12 at 14:06:19–14:06:26 CST, with the GPU to itself. Builds: nvcc 13.2 `-O3` for sm_90a of the B300 records' `test.cu` (md5s in `build206/md5.txt`; the build logs are empty but T1169's, which holds only the unused-variable warning 550-D). One process each under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out206/`). SASS is in `sass206/`.

**Results.**
- **T1166** (T1163's eight-lane shuffles after exits, with a watchdog): all 58 rows `mismatch=0`, `RESULT PASS`; the SASS is identical to T1163's sm_90a build.
- **T1168** (floating min/max algebra): every two-input, fold, self and seeded row passed (`VERDICT PASS`); the three-input rows print `SKIP target_requires_sm100`. Plain `max(x,x)` preserved every NaN payload, as on the B300, because ptxas stores the input register.
- **T1169** (mbarrier phase cumulativity): CAL and CAL2 stale in all 4,440,000 trials, TEST and DIRECT 0.
- **T1170** (shuffles through overlapping subgroups): every mode `mismatches=0`, `RESULT PASS`.

See the B300 records.

## Job 23837144, batch 207: T1174, T1178–T1184, T1186, T1187 and T1189

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out207/sacct.txt`). Job 23837144 (`out207/job-hopper207-i.sh`, `out207/run207.sh`) ran on November 12 at 14:37:51–14:38:10 CST, with the GPU to itself. Builds: nvcc 13.2 `-O3` for sm_90a of the B300 records' `test.cu` (md5s in `build207/md5.txt`; empty build logs). One process each under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out207/`). SASS is in `sass207/`.

**Results.**
- **TMA geometry.** T1174 (outer traversal steps), T1179 (steps written through `tensormap.replace`) and T1182 (stores) matched the compact sampled reading in every row; T1186 (aligned rank-4/5 inner crossings), T1187 (the same with 128-byte swizzle) and T1189 (negative-coordinate lower crossings) read `bad=0` and `guard_bad=0` in all 160 copies.
- **T1178 and T1181** (aligned-barrier loops with a lane-dependent retry): every row completed with `err=0`; the two-latch loop keeps one `BAR.SYNC` on sm_90a.
- **T1180** (`try_wait` predicate after the retry loop): LOOP_POST, LOOP_DER and POST_ST read stale in every trial and LOOP_BRA in 3.1%; FWD_POST, which ptxas does not split on sm_90a, read correctly, as did LOOP_AND, GUARD_IN and LOOP_IN.
- **T1183** (packed f16 atomics): no unequal packed pair, while split-natural left 17.5% unequal.
- **T1184** (wait answers copied in the block): CARRY_MOV read stale in every trial; CARRY_AND was correct.

See the B300 records.

## Job 23837557, batch 208: T1191

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out208/sacct.txt`). Job 23837557 (`out208/job-hopper208-i.sh`, `out208/run208.sh`) ran on November 12 at 15:34:51–15:34:53 CST, with the GPU to itself. Build: nvcc 13.2 `-O3` for sm_90a of the B300 record's `test.cu` (md5 in `build208/md5.txt`; empty build log). One process under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out208/`). SASS is in `sass208/`.

**Results.**
- **T1191** (a warp meet carrying pending reads through another warp's GPU release): WARP, NO_MEET and CTA_CONTROL read 0 overwritten probes in both memory modes; in mapped memory WARP_RELAXED_FLAG fired 35 times and EARLY 5 times; device memory 0 everywhere. As on the B300 and the A100, NO_MEET's zero leaves S and P unseparated.

See the B300 record.

## Job 23838530, batch 209: T1192, T1193, T1194, T1196, T1197 and the T1153 reproducer

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out209/sacct.txt`). Job 23838530 (`out209/job-hopper209-i.sh`, `out209/run209.sh`) ran on November 12 at 15:45:40–15:46:28 CST, with the GPU to itself. Builds: nvcc 13.2 `-O3` for sm_90a of the B300 records' `test.cu` (md5s in `build209/md5.txt`; the logs are empty but T1192's, which holds only the unused-variable warning 177-D for `slot`). The reproducer's three sm_90a binaries were built on Della with CUDA 13.3, 13.2 and 12.9. One process each under a 150 s kill (60 s for the reproducer), `SANITY OK` before and after (`out209/`). SASS is in `sass209/`.

**Results.**
- **T1192** (cluster co-location with one SM's thread slots free): void, as on the B300. Every probe CTA, calibrations included, started only after the host's final release, so the placement question is unanswered; with the GPU to itself here, time slicing with another context does not explain it.
- **T1193 and T1197** (`ex2.approx` over all 2^32 inputs): the same counts as on the B300 and the A100: the unit cut holds in both forms, and the plain form misses only the exact power at −127.
- **T1194** (the softmax fragment's weight at score = max): rows 0 and 1 give 1 + 6 ulp and +∞, as elsewhere; the packed forms are absent on sm_90a.
- **T1196** (cluster start refill by count), the isolated run: whole-cluster owed starts came within 0.29 µs; with partly exited clusters no start was owed, every one coming with K or more clusters live (up to 116 against K = 66 for clusters of 2), so the promise is untested under partial exits there.
- **The T1153 reproducer** (`hardware/b300-2026-11-03/T1153/repro/`): modes 0–4 gave the wrong answer in all 17,301,504 trials under 13.3, 13.2 and 12.9, and the control (mode 5) was correct (`out209/R1153-*.txt`).

See the B300 records.

## Job 23839909, batch 210: T1199, T1200, T1201 and T1203

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out210/sacct.txt`). Job 23839909 (`out210/job-hopper210-i.sh`, `out210/run210.sh`) ran on November 12 at 17:05:27–17:07:00 CST, with the GPU to itself. Builds: nvcc 13.2 `-O3` for sm_90a of the B300 records' `test.cu` for T1199, T1200 and T1203 (md5s in `build210/md5.txt`; the logs are empty but T1203's, which holds only the host macro's shadowing warning 549-D). T1201 needs CUDA 13.3 or later, so its two sm_90a binaries were built on Della with nvcc 13.3 and 13.4 (their SASS is in the B300 record). One process each under a 150 s kill, `SANITY OK` before and after, `rc=0` (`out210/`). SASS is in `sass210/`.

**Results.**
- **T1199** (does an `mbarrier.init` reach an asynchronous `complete_tx` without a proxy fence): both calibrations read 0 stale, as on the B300, so no window opened: inconclusive. No row lost a trial here.
- **T1200** (an observed fill's `complete_tx` against a DSMEM overwrite through relaxed relays): mode 1 left 0 tile words old in all 6 cells and the calibration fired in every cell; the zero is separated from delay in the depth-1 flooded cell.
- **T1201** (a completed bulk group against a peer store through a relaxed handoff): both builds keep the peer's store after its poll, but every row, the no-wait calibration included, read 0: inconclusive. (On the B300 the rows are void: ptxas for sm_100a/sm_103a issues the store before the poll's exit test.)
- **T1203** (a two-latch aligned join): `PASS all rows`; the two-latch kernel is instruction-identical to its single-latch twin here too (class (i)).

See the B300 records.

## Job 23840127, batch 211: T1204, T1207 and T1208

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out211/sacct.txt`). Job 23840127 (`out211/job-hopper211-i.sh`, `out211/run211.sh`) ran on November 12 at 17:17:44–17:17:53 CST, with the GPU to itself. Builds: nvcc 13.2 `-O3 -lineinfo` for sm_90a of the B300 records' `test.cu` (md5s in `build211/md5.txt`; the logs are empty but T1204's, which holds only warning 549-D). One process each under a 150 s kill, `SANITY OK` before and after (`out211/`). SASS is in `sass211/`.

**Results.**
- **T1204** (an aligned barrier after a private retry with a latent post-barrier edge): failed exactly as on the B300. MODE0 selector 2 counted `calls` 65,536 of 32,768 with every lane bad, `rc=4`, so MODE1 and MODE2 did not run. The sm_90a code keeps the counter in a uniform register and reaches `BAR.SYNC` with the warp diverged.
- **T1207** (16-byte vector `red`/`atom` add atomicity): `red-v4` and `atom-v4` mixed element orders in 0 of 50,688,000 slot pairs each, where the four-scalar control mixed 69%; the 32-byte rows print `skipped` (sm_90 lacks them).
- **T1208** (an imported read through a local release/acquire, `bar.warp.sync` and a GPU release/acquire): 0 future reads in every mode, the calibration included: inconclusive, as on the B300.

See the B300 records.

## Job 23840355, batch 212: T1209 and T1213

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out212/sacct.txt`). Job 23840355 (`out212/job-hopper212-i.sh`, `out212/run212.sh`) ran on November 12 at 17:33:06–17:33:19 CST, with the GPU to itself. Builds: nvcc 13.2 `-O3 -lineinfo` for sm_90a of the B300 records' `test.cu` (md5s in `build212/md5.txt`; empty logs). One process each under a 150 s kill, `SANITY OK` before and after (`out212/`): T1209, T1213, then T1213's rows 10 and 11 alone. SASS is in `sass212/`.

**Results.**
- **T1209** (a relaxed `try_wait` loop, a no-effect rendezvous, then a weak load): V0 (calibration) stale in every trial; V1 stale in 540,665 and 540,667 of 540,672, because nvcc 13.2 places its load before the loop's `TRYWAIT`; V2 (`bar.warp.sync`) 0, its load after the loop behind `WARPSYNC.ALL`; V3 `skipped`. The order is a compiler barrier, as on the B300.
- **T1213** (a tile tensor store crossing the tensor's bounds): every upper-bound row wrote exactly its in-bounds elements and changed no other byte; in the racing form Q saw no payload or write-back while the calibration fired. The three lower-bound rows, outside PTX (S:22046–22048) and run by mistake, each raised "an illegal instruction was encountered" (`rc=4`).

See the B300 records.

## Job 23842641, batch 213: T1218 and T1219 (test-b)

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out213/sacct.txt`). Job 23842641 (`out213/job-hopper213-i.sh`, `out213/run213.sh`) ran on November 12 at 18:16:25–18:16:35 CST, with the GPU to itself. Builds: nvcc 13.2 `-O3 -std=c++17 -lineinfo` for sm_90a of the B300 records' `test-b.cu` (md5s in `build213/md5.txt`; empty logs). One process each under a 150 s kill, sanity before and after (`out213/`). SASS is in `sass213/`.

**Results.**
- **T1218** (a bulk store's `.read 1` wait before other warps overwrite its source, and the price of K1's edits): 0 late words in every row and pass. `CAL_window` returned within 11 cycles in every round, as two waits on one `DEPBAR` must; it measures no hardware window. Prices per round: the full-wait edit +10.6% (from `CCTL.IVALL`'s L1 invalidation), the fence edit about 0.5% by the step timer (5.9 cycles; loop median −0.5%).
- **T1219** (does a fence after `.read 1` wait out the newer in-flight store): no. Reuse took 288 ns with or without the fence, against 2,368 ns for the arms that drain the store. In the epilogue loop the fence edit cost −0.07% at grid 132 and 0.00% at grid 1; giving up the overlap cost 5% and 72%. T1219 started at 3% busy, from T1218's tail in the same job.

See the B300 records.

## Job 23844489, batch 215: T1227, T1225 and T1226

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out215/sacct.txt`). Job 23844489 (`out215/job-hopper215-i.sh`, `out215/run215.sh`) ran on November 12 at 19:46:15–19:46:27 CST, with the GPU to itself. Builds: nvcc 13.2 `-O3 -std=c++17 -lineinfo` for sm_90a of the B300 records' `test.cu` (T1227, T1225) and `test-b.cu` (T1226; md5s in `build215/md5.txt`; empty logs). One process each, sanity before and after (`out215/`). SASS is in `sass215/`. Batch 214, which held T1227 alone, was cancelled before it ran and replaced by this batch.

**Results.**
- **T1227** (can one converged warp's mbarrier poll answer its lanes differently): 0 mixed answers for `test_wait` (MODE0: 5,942,745–5,945,030 polls per seed, the transition sampled in every one of 1,212,416 trials) and for `try_wait` (MODE1: the transition sampled in only 123–149 trials per seed). The calibration mixed in 663,675–665,083 trials per seed.
- **T1225** (a two-block retry sharing the barrier loop's header): MODE0, the question, OK at selector 2 for trips 1 and 2. Both calibrations split as on the B300: MODE2 and MODE1 selector 2 counted `calls` 65,536 of 32,768, and MODE1 saw an early release in all 1,024 CTAs.
- **T1226** (a divergent `bra.uni` poll, run as test-b): MODE2 split at selectors 2 and 3 as on the B300. MODE1, FA4's plain-`bra` shape, OK at selectors 2 and 3 for trips 1 and 2. The refused rows printed `REFUSED`.

See the B300 records.

## Job 23844798, batch 216: the barrier-split reproducer, first version (T1225/repro)

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out216/sacct.txt`). Job 23844798 (`out216/job-hopper216-i.sh`, `out216/run216.sh`) ran on November 12 at 19:59:16–19:59:27 CST, with the GPU to itself. Build: nvcc 13.2 `-O3` for sm_90a of `T1225/repro/repro.cu` (md5s in `build216/md5.txt`; empty log). One process per mode under a 60 s kill, sanity before and after (`out216/`). SASS is in `sass216/`.

**Results.** Mode 0 (T1204's latent-edge shape): `calls != 1` in 126,976 of 131,072 lanes, WRONG. Mode 1 (the trip loop's latch into the retry): wrong in all 131,072 lanes, with an early release in all 4,096 CTAs. Mode 2 (the latch to the header, the control): CORRECT. The same as on the B300 under ptxas 12.9–13.3, except which lanes carry mode 0's doubled count.

See `T1225/repro/` in the B300 records. This batch ran the reproducer's first version (md5 1d5c11d5); batch 217 ran the version filed there.

## Job 23845444, batch 217: the barrier-split reproducer (T1225/repro), ptxas 13.3, 13.2 and 12.9

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out217/sacct.txt`). Job 23845444 (`out217/job-hopper217-i.sh`, `out217/run217.sh`) ran on November 12 at 20:24:11–20:24:29 CST, with the GPU to itself. Binaries: the sm_90a builds of `T1225/repro/repro.cu` (md5 39a39ee1) made with CUDA 13.3, 13.2 and 12.9 on <b300-node> and copied here (md5s in `build217/md5.txt`, matching the B300 record's `md5.txt`). One process per build and mode under a 60 s kill, sanity before and after (`out217/`).

**Results.** Under every toolkit: mode 0 (aligned `bar.sync`, the latch into the retry) and mode 2 (the non-aligned `barrier.sync`) WRONG, with `calls != 1` in all 131,072 lanes and an early release in all 4,096 CTAs; mode 1 (the latch to the header) CORRECT. All 4,096 CTAs completed in every run.

See `T1225/repro/` in the B300 records.

## Job 23877263, batch 218: T1229 and T1232

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out218/sacct.txt`). Job 23877263 (`out218/job-hopper218-i.sh`, `out218/run218.sh`) ran on November 13 at 10:34:31–10:34:40 CST, with the GPU to itself (0 MiB used before T1229, 0 MiB and 2% busy before T1232, from T1229's tail). Builds: nvcc 13.2 `-O3 -std=c++17` for sm_90a of the B300 records' `test-b.cu` (T1229, md5 f9236854; T1232, md5 58a4c0e1; md5s in `build218/md5.txt`; empty logs). One process each under a 150 s kill, sanity before and after (`out218/`). SASS is in `sass218/`; it lists the same instructions, in the same order, as the records' `test-b-90a-132.sass`.

**Results.**
- **T1229** (does `atom.add.v4.f32` update its four elements in one common order, run as test-b): 0 unequal of 34,603,008 contended vectors, with both whole outcomes (16,734,065 all-zero, 17,868,943 all-one) and no invalid element. In the same process the scalar calibration split 4.7% of its vectors at gap 0 and 24.6% at gap 2, and the crossed control 100%; `cross_sm` 132/132 in every row.
- **T1232** (a proxy fence run only by the writing lanes, then `bar.warp.sync`, run as test-b): rows 1 and 2 had 0 stale of 201,129,984 other-lane words; row 4, without the proxy fences, 125,349,828 (62.3%); `nonzero_lane0` 0. Rows 0 and 3 printed `REFUSED`.

See the B300 records.

## Job 23892212, batch 219: T1233

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out219/sacct.txt`). Job 23892212 (`out219/job-hopper219-i.sh`, `out219/run219.sh`) ran on November 13 at 13:08:08–13:08:16 CST, with the GPU to itself (0 MiB used, 0% busy). Build: nvcc 13.2 `-O3 -std=c++17` for sm_90a of the B300 record's `test-b.cu` (md5 062ebba3; `build219/md5.txt`; empty log). One process under a 120 s kill, sanity before and after (`out219/`). SASS is in `sass219/`; it lists the same instructions, in the same order, as the record's `test-b-90a-132.sass`.

**Results.** T1233 (does a `.relaxed` `barrier.cluster` round keep an earlier read from returning a peer's later write, run as test-b), 66 two-CTA clusters, three repetitions of 3,300,000 reads per row and flood: with the flood, both question rows (global and remote shared) read the post-round value in all 9,900,000 reads, as did both calibrations; without it, the question rows read 0 and the remote shared calibration read the post-round value in all 9,900,000. The default-arrive controls read 0 in every row; `older`, `later` and `unwritten` were 0 everywhere. In the SASS the question load precedes a bare `UCGABAR_ARV` and is first waited on after `UCGABAR_WAIT`, as on the B300.

See the B300 record.

## Job 23896703, batch 220: T1238

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out220/sacct.txt`). Job 23896703 (`out220/job-hopper220-i.sh`, `out220/run220.sh`) ran on November 13 at 14:03:42–14:03:47 CST, with the GPU to itself (0 MiB used, 0% busy). Build: nvcc 13.2 `-O3 -std=c++17` for sm_90a of the B300 record's `test.cu` (md5 450b8bb3; `build220/md5.txt`; empty log); its SASS (`sass220/`) lists the same instructions as the record's `test-90a-132.sass`. One process under a 120 s kill, sanity before and after. An earlier submission of this batch (job 23896645) was cancelled before it ran: a character in its run script's description broke the script's generation, and the script was rewritten.

**Results.** T1238 (does one map describe `ldmatrix`/`stmatrix` m8n8.b16 results and footprints): all six load and six store forms gave the expected value in every checked halfword and left every gap untouched (`bad`, `inactive_pair_bad` and `untouched_bad` 0), every applicable calibration positive; `VERDICT matrix_row_fragment_map=CONSISTENT`.

See the B300 record.

## Job 23897840, batch 221: T1239

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out221/sacct.txt`). Job 23897840 (`out221/job-hopper221-i.sh`, `out221/run221.sh`) ran on November 13 at 14:12:24–14:12:33 CST, with the GPU to itself (0 MiB used, 0% busy). Build: nvcc 13.2 `-O3 -std=c++17` for sm_90a of the B300 record's `test-b.cu` (md5 b55333df; `build221/md5.txt`; empty log); its SASS (`sass221/`) lists the same instructions as the record's `test-b-90a-132.sass`. One process under a 120 s kill with `CUDA_MODULE_LOADING=EAGER`, sanity before and after.

**Results.** T1239 (does a target grid keep being admitted while a foreign grid stays resident on every SM waiting for it, run as test-b), 132 SMs, 20 trials per row: `persistent-fit` calibrated in all 20, all 132 targets entered before the first foreign release in every trial, 0 foreign watchdogs, 0 target timeouts; `blocked-control` no target before the first release, 2,640 foreign watchdogs (every foreign CTA escaped at 100 ms), then all targets ran; `alone` all complete.

See the B300 record.

## Job 23901077, batch 222: T1243

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out222/sacct.txt`). Job 23901077 (`out222/job-hopper222-i.sh`, `out222/run222.sh`) ran on November 13 at 14:51:30–14:51:36 CST, with the GPU to itself (0 MiB used, 0% busy). Build: nvcc 13.2 `-O3 -std=c++17` for sm_90a of the B300 record's `test-b.cu` (md5 5d0976e6; `build222/md5.txt`; empty log). One process under a 120 s kill, sanity before and after. SASS is in `sass222/`.

**Results.** T1243 (is a `cp.async.bulk` requested before a release `mbarrier.arrive` visible to an acquiring `test_wait` that returns true for that phase, run as test-b), 132 CTAs × 8 trials × 8 launches = 8,448 trials per row, at 16 B, 4 KiB and 32 KiB behind a 128 KiB pad queue: Mode 0 (release arrive, acquiring query) was true at the first query in every trial and read the destination's old value in every one (8,448 of 8,448 at each size). The store calibrations (Modes 1 and 2) saw the copy write after their marker in every trial; Modes 5 and 6 saw the copy's completion still pending after two true queries in every trial; Mode 3 (expect first) and Mode 4 (no copy) were clean; `final_bad` and `slow_wait` 0 everywhere. As on the B300, the machine does not follow the coverage clause's literal reading (S:29967–29969) for a copy whose bytes the phase does not expect; it follows PTX's tracking text (S:20688–20691, S:28935–28937), a conflict in the text recorded as such (see the B300 record).

See the B300 record.

## Job 23901872, batch 223: the T1243 reproducer

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out223/sacct.txt`). Job 23901872 (`out223/job-hopper223-i.sh`, `out223/run223.sh`) ran on November 13 at 14:59:25–14:59:33 CST, with the GPU to itself. Build: nvcc 13.2 `-O3 -std=c++17` for sm_90a of `T1243/repro/repro.cu` (md5 8fae1dc6; `build223/md5.txt`; empty log). One process under a 120 s kill, sanity before and after. SASS is in `sass223/`. An earlier attempt at this batch stopped at its build (a wrong path in the generated script) and submitted nothing.

**Results.** One thread per CTA, 132 CTAs × 64 trials: a single `cp.async.bulk` with no prior `expect_tx`, `mbarrier.arrive.release.cta`, `mbarrier.test_wait.parity.acquire.cta` on phase 0, then `fence.sc.cta` and a load of the destination's last word. At 16 B and at 4 KiB, all 8,448 queries returned true and all 8,448 reads returned the stale seed; every copy landed afterwards (`final_bad` 0). The SASS issues `UBLKCP.S.G` before the arrive, which lowers to a bare `SYNCS.ARRIVE.TRANS64.A1T0`, then `SYNCS.PHASECHK.TRANS64`, `MEMBAR.SC.CTA` and the predicated `LDS`.

See `T1243/repro/` in the B300 records.

## Job 23902804, batch 224: T1244

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out224/sacct.txt`). Job 23902804 (`out224/job-hopper224-i.sh`, `out224/run224.sh`) ran on November 13 at 15:12:21–15:12:27 CST, with the GPU to itself (0 MiB used, 0% busy). Build: nvcc 13.2 `-O3 -std=c++17` for sm_90a of the B300 record's `test-b.cu` (md5 fdb2262f; `build224/md5.txt`; empty log). One process under a 120 s kill, sanity before and after; the script would have rerun the remaining variants after a HANG, and none occurred. SASS is in `sass224/`, identical to the sm_90a SASS built for the B300 record.

**Results.** T1244 (when the lanes of one warp run `elect.sync` with the full mask at two diverged sites, is there one election or one per site; run as test-b), 592 one-warp CTAs × 256 rounds = 151,552 rounds per variant: both question variants (halves at sites A and B, and even/odd lanes at A and B) gave one leader for the whole warp, lane 0, in all 151,552 rounds, with 16 lanes active at lane 0's site on entry in every round. The two-leader calibration (each half with its own half mask) gave one leader per site in every round; the one-site calibration gave one leader with all 32 lanes active; the test-b DIV-one variant (both diverged halves calling the one site C) gave one leader with 16 lanes active. In the SASS each site checks divergence (`VOTEU.ANY`, `BRA.DIV`) and, when diverged, runs `WARPSYNC.COLLECTIVE` … `ELECT` … `ENDCOLLECTIVE`.

See the B300 record.

## Job 23905051, batch 225: T1248

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out225/sacct.txt`). Job 23905051 (`out225/job-hopper225-i.sh`, `out225/run225.sh`) ran on November 13 at 15:38:46–15:38:52 CST, with the GPU to itself (0 MiB used, 0% busy). Build: nvcc 13.2 `-O3 -std=c++17` for sm_90a of the B300 record's `test-b.cu` (md5 2b38acc1; `build225/md5.txt`; empty log). One process under a 120 s kill, sanity before and after. SASS is in `sass225/`, identical to the sm_90a SASS built for the B300 record.

**Results.** T1248 (does a two-lane `bar.warp.sync 3` carry a writer lane's `fence.proxy.async.shared::cta` to another lane's shared-to-global bulk copy; run as test-b with two added rows), 264 CTAs × 256 trials × 128 words = 8,650,752 words checked per row and repetition, 12 interleaved repetitions: row 0 (no fence) 135,168 stale words in every repetition; rows 1 (shared `bar.warp.sync 3`), 2 (named barrier) and 3 (each lane its own `bar.warp.sync 3`) 0 in every repetition; row 4 (row 3 with `fence.acq_rel.cta`, no proxy fence) 25,912–26,385 stale words per repetition. In this build's SASS lane 0 waits, before its copy, on the scoreboard the writer's fence sets in rows 1–4 (`FENCE.VIEW.ASYNC.S` in rows 1–3; in row 4 the one `MEMBAR.ALL.CTA` sets, which rows 1–3's `FENCE.VIEW.ASYNC.S` also waits on), so the zeros of rows 1–3 are compiled-only. Row 4 shows that this wait, without the view fence, does not make the stores visible to the copy.

See the B300 record.

## Job 23908832, batch 226: T1252

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out226/sacct.txt`). Job 23908832 (`out226/job-hopper226-i.sh`, `out226/run226.sh`) ran on November 13 at 16:33:14–16:33:26 CST, with the GPU to itself (0 MiB used, 0% busy). Build: nvcc 13.2 `-O3 -std=c++17` for sm_90a of the B300 record's `test-b.cu` (md5 5a428ed3; `build226/md5.txt`; empty log). One process under a 120 s kill, sanity before and after. SASS is in `sass226/`, identical to the sm_90a SASS built for the B300 record.

**Results.** T1252 (does `bar.warp.sync` compose 31 writer lanes' `fence.proxy.async.shared::cta` into lane 0's shared-to-global bulk copy, lane 0 itself unfenced; run as test-b: the early-copy calibration E refused and not run, the named barrier non-aligned, three split-rendezvous rows added), 132 CTAs × 1,024 trials × 8 launches × 124 words = 134,086,656 words checked per row: every row read 0 stale. That includes both unfenced window rows (S, with the shared warp meet, run twice; S2s, split) and A2s (split, `fence.acq_rel.cta` in place of the proxy fence). With no row showing a window, this H200 run is inconclusive. In this build's SASS lane 0 also waits on the writers' fence scoreboard before its copy in every fenced row, so the question rows are compiled-only here in any case.

See the B300 record.

## Job 23911283, batch 227: T1253

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out227/sacct.txt`). Job 23911283 (`out227/job-hopper227-i.sh`, `out227/run227.sh`) ran on November 13 at 17:09:40–17:09:57 CST, with the GPU to itself (0 MiB used, 0% busy). Build: nvcc 13.2 `-O3 -std=c++17` for sm_90a of the B300 record's `test-b.cu` (md5 a9586d18; `build227/md5.txt`; empty log). One process under a 120 s kill, sanity before and after; it finished with `rc=0`, no hang. SASS is in `sass227/`, identical to the sm_90a SASS built for the B300 record.

**Results.** T1253 (does generic shared-memory visibility compose through two overlapping two-lane `bar.warp.sync` rounds, masks 0x3 then 0x6, with no intermediate read; run as test-b: clock stamps classify any stale read, unbuffered output, 1,024 launches per row), 132 CTAs × 1,024 trials × 1,024 launches = 138,412,032 reads per row: every row read 0 stale, the questions (Q, all pairs) and the calibrations with the first pair missing (C) alike, at H = 1 and 2, with one warp and with four. Because C never fired, the zeros decide nothing here: inconclusive. In this build's SASS the H = 2 calibration kernel reconverges lanes 1 and 2 twice (the arrangement the pre-run check warned could hang); it did not hang.

See the B300 record.

## Job 23917307, batch 228: T1254

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out228/sacct.txt`). Job 23917307 (`out228/job-hopper228-i.sh`, `out228/run228.sh`) ran on November 13 at 17:57:11–17:57:20 CST, with the GPU to itself (0 MiB used, 0% busy). Build: nvcc 13.2 `-O3 -std=c++17` for sm_90a of the B300 record's `test-b.cu` (md5 1c6724e5; `build228/md5.txt`; empty log). One process under a 300 s kill, sanity before and after, `rc=0`, no hang. SASS is in `sass228/`, identical to the sm_90a SASS built for the B300 record.

**Results.** T1254 (is a warp's `barrier.arrive` credited at a count-64 named barrier before another warp that first observes the arriver's later signal; run as test-b: non-aligned barrier forms, a NEG row, a holder "returned" flag), 528 CTAs × 4,000 trials × 4 launches = 8,448,000 trials per row: every row's counts identical in kind across the H200 and the A100: the two swap calibrations with a delay (W1 signals, waits 256 or 2,048 cycles, then arrives) HIT in every trial; CAL_SWAP0 (signal, then arrive at once) and its rerun never; the question rows Q_REL (`barrier.arrive` then a release store) and Q_MBAR (arrive then an mbarrier arrive) never HIT, every trial timing out in W4's rescue; NEG (W1 syncs, then signals; a HIT impossible) 0; the observer-side calibration CAL_NODEP_SWAP HIT in 888 trials, and Q_NODEP 0 (with W2 credited first without seeing the flag in 323,976 trials); `ambiguous` and `hit-with-W3-not-first` 0 everywhere. The question rows' zeros match FIFO crediting; with CAL_SWAP0 at 0 the window they ask about was never shown to open, so they decide nothing beyond that (inconclusive, as the pre-run check predicted). Q_NODEP's barrier waits on its flag load as compiled, so its zero is compiled-only.

See the B300 record.

## Job 23918728, batch 229: T1255

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out229/sacct.txt`). Job 23918728 (`out229/job-hopper229-i.sh`, `out229/run229.sh`) ran on November 13 at 18:02:13–18:02:19 CST, with the GPU to itself (0 MiB used, 0% busy). Build: nvcc 13.2 `-O3 -std=c++17` for sm_90a of the B300 record's `test-b.cu` (md5 c177a2f9; `build229/md5.txt`; empty log). One process under a 120 s kill, sanity before and after, `rc=0`, `DONE` (all 219 rows, no budget omission). SASS is in `sass229/`, identical to the sm_90a SASS built for the B300 record.

**Results.** T1255 (does one converged warp's `mbarrier` query, four in a row on a fresh count-one barrier while another warp's arrive lands after a dithered delay (base 0–65,536 cycles, plus up to the base and 64 more), ever give its lanes different answers; run as test-b: barriers invalidated, delays dithered and extended, row times printed), 256 CTAs × 64 trials × 4 queries per row, three repetitions: no query in any row gave a mixed answer.
- Kind 0 (`test_wait`): every query read false; it never overlapped a completion, so it sampled nothing.
- Kind 1 (unhinted one-shot `try_wait`, the new row): 227 completions fell between two of a trial's four queries (at base delays from 256 to 4,096 cycles, 56–59 per row at 4,096 and none at 8,192 and above), and 0 mixed.
- Kind 2 (hinted `try_wait`; common hint 0 or 100,000, or per-lane hints 0 and 100,000): about 101,000 such transitions per variant, 0 mixed.
- The Mode 2 detectors (lanes split between a completed and an incomplete barrier) read the expected split in every query (`detector_bad` 0).

See the B300 record.

## Job 23919419, batch 230: T1259

**Machine and run.** Delta node `<h200-node>`, NVIDIA H200, driver 595.71.05 (`out230/sacct.txt`). Job 23919419 (`out230/job-hopper230-i.sh`, `out230/run230.sh`) ran on November 13 at 18:14:07–18:14:14 CST, with the GPU to itself (0 MiB used, 0% busy). Build: nvcc 13.2 `-O3 -std=c++17` for sm_90a of the B300 record's `test-b.cu` (md5 f3a27439; `build230/md5.txt`; empty log). One process under a 300 s kill, sanity before and after, `rc=0`. The host check passed: maps A and B differ in 1 of 32 32-bit words. SASS is in `sass230/`, identical to the sm_90a SASS built for the B300 record.

**Results.** T1259 (does `fence.proxy.tensormap::generic.acquire.gpu [map], 128` executed by one thread order a tensor copy through `map` that a different thread issues after synchronizing with it; run as test-b), 8,192 trials per row, two repetitions with identical counts; `other` and timeouts 0 everywhere:
- C0 (a remote writer rewrites the map each trial, no acquire anywhere) 4,096 stale, all in odd trials; D0 (no acquire, warp 0 spinning 400, 2,000 or 8,000 cycles in its place) 4,096 at every delay; N0 (the issuer acquires) 0.
- Q1 (another warp of the issuer's CTA acquires, then `bar.sync`, then warp 1 copies) 0, the acquire taking 46 cycles per trial.
- **Q2 (the remote writer acquires the map itself before its release flag; the issuer, on another SM, has no acquire) 4,096 stale**, and Q2f (the same with the reader as CTA 2 of 3) 4,096 stale: the calibration's count and parity. The writer and reader SMs (124/126; 128/126 in Q2f) are in different TPCs.
- L0 (the reader CTA's warp 0 writes the map, release only) 4,096; Q3 (the same warp also acquires; warp 1 copies after `bar.sync`) 0; LN (the issuer acquires) 0.
- In this SASS the Q2 writer's acquire (`DEPBAR; UTMACCTL.IV; UTMACMDFLUSH`, with no `CCTL` on sm_90a) follows its release of the installed map and precedes the release-ordered flag store; the issuer's copy (`UTMALDG.1D`) follows `bar.sync` with no acquire on its path.
- By the proposal's reading, Q2's stale copies at the calibration's scale refute A2 on the H200: a writer's own acquire does not make the rewritten map visible to another SM's later copy through a release/acquire flag. Q1 and Q3 at 0, with D0 stale at every delay, make A3 (the acquire serves its own CTA) plausible.

See the B300 record.

## Open questions

- T116: whether arm 0's zero comes from the predicated-off fences on its path.
- T125: whether B300's zero comes from its divergent branch before the arrive or from the hardware.
- T042b: why the H200's mbarrier store-buffering rate is 80 to 12,800 times B300's with the same code (arrive latency or tester alignment).
