# T1470 (B300): Tensor Memory handed from one warp to another through the allocator: no access of the predecessor, completed or left pending at the free, was ever seen after the successor's store; no same-shape calibration fired: the grant's latency outlasts the MMA writes' window, and the copy, store and load forms opened none: HW0 delay? (MMA, 13.3), HW0 uncal. (cp, st), CO (ld)

**Question.** Draft `HandOff` orders a warp's Tensor Memory accesses, completed before its `tcgen05.dealloc`, before the accesses of the warp that `tcgen05.alloc` next grants the same columns. Critic ours (M4) found no record behind it. PTX gives an execution order only: `alloc` "blocks if the requested amount of Tensor Memory is not available and unblocks as soon as the requested amount of Tensor Memory becomes available" (S:41445–41450). It states no memory order from a free to the next grant, and nothing about a new allocation's contents (S:41445–41456). I15d (`litmus/inherent/`) asks the read form: warp 0 stores, waits, loads, waits, frees; warp 4, in the same lane quarter, is granted the columns and stores. Can warp 0's load return warp 4's value? This record asks that and the write-write form: can the predecessor's earlier store, completed by `wait::st`, land after the successor's store? It asks the same of the two asynchronous writers, `tcgen05.cp` and `tcgen05.mma`, completed through `tcgen05.commit` and an mbarrier wait.

**Program** (`hardware/tests/tmem-handoff/test.cu`, `run.sh`, `audit.py`). One CTA per SM (120 KiB of dynamic shared memory, 384 threads), 1,024 trials per CTA. Warp 0 (A) and warp 4 (B) share sub-partition 0, so both use lane quarter 0 (lanes 0–31). Every `tcgen05` instruction is run by the whole warp (S:41560–41569); only the MMA, copy and commit issue from lane 0. Each trial:
- A allocates COLS columns (`.cta_group::1`), publishes HELD, waits for B's ENTER, then runs its row's body on column 0 of its grant: lane i stores or loads its own lane i. It stamps `%clock64`, deallocates, and publishes FREED (a relaxed shared-memory flag, which gives no PTX order).
- B waits on HELD, publishes ENTER, waits on FREED, allocates COLS and stamps `%clock64`. Every grant landed at A's base: base mismatch 0 in every cell. B then stores b to column 0, waits `wait::st`, loads it back (first readback), `wait::ld`, spins 4,000 cycles, loads again (second readback), `wait::ld`, and deallocates.
- A's value a and B's value b carry a tag, the lane, the launch and the trial. A cell is one row × flood × compiler: 64 launches × 148 CTAs × 1,024 trials = 9,699,328 trials of 32 lanes.

Rows:
- **Questions** (every access completed before the free): `rd` (store a, `wait::st`, two backlog `ld.x32`, `ld.x1`, `wait::ld`, free; fire if A's load reads b); `wr` (four backlog `st.x32`, `st.x1` of a, `wait::st`, free; fire if B's readback reads a); `cp` (the warp fills a 16 KiB shared source with a and runs `fence.proxy.async.shared::cta`; lane 0 issues COLS/8 − 1 backlog `tcgen05.cp.128x256b` to the rest of the grant, then one to columns 0–7, then `tcgen05.commit` to an mbarrier; the warp waits, runs `tcgen05.fence::after_thread_sync` and frees); `mma` (lane 0 issues NMMA = 32 accumulating `tcgen05.mma.cta_group::1.kind::f16`, M128 N256 K16, into columns 0–255, then commits; the warp waits, after-fences and frees).
- **Calibrations, same shape** (PTX leaves the access pending at the free): `rd_nowait`, `wr_nowait`, `cp_nowait`, `mma_nowait` drop the wait (the copy and MMA rows wait on the mbarrier after the free instead).
- **Flag controls, no allocator**: A raises PRE right after issuing its measured access (`rd_flag` after the load, before `wait::ld`; `wr_flag` after the store, before `wait::st`; `cp_flag`, `mma_flag` right after the commit). B, seeing PRE, stores b at A's address while A still holds the columns, waits `wait::st`, and after its own grant only reads back. `mma_flagd` adds a spin of FLAGD cycles (450 in the full run) between B seeing PRE and its store, to match the allocator path's delay. These rows are PTX races; they show whether a window exists without the allocator.
- **Detectors**: `rd_early`, `wr_early`, `cp_early`, `mma_early`. A raises PRE first, spins (t·977 mod 2,048 cycles), then runs its body, so its access is issued after B's pre-grant store (for `rd_early`, PRE comes after A's `wait::st`). These rows show that the readbacks see the overtaking outcome when it happens.

Floods:
- `f0`: none; COLS 512.
- `f1`: warps 1–3 and 5–11 stream `st.volatile.shared`; COLS 512.
- `f2`: COLS 256. Warp 8 (sub-partition 0, beside A and B) holds the other 256 columns for the launch, and warps 1–3 and 5–11 stream `tcgen05.st`/`ld` x32 over them in their own lane quarters.
- `f3`: COLS 256. Warp 8 holds the other 256, and its lane 0 streams rounds of 16 MMAs (as the MMA rows') into them, each round committed and awaited, so A's copies and MMAs queue behind them.

In the MMA rows, A's lane 0 stamps `%clock64` right after its commit, and B stamps it right before its measured store: the post-grant store, or the pre-grant one in the flag rows. The host prints that lag's quantiles over every trial and over the fired trials. The lag stamps were added after the full run, so the full run's cells have none.

The value written by the MMA rows changes between runs. In the full run the operands are zero, so D = 0.0 and a = 0. But every MMA after the first accumulates (D = A·B + D, `test.cu`'s `k != 0`), so with zero operands a late MMA that reads D after B's store writes b back. Only the first MMA, or one that reads D before B's store and writes after it, can leave 0. The zero-operand MMA rows are therefore nearly blind to late writes: 13.3's `mma_flag` at `f0` fired in 394 trials with zero operands and in 9,699,328 of 9,699,328 with nonzero ones. Their detector `mma_early` fires through the first MMA alone. A freed column that loses its contents also reads 0 (T1195), so in rows where B writes only before its grant (the flag and early rows), a loss counts as a fire. From the follow-ups on, `-DONES=1` makes the operands f16 1.0. A's MMAs then write 16k after k of them (512.0 after 32), a fire is any value neither b nor 0, and a 0 counts as other (a loss).

The program grants after a flag rather than in I15d's literal shape, where B calls `alloc` while A holds the columns and blocks in it until the free. That shape traps in ptxas's per-CTA allocation record (below, `-DBLOCKED=1`); with the flag, B allocates after A's free. B's grant came 482–973 cycles (p01–p99 over all rows and floods; 617–1,065 under 12.9) after A's stamp just before its free. The blocked processes that did not trap (nine at `f0`, 151,552 trials each, every row 0) were granted a little sooner: p50 530 cycles (`wr_f0`) and 503–504 (`rd_f0`), against 544 and 565 on the flag path.

**Runs.** NVIDIA B300 SXM6 AC (148 SMs, driver 615.71.10), GPU 1 of our B300 node through the agent board. The GPU was shared with another member's backfill job: another context held 78.8 GB on it in every snapshot (`outputs/gpu.txt`). Its utilization was not sampled inside our processes, and some snapshots after a process show GPU 1 at 0%.
- **Full run** (06:43–06:47 EST), with three compilers, all for `sm_103a`: ptxas 13.3 (V13.3.73), ptxas 12.9 (V12.9.86), and the driver JIT of 13.3's PTX (release 13.4, V13.4.89, from the JIT cubin's notes). It ran every row under every flood: `outputs/run-<build>.txt`. Its source is `test.cu` at commit d9733d0c5.
- **Follow-ups under 13.3** (06:48–07:06), from `test.cu` as committed with this record, whose `ONES=0` code is the full run's plus the lag stamps:
  - zero operands with FLAGD 450, 650 and 900 (`run-13.3-lag.txt`: three processes in that order, each from its `device` line; the first ran `mma_nowait`, `mma_flag` and `mma_flagd`, the others `mma_flagd`);
  - `ONES=1` with FLAGD 450 and 650 (`run-13.3-ones.txt`);
  - `ONES=1` with FLAGD 250, 300, 350 and 400 (`run-13.3-ones-sweep.txt`);
  - `ONES=1` with NMMA 128 and 256 (`run-13.3-ones-nmma.txt`).
- **Blocked diagnostic** (`-DBLOCKED=1`, 13.3): five processes of one launch per row, `wr_f0`, `rd_f0`, `wr_f1` and `rd_f1` (`blocked-status.txt`).

Every process of the full run and the follow-ups exited 0. In every cell, every CTA ran (148 SMs, one CTA each), no wait timed out, and every grant was at A's base.

**Result.** Trials fired per cell, by flood f0 / f1 / f2 / f3, of 9,699,328. In the `rd` rows a fire is A's load reading b; in the others it is either readback of B's reading a. With zero operands, a fired MMA trial is a readback of 0, which a lost column also gives, and most late MMA writes are invisible (above): the full run's MMA cells, the 12.9 and JIT ones in particular, are inconclusive for the MMA form.

| row | 13.3 (f0 / f1 / f2 / f3) | 12.9 | jit |
|---|---|---|---|
| `rd` | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| `wr` | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| `cp` | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| `mma` | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| `rd_nowait` | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| `wr_nowait` | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| `cp_nowait` | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| `mma_nowait` | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| `rd_flag` | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| `wr_flag` | 617 / 561 / 244 / 2,544,533 | 8 / 2 / 32,606 / 60,205 | 610 / 597 / 284 / 2,518,277 |
| `cp_flag` | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 | 0 / 0 / 0 / 0 |
| `mma_flag` | 394 / 164,008 / 233,529 / 7,335 | 0 / 263,403 / 113,217 / 0 | 323 / 163,730 / 233,541 / 7,409 |
| `mma_flagd` | 293 / 359 / 420 / 885 | 0 / 0 / 0 / 0 | 340 / 373 / 474 / 811 |
| `rd_early` | 9,102,548 / 9,146,747 / 9,203,290 / 9,247,308 | 8,875,264 / 8,580,835 / 8,771,478 / 8,833,158 | 9,102,550 / 9,146,523 / 9,203,786 / 9,247,152 |
| `wr_early` | 9,699,194 / 9,688,736 / 9,684,110 / 9,698,583 | 9,699,315 / 9,531,177 / 9,667,017 / 9,682,081 | 9,699,021 / 9,688,868 / 9,683,977 / 9,698,491 |
| `cp_early` | 9,698,971 / 9,698,632 / 9,698,585 / 9,698,754 | 9,699,328 / 9,699,328 / 9,699,328 / 9,699,328 | 9,698,931 / 9,698,685 / 9,698,635 / 9,698,654 |
| `mma_early` | 9,699,320 / 9,690,746 / 9,696,727 / 9,699,269 | 9,481,495 / 9,238,193 / 9,404,503 / 9,426,743 | 9,699,311 / 9,690,657 / 9,696,844 / 9,699,256 |

- **Questions and same-shape calibrations.** Every question row and every `nowait` row gave 0 in every cell of every build: 12 cells per row, about 116 million trials. The MMA rows' zeros say little here (above). The first and second readbacks agreed in every row (`run-*.txt`: B1 and B2 counts equal).
- **Detectors.** Every detector fired in 88–100% of each cell's trials: the readbacks see an access that overtakes (`mma_early`, with zero operands, only through its first MMA).
- **Other values.** Lanes reading neither a nor b, at B's first readback, appeared only in rows where B writes only before its grant (`wr_flag`, `cp_flag`, `wr_early`, `cp_early`):
  - 13.3: `wr_flag` 26,240 / 14,432 / 18,336 / 16,256; `cp_flag` 10,144 / 23,872 / 18,752 / 49,184; `wr_early` 4,224 / 10,656 / 8,256 / 7,136; `cp_early` 11,424 / 22,272 / 23,776 / 18,368.
  - JIT: of the same size.
  - 12.9: 64 lanes in `wr_flag_f0`, none elsewhere.

  Each came in whole warps of 32 lanes. Every one was 0: the sample, which keeps the first nonzero such value, stayed 0. They are the predecessor's freed columns losing their contents before the next grant while another context is busy (T1195), not an order. No question or `nowait` row, where B stores after its grant, read one.

**Calibrations: the window and the allocator's latency.** The flag controls fired for `tcgen05.st` (`wr_flag`, a hoisting artifact: below) and, with zero operands, for the MMA in some cells. They never fired for `tcgen05.cp` or `tcgen05.ld`. The zero-operand MMA counts decide nothing: a fire there is a 0, which a lost column, the first MMA or an MMA reading D before B's store gives, while later MMAs write b back. They do not track the losses either: at `f3`, 7,335 fired trials under 13.3 against 1,537 trials with losses in `cp_flag`; and in `run-13.3-lag.txt`, `mma_flagd` fired in 203 trials at 697 cycles but 0 at 897 and 1,134.

The follow-ups with nonzero operands decide the MMA form. There a loss (0) is counted apart from a late write (any value neither b nor 0). Losses showed beside 0 late writes at every lag from 462 cycles: 10,176–28,480 lanes in every `mma_flagd` cell of the sweep.

The follow-ups with nonzero operands, all under 13.3. The lag is B's measured store less A's post-commit stamp, p01 over all floods to p99 over all floods, sampled in one trial of 16 (`run-13.3-ones*.txt`):

| row (13.3, `ONES=1`) | lag (cycles) | fired trials f0 / f1 / f2 / f3 |
|---|---|---|
| `mma_flag` (no spin) | 170–424 | 9,699,328 / 2,899,019 / 9,550,737 / 8,732,748 |
| `mma_flagd`, FLAGD 250 | 462–704 | 0 / 0 / 0 / 0 |
| `mma_flagd`, FLAGD 300 | 501–731 | 0 / 0 / 0 / 0 |
| `mma_flagd`, FLAGD 350 | 564–769 | 0 / 0 / 0 / 0 |
| `mma_flagd`, FLAGD 400 | 616–836 | 0 / 0 / 0 / 0 |
| `mma_flagd`, FLAGD 450 | 666–910 | 0 / 0 / 0 / 0 |
| `mma_flagd`, FLAGD 650 | 858–1,059 | 0 / 0 / 0 / 0 |
| `mma_nowait` (allocator, MMAs pending at the free) | 624–1,145 | 0 / 0 / 0 / 0 (in each of 7 processes) |
| `mma` (allocator, MMAs completed) | 1,034–1,657 | 0 / 0 / 0 / 0 (NMMA 128 and 256) |
| `mma_early` (detector) | negative | 9,699,328 in every flood |

- **Where the window closes.** Without the allocator, a store by B about 250 cycles after A's commit was overtaken by A's MMA writes in 30–100% of trials. Every fired trial's lag was at most 360 cycles (`mma_flag`'s fired quantiles, p100 251–360). At 462 cycles and later, nothing was overtaken in any flood: every `mma_flagd` row gave 0 of 9,699,328 per cell.
- **Where the allocator puts B's store.** Through the allocator, B's first store comes 624 cycles or more after A's commit at the 1% quantile; the minimum is not recorded. It is 644 at every quantile at `f0`, and 624–1,145 (p01–p99) over the floods. The grant alone comes 482–973 cycles after A's stamp before the free.
- **Why NMMA does not help.** Lengthening the chain to 128 or 256 MMAs left the window where it was (`mma_flag` at 251 cycles fired 99.6–100% at `f0`; `mma_flagd` at 664–911 fired 0), because issue is back-pressured. `mma_early`'s lag (B's store less A's post-commit stamp, negative) went at `f0` from −4,708 to −17,006 and −33,390 cycles (p50), 128 cycles per MMA. So only a few MMAs are pending when the commit issues.
- **The other writers.** `tcgen05.cp` opened no window: `cp_flag` fired 0 in every cell while `cp_early` fired. The copy rows have no commit stamp, so no copy lag was measured, and the copy form is uncalibrated. `tcgen05.st` and `tcgen05.ld` between warps of one sub-partition share one pipe, so their calibrations cannot open a window (T554, T481b–d). `wr_flag`'s fires are no window either: ptxas hoisted PRE's store above A's stores (SASS, below), so B's store could issue before A's.

So no same-shape calibration fired. For the MMA, the allocator's grant latency outlasts the window its writes opened; the copy, store and load forms opened none. The zeros of the question rows cannot tell a free that orders the predecessor's accesses from a hand-off that is merely slow.

**The blocked shape traps.** In I15d's literal shape (`-DBLOCKED=1`), B calls `alloc` while A holds every requested column and blocks in it until A's free. That program is defined: equal column counts, every column freed (S:41445–41450, S:41464–41470). Yet the launch trapped at a `dealloc`'s allocation-record check (`unspecified launch failure`). Which warp's `dealloc` trapped is not recorded: A's and B's call the same two `BPT.TRAP` targets.
- `wr_f1`: 5 of 5 processes; `rd_f1`: 5 of 5;
- `rd_f0`: 1 of 5; `wr_f0`: 0 of 5 (`blocked-status.txt`).

In SASS, ptxas keeps a per-CTA record of granted columns in shared memory:
- `alloc` is `ELECT`, a `UTCATOMSWS.FIND_AND_SET.ALIGN` loop, an `ATOMS.OR` into the record and the `STS` of the address.
- `dealloc` checks the record (`LDS`; on a mismatch, a `CALL` to `__cuda_sm10x_tcgen05_guardrail_trap_col_being_dealloced_not_returned_by_alloc` or `…_unallocated_columns_being_dealloced`), then issues the hardware free (`UTCATOMSWS.AND`), then clears the record (`ATOMS.AND`).

The record is cleared after the hardware free, so a grant blocked on that free can set its bits (`ATOMS.OR`) before the predecessor clears them. The successor's record is then missing those columns, and its free traps. That is the order in SASS; the race itself is not observed. `-Xptxas --gno-tensor-memory-access-check` left the SASS identical, in all 68 kernels, to the same `ONES=1` build without it (`followups/ones/test450.sass` in the raw outputs): the check is not the optional access check. That is a plausible cause of T776's 13.3 and 13.1 traps, not established (T776's program also grew its allocations, which PTX forbids). It is a compiler defect against a defined program, so the litmus files keep I15d's shape, and the test sequences B's `alloc` after FREED.

**SASS** (`outputs/audit-<build>.txt`, `audit-13.3-followups.txt`, `sass-excerpts.txt`). `audit.py` finds, in each of the 68 kernels per build, A's measured access and the next `UTCATOMSWS.AND`, and reports whether a wait lies between them:
- `FENCE.VIEW.ASYNC.T`, `wait::st`'s lowering, for the stores;
- a wait on the `LDTM`'s scoreboard, for the loads;
- `SYNCS.PHASECHK`, the mbarrier wait, between the `UTCBAR` commit and the free, for copies and MMAs.

PASS in all 68 kernels of 13.3, 12.9 and the JIT, and in every follow-up binary:
- **The `nowait` rows.** `wr_nowait`, `cp_nowait` and `mma_nowait` have no wait before the free in any build or flood. The MMA case runs `UTCHMMA` … `UTCBAR` … `LDS`/`ATOMS` bookkeeping … `UTCATOMSWS.AND` with no `SYNCS.PHASECHK` and no scoreboard wait on the MMA unit. Whatever orders those pending writes before the next grant, if anything does, is the hardware's.
- **`rd_nowait`.** ptxas still waits on the loads' scoreboard before the dealloc in every build (T776's finding, again under 13.3, 12.9 and the 13.4 JIT), so the read form's calibration is compiler-ordered (CO).
- **The flag rows.** PRE's `STS` follows A's measured access in `cp_flag`, `mma_flag` and `mma_flagd` in every build. In `wr_flag` (every build) and `rd_flag` (12.9 in every flood, 13.3 at `f3`), ptxas hoisted it above A's measured store or load, so those two rows are not window controls.

**Caveats.**
- **One machine, one context of ours, a shared GPU.** Another member's job held memory on GPU 1 in every snapshot. T1195's losses appear when another context is busy, but its utilization inside our processes was not sampled, so whether 12.9's lack of losses reflects the compiler or an idle tenant is open. Single-CTA hand-offs only: two warps of one CTA, `cta_group::1`, grants of 512 and 256 columns at the predecessor's base.
- **Not tested:**
  - a successor in another CTA (`HandOff` has no same-CTA premise);
  - `cta_group::2` and paired frees;
  - `relinquish_alloc_permit`;
  - other MMA kinds and shapes;
  - `tcgen05.cp` shapes other than `.128x256b`;
  - lane quarters other than 0;
  - successors that read without storing first.
- **Coverage gaps by build.** Only the 13.3 follow-ups with nonzero operands decide the MMA form. The full run's zero-operand MMA cells, 12.9's and the JIT's included, are nearly blind to late accumulating writes: inconclusive.
- **Delay.** The question rows' zeros are a delay, not a calibrated absence: no same-shape calibration fired. A writer whose pending accesses outlast about 620 cycles after the predecessor's last issue could still decide it, such as a longer-latency asynchronous operation into the freed columns. A successor blocked in `alloc` is granted only a little sooner (above).

**Meaning.** In the class tested, the hardware never refuted `HandOff`: two warps of one CTA, the successor granted the same columns.
- Completed `tcgen05.ld`, `tcgen05.st` and `tcgen05.cp` accesses: 0 of 9,699,328 trials per cell, 12 cells per row (4 floods × 3 compilers).
- Completed MMAs: 0 in the 13.3 follow-ups with nonzero operands (NMMA 128 and 256, four floods each). The full run's zero-operand MMA cells are nearly blind.
- Detectors fired in the same processes, and even accesses left pending at the free (the `nowait` rows) were never seen crossing.

But no same-shape calibration fired. For the MMA, the allocator path held the successor's first store 624 cycles or more (p01) after the predecessor's commit. Without the allocator, MMA writes were seen overtaking a store only up to 360 cycles after the commit. `tcgen05.cp`, `st` and `ld` opened no window at all. So the record shows the order holding on this machine through the allocator's latency at most, and cannot tell that from an order the free itself gives.

Status:
- MMA form: HW0, delay? (13.3, nonzero operands).
- Copy form: HW0 uncal.
- Store form: HW0 uncal. (one pipe).
- Read form: CO (ptxas waits on the loads before the dealloc).
- The ptxas trap in I15d's literal shape: HW+ (13.3, every `f1` process).

**Files.**
- `outputs/run-13.3.txt`, `run-12.9.txt`, `run-jit.txt`: the full run. Per row: a `row` line (trials, lanes, fires and others per side, base mismatches, timeouts, SMs) and a `lat` line (B's grant stamp less A's pre-free stamp: quantiles, bins, sampled other values).
- `outputs/run-13.3-lag.txt`, `run-13.3-ones.txt`, `run-13.3-ones-sweep.txt`, `run-13.3-ones-nmma.txt`: the follow-ups, with `lag` lines.
- `outputs/audit-*.txt`: the SASS audit.
- `outputs/blocked-status.txt`: the blocked diagnostic, `blocked <row> <i> exit <rc> <launch failures>`.
- `outputs/status.txt`: the full run's exit codes and seconds.
- `outputs/gpu.txt`: each build's `nvcc --version` and `nvidia-smi` before and after.
- `sass-excerpts.txt`: flood-0 windows from A's measured access to the free, per build.
- `sha256.txt`.

The raw outputs are in `<hw-outputs>/t1470/` on our B300 node (`SHA256SUMS`): each build's binary and SASS (xz), the JIT's PTX and cubin, the follow-ups' binaries and SASS, the blocked runs' logs, and the tabulating scripts (`tools/`). Rerun: `OUT=<new dir> LAUNCHES=64 hardware/tests/tmem-handoff/run.sh` (`TOOLCHAINS`, `ROW_CAP`, `BLOCKED_DIAG`). For the follow-ups, build with `-DONES=1` and `-DFLAGD=<n>` or `-DNMMA=<n>` and run `./test 64 mma_nowait_f0 mma_flagd_f0 …`.
