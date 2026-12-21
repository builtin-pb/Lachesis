# T1670 (B300): D-RACQ's looser half — a relay through the restricted acquire never read stale, but this machine cannot separate the readings (CO)

This record tests a shared store released by the restricted release, acquired by the restricted acquire, then relayed by the acquiring thread's `st.release.cta.global` to a third warp. That warp never read the store stale. This held in the litmus file's one-CTA placement and in a two-CTA cluster. In the cluster, the same program without the restricted fences did read stale. But the restricted acquire compiles to one `NOP` that waits on every scoreboard, and the restricted release completes the store before the arrive, so the zero is compiled order: it cannot tell the model's reading from PTX's.

**Question.** `litmus/fences/restricted-acquire-relayed-by-global-release-shared-store-races.litmus` has three threads:
- **W** stores `x` in its CTA's shared memory, runs `fence.release.sync_restrict::shared::cta.cluster`, and arrives `.relaxed.cluster` on the barrier B.
- **A** waits on B (`try_wait.parity.relaxed.cluster`), runs `fence.acquire.sync_restrict::shared::cluster.cluster`, and stores `g` with `st.release.cta.global`.
- **R** spins `ld.acquire.cta.global` on `g`, then reads `x`.

PTX applies the restricted acquire only to A's later operations on `.shared::cluster` objects ([S:27052–27054](../../../reference/ptx-isa-9.4.txt#L27052)). So A's global release carries nothing, and R's read races with W's store ([S:7116–7119](../../../reference/ptx-isa-9.4.txt#L7116)). The model (D-RACQ, at `RestrictedSync`) continues the path from the acquire as from any event, so it judges the program clean and forbids R reading `x` stale. The litmus file said "No record of this program". Does R ever read `x` stale?

**Result.** R never read `x` stale in any question row, under either ptxas:
- 740,000,000 trials per row in the cluster placement;
- 106,086,400 trials per row in one CTA;
- this held with no flood and with both floods.

In the cluster placement under the heavy flood, the calibration N read `x` stale in 1,519,264 (13.3) and 1,526,767 (12.9) of 740,000,000 trials (0.21%), in the same processes. N is the same program with both restricted fences dropped and the same relay. So without the synchronization, the stale outcome is reachable through this relay. But R, the program with only the restricted acquire dropped, never read stale either. Its code is Q's less A's scoreboard-waiting `NOP`. Status:
- **cluster placement, heavy flood:** HW0 cal.;
- **writer:** CO;
- **one CTA:** only the timing row fired.

The record shows that the B300 never produced the outcome the model forbids. It cannot show that the acquire ordered anything.

Each cell counts the trials in which R read `x` stale, from run 2 ([outputs/run2-13.3.txt](outputs/run2-13.3.txt), [outputs/run2-12.9.txt](outputs/run2-12.9.txt)). Totals: 740,000,000 trials per cluster row (`clu`) and 106,086,400 per one-CTA row (`cta`). No read was above the current trial's value (`other` 0), and no wait timed out (`aborts` 0).

| row | program | flood | clu 13.3 | clu 12.9 | cta 13.3 | cta 12.9 |
| --- | --- | --- | --- | --- | --- | --- |
| Q | the litmus program | none, f1, f2 | **0, 0, 0** | **0, 0, 0** | **0, 0, 0** | **0, 0, 0** |
| N | calibration: no restricted fence on either side | none, f1, f2 | 0, 0, **1,519,264** | 0, 2, **1,526,767** | 0, 0, 0 | 0, 0, 0 |
| R | the restricted release only (the acquire dropped) | none, f1, f2 | 0, 0, 0 | 0, 0, 0 | 0, 0, 0 | 0, 0, 0 |
| T | timing calibration: R reads `x` before its spin on `g` | none, f1, f2 | 710,716,028; 739,999,696; 739,998,175 | 570,694,124; 739,997,910; 739,998,185 | 106,086,400; 105,884,427; 105,826,753 | 106,086,400; 105,898,083; 105,826,392 |

Run 1, with a tenth of the cluster trials and a quarter of the one-CTA trials, gave the same zeros. Its N f2 read stale in 152,574 (13.3) and 152,042 (12.9) of 74,000,000 ([outputs/run1-13.3.txt](outputs/run1-13.3.txt), [outputs/run1-12.9.txt](outputs/run1-12.9.txt)).

**Harness** ([test.cu](test.cu), [build.sh](build.sh), [run.sh](run.sh)). Each thread is lane 0 of its warp and runs the litmus thread's instructions in inline PTX: verbatim in `cta` but for W's delay, and in `clu` with the changes listed below (values, parity, bounded waits, remote operations). Global addresses are formed by `cvta.to.global`. Rows are compile-time template instances, all loaded before the first launch.
- **cta** (the litmus file's placement). W, A and R are warps 0, 1 and 2 of one CTA; 1,036 CTAs per launch (7 per SM; 2 per SM at 1,024 threads).
  - Each of the CTA's 256 trials has its own barrier word and `x` in shared memory, and its own `g`, a 128-byte global line zeroed before each launch.
  - Before a trial, thread 0 zeroes `x` and initializes the barrier. Then `barrier.sync 1, 96` holds warps 0–2: the litmus file's `barrier.sync 0`, its block being 96 threads.
  - W spins d cycles on `%clock64` before its store, with d = 256 × (hash mod 16).
- **clu** (two-CTA clusters, 74 per launch, one CTA per SM). The shape and flood are T1483's c2, whose `fn_cta_a_f1` calibration fired for this data placement.
  - W is rank 1's warp 0. It stores into its own shared memory, then arrives through `mapa` on B in rank 0.
  - A and R are rank 0's warps 1 and 2. R reads W's `x` with `ld.shared::cluster`.
  - Values are v = i + 1 for trial i. R arrives on a start barrier in W's CTA once per trial, so W never runs ahead of R.
  - Every wait is bounded at 2^20 polls. W's CTA sat on the SM paired with rank 0's (equal `%smid` / 2, T1483's TPC-peer test) in every launch (`same_tpc` 7,400 of 7,400).
- **Flood.** Floods run until W finishes.
  - f1: warps 3–8 of W's CTA store continuously. In `cta` they store into their own CTA's shared memory; in `clu` into rank 0's shared memory with `st.shared::cluster` (T370's, T1483's).
  - f2: the same from warps 3–31 (1,024-thread CTAs).
  - none: 288-thread CTAs with no flood.
- **Builds.** `nvcc -O3 -arch=sm_103a` with CUDA 13.3 (`cuda_13.3.r13.3/compiler.38244171_0`) and 12.9 (`cuda_12.9.r12.9/compiler.36037853_0`); no JIT run.

**SASS** ([sass-excerpts.txt](sass-excerpts.txt), from [excerpts.py](excerpts.py); full listings in `outputs/test-<build>.sass.xz`). Both builds compile Q in written order, in both placements and every flood:
- **W:** `STS` of `x`, `MEMBAR.ALL.CTA`, `FENCE.VIEW.ASYNC.S`, then the arrive. The arrive is `SYNCS.ARRIVE.TRANS64.A1T0` local, or `SYNCS.ARRIVE.TRANS64.RED.A1T0` remote.
- **A:** a `SYNCS.PHASECHK.TRANS64.TRYWAIT` loop, a `NOP` (the restricted acquire), then `MEMBAR.ALL.CTA` and `STG.E.STRONG.SM` of `g`. The `NOP`'s control word is `0x03ffe2…` in every build and placement (wait mask 0x3f, all six scoreboards), where other `NOP`s read `0x000fe2…`. After the wait loop A has nothing outstanding for it to wait on.
- **R:** an `LDG.E.STRONG.SM` loop on `g`. Then, after the loop's exit, `LDS` of `x` (cta) or `LD.E` through the cluster window (clu).

With registers and constants masked, each row's memory and synchronization instructions differ from Q's only where the source does (the `clu` T rows also zero registers with `CS2R`):
- **N** lacks W's `MEMBAR.ALL.CTA; FENCE.VIEW.ASYNC.S` and A's `NOP`.
- **R** lacks only A's `NOP`.
- **T** moves R's read of `x` above its spin.

So the restricted release is the restricted proxy release's sequence, as in T785, T1483 and T992. The restricted acquire is one `NOP` waiting on every scoreboard, as [writing-tests](../../index/writing-tests.md) says of it on sm_103a; T992 reported no instruction in its place.

**Reading.**
- **What the zero shows.** The B300 never produced the outcome the model forbids for this program: 0 of 4.44G cluster and 636.5M one-CTA question trials in run 2 (all floods, both builds), and none in run 1. N f2, with the same relay, shows the detector and the reordering window: without W's fence, W's remote arrive overtakes its own `STS`, and R reads the old `x` through A's relay.
- **Why it separates nothing.** What keeps `x` fresh is W's restricted release, not the acquire. Row R, with the acquire dropped, is 0 under the same flood. W's `MEMBAR.ALL.CTA` completes the `STS` before the arrive issues, so every later reader sees `x`, whatever A's acquire orders. The stale read PTX allows is a race's outcome, which no machine must produce. The stricter alternative D-RACQ names (ending the carried path at A's later `.shared::cluster` operations) also calls Q racy. So neither reading is refuted, and none can be by this program as compiled: CO at the writer.
- **One CTA.** The placement never read stale without the fences either (N 0 of 106M, every flood), as in T1549: one SM delivered W's `STS` before its own arrive. Its zero is calibrated only by timing (T).
- **The litmus file.** PTX's verdict, `bad`, stands. Its "No record of this program" can now cite T1670 as HW0 cal. in the cluster placement, CO, not separating. That is an edit for its owner.

**Run.** 2026-12-19, our B300 node, GPU 3 (B300 SXM6 AC, UUID GPU-ae38f0ec…, 148 SMs), driver 620.70.10 (CUDA 13.5 driver API, 13050). Run 1 was 15:00:04–15:00:57 EST and run 2 was 15:02:28–15:08:24 EST. Both ran as agent-bus backfill (`bus run --gpus 3 --kind benchmark-timing`), with GPU 3 free on the board and no booking. Another tenant's processes, not on the board, shared the GPU: 202,066–204,191 MiB in use (ours well under 1 GiB). Utilization read before and after each build ranged from 0% to 100%; a reading taken right after one of our builds may include it.

**Caveats.**
- B300 only, two ptxas builds, no JIT.
- No delay-matched spin replaced W's fence, so the fence's order is not separated from its delay. The question is the acquire's order, which row R already shows the zero does not need.
- The cluster placement adds a `.shared::cluster` remote arrive and read where the litmus file has one CTA. The model's verdict is the same: W's store is in the fence's CTA's shared memory, so it is in the release's class.
- The other lanes of each warp meet only the CTA barriers.

**Files.** [test.cu](test.cu), [build.sh](build.sh), [run.sh](run.sh), [excerpts.py](excerpts.py), [sass-excerpts.txt](sass-excerpts.txt), [outputs/](outputs/) (both runs, both builds' SASS), [sha256.txt](sha256.txt). The binaries, cubins and PTX that ran are kept on the node (`<hw-outputs>/b300-2026-12-19/T1670/`), the binaries hashed in `sha256.txt` as `build/<version>/test`.
