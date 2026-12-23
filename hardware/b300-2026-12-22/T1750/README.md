# T1750 (B300): a ring of restricted fences around a shared access never load-buffered, but only because ptxas makes the restricted acquire wait for every earlier load; the middle access adds no order (CO)

**Question.** Two threads each run a relaxed load of the other's flag, `fence.acquire.sync_restrict::shared::cluster.cluster`, `fence.release.sync_restrict::shared::cta.cluster` and a relaxed store of their own flag. Thread 0 has one more access between its fences. The model now forbids both loads reading 1 when that access is a shared load or store, and admits it with a global store there (`litmus/fences/restricted-fences-ring-around-{shared-load,shared-store,global-store}.litmus`). Does the B300 ever show the forbidden outcome?

**Answer.** No: 0 of 117,964,800 trials per row in the placement and lever whose calibration fired. The zero is compiled order. Under every ptxas here the restricted acquire is one `NOP` waiting on all scoreboards, so the flag store issues only after the flag load has returned, whatever stands between the fences. The row the model admits (global store) and the row with nothing between read 0 for the same reason, so the test does not separate the model's reading from a looser one. Without the acquire, a program PTX lets load-buffer, the same code does so with the shared load or store still in front of the release: the middle access and the release do not hold the flag load.

**Rows** ([ring.cu](../../tests/ring-restricted/ring.cu)). Each thread is one `asm` statement in the litmus thread's order. Counts are trials with both loads 1, summed over six builds (ptxas 13.3, 12.9, 13.0, 13.1, 13.2 and the driver's JIT). Every row had the same sign in every build; per build, see [outputs/](outputs/).

Two CTAs of a four-CTA cluster on two SMs of different TPCs, flags of `.cluster` scope, g evicted from L2, a flood of global loads and stores (lever 2):

| fences in both threads | nothing | shared load | shared store | global store | trials per cell | as compiled |
| --- | --- | --- | --- | --- | --- | --- |
| **both (the question)** | **0** | **0** | **0** | **0** | 117,964,800 | the store waits for the load |
| acquire only | 0 | 0 | 0 | 0 | 11,796,480 | the store waits for the load |
| release only | 2,591 | 1,789 | 1,987 | 1,748 | 11,796,480 | free |
| none (calibration) | 9,495 of 23,592,960 | 4,539 | 4,537 | 3,358 | 11,796,480 | free |

The calibration rate is 0.040% with nothing between, run first and last in each process; the release-only rate is 0.015–0.022%, at which each question cell would have shown about 17,000–26,000.

**Placements and levers with no calibration: undecided.** All rows read 0 here, the unfenced ones too.
- The same clusters without the flood (levers 0 and 1): 11,796,480 trials per cell and lever.
- The litmus files' own placement, two warps of one CTA with `.cta` flags: 27,279,360 per cell and lever. No test of ours has seen load buffering inside one SM (T952), so this null is worth nothing beyond the code, which is the same as across SMs.

**As compiled** ([sass-audit.txt](sass-audit.txt), by [audit.py](../../tests/ring-restricted/audit.py)). On sm_103a (all six builds), and on sm_100a and sm_90a under the five offline ptxas (compiled, not run):
- `fence.acquire.sync_restrict::shared::cluster.cluster`: one `NOP` with wait mask 0x3f, all scoreboards, the flag load's among them.
- `fence.release.sync_restrict::shared::cta.cluster`: `MEMBAR.ALL.CTA; FENCE.VIEW.ASYNC.S`, neither waiting on an earlier load. The flag store waits only on the second.
- The question's thread 0: `LDG.E.STRONG.GPU` (g); `NOP` (waits all); `LDS`, `STS` or `STG` (the middle); `MEMBAR.ALL.CTA`; `FENCE.VIEW.ASYNC.S`; `STG.E.STRONG.GPU` (f).
- A middle `LDS` is not awaited by the release's code or the flag store, so the link from the shared load to the flag store is not compiled order.
- Without the acquire, ptxas may move the shared access: 12.9 and 13.0 take the shared load out of the span in the release-only row, and most builds move it in the unfenced rows. The release-only shared store, and the shared load under 13.1–13.3 and the JIT, stay in place, and those still load-buffered.

**What it shows.**
- The forbidden outcome cannot come from these programs under any ptxas we have: the acquire's wait is in every target's code. The model's verdict is safe as compiled.
- It gives no support beyond that. The order comes from the acquire's wait for the flag load, which holds every later instruction, so it says nothing about a shared access coming back to itself. What the hardware would do with a weaker lowering of the acquire was not measured; the release-only code is that lowering with no wait at all, and it load-buffers.
- Restricted releases do not hold an earlier global load before a later global store (HW+, the release-only rows). PTX grants no such order.

**Caveats.** One machine and driver. The cluster placement changes the flags' scope from `.cta` to `.cluster` and puts the threads in two CTAs; the shared word stays in thread 0's CTA, inside both fences' classes. The model's verdict on that variant was not checked: the only `evtchk` at hand was built before the branch's change.

**Run.** 2026-12-22, 02:14:32–02:16:28 EST, GPU 7 (B300 SXM6 AC, 148 SMs), driver 620.70.10, agent-bus backfill, `rc=0` in every process. Another tenant held 66,040 MiB on the GPU, at 0–1% utilization between our processes. Rebuild and rerun: `SRC=ring.cu BIN=<dir> build.sh`, then `NAME=ring BIN=<dir> OUT=<dir> run.sh` in [tests/ring-restricted](../../tests/ring-restricted/). Hashes in [sha256.txt](sha256.txt).
