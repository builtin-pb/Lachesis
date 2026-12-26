# T1810 (B300, two GPUs): a kernel that starts early still sees what the kernel before last heard from a peer: 0 old of 5.5 G lines (HW0 cal.); the start of a kernel empties the L1 of every SM

**Question.** One stream of GPU 0 runs K1, W, K2. P, on GPU 1, stores rows by plain stores and releases a `.sys` flag; K1 polls the flag by `ld.acquire.sys` and passes nothing on. W starts after K1 and writes rows of its own. K2 is launched with programmatic stream serialization allowed, so it may start before W has ended, and runs `griddepcontrol.wait`. PTX lets it start "before the completion of the current grid" ([S:28635–28643](../../../reference/ptx-isa-9.4.txt#L28635)), W's, and says that the wait makes the prerequisites' operations visible (S:28645–28647); it does not say what K2 has of what K1 only heard. Can K2 read P's old rows?

**Answer.** Not seen: 0 of 5.5 G lines in 144,000 launches, by loads, bulk copies and `atom.add`, whether W triggers its dependents never, last or first, P's rows on GPU 0 or on P's own GPU. Nor without the wait: 0 of 4.4 G in 115,200 launches, in which K2 did read W's own rows old. So the heard rows are K2's from its start, as at an ordinary launch.

| Program | P's rows, old | W's rows, old | What it shows |
|---|---|---|---|
| **K2 waits: loads, copies, atomics; nobody read the old rows; W on one SM** | **0 of 5 × 1.09 G** | **0** | HW0 cal. |
| K2 does not wait: loads, copies, atomics; nobody read the old rows | 0 of 4 × 1.09 G | up to 74 % | W's rows need the wait; P's do not (HW+; HW0 cal.) |
| no K1 | 59 % | 0 | K1 is what orders P before K2 |
| P's flag relaxed, K2 does not wait | 137 of 1.09 G by loads, 0 by copies and atomics | up to 60 % | P's stores can still be under way when K2 starts |
| K1's poll relaxed | 0 of 2 × 1.09 G | as above | **did not fire**: see the L1 below |
| W may start early too | 0 of 2 × 1.09 G | as above | a chain of early starts |

## Program

[probe.cu](../../tests/heard-then-early/probe.cu), run by [harness.cpp](../../tests/heard-then-early/harness.cpp) from [plan.py](../../tests/heard-then-early/plan.py). Round r writes r over r − 1; each kernel is launched once a round, one CTA per SM (148).

- **P** (256 threads a CTA) waits until the first readers have read, stores beside the rows (plain stores all over 256 MiB, or reductions onto four lines or one), then 65,536 lines of rows, scattered over its threads; after `bar.sync`, one thread of each CTA adds to one counter by `red.release.sys`. It is launched last, so W and K2 are queued before K1 can hear.
- **K1**: every CTA reads its SM's 256 lines weakly while they are old; CTA 0 then polls the counter, the others exit.
- **W** reads its SM's lines weakly as it starts, stores beside its rows and then its rows, and exits with no fence. `griddepcontrol.launch_dependents`: never, after its last store, or before its first.
- **K2** reads its SM's lines weakly, waits or not, then reads P's rows and W's rows, in the same CTA. So every launch without the wait calibrates itself: W's rows old, P's new.
- **B**, a bystander in another stream of GPU 0, lives through all of it with one CTA per SM and reads P's rows again and again. Its L1 lines are its SM's, so also those of K2's CTA there. It counts lines still old at its first look after each step: P's flag seen, W running, K2 started on its SM, K2 done.

The programs (28,800 launches each) alternate launch by launch, over six pairs of floods, one address or two for P's rows and flag, ptxas 13.3 and 12.9.

## What could make K2 stale, and what the run could see

**An old line in an L1.** Old lines were there, and could not reach K2.

- *At the hearing they are there.* When B sees P's flag, 96 % of its lines are still old (with the rows on GPU 1, 99 %: all but the SM whose L1 K1's acquire emptied). A `.sys` acquire empties one L1, not the other 147.
- *Once W runs they are gone:* 0 of 1.09 G in each program with P's release, also when W has one CTA on one SM, and when W itself starts early. That is why K1's relaxed poll left nothing old: the kernel boundary after K1 does the acquire's work on every SM.
- *K2's own start empties them too.* In a program without K1 (`line_b`), P stores while W runs, B holding the old rows. B's lines are 65 % old at its first look after W and P's flag, and 0 of 2.0 G once K2 has started, W still running if it triggered first. **So no old line lived in an L1 from before K2's start until its load.**
- *Within K2 they do live* (`line_k2`): K2 reads the old rows, P stores, K2 polls the flag relaxed, waits, reads. Where W never triggers it has ended before K2 begins: 94 % old with the wait and 94 % without, so `griddepcontrol.wait` alone empties nothing. Where W ends while K2 runs: triggering last, under 0.3 % old, wait or not; triggering first, 0 with the wait, and 41 % without, where K2 may read before W's end. I read this as the end of a kernel, like its start, emptying every L1 (an inference). Such a K2 has not heard of the rows by PTX; the question's K2 cannot do this, since the rows are new before it starts.
- *Copies* never read an old line (0 in `line_k2` too): there is no old copy but the L1's.

**P's stores still under way.** The release ends that. With the flag relaxed, B found 0.05 % of the lines old after W had started, and K2, before its wait, up to 171 of 1.09 G. All of K2's come from one of the 72 settings (rows on GPU 0, one address, W triggering first), under both ptxas; so for this cause the calibration is weak, and with the rows on GPU 1 or W triggering never or last it did not fire at K2.

**W's own stores**, the wait's calibration: without the wait, W triggering first, last and never, old in 53 %, 6.6 % and 0 (loads), 60 %, 7.5 % and 12 lines (copies), 55 %, 6.0 % and 1 line (atomics) of 364 M; without B, 74 %, 10.6 % and 4,318 lines. With the wait 0 throughout, also where K2 had just read those rows old (`own_line`: 698 M lines old before the wait, 0 after).

No poll timed out and no line held a third value. Trials of one launch are not independent.

## Machine code

[sass-excerpts.txt](sass-excerpts.txt), by [audit.py](../../tests/heard-then-early/audit.py). K2 with and without the wait differ in `ACQBULK` alone; its reads are 32 `LDG.E`, 2 `UBLKCP.S.G` behind `FENCE.VIEW.ASYNC.G`, or 32 `ATOMG.E.ADD.STRONG.SYS`. K1's acquire is `LDG.E.STRONG.SYS`, `CCTL.IVALL`; relaxed, no `CCTL`. W: `STG.E`, `EXIT` (or `PREEXIT`, `EXIT`), no `MEMBAR`. P: `MEMBAR.ALL.SYS` before the counter; relaxed, none. The three are separate launches, so ptxas orders nothing between K1's poll and K2's reads: the zeros are the machine's.

## What it does not show

That the L1s are emptied at a start is how this driver or GPU launches kernels from a stream, not a rule of PTX; launches from a CUDA graph, other drivers and other machines were not run. All kernels here ask for one split of the SM's memory between shared memory and L1: in a pilot without that, K2 did not start while B lived. Not run either: more than two GPUs, two processes, a K1 that hears by an mbarrier or a bulk copy. T1026 and T1030, which found no window in which an early start reads an old L1 line, are explained by the start's emptying them.

## Machine, files, rerun

GPU 5 (the stream and B) and GPU 7 (P), B300 SXM6 AC, NVLink, driver 620.70.10, December 22, 2026, 17:23–17:36 EST, through the board, backfill. Others held 18 GB and 66 GB on them, at 1 % and 0 % utilization at the start. Pilots from 17:13 chose the floods and are not used.

- [outputs/](outputs/): `sum.txt` ([table.py](../../tests/heard-then-early/table.py); `keeper` is B's old lines over lines looked at: flag seen before W, W running before the flag, both, K2 started, K2's reads done, all of K2 done; `early_old` K2's first look; `waited` cycles), the raw rows, packed, and `run.log`. [sha256.txt](sha256.txt).
- Rerun: [build.sh](../../tests/heard-then-early/build.sh), [run.sh](../../tests/heard-then-early/run.sh), about 13 minutes. T1800 is the harness this one came from.
