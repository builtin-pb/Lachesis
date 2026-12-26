# T1860 (B300): `griddepcontrol.wait` reaches past a launch that never waited: 0 early returns in 52,200 launches (HW0 cal.)

**Question.** One stream, launches 1, 2, 3; 2 and 3 may start early (`CU_LAUNCH_ATTRIBUTE_PROGRAMMATIC_STREAM_SERIALIZATION`). Launch 1 lets its dependent start and stores late. Launch 2 ends with no thread having run `griddepcontrol.wait`. Launch 3 waits, then reads. Is its wait over when launch 2 is, with launch 1 still running? PTX has it wait for "all prerequisite grids in flight" ([S:28645–28647](../../../reference/ptx-isa-9.4.txt#L28645)); CUDA's header says "until all direct grid dependencies have completed" (`cudaGridDependencySynchronize`, `cuda_device_runtime_api.h:457`, CUDA 13.3 and 12.9), and launch 3's direct dependency is launch 2.

**Answer.** It waits for launch 1. In 52,200 launches of programs with such middles, launch 1 was still running when every CTA of launch 3 had started, and launch 3's wait returned after launch 1's last store in every CTA: no old row, no lost store, no missing reduction. An ordinary start waits for launch 1 too. Without the wait launch 3 read old rows in every launch where the two overlapped.

| Launch 2 (launches 2 and 3 with the attribute) | Launch 3 | Launches | 1 running and 3 started | Wait back early, or old rows |
|---|---|---:|---:|---:|
| **exits at once** | **waits, loads** | 8,400 | 7,200 | **0** |
| **exits by a guard before its wait, as `sgl-silu-and-mul` with no rows** | **waits, loads** | 5,400 | 5,400 | **0** |
| **works, then exits** | **waits, loads** | 8,400 | 7,200 | **0** |
| exits at once | waits, bulk copy | 5,400 | 5,400 | 0 |
| exits at once | waits, stores over launch 1's late store | 5,400 | 5,400 | 0 (launch 3's store lasts) |
| each of the first three | does not wait, loads | 22,200 | 19,800 | **19,800** |
| exits at once | does not wait, stores | 5,400 | 5,400 | 5,400 (launch 1's store lasts) |
| exits at once | an ordinary launch, loads | 5,400 | 0 | 0 |
| half its CTAs, one thread a CTA, or all threads wait | either | 5,400 | 0 | 0 (3 starts only after 1 has ended) |
| the same, but `launch_dependents` first | waits, loads | 10,200 | 9,000 | 0 |
| launch 1 never triggers | either | 1,800 | 0 | 0 (3 starts only after 1 has ended) |
| **two such middles** (exit, guard or work) | **waits, loads** | 7,200 | 7,200 | **0** |

The launches without overlap in the first rows are those with a memset between launches 2 and 3, below.

## Program

[probe.cu](../../tests/wait-past-exit/probe.cu), run by [harness.cpp](../../tests/wait-past-exit/harness.cpp) from [plan.py](../../tests/wait-past-exit/plan.py). Launch 1 (one CTA per SM, 148, or one) runs `launch_dependents` in every thread, waits until every CTA of launch 3 has said that it started, or for a time limit, stays 40,000 or 400,000 cycles more, stores 37,888 rows and counts itself off. Launch 3 (148 CTAs) says that it has started, waits or not, reads launch 1's count, then uses its rows. So an early return would show by launch 1's own count and by the rows, and each clean launch is one where the three overlapped.

- **The wait follows launch 1, not a delay:** 45,600 cycles where launch 1 stays 40,000 after launch 3's start, 405,600 where it stays 400,000; back 1 to 5 µs after launch 1's last store.
- **Reductions still landing at launch 1's end** (606,208 onto one word) are covered two launches back as well: 0 of 5,400 launches short after the wait, 5,351 of 5,400 when launch 3 polls launch 1's last count instead. Where launch 1 never triggers, launch 3 without the wait starts at its end and reads short in all 2,700 launches with a CTA on every SM (none with one CTA); with it, 0.
- **Launch 3 submitted after launch 2 had gone** (`late`, `asked`): the host launches 2 once launch 1 runs, and 3 15 ms later. Launch 2 had ended at least 7 ms before launch 3 started (99 % of launches; launch 2 as `works`), launch 1 still running in all: 0 early. Asked throughout, the host never heard that the stream had ended.
- **A memset between launches 2 and 3:** launch 3 then never starts before launch 1's end, waiting or not (stream and graph).
- **A CUDA graph captured from the stream** holds only the edges 1→2 and 2→3, both programmatic, and behaves alike (`graph`; `again`, one graph updated and launched each time): 0 early, while without the wait every launch that could start early read old rows. So here "direct" does not mean that launch 1 is left out.
- **Longer chains:** in a stream at most seven launches start while launch 1 runs; the eighth is held until launch 1 ends, though those between have nothing left to do. In a graph a chain of 126 exiting middles still overlapped, its wait covering launch 1.

I read the last point, and the wait's reach, as this: a launch that has exited is not complete before those ahead of it are, so waiting for the direct dependency waits for all. That is an inference; the runs show only the outcome.

## Machine code

[sass-excerpts.txt](sass-excerpts.txt), by [audit.py](../../tests/heard-then-early/audit.py). The wait is `ACQBULK`, the trigger `PREEXIT`; launch 3 with and without the wait differ in `ACQBULK` alone, and its reads of the count and the rows follow it. The middle that exits at once is `EXIT`. The driver's JIT gives ptxas 13.3's instructions.

## What it does not show

One machine and one driver. Not run: launch 2 or 3 in another stream behind an event, cluster launches, graphs built by hand, several processes, other GPUs. A captured graph keeping launch 1 covered is what this driver does; PTX orders a graph's node only after its direct dependencies (S:7298–7300).

## Machine, files, rerun

GPU 0, B300 SXM6 AC, driver 620.70.10, December 23, 2026, 08:04–08:35 EST, through the board, backfill, shared with training runs (80 GB, 100 % utilization), which slices time and delays launches but leaves a kernel in flight. ptxas 13.3 and 12.9 (12.8 has no `sm_103a`) and the driver's JIT; 300 launches a program and setting, 100 where the host waits. Pilots from 07:37, and a first full run stopped because its late launches were not late, are not used.

- [outputs/](outputs/): `sum.txt` ([table.py](../../tests/wait-past-exit/table.py), which explains the columns; all together, then by setting), the raw rows, packed, and `run.log`. [sha256.txt](sha256.txt).
- Rerun: [build.sh](../../tests/wait-past-exit/build.sh), [run.sh](../../tests/wait-past-exit/run.sh), about 31 minutes.
- Litmus: `litmus/launches/early-chain-middle-exits-then-waited-load-clean`, `early-chain-middle-exits-then-load-without-wait-stale`.
