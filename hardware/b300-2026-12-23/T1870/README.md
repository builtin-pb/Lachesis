# T1870 (B300): an `ld.global.nc` after its own thread's `griddepcontrol.wait` reads the old value: 587,853 of 588,000 (HW+)

**Question.** A launch started early (`CU_LAUNCH_ATTRIBUTE_PROGRAMMATIC_STREAM_SERIALIZATION`) runs `griddepcontrol.wait`, then loads by `ld.global.nc` what the launch before stores. PTX has the wait make the prerequisites' operations "visible to the current grid" ([S:28645–28647](../../../reference/ptx-isa-9.4.txt#L28645)), and puts such loads outside its memory model (S:6802–6803). T065 and T579 read nothing old. Does the order hold in other code?

**Answer.** No. ptxas issues the load before the wait (`LDG.E.CONSTANT`, then `ACQBULK`) in every row whose threads count themselves in before they wait, though every thread waits and then loads. So the load reads the value from before the store in nearly every launch pair. An `ld.global` in the same place stays after the wait and reads nothing old. Where the wait is the kernel's first act the `.nc` load stays after it, as in the three vLLM kernels of `kernels/production` that wait. That is not the only such shape: T065 and T579 load, store and count before the wait, and their load stayed behind it for another reason (below).

| Row (each run: 4,000 launch pairs, 147 reading CTAs) | Load in the machine code | Old, of 588,000 |
|---|---|---:|
| **every thread waits, after thread 0 has added to a counter; `.nc`** | before the wait | **587,853** |
| the same, `ld.global` | after | 0 |
| **every thread waits behind a test true of each (`tid < n`); `.nc`** | before | **587,853** |
| the same, `ld.global` | after | 0 |
| **thread 0 alone waits and its own load counts; `.nc`** | before | **587,853** |
| the same, `ld.global` | after | 0 |
| **thread 0 waits, `bar.sync`, thread 31 loads; `.nc`** | before both | **587,853** |
| the same, `ld.global` | after | 0 |
| no wait, `.nc` | – | 587,853 |
| the wait first of all, then `.nc` | after | 0 |
| a launch that has ended writes, the one between still runs; early start, no wait, `.nc` | – | 0 |

The numbers were the same in all four runs (ptxas 13.3 and 12.9, twice each). The 147 others are one launch pair a row, in which the prerequisite's 1 ms ran out before the readers came (`late`). Where the wait comes first the 1 ms runs out in every pair, as no reader can say that it runs, so there the zeros say little beyond the machine code.

## Program

[probe.cu](../../tests/nc-before-wait/probe.cu), from T065: the prerequisite (one CTA) lets its dependents start, waits until every dependent CTA has said that it runs, at most 1 ms, writes epoch e into one line per dependent CTA and exits. The dependent (147 CTAs of 32 threads) says that it runs, waits as its row has it, and loads its line; one thread's read counts. Nobody reads the line before. Every thread stores what it read: else ptxas moves the load into the branch of the thread that uses it, after the wait.

In the last row the reader's start comes after the end of the launch that wrote, while the launch between runs until the readers have come (its 1 ms never ran out), and each line was read by `.nc` in the epoch before, on whatever SM. It has no calibration of its own for a line left in an L1; T664 and T874 have one for plain starts, [T1871](../T1871/README.md) for a chain of early ones.

## Machine code

[sass-excerpts.txt](sass-excerpts.txt): the loads, waits, barriers and first reductions of each row under ptxas 13.3; 12.9 has the same order. `-O1` keeps the load after the wait in the shapes tried by hand; `-O2` and `-O3`, the default, do not.

**Why T065 and T579 read nothing old.** Their dependent is one kernel for all modes, so after the wait a test of the mode chooses between the `.nc` load and an `ld.global`, and ptxas leaves the `.nc` load behind that test and so behind the wait. [shapes.cu](../../tests/nc-before-wait/shapes.cu), compiled and not run, has that dependent with its mode an argument, as it was, and fixed at compile time ([shapes.txt](shapes.txt); ptxas 13.3 and 12.9, `-O2` and `-O3`, `sm_103a` and `sm_100a` give one order):

| Before the wait | After the wait | The `.nc` load |
|---|---|---|
| nothing | load | after the wait |
| an atomic, with or without a branch around it | load | **before the wait** |
| the same | a test, then the load | after |
| a loop on a flag | load | after |
| a `.nc` load of the line, an atomic | load | **one load, before the wait, serves both** |
| T579, the mode an argument | a test of the mode, then the load | after |
| T579, mode 2 (nothing loaded before), fixed | load | **before** |
| T579, modes 0 and 4 (the line loaded before; 4 also polls a flag), fixed | load | **the first load serves both** |

So T579's zeros say that a load the machine code keeps after `ACQBULK` is fresh, also of a line loaded before; the compiler keeps it there in some shapes only. `kernels/production/vllm-nvfp4-quant`, `vllm-per-token-group-quant-fp8` and `vllm-silu-and-mul-nvfp4-quant`, compiled by ptxas 13.3 for `sm_100a`: `ACQBULK` before every `LDG`.

## What it does not show

One machine. Other ptxas versions than 12.9 and 13.3 were not run (13.0 and 12.8 keep the order in the shapes with the wait first, not tried in the others). Which shapes keep the load after the wait is what these programs show, not a rule ptxas states.

## Machine, files, rerun

GPU 1, B300 SXM6 AC, driver 620.70.10, December 23, 2026, 13:22–13:23 EST, through the board, backfill, shared with others' work (228 GB, 100 % utilization), which slices time and leaves a kernel in flight. [outputs/run.txt](outputs/run.txt); [sha256.txt](sha256.txt). Rerun: [build.sh](../../tests/nc-before-wait/build.sh), [run.sh](../../tests/nc-before-wait/run.sh), under a minute. Litmus: `litmus/launches/next-launch-early-wait-after-branch-then-nc-load-stale`.
