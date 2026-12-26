# T1850 to T1859 (B300): what a `multimem` instruction does at each of several GPUs

**Question.** A `multimem` address names one place in each of several GPUs' memories (S:6846–6852). Is a store or reduction there one event with several places, or one access for each memory? What does a flag order, at which scope, and what may `multimem.ld_reduce` return?

**Result.** One access for each memory, not ordered with each other.

- **No common order of writes (T1856).** Two GPUs' `multimem.st.relaxed.sys` to one line left *different* values in the two memories in 0.009 to 0.014 % of lines. Each copy held a value of the round.
- **Not seen everywhere at once (T1852).** One `multimem.st.release.sys`, read by an acquire at the next GPU, was still old at the reader's own memory: 0.6 to 1.4 % of trials; with `fence.proxy.alias` between, 0.004 to 0.05 %.
- **A `.sys` release orders everything before it, at every GPU (T1850).** 0 stale, whether the flag is one `multimem.red`, a `multimem.st`, a `multimem.red.async` or a `red` for each GPU. A `.gpu` release does not order an earlier `multimem.st` (T1851), at the writer's own GPU either, but it does the writer's stores to its own memory.
- **The group's address is another address (T1854).** One thread's `multimem.st` or `.red`, then its load at its GPU's own address: old nearly every time; own store, then `ld_reduce`: old in up to 24 %. 0 with `fence.proxy.alias`, or with both at the group's address.
- **`ld_reduce` is no snapshot (T1853):** it summed the second of two relaxed writes without the first. It never read an L1: every form is `LDGMC…STRONG.SYS` (T1855).
- **Its `bf16` sums are not rounded to nearest (T1859):** 20 to 26 % of the results were the farther neighbour of the exact sum, two halves with equal inputs could differ, and `.acc::f32` changed nothing. The error stayed under one unit in the last place. `f32` and `f64` sums were the exact sum, rounded once.

Status: HW+ for what occurred; HW0 cal. for the zeros, the release's own CO on the writer's side (`MEMBAR.ALL.SYS` before the flag) · B only, two and three GPUs over NVLink, one process · ptxas 13.3.73 and 12.9.86, alike.

## Counts

Trials and wrong ones, over all traffic modes; two GPUs, then three (ptxas 13.3). Every row, both ptxas, and the rate in each mode: [summary.txt](outputs/summary.txt). **Bold** asks; the row after it is its calibration, from the same launches in turn.

| Row | Two GPUs | wrong | Three GPUs | wrong |
|---|---:|---:|---:|---:|
| **T1850** `multimem.st`, `multimem.red.release.sys` flag; acquire, load at own address | 209,715,200 | **0** | 314,572,800 | **0** |
| the flag relaxed | same | 9,485,583 | same | 15,996,739 |
| the flag first | same | 12,068,128 | same | 19,796,973 |
| **T1851** the flag `.release.gpu` | same | **1,034,564** | same | **2,304,246** |
| **T1851** own `st`, `multimem.red.release.gpu` flag; the others read the writer's memory | same | **0** | same | **0** |
| the flag relaxed | same | 10,857 | same | 21,480 |
| **T1852** one `multimem.st.release.sys`: seen at the next GPU, then own copy | 314,572,800 | **1,834,032** | 471,859,200 | **6,641,692** |
| the same, `fence.proxy.alias` between | same | **13,160** | same | **182,168** |
| **T1852** seen at one's own, then at the next GPU, or in the sum | same | **0, 0** | same | **0, 0** |
| **T1853** two writes, `fence.release.sys` between: the second summed without the first | same | **0** | same | **0** |
| both relaxed | same | 31,131,782 | same | 54,494,470 |
| **T1853** all-reduce: own `st`, `red.release.gpu` to each GPU, relaxed poll, `ld_reduce` | 262,144,000 | **0** | 393,216,000 | **0** |
| the flags relaxed | same | 72,000 | same | 66,942 |
| **T1854** `multimem.st`, `fence.proxy.alias`, own load | same | **0** | same | **0** |
| no fence | same | 254,994,833 | same | 380,443,580 |
| **T1855** relaxed poll, then `ld_reduce` | 209,715,200 | **0** | 314,572,800 | **0** |
| relaxed poll, then a weak load of a line the L1 holds | same | 52,447,987 | same | 78,692,667 |
| **T1856** two GPUs' `multimem.st.relaxed.sys`: lines whose copies differ | 131,072,000 | **11,962** | 131,072,000 | **18,071** |
| an `st` for each memory instead | same | 83,161,462 | same | 63,915,573 |
| **T1856** additions lost by `multimem.red.add.u32` (`.sys`, `.gpu` or `.cta`; also beside `red` at each memory's own address) | 838,860,800 each | **0** | 1,887,436,800 each | **0** |
| a load and a store instead | same | 832,853,694 | same | 1,873,264,351 |
| **T1856** `multimem.red.add.f32` of 2²⁴, 1 and 1: lines whose copies differ | 131,072,000 | **5,322** | 131,072,000 | **12,439** |
| **T1857** `multimem.st`, `multimem.red.release.sys`, then `atom.acquire.sys.cas` at one's own address: another GPU's word old | 262,144,000 | **0** | 393,216,000 | **0** |
| the reduction relaxed | same | 8,103,642 | same | 16,422,742 |
| **T1858** parts stored by the launch before; `griddepcontrol.wait`, relaxed flags, `ld_reduce` | 419,430,400 | **0** | 629,145,600 | **0** |
| no wait | same | 106,367,787 | same | 145,291,265 |

No trial of the first run timed out. T1857 also reads the thread's own word: 0 old, against 8,038,270 and 6,382,074.

A second run, on two GPUs, asks what PTX promises where the first did not reach ([second-summary.txt](outputs/second-summary.txt), 13.3 and 12.9; about 330 M and 367 M trials a row; another job of ours shared one GPU, so up to 13 % of 13.3's trials timed out in the heaviest traffic and are not counted).

| Row | wrong, 13.3 | wrong, 12.9 |
|---|---:|---:|
| **T1851, the writer's own GPU,** which `.gpu` covers: `multimem.st`, `.release.gpu` flag at the group's address, `ld_reduce.acquire.gpu` poll, `fence.proxy.alias`, own load | **0** | **0** |
| the same with the flag relaxed: *does not fire* | 0 | 0 |
| **T1851, the writer's own GPU:** `red.release.gpu` flag at its own address, `ld.acquire.gpu` poll, data by `ld_reduce` | **0** | **0** |
| the flag relaxed | 1,949,914 | 1,932,859 |
| the flag released, no `fence.proxy.alias`, own load | 7,298,889 | 6,199,893 |
| **T1855** `ld_reduce.acquire.sys` of a flag, then a weak load of the data | **0** | **0** |
| the poll relaxed: the L1's old line | 52,430,238 | 52,430,020 |
| the flag relaxed | 1,225,404 | 1,239,504 |

So a `.gpu` release holds where PTX says it does; the first of these rows is uncalibrated, as the fence's thousands of cycles may hide a late store.

T1859, 3,200 sums each on two and three GPUs ([values-summary.txt](outputs/values-summary.txt)): `f32` and `f64`, 0 not the exact sum rounded once; `bf16` halves not nearest, 1,249 of 6,398 and 1,640 of 6,400; halves of one pair that differ, 309 and 416; every GPU got the same bits.

## How it works

[probe.cu](../../tests/multimem/probe.cu), driven by [harness.cpp](../../tests/multimem/harness.cpp): one process, a multicast object over the GPUs' memories (`cuMulticastCreate`, `cuMulticastBindMem`), each memory mapped at an address of its own and all at the group's, as PyTorch's symmetric memory does for the production kernels. A trial is one lane's 128-byte line of data and its own line of flag; 64 CTAs on each GPU, one per SM; GPU 0 writes, a reader on every GPU. The readers have the old line in their L1 (but in T1852, T1853). The other warps make traffic: stores to other lines of every memory (1), sums of other lines (8), stores to one memory (32) or to the GPU's own (64), rereading the trial's line so that the L1 keeps it (16; 17 is both). A row is asked in all modes of its group.

- What makes one write late at one GPU is traffic into that GPU's memory: in mode 32 the late copy is always the flooded memory's (`stale_by_gpu` in the raw rows).
- In the machine code a `multimem.st` or `.red` is the ordinary `STG` or `REDG` at the group's address ([sass-excerpts.txt](sass-excerpts.txt)). The switch or the memories then act on their own: my picture, not measured.
- The reader's `fence.proxy.alias` cures T1854, where the write is the thread's own, and not T1852, where another thread made it.

## What it does not show

- **The zeros on the writer's side are compiled:** the release waits for the stores before the flag is issued, so they cannot tell order from delay there.
- T1852's "own first, then the next GPU" and T1853's fenced writes were never wrong; no text promises the first, and delay may explain it.
- T1852 with the fence contradicts one event at several places only if the store and the acquire, at two addresses of one location, synchronize (D-VA); by PTX's letter they are in two proxies. T1856 needs no such reading: both stores use the group's address.
- PTX calls several rows races where the B300 showed nothing: data at two addresses with no alias fence (T1850), a `.gpu` flag to another GPU (T1853), relaxed flags after a launch's wait (T1858). The zeros are facts of this machine.
- `.weak` data read by several GPUs, vectors torn in part, `multimem.cp.async.bulk`, `multimem.st.async`, more than three GPUs, several processes, other machines.
- Polling the flag with a *weak* `ld_reduce` timed out in a pilot; not studied.
- How `bf16` is rounded: only that it is one of the two neighbours. No wide range of exponents near overflow or the subnormals.

## Run

2026-12-23, 00:04–00:14 EST (values to 00:33; the second run from 00:42), one shared B300 node, driver 620.70.10, through the agent board as backfill on three GPUs, idle when the run began and ended (one held another user's memory); about 10 minutes, and as much for pilots and values. [build.sh](../../tests/multimem/build.sh), [run.sh](../../tests/multimem/run.sh), [plan.py](../../tests/multimem/plan.py) (the rows), [table.py](../../tests/multimem/table.py), [values.py](../../tests/multimem/values.py), [audit.py](../../tests/multimem/audit.py). Hashes: [sha256.txt](sha256.txt).
