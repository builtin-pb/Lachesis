# T2050 to T2054 (B300): a release fence publishes to a launch started early only if it comes before its CTA's *first* `launch_dependents`

**Question.** PTX: "A release fence preceeding a griddepcontrol.launch_dependents in program-order synchronizes with the start of a dependent grid if either both grids have the same memory synchronization domain and the fence scope is gpu, or if the fence scope is sys" (S:28640–28643); and "Repeated invocations of this instruction by threads in the current CTA will have no additional side effects past that of the first invocation" (S:28639–28640). [T2023](../../b300-2026-12-25/T2020/README.md) (job ours) had every thread fence at `.gpu` before its call: never old. It left open whether a fence counts that comes before a call but after another thread's; the other scopes; a launch between; and how the dependent reads.

**Answer.** PTX's first sentence by itself is not what the machine does: where one thread calls at once and the others work, fence and then call, the dependent starts on that one call and reads old data in every thread. With the second sentence, a fence before the first call of its CTA, every row is as PTX says.

Launches of one stream: a writer (148 CTAs, one an SM, of 128 threads) and a reader started early (`PROGRAMMATIC_STREAM_SERIALIZATION`), which reads before its own `griddepcontrol.wait`. *Work*: each thread adds 1,024 times to one counter, so that writes stay in flight, then stores a line by a plain store. After its last call the writer stays 60,000 cycles; only threads that read while it still ran are counted, all of them but in the rows of bulk copies. 400 launches a row, all rows in turn; ptxas 13.3, 12.9.

| T | The writer | Lines old | Threads with the counter short |
|---|---|---:|---:|
| 2050 | all work, call (control) | 11, 12 % | 72, 75 % |
| | all work, `fence.release.gpu`, call | **0, 0** | **0, 0** |
| | **warp 0 calls at once**; the others work, fence `.gpu`, call | **100, 100 %** | **100, 100 %** |
| | **thread 0 calls at once**; the others work, fence `.gpu`, call | **100, 100 %** | **100, 100 %** |
| | warps 1–3 work; `bar.sync`; thread 0 alone calls (control) | 14, 12 % | 91, 75 % |
| | the same, thread 0 fencing `.gpu` before its call | **0, 0** | **0, 0** |
| | warps 1–3 work; `bar.sync`; every thread calls, the warps apart (control) | 16, 12 % | 93, 76 % |
| | the same, every thread fencing `.gpu` before its call | **0, 0** | **0, 0** |
| 2051 | all work, `fence.release.sys`, call | **0, 0** | **0, 0** |
| | all work, `fence.release.cta`, call | 11, 15 % | 72, 93 % |
| | `fence.release.gpu` before the work | 11, 12 % | 71, 75 % |
| | `fence.release.gpu` after the call | 15, 15 % | 88, 86 % |
| 2052 | no fence; **a launch between calls at once**, the reader behind it (control) | 9, 9 % | 75, 90 % |
| | the same, the writer fencing `.gpu` before its call | **0, 0** | **0, 0** |
| 2053 | no fence; the reader loads by `ld.global.nc` (control) | 11, 14 % | 71, 90 % |
| | the same with the fence | **0, 0** | **0, 0** |
| | no fence; the reader loads at another address of the same memory (control) | 14, 12 % | 91, 77 % |
| | the same with the fence | **0, 0** | **0, 0** |
| | no fence; the reader bulk-copies (`cp.async.bulk`), with no proxy fence for the writer's stores (control) | 3, 2 % | – |
| | the same with the fence | **0, 0** | – |

| 2054 | *the launch that calls*, its line in the L1 at a second address, stores it at the first, fences `.gpu`, and loads it at the second (control) | 100, 100 % | – |
| | the same, but it calls and loads only once it has seen a flag that the launch so started sets, by an acquire poll | **0, 0** | – |
| | the same by a relaxed poll | 0, 0 | – |

Each zero of T2050 to T2053 is of 60.6 M lines and 7.6 M threads a build (bulk copies: 10.9 M lines), of T2054 of 37.9 M lines (2,000 launches). In the rows of bulk copies the counter's control did not fire, so only the lines count there.

- **One thread's call is its CTA's.** The dependent starts once each CTA has one, whichever thread it is; the other threads' fences come too late.
- **The fence carries what its thread had heard:** the other warps' work, by a CTA barrier.
- **A launch's start makes two addresses one for others than itself** (T2054): the launch that called finds its own store at the other address once it has heard from the launch it let start, where its fence alone leaves the old line. The start of a kernel empties the L1s ([T1810](../../b300-2026-12-22/T1810/README.md)), so the relaxed poll shows it too.
- **The machine code.** `launch_dependents` is `PREEXIT`, the fences `MEMBAR.ALL.GPU` and the like, each in the order of the text; the reader's loads stand before its `ACQBULK` (the wait), as its counts, which use them, are written before it.

## What it does not show

One machine and driver, one process. A fence completes the writes in flight before its thread goes on, so the zeros show order by completion, not an order apart from it. Not run: a load before the fence against a store of the dependent (it would need a load that stays out for microseconds to fire without the fence); several memory synchronization domains (the runtime's default is one for all launches), CUDA graphs, clusters, tensor maps.

## Machine, files, rerun

GPU 1, B300 SXM6 AC, driver 620.70.10, December 25, 2026, 20:28 and (T2054) 21:19 EST, through the board, backfill, 30 s each; the program gained the rows of T2054 between the two, its others unchanged. [build.sh](../../tests/launch-order/build.sh), [order.cu](../../tests/launch-order/order.cu), [order.cpp](../../tests/launch-order/order.cpp); [outputs/order.txt](outputs/order.txt), [outputs/back.txt](outputs/back.txt); cubins: [sha256.txt](sha256.txt). Litmus: `litmus/launches/launch-dependents-*`.
