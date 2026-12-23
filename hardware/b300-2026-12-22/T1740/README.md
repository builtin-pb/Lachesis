# T1740 (B300, two GPUs): a flag stored at one address and polled at another carries its data at `.sys`, over NVLink and on one GPU, with or without `fence.proxy.alias` (HW0 cal.); but one thread's own two `.sys` accesses of a word at two addresses pass each other (HW+), and a `.cta` flag at two addresses is mostly never seen (HW+)

**Question.** Each rank of a multi-GPU job is its own process and maps its peers' memory at another address than they do, so its flags are stored at one address and polled at another. PTX calls two addresses two proxies ([S:7049–7061](../../../reference/ptx-isa-9.4.txt#L7049)), so its words give such a flag no synchronization (S:7106, S:7252–7256), though it "eventually become[s] observable" at system scope "even if these used distinct memory addresses" (S:7075–7094). The rule to test (approved, if the test agrees): two accesses at two addresses count as made through one proxy when both are `.sys`; the data behind the flag still needs `fence.proxy.alias`; `.gpu` stays a race.

**Answer.**

| Claim of the rule | Machine | Status |
|---|---|---|
| Two threads: an aliased `.sys` flag is seen | always, also where the reader's L1 holds the flag's line under its own address | agrees, HW0 cal. |
| Two threads: it orders the data, `fence.proxy.alias` on the path | 0 stale | agrees, HW0 cal. for data read by a load; for data read by a bulk copy only the writer's half is calibrated, the reader's cannot be told |
| Without that fence: a race | 0 stale all the same across SMs and GPUs | not refuted; the rule is stricter than the machine |
| Two threads: `.sys` atomics at two addresses are atomic | 0 of 419 M updates lost | agrees, HW0 cal. |
| **One thread:** its own two `.sys` accesses at two addresses keep their order | **no:** a load returned the value before the thread's own store, a second load an older value than the first, and of two stores the first stayed | **refuted, HW+**: the rule must speak of two different threads. With `fence.proxy.alias` between: 0 |
| `.gpu` flags stay a race | on one GPU `.gpu` behaved as `.sys` in every row | not refuted; stricter than the machine |
| (if extended to `.cta`) | an aliased flag was not seen in 87 % of trials, aliased data were stale in 78 % | refuted, HW+ |

## Program

[probe.cu](../../tests/alias-flag/probe.cu), run by [harness.cpp](../../tests/alias-flag/harness.cpp) from the plans of [plan.py](../../tests/alias-flag/plan.py). A writer kernel on one GPU and a reader kernel on the other, 128 CTAs each, one per SM, one measured warp and seven for traffic. In each of 64 rounds a lane of the reader loads its 128-byte line of data by a weak load at its own address (so its L1 holds it), tells the writer, and polls its own flag line; the writer waits 0–2,047 cycles, writes the data, then the flag. The accesses are spelled as the kernels spell them: `st.global`, or a 4 KiB `cp.async.bulk` store and `wait_group 0`; `st.release.sys`, `red.release.sys.add` (Mega MoE's) or `fence.release.sys; st.relaxed.sys`; an `ld.acquire.sys` poll, or an `ld.relaxed.sys` poll and `fence.acquire.sys`; `ld.global`, or `fence.proxy.async.global` and a bulk load (Mega MoE's); one word both flag and data, `st.relaxed.sys.v4.b32` and `ld.relaxed.sys.v4.b32` (SGLang's).

**Addresses are arguments:** a row at one address and its twin at two run the same instructions. Every memory is mapped at address A, at address B and where the driver puts it. "Two" below: the writer uses A, the reader B, for the flag, the data or both; in the two-process runs also each rank's driver-chosen address, which differed (first lines of the outputs). The two-process runs share memory by exported handles, as real ranks do. Data and flag lie on the reader's GPU (a push), the writer's, or one on each. Calibrations and questions of a group alternate launch by launch.

## Two GPUs, two threads

Stale trials, over ptxas 13.3 and 12.9, one process and two, four placements, quiet and under traffic:

| Data written, read | Trials, two addresses, no alias fence | the same with the fence (writer, reader or both) | one address | **stale, all these** | flag relaxed at the writer | at the reader | data in flight |
|---|---|---|---|---|---|---|---|
| store, load (three spellings) | 11.3 G | 26.4 G | 15.1 G | **0** | 9.5–10.2 % | 95 % | 15–16 % |
| store, bulk load | 1.9 G | 4.4 G | 2.5 G | **0** | 13 % | 0: cannot see | 22 % |
| bulk store, load (with and without the writer's async fence) | 6.7 G | 17.6 G | 10.1 G | **0** | 4.2 % | 90 % | 23 % |
| bulk store, bulk load | 3.8 G | 8.8 G | 5.0 G | **0** | 2.2 % | 0: cannot see | 20 % |

- **Seen:** no poll of a strong flag timed out (0 of 113.7 G trials). In the same groups a weak poll, which hits the L1, missed the flag in 99.5 % of trials.
- **One word as flag and data:** 210 M trials per address row, always seen, never torn.
- **Atomics:** `atom.relaxed.sys.add` from both GPUs on 64 counters at two addresses: 0 of 419 M updates lost; a load and a store in its place lost 99.8 %.
- **A slot used again** (the owner clears it weakly at its own address, tells the peer, the peer stores the next value at its address): 0 of 52 M values lost per row with `fence.release.sys` after the clear, at one address or two, with or without the alias fence at the peer; without the release the old clear landed on the new value in 15.5 %.
- **Scope, not alias:** a `.gpu` release did not order data stored into a peer's memory: stale in about 1 of 4,000 trials under traffic, at one address as at two, whatever the reader's scope. A `.sys` release with a `.gpu` acquire: 0.
- **PTX 9.4's directed fences** (`fence.proxy.alias.release.sys`, `.acquire.sys`, in place of the release and acquire fences; the driver's JIT alone takes them): 0 stale of 210 M per row, calibrations firing.

**What the rows can see.** Latency per load: a line of the peer's memory 3,110 cycles, again from the same SM 49, from another SM of the same GPU 3,110; own memory 315, 49, 308. So the reader's L1 keeps a peer's lines and its L2 does not: the L1 is the only cache in which an alias can go stale, and every acquire above `.cta` empties it whole (`CCTL.IVALL`), whatever the address. "At the reader" calibrates exactly that. The bulk load does not read the L1, so its rows see only the writer and the link. "At the writer" and "in flight" calibrate the link and the peer's L2. Rows with the alias fence show nothing the fence alone would not do: with it and a relaxed flag on that side, also 0. The rows without it are the ones that speak.

**Delay.** The writer's zeros are not separated from time: under traffic a release takes 88,000 cycles; spins of 3,000, 10,000, 30,000 and 100,000 cycles in its place left 15 %, 3.4 %, 0.004 % and 0. T1643 separated them on one GPU. The comparison of one address with two does not need it.

## One GPU, two threads

| | `.sys` | `.gpu` | `.cluster` | `.cta` |
|---|---|---|---|---|
| two SMs, release and acquire, flag, data or both at two addresses | 0 of 2.7 G | 0 of 2.7 G | not run | – |
| the same, the L1 also holding the flag's line | 0 of 0.6 G | 0 of 0.6 G | not run | – |
| their calibrations: relaxed writer, relaxed reader | 0.5 %, 95 % | 0.5 %, 95 % | | |
| one CTA (one L1), release and acquire, data at two addresses, no alias fence | 0 of 26 M | 0 | 0 | **78 % stale** |
| the same, alias fence at the writer or at the reader | 0 | 0 | 0 | 0 |
| one CTA, the flag at two addresses: not seen in 2^18 cycles | 0 | 0 | 0 | **87 %** |
| one CTA, relaxed reader, data at two addresses | 71 % stale | 70 % | 70 % | 79 % |
| the same at one address | 0 | 0 | 0 | 0 |

A `.cluster`, `.gpu` or `.sys` poll reads the L2 and its acquire empties the L1; a `.cta` poll reads the L1, which files a line under its virtual address, and its acquire leaves the L1 as it is (T1062). Mixed flags (`.sys` stored, `.gpu` polled, and the reverse) also gave 0 on one GPU.

## One thread, or one reader, two addresses of one word

x and y are two addresses of one word; the L1 holds y's line beforehand. Trials: 503 M per row for a store first, 419 M for two loads; the worst rate is the worst single run's.

| The thread does | One address | Two addresses | worst | with `fence.proxy.alias` between |
|---|---|---|---|---|
| `st.relaxed.sys [x]`, `ld.relaxed.sys [y]`: the old value | 0 | **138,418** | 0.07 % | 0 |
| `red.relaxed.sys.add [x]`, `ld.relaxed.sys [y]`: the old value | 0 | **147,332** | 0.08 % | 0 |
| `st.release.sys [x]`, `ld.acquire.sys [y]`: the old value | 0 | **205,389** | 0.11 % | not run |
| `ld.relaxed.sys [x]`, `ld.relaxed.sys [y]`, another thread storing: new, then old | 0 | **8,411** | 0.009 % | 0 |
| `st.relaxed.sys [x]`, `st.relaxed.sys [y]`: the first stays | 0 | **1,615,443** | 2.5 % | 0 |
| the same at `.gpu` | 0 | as `.sys` | | not run |
| calibration: store and load both `.cta`, or weak | 0 | half of all | 100 % | |

The loads fail only under traffic from the CTA's other warps; two stores into a peer's memory also on a quiet machine. In the machine code the two accesses are neighbours with nothing between ([sass-excerpts.txt](sass-excerpts.txt)). My picture, not measured: the SM queues accesses by virtual address, so two names of one word may wait in different queues. PTX's words have it so: a thread's accesses through aliases need the fence (S:7353–7354, S:7612–7626). A reader whose loads all use its own address, the writer's store at the other, never went back (0 of 1.0 G at `.sys` and at `.gpu` each; at `.cta` 74 % never saw it): that part of the rule, between threads, holds.

At one address, a weak load right after an `.sys` load of the same word returned an older value in 2 to 5 % of transitions: weak loads may hit the L1.

## What the fence is and costs

`fence.proxy.alias` is one code under ptxas 12.9, 13.0, 13.1, 13.2, 13.3 and the JIT: `MEMBAR.SC.SYS` or `MEMBAR.SC.GPU`, chosen by a bit the driver puts in the constant bank (`c[0x0][0x2d8]`), then `CCTL.IVALL`. By its time the bit chose `.SYS` here, for one GPU too. PTX 9.4's `.alias.release.sys` is `MEMBAR.ALL.SYS`, `.alias.acquire.sys` is `CCTL.IVALL`: the code of the ordinary release and acquire fences.

| Cycles, nothing pending | one warp on the GPU | 128 CTAs at once |
|---|---|---|
| `fence.proxy.alias` | 3,230 | 8,480 |
| `fence.release.sys` | 3,230 | 8,450 |
| `fence.release.sys; fence.proxy.alias` | 6,460 | 17,550 |
| `fence.acquire.sys; fence.proxy.alias` | 3,230 | 8,290 |
| `fence.sc.sys`, `fence.sc.gpu` | 3,310, 265 | 8,500, 265 |

So it doubles a release and adds about 3,200 cycles to an acquire, at least; eight stores pending add 330 on the quiet GPU. (`fence.acquire.sys` alone reads as 2 cycles: it is issued and not waited for, so its refills are not counted.)

## What it does not show

Chains through a third thread, store buffering with `fence.sc`, `multimem` addresses, tensor copies, `.cluster` across two CTAs, more than two GPUs, other machines. The reader's first load of the old data races by PTX's words (the meeting is relaxed): the zeros are evidence about the machine, not checks of a guarantee; the "cold" rows, without that load, are 0 too. On one GPU `.gpu`'s agreement with `.sys` is a fact of this machine, not a promise of PTX.

## Machine, files, rerun

GPUs 0 and 5 (B300 SXM6 AC, 148 SMs, NVLink), driver 620.70.10, December 22, 2026, 02:42–04:13 EST, through the board. Another job ran one timing on GPU 5 from about 02:46 to 02:47, by mistake; the rows measured in that minute were not rerun, and extra load does not make a stale read or hide a calibration that fired. ptxas 13.3.73 and 12.9.86, the same instructions on every path measured; the JIT for the directed fences. A first full run (02:01–02:39), partly beside another job's, gave the same picture and is not used.

- [outputs/](outputs/): `sum-*.txt`, one line per program and pair of addresses ([table.py](../../tests/alias-flag/table.py)); the raw rows, packed; `cost-*.txt`; `run.log`. Row names: data, flag form, scope, alias fence (0 or 1); `maps=AA/AB` is the writer's data and flag address, then the reader's.
- [sass-excerpts.txt](sass-excerpts.txt): the memory instructions between data and flag of every program ([audit.py](../../tests/alias-flag/audit.py)). [sha256.txt](sha256.txt).
- Rerun: [run.sh](../../tests/alias-flag/run.sh). The `one-location` rows were added after the main run; the kernels of the main run are instruction for instruction the same in the final build.
- Litmus: 17 new files and 5 updated in `litmus/launches/`, on branch `job/TRIALIASHW1-litmus`, from `job/TRIMULTI1`, whose syntax they need.
