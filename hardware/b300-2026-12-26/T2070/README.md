# T2070 to T2078 (B300) · What a later kernel sees

**An implicit start exposed unfinished publication.** Without any explicit trigger, a programmatic dependent read a short reduction count 2,059,200 times in 2,424,832 reads before its wait, and saw old plain and strong stores too. After the wait all three counts were zero. An early graph fork let each child see the parent's fenced prefix while the second child missed the first child's entire marker array. In the separate [slot experiment](#t2078--when-can-another-launch-take-the-writers-slot), a bulk writer exiting immediately delayed reuse almost as long as a writer explicitly waiting for all the work.

## T2070 · Ordinary edges

[edges.cu](../ours/edges.cu) runs 128 rounds per row. A has 148 CTAs of 128 threads. Each thread adds 1,024 times to a shared global counter with `red.relaxed.gpu`, then writes two distinct lines by plain and relaxed system stores. After a CTA barrier, thread zero of the CTA writes its tail, after any trigger. Each CTA of the reader samples the next CTA's lines and tail, and each thread reads the counter. **N = 2,424,832** thread samples per arm. The tail is sampled 128 times per CTA. Short counts are reads below 19,398,656, not counts of missing increments. Every final counter checked out. All 46 arms had N samples, zero unexpected values and zero flag poll timeouts.

| Path | Old plain | Old strong | Short count | Old tail |
|---|---:|---:|---:|---:|
| Same stream, event between streams, successful stream query, graph edge, graph chain (both arms), graph join, each | 0 | 0 | 0 | 0 |
| Reverse graph (detector), independent streams, graph without an edge, each | N | N | N | N |

PTX S:7284–7300. The ordered rows and controls separated here. The independent launches happened to give one extreme of the possible schedules. A zero does not distinguish synchronization from a long enough delay.

## T2071 · Trigger, scope and implicit start

PTX S:28635–28652. The programmatic stream reader samples before `griddepcontrol.wait`, after it, or omits it. Before and omit can miss the tail even when the prefix is published. The second call in repeat follows a GPU release, but the first call precedes all work.

| Reader | Old plain | Old strong | Short count | Old tail |
|---|---:|---:|---:|---:|
| `trigger-before` | 360,960 | 362,853 | 2,326,528 | 1,540,096 |
| `trigger-after` | 0 | 0 | 0 | 0 |
| `gpu-before` | 0 | 0 | 0 | 1,887,104 |
| `gpu-after` | 0 | 0 | 0 | 0 |
| `trigger-omit` | 360,960 | 362,247 | 2,325,664 | 1,540,096 |
| `gpu-omit` | 0 | 0 | 0 | 1,932,544 |
| `sys-before` | 0 | 0 | 0 | 1,802,624 |
| `cta-before` | 360,958 | 361,952 | 2,322,272 | 1,540,096 |
| `repeat-gpu-before` | N | N | N | N |
| `cta0-exits-before` | 262,144 | 262,320 | 2,184,768 | 2,228,224 |
| `cta0-exits-after` | 0 | 0 | 0 | 0 |
| `end-before` | 19,273 | 21,930 | 2,059,200 | 32,768 |
| `end-after` | 0 | 0 | 0 | 0 |
| `remote-gpu-before` | 0 | 0 | 0 | 1,851,904 |
| `remote-sys-before` | 0 | 0 | 0 | 1,744,384 |
| `remote-none-before` | 360,956 | 362,160 | 2,322,656 | 1,540,096 |
| `remote-none-after` | 0 | 0 | 0 | 0 |

The `end` writer never issues `PREEXIT`. An implicit start can miss writes even though no thread asks for an early launch, as for reductions in [T893](../../index/admission-pdl.md). In `cta0-exits`, CTA 0 alone does not trigger. Its own tail was old in 0 of 16,384 before-wait samples. The other CTAs' tails were often old. In `remote` the reader requests CUDA's remote memory synchronization domain on the **same** device. Four domains were reported. The mapping was not measured. The GPU fence did as well as the system fence here, insufficient to infer a guarantee across domains.

The writer's SASS has `REDG.E.ADD.STRONG.GPU`, `STG.E`, `STG.E.STRONG.SYS` and the CTA barrier. A release adds `MEMBAR.ALL.CTA`, `.GPU` or `.SYS` before `PREEXIT`. Repeat also has an earlier `PREEXIT`. Reader loads stay before or after `ACQBULK` as intended. The unfenced and CTA arms calibrate the launch window. No spin matched the cost of a release or wait. Omission is a diagnostic under S:28649–28652.

## T2072 · Three launches

B can publish a marker for C. Only C in a chain, fork or join measures it. The B column in the transcript is otherwise filled by construction.

| Path and arm | Old plain | Old strong | Short count | Old tail | B marker old |
|---|---:|---:|---:|---:|---:|
| Ordinary graph fork, C | 0 | 0 | 0 | 0 | N |
| Ordinary graph chain or join, C | 0 | 0 | 0 | 0 | 0 |
| Early stream chain, C before | 311,296 | 311,513 | 2,097,248 | 1,540,096 | N |
| Early stream chain, C after | 0 | 0 | 0 | 0 | 0 |
| Early graph fork, B before | 360,475 | 362,182 | 2,267,264 | 1,540,096 | — |
| Same with GPU release, B before | 0 | 0 | 0 | 1,868,032 | — |
| Either early fork, C after | 0 | 0 | 0 | 0 | N |
| Graph launch-completion port, C before | N | N | N | N | — |
| Same, C after | 0 | 0 | 0 | 0 | — |
| Two programmatic parents or one ordinary and one programmatic, C before or after | 0 | 0 | 0 | 0 | 0 |

In the early chain B issues `PREEXIT` before its own `ACQBULK`. B's reads after that wait were all current, as were B's ordinary fork reads. In each early fork both leaves depend on A, neither on the other. B reads the prefix before waiting, then delays its own marker. C's wait for A never delivered that sibling marker here. The graph launch-completion port admits C once A's blocks have started. In both early joins even the before arm saw everything, so there is **no demonstrated overlap window for those joins**.

## T2073 · Flag handoff and progress

With independent streams and an acquire poll, a release flag per CTA gave zero old plain, old strong or short counts in N reads. A relaxed flag gave 23,424, 43,590 and 397,152 respectively. Putting the flag before the work gave N of each. Here each counter covers one CTA, target 131,072. The flag release added `MEMBAR.ALL.GPU`.

In the separate one-thread test the prerequisite received the constant bit in 128/128 rounds from a prior writer and 128/128 from a dependent sending before its wait. A dependent sending only after its wait could not satisfy the bounded poll in time (128/128 misses). So too when the prerequisite never signalled or signalled only after the poll. The final bit was always set. This witnesses backward communication during overlap. The timeouts measure a finite poll, without proving permanent deadlock.

## T2074 · Plain, module and reduction images

[objects.cu](../ours/objects.cu) primes the previous zero image. Its 255 CTAs of 128 threads split into equal disjoint thirds for `.ca`, `.cg` and `.nc`. **M = 1,392,640** samples per instruction per row. All three paths agreed in every completed row and every `other` count was zero. Their SASS loads are `LDG.E.STRONG.SM`, `LDG.E.STRONG.GPU` and `LDG.E.CONSTANT`. The before and prefix reads precede `ACQBULK`, the wait reads follow it.

The stream-ordered plain array, module variable and scalar reduction all gave 0/M old, reverse gave M/M each. Both plain and module gave M/M before a delayed update and 0/M after the grid wait. Plain with a GPU release and trigger gave 0/M before the wait. The delayed controls show that an early reader can see old bytes. They do not establish cache retention through the update. PTX excludes `.nc` from the memory consistency model (S:6802–6803).

## T2075 · Bulk stores and bulk add-reductions

For **each** operation and load path, 0/M old after full wait, read-only wait, commit alone or issue alone at the stream boundary. Also 0/M in both trigger rows, which release at GPU scope and trigger after the specified wait. Reverse and `commit-before` gave M/M old each. The latter triggers **before** a delayed issue. Moving the reader's wait before that read gave 0/M.

Each CTA queued four 32 KiB stores ahead of a 512-byte payload. Issue has `UBLKCP.G.S` or `UBLKRED.G.S.ADD` followed by exit without a wait. Commit adds `UTMACMDFLUSH`, read adds `DEPBAR.LE SB0, 0x0`, full adds `CCTL.IVALL` as well. Read-trigger has the first `DEPBAR` before the GPU fence and trigger and another after. The controls detect a missing update, **never a write known to be outstanding at exit**. These zeros cannot tell whether the operation drained before exit, the successor waited for it, or the sampling window was too late. S:23078–23100 distinguishes the two waits. T2078 below adds live and slot controls with a larger queue.

## T2076 · Aliases and reuse

Two virtual addresses for one backing gave 0/M old by each path in stream and GPU-release prefix rows, with or without `fence.proxy.alias`. Reverse and before gave M/M, wait 0/M. Replacing the backing under the same address gave zero old in 4,177,920 reads, with all 4,177,920 old before remapping. A separate free and reallocation returned the same address 128/128 times. All 4,177,920 reads saw the old marker before free and all saw the new one after a fresh store. Both experiments initialize the new object. No recycled uninitialized bytes were tested.

## T2077 · Tensor-map handoff

With the rank-one byte pitch supplied, [objects.cu](../ours/objects.cu#L141) completed both edits. Each round verified the old tile through all 255 descriptors. The writer moved the base by 128 bytes using `tensormap.replace` or copied the whole 128-byte descriptor. One sample is the first word of a 16-byte tile, **32,640 samples per edit per row**. [Output](outputs/maps.txt).

| Old tile reads | Replace | Copy |
|---|---:|---:|
| Reverse, both tensor-map fences | 32,640 | 32,640 |
| Ordinary stream, each of neither fence, release only, acquire only, both | 0 | 0 |
| Trigger before the edit, reader waits first, same four combinations | 0 | 0 |
| Edit and proxy release before trigger, proxy acquire and read before wait, with and without a separate GPU release fence | 0 | 0 |

All 20 forward rows read only the new tag. No unexpected words. SASS has one `STG.E.64` for replacement or eight `STG.E.128` for copying. The proxy release adds `MEMBAR.ALL.GPU` and the extra release adds a second. The acquire adds `CCTL.E.C.LDCU.IV.DEEP` and `UTMACCTL.IV`. Both are absent in the no-acquire reader. `UTMALDG.1D` follows `ACQBULK` in wait rows and precedes it in prefix rows. Every reader still has the shared async-proxy fence for the barrier. “Neither” refers only to the tensor-map fences on the measured handoff.

Reverse verifies the detector. No forward control demonstrated a stale cached descriptor surviving an edit, or that the prefix reader overlapped the writer. The zeros cannot establish that the proxy fences are redundant. Under PTX S:7313–7316, kernel start supplies no tensor-map acquire. No peer descriptor ran.

## T2078 · When can another launch take the writer's slot?

**The B300 behaved as if it held the slot while the bulk work drained.** When the writer exited directly after issue, the first probe on its SM came almost as late as with a full wait. A concurrent reader saw old data after commit in every live control. No slot successor did. [Program](../ours/bulk.cu#L51) and [output](outputs/bulk.txt).

Thread zero of a single 128-thread CTA issued 31 disjoint 128 KiB bulk stores from the same shared buffer, then one 128 KiB store or add-reduction to a separate destination. Host means mapped pinned memory. The reductions target device memory. The table gives **minimum / integer mean** over 128 rounds, in cycles on the same SM, from the clock read just **before** the last bulk instruction to the successor's clock read just before its first payload load.

| Queue → last operation | Issue only | Commit only | Read wait | Full wait | Live | After-read |
|---|---:|---:|---:|---:|---:|---:|
| Device → device copy | 53,749 / 53,750 | 53,754 / 53,755 | 53,767 / 53,768 | 53,782 / 53,782 | 53,783 / 53,783 | 53,791 / 53,792 |
| Device → device add | 54,773 / 54,773 | 54,778 / 54,779 | 54,791 / 54,792 | 54,805 / 54,806 | 54,807 / 54,807 | 54,815 / 54,816 |
| Host → host copy | 67,075 / 67,076 | 67,081 / 67,321 | 67,094 / 67,094 | 67,108 / 67,108 | 67,108 / 67,196 | 67,118 / 67,118 |
| Host → device add | 67,094 / 67,095 | 67,100 / 67,101 | 67,113 / 67,114 | 67,127 / 67,128 | 67,128 / 67,129 | 67,137 / 67,138 |

The direct read-wait comparison is `read`. It adds only 18–19 cycles to the minima, full wait 32–33. Both marked arms finish with a full wait. In `live` the writer marks after commit, before waiting. In `after-read` it also waits for source reads before marking. The 53,791-cycle minimum for device stores in `after-read` includes the marker and final wait. The read wait alone gave 53,767.

**What the clocks include.** In the issue-only copy SASS, after bulk instruction 31, `CS2R SR_CLOCKLO` at 0xe20 precedes the timestamp store at 0xe40, `UBLKCP.G.S` at 0xe50 and `EXIT` at 0xe60. For add, `UBLKRED.G.S.ADD` at 0xe80 leads through predicate and branch instructions to `EXIT` at 0xec0. Neither has a commit or wait. Commit adds `UTMACMDFLUSH`, read adds `DEPBAR.LE SB0, 0x0`, full adds `CCTL.IVALL` too. In the marked arms the flag store is before the first `DEPBAR` or between the two, respectively. The slot reader takes `CS2R` at 0x100 then `LDG.E.STRONG.SYS` at 0x110, before even checking the writer's ID at 0x170. The matching SM branches from 0x300 to 0x760, skipping the concurrent reader's second timestamp and load. The dependent uses `LDG.E.STRONG.SYS` at 0x110, `ACQBULK` at 0x120 and another such load at 0x140.

**Could the other CTAs or launch explain it?** The reader grid is already running in another nonblocking stream. Each CTA reserves 128 KiB out of 228 KiB per SM, occupancy checked at one. The writer waits for 147 reader CTAs to register on the other SMs **before** queuing any stores. Each reader issues its first load before registering. They hold those slots, one watching the destination, the others polling a flag. All bulk traffic comes from the writer. The remaining CTA must take the writer's slot, assuming uninterrupted residency. All 128 rounds per row qualified, with one match, no arm or hold failure, stable observed SM IDs and correct final images.

* The same reader wave with 8,192 scalar adds per writer thread took **445 / 446** cycles from thread zero's clock before its last contended add. A fixed launch or holding cost cannot explain 53–67 thousand cycles.
* Keeping both the final device add and its reader unchanged, moving just the preceding stores to host raised the issue minimum by **12,321** cycles. With the same device queue, changing only the tail from copy to add raised it by **1,024**. Timing follows the bulk traffic. Even the after-read arm, where the other observer waits for the marker instead of continually sampling the payload, has nearly the same gap.

**What arrived.** Each observer sampled the last word of each 4 KiB region, 4,096 reads per row. The concurrent arm saw old then new at every sampled word in issue, commit, read and full rows. Those reads may start before issue. More decisively, after observing the live marker it reloaded and still saw old then new in **16,384/16,384** across the four paths, against **0/16,384** after the read-wait marker. Neither marker dates exit. The slot observer saw **0/98,304** old, the programmatic dependent **0/98,304** before its wait and zero again after it, the ordinary stream reader **0/65,536**. Only `commit-trigger` and `read-trigger` explicitly trigger. No bad words or timeouts. Both scalar timing controls printed `UNCALIBRATED`. Neither the slot reader nor the implicit dependent saw a short count. Their sensitivity to a brief post-exit window remains unknown.

**Limit.** Slot reuse tracks the cost of waiting out this queue. The gap can include a stall issuing the last operation, retirement, scheduling or contention before the successor's timestamp. It does not locate the last thread's exit, actual slot release or final write completion. In particular, retaining shared storage through source consumption could suffice if the writes finish by the first observable load. The live marker is in a different, fully waited arm. No write was shown to survive exit and no general publication guarantee follows. One B300, one CTA per SM, this queue depth and size only. Neither peers nor other sizes were tested for this timing result.

## Machine, files and limits

**T2070–T2076.** One NVIDIA B300 SXM6 AC, GPU 2 as reported by the runner, December 26, 2026, 03:31:43–03:32:16 EST. CUDA driver API 13050, package version unrecorded, ptxas 13.3.73, sm_103a, nvcc `-O3 -lineinfo`. [Transcript](outputs/one-gpu.txt) and [SHA-256](sha256.txt). The source and executable hashes in the log match checkout `ebd281fa77` and the supplied binaries respectively. The transcript shortens the artifact directory to `.`, drops the absolute checkout prefix, and joins the split `alias-reverse ca` line, putting the interleaved encoder error on its own following line. The hash list covers the original log, run transcript, executables and SASS in the supplied artifacts, and the archived text. Only the text is included here.

To repeat the recorded invocation on one booked GPU with visibility set, from that revision run

```sh
ROUNDS=128 bash hardware/b300-2026-12-26/ours/run.sh
```

`edges` exited 0. `objects` exited 1 at the first `cuTensorMapEncodeTiled` call (line 203, invalid argument, null pitch pointer). No tensor-map or readonly-proxy result. Peers skipped. T2077 reran the descriptor rows.

**T2077–T2078.** One B300, GPU 0 as reported by the runner, December 26, 2026, 03:54:55–03:55:03 EST for maps, 03:55:03–03:55:14 for bulk. Both exited 0. CUDA 13.3.73, sm_103a, same compiler flags. All seven logged source hashes match `ff3785e870`. Checked both executable hashes and the supplied SASS. [Maps](outputs/maps.txt) and [bulk](outputs/bulk.txt) retain the original lines with the artifact directories made relative to the run directory. [Hashes](sha256.txt) include both original logs, each artifact directory's run.txt, executable and SASS, and both archived texts. On one booked GPU with visibility set, from that revision run

```sh
ROUNDS=128 bash hardware/b300-2026-12-26/ours/run.sh maps
ROUNDS=128 bash hardware/b300-2026-12-26/ours/run.sh bulk
```

See also [T2050–T2054](../../b300-2026-12-25/T2050/README.md) and `litmus/launches/handoff-*`.
