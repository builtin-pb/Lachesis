# T1477 (B300): a peer CTA's `st.async` or `red.async` into a CTA's shared memory, completing on that CTA's barrier, read after a `.cta` wait (default, the kernels' hinted default, `.acquire.cta`, `.relaxed.cta` then `fence.acquire.cta`) by `ld.volatile.shared` or `atom.relaxed.cta`, the peer on the same TPC or across a 16-CTA cluster: HW0 cal. (calibrated at the landing's edge only with the cluster network contended)

**Question.** T1476's rule for the two per-element remote writes that complete on the destination CTA's barrier. PTX: `st.async` "is performed in the generic proxy" ([S:18572](../../../reference/ptx-isa-9.4.txt#L18572)); "upon completion of the asynchronous operation, a complete-tx operation will be performed on the mbarrier object" ([S:18602–18606](../../../reference/ptx-isa-9.4.txt#L18602)); without `.sem` it is "a weak store to shared memory, which signals its completion through an mbarrier object" ([S:18613–18617](../../../reference/ptx-isa-9.4.txt#L18613)), and the text gives that complete-tx no stated semantics. `red.async` with `.relaxed`: "The reduce operation is a relaxed memory operation. The complete-tx operation on the mbarrier has .release semantics at .cluster scope" ([S:28152–28157](../../../reference/ptx-isa-9.4.txt#L28152)); its destination and barrier "belong to the same CTA", "different from the CTA of the executing thread" ([S:28159–28165](../../../reference/ptx-isa-9.4.txt#L28159)). The waits are T1476's. PTX's S:20688–20691 (once a phase completes, all threads participating in the barrier can access the results) is stated for asynchronous copies ([S:20642–20653](../../../reference/ptx-isa-9.4.txt#L20642)), and these two instructions stand outside that section (9.7.10.12, 9.7.15.7), so here the text does not settle the order; the litmus files expect `unseen`. No earlier record runs either instruction against a `.cta` wait. Is a word ever stale?

**Program** (`hardware/tests/peer-engine-cta-wait/st-red.cu`, `run.sh`; T1476's harness). The first pass ran `st-red.cu` as of 337a8cf36; the current one adds T1476's wait `hnt` and cluster size (second pass, below) and the relaxed-only wait `rx` (third pass). 74 two-CTA clusters, one CTA per SM, 64 threads per CTA. In iteration `it` rank 0's warp writes N words of rank 1's static shared buffer, its lanes taking the words last first, each instruction completing on rank 1's `full` barrier; rank 1's lane 0 arms `full` for 4N bytes, its warp waits, reads every word last first, and lane 0 hands the buffer back on rank 0's `free` (`.release.cluster` arrive, `.acquire.cluster` wait). Axes:
- **Unit**: `st`, `st.async.shared::cluster.mbarrier::complete_tx::bytes.u32` of `v = it % 4 + 1` in both halves (stale: the previous iteration's value); `red`, `red.async.relaxed.cluster.shared::cluster.mbarrier::complete_tx::bytes.add.u32` of 1, the word holding `it + 1` after iteration `it` (stale: `it`).
- **Wait**: T1476's `def`, `acq`, `rlx`; `hnt` in the second pass; `rx`, the `.relaxed.cta` loop with no fence, in the third.
- **Reader**: `ld`, `ld.volatile.shared`; `atom`, `atom.relaxed.cta.shared::cta.add.u32` of 0 (`ATOMS.ADD` in the SASS).
- **N**: 1, 32, 1,024 words. **Flood**: 0 none; 1, rank 1's warp 1 keeps eight 16 KiB bulk copies into its own shared memory in flight (T1476's); 2, that and rank 0's warp 1 streaming weak `st.shared::cluster.v4` stores into 8 KiB of rank 1 (the network both instructions use).
- **Mode**: `q`, 20,000 iterations (1,480,000 buffers per row); `cal`, 2,000 iterations: rank 0's lane 0 arrives relaxed on rank 1's `iss` barrier after its warp's writes (`__syncwarp`, dly ≥ 0) or −dly cycles before them (dly < 0); rank 1 runs the same wait loop on `iss`, spins dly cycles, reads, then waits on `full` and records the gap; dly ∈ {−512, −256, −128, −64, 0, 64, 128, 256, 512, 1,024, 2,048, 4,096} for `def`, {−256, 0} for `acq` and `rlx`.

A buffer is mixed when it holds both stale and fresh words. Toolchains as T1476.

**Result** (`outputs/run-st-red-*.txt`, `outputs/summary.txt`). Every process exited 0. Question rows: stale buffers of all buffers per unit, reader and wait, over three sizes, three floods and 6 builds; no buffer held any other value:

| unit | reader | `def` wait | `acq` wait | `rlx` wait |
|---|---|---|---|---|
| st | ld | 0 of 79,920,000 | 0 of 79,920,000 | 0 of 79,920,000 |
| st | atom | 0 of 79,920,000 | 0 of 79,920,000 | 0 of 79,920,000 |
| red | ld | 0 of 79,920,000 | 0 of 79,920,000 | 0 of 79,920,000 |
| red | atom | 0 of 79,920,000 | 0 of 79,920,000 | 0 of 79,920,000 |

Calibration rows (same process, each question row's unit, wait, reader, size and flood): rows reading any stale buffer, of all and of those with the signal sent after the writes; stale and mixed buffers; the largest dly ≥ 0 still stale; the smallest gap of a stale buffer (202 to 230 cycles, the gap's floor: the read and an immediately successful try_wait):

| unit | reader | wait | rows firing (all; dly >= 0) | stale buffers | mixed buffers | latest dly >= 0 still stale | smallest stale gap |
|---|---|---|---|---|---|---|---|
| st | ld | def | 322/648; 108/432 | 41,194,835 of 95,904,000 | 7,402,969 | 1024 | 202 |
| st | ld | acq | 72/108; 18/54 | 10,490,168 of 15,984,000 | 2,465,688 | 0 | 225 |
| st | ld | rlx | 72/108; 18/54 | 10,491,234 of 15,984,000 | 2,465,301 | 0 | 227 |
| st | atom | def | 320/648; 107/432 | 40,164,740 of 95,904,000 | 8,033,798 | 1024 | 202 |
| st | atom | acq | 72/108; 18/54 | 10,402,023 of 15,984,000 | 2,428,456 | 0 | 225 |
| st | atom | rlx | 72/108; 18/54 | 10,401,958 of 15,984,000 | 2,429,055 | 0 | 227 |
| red | ld | def | 322/648; 108/432 | 41,424,370 of 95,904,000 | 6,930,945 | 1024 | 203 |
| red | ld | acq | 72/108; 18/54 | 10,481,604 of 15,984,000 | 1,851,839 | 0 | 228 |
| red | ld | rlx | 72/108; 18/54 | 10,487,661 of 15,984,000 | 1,852,173 | 0 | 230 |
| red | atom | def | 321/648; 107/432 | 40,343,267 of 95,904,000 | 7,692,887 | 1024 | 203 |
| red | atom | acq | 72/108; 18/54 | 10,367,270 of 15,984,000 | 2,088,932 | 0 | 228 |
| red | atom | rlx | 72/108; 18/54 | 10,368,689 of 15,984,000 | 2,089,536 | 0 | 230 |

```
edge run-st-red-13.3.txt shapes 108 cal fired before issue 108 after issue 36 not after, by flood {0: 36, 1: 36} by size {1: 24, 32: 24, 1024: 24}
edge run-st-red-12.9.txt shapes 108 cal fired before issue 108 after issue 36 not after, by flood {0: 36, 1: 36} by size {1: 24, 32: 24, 1024: 24}
edge run-st-red-13.0.txt shapes 108 cal fired before issue 108 after issue 36 not after, by flood {0: 36, 1: 36} by size {1: 24, 32: 24, 1024: 24}
edge run-st-red-13.1.txt shapes 108 cal fired before issue 108 after issue 36 not after, by flood {0: 36, 1: 36} by size {1: 24, 32: 24, 1024: 24}
edge run-st-red-13.2.txt shapes 108 cal fired before issue 108 after issue 36 not after, by flood {0: 36, 1: 36} by size {1: 24, 32: 24, 1024: 24}
edge run-st-red-jit.txt shapes 108 cal fired before issue 108 after issue 36 not after, by flood {0: 36, 1: 36} by size {1: 24, 32: 24, 1024: 24}
```

**Second pass** (`outputs/pass2/`, the current `st-red.cu`, after the record check, 00:54–00:58 EST): T1476's wait `hnt` (the kernels' `try_wait` with the suspend-time hint `10000000`; its calibrations at dly −256 and 0, as `acq`'s and `rlx`'s) at K = 2, and K = 16 (rank r < 8 writing to rank r ^ 15 = 15 − r, its mirror rank) with `def` and `hnt`, on the six builds (K = 8 and 4 on ptxas 13.3), each row with its calibrations in the same process.

Placement, per launch:

| cluster | pairs per launch | pairs whose SMs share `smid >> 1` | `smid` gap of a pair | rows |
|---|---|---|---|---|
| K=2 | 74 | 74 | 1-1 | 648 |
| K=4 (13.3) | 66 | 0 | 5-17 | 576 |
| K=8 (13.3) | 60 | 0 | 13-49 | 576 |
| K=16 | 56 | 0 | 15-107 | 3456 |

Question rows (stale buffers of all, three sizes, three floods; K = 2 and 16 over six builds, K = 8 and 4 over ptxas 13.3; no buffer held another value):

| unit | reader | K = 2 `hnt` | K = 16 `def` | K = 16 `hnt` | K = 8 `def` | K = 8 `hnt` | K = 4 `def` | K = 4 `hnt` |
|---|---|---|---|---|---|---|---|---|
| st | ld | 0 of 79,920,000 | 0 of 60,480,000 | 0 of 60,480,000 | 0 of 10,800,000 | 0 of 10,800,000 | 0 of 11,880,000 | 0 of 11,880,000 |
| st | atom | 0 of 79,920,000 | 0 of 60,480,000 | 0 of 60,480,000 | 0 of 10,800,000 | 0 of 10,800,000 | 0 of 11,880,000 | 0 of 11,880,000 |
| red | ld | 0 of 79,920,000 | 0 of 60,480,000 | 0 of 60,480,000 | 0 of 10,800,000 | 0 of 10,800,000 | 0 of 11,880,000 | 0 of 11,880,000 |
| red | atom | 0 of 79,920,000 | 0 of 60,480,000 | 0 of 60,480,000 | 0 of 10,800,000 | 0 of 10,800,000 | 0 of 11,880,000 | 0 of 11,880,000 |

Calibration rows, per cluster size, unit and wait over readers, sizes and floods:

| cluster | unit | wait | rows firing (all; dly >= 0) | stale buffers | mixed buffers | latest dly >= 0 still stale | smallest stale gap |
|---|---|---|---|---|---|---|---|
| K=2 | st | hnt | 144/216; 36/108 | 20,897,801 of 31,968,000 | 4,921,935 | 0 | 225 |
| K=2 | red | hnt | 144/216; 36/108 | 20,867,805 of 31,968,000 | 4,837,773 | 0 | 225 |
| K=4 (13.3) | st | def | 107/216; 35/144 | 9,683,565 of 28,512,000 | 2,036,552 | 1024 | 263 |
| K=4 (13.3) | st | hnt | 24/36; 6/18 | 2,672,749 of 4,752,000 | 571,054 | 0 | 263 |
| K=4 (13.3) | red | def | 106/216; 34/144 | 9,890,503 of 28,512,000 | 1,965,996 | 1024 | 264 |
| K=4 (13.3) | red | hnt | 24/36; 6/18 | 2,692,298 of 4,752,000 | 568,653 | 0 | 264 |
| K=8 (13.3) | st | def | 111/216; 39/144 | 9,484,857 of 25,920,000 | 1,936,772 | 2048 | 263 |
| K=8 (13.3) | st | hnt | 24/36; 6/18 | 2,544,088 of 4,320,000 | 553,440 | 0 | 263 |
| K=8 (13.3) | red | def | 112/216; 40/144 | 9,808,170 of 25,920,000 | 1,896,111 | 2048 | 264 |
| K=8 (13.3) | red | hnt | 24/36; 6/18 | 2,553,223 of 4,320,000 | 548,651 | 0 | 264 |
| K=16 | st | def | 633/1296; 204/864 | 50,372,043 of 145,152,000 | 11,703,886 | 1024 | 202 |
| K=16 | st | hnt | 144/216; 36/108 | 13,798,866 of 24,192,000 | 3,166,747 | 0 | 202 |
| K=16 | red | def | 636/1296; 204/864 | 51,371,626 of 145,152,000 | 10,970,201 | 1024 | 202 |
| K=16 | red | hnt | 144/216; 36/108 | 13,857,088 of 24,192,000 | 3,054,927 | 0 | 202 |

```
edge run-st-red-hnt-12.9.txt shapes 36 cal fired before issue 36 after issue 12 not after, by flood {0: 12, 1: 12} by size {1: 8, 32: 8, 1024: 8}
edge run-st-red-hnt-13.0.txt shapes 36 cal fired before issue 36 after issue 12 not after, by flood {0: 12, 1: 12} by size {1: 8, 32: 8, 1024: 8}
edge run-st-red-hnt-13.1.txt shapes 36 cal fired before issue 36 after issue 12 not after, by flood {0: 12, 1: 12} by size {1: 8, 32: 8, 1024: 8}
edge run-st-red-hnt-13.2.txt shapes 36 cal fired before issue 36 after issue 12 not after, by flood {0: 12, 1: 12} by size {1: 8, 32: 8, 1024: 8}
edge run-st-red-hnt-13.3.txt shapes 36 cal fired before issue 36 after issue 12 not after, by flood {0: 12, 1: 12} by size {1: 8, 32: 8, 1024: 8}
edge run-st-red-hnt-jit.txt shapes 36 cal fired before issue 36 after issue 12 not after, by flood {0: 12, 1: 12} by size {1: 8, 32: 8, 1024: 8}
edge run-st-red-k16-12.9.txt shapes 72 cal fired before issue 72 after issue 24 not after, by flood {0: 24, 1: 24} by size {1: 16, 32: 16, 1024: 16}
edge run-st-red-k16-13.0.txt shapes 72 cal fired before issue 72 after issue 24 not after, by flood {0: 24, 1: 24} by size {1: 16, 32: 16, 1024: 16}
edge run-st-red-k16-13.1.txt shapes 72 cal fired before issue 72 after issue 24 not after, by flood {0: 24, 1: 24} by size {1: 16, 32: 16, 1024: 16}
edge run-st-red-k16-13.2.txt shapes 72 cal fired before issue 72 after issue 24 not after, by flood {0: 24, 1: 24} by size {1: 16, 32: 16, 1024: 16}
edge run-st-red-k16-13.3.txt shapes 72 cal fired before issue 72 after issue 24 not after, by flood {0: 24, 1: 24} by size {1: 16, 32: 16, 1024: 16}
edge run-st-red-k16-jit.txt shapes 72 cal fired before issue 72 after issue 24 not after, by flood {0: 24, 1: 24} by size {1: 16, 32: 16, 1024: 16}
edge run-st-red-k4-13.3.txt shapes 72 cal fired before issue 72 after issue 24 not after, by flood {0: 24, 1: 24} by size {1: 16, 32: 16, 1024: 16}
edge run-st-red-k8-13.3.txt shapes 72 cal fired before issue 72 after issue 24 not after, by flood {0: 24, 1: 24} by size {1: 16, 32: 16, 1024: 16}
```

**Third pass** (`outputs/pass3/`, the current `st-red.cu`, 02:25–02:26 EST, entry `user-20261210-022455-…` on GPU 2, `bus run` backfill; the next row a later check proposed): wait `rx`, the `.relaxed.cta` try_wait loop alone, no `fence.acquire.cta`, which PTX lets order nothing after it (S:29944–29947); its calibrations, as `acq`'s, at dly −256 and 0 on the same relaxed loop. Both units, both readers, 1, 32 and 1,024 words, three floods, at K = 2 and 16 on the six builds. The current `st-red.cu` adds only this wait: its other 16 kernels per build compile byte-identically to the second pass's, offline and JIT, so the earlier passes stand for it. SASS (`outputs/pass3/audit.txt`, all 120 kernels; `sass-excerpts-pass3.txt`, the 24 `rx` ones): every `rx` kernel clean, the reader after the wait loop's exit with no memory or ordering instruction between, the window `rlx`'s but for one `NOP`: without the fence ptxas kept the same order, so this run tests the machine, not what ptxas may do with a relaxed wait elsewhere. Question rows: 0 stale of 561,600,000 buffers (K = 2: 79,920,000 per unit and reader; K = 16: 60,480,000; placement as the second pass's, 74 pairs on one `smid >> 1` at K = 2, none at K = 16, gaps 15 to 107). Calibrations as for the other waits: every flood-2 shape fired after the writes (12 of 36 shapes per run file), the flood-0 and flood-1 shapes only before them (`outputs/pass3/summary.txt`).

**SASS** (`sass-excerpts.txt`; `audit.py`). In each of the 72 kernels (12 per build, six builds) the question wait is one `SYNCS.PHASECHK.TRANS64.TRYWAIT` loop, and between its exit and the first unpredicated read (`LDS` or `ATOMS.ADD`) there is no ordering instruction (`MEMBAR`, `CCTL`, `FENCE`, `DEPBAR`, `ERRBAR`, `BAR`, `WARPSYNC`, `NANOSLEEP`, other `SYNCS`), no other memory access and no wait on a memory scoreboard. The three waits compile as in T1476 (`fence.acquire.cta` emits no instruction). Second pass (`sass-excerpts-pass2.txt`, `outputs/pass2/audit.txt`): 96 kernels (16 per build: two units, four waits, two readers), all clean, each wait's out-of-line loop holding only the wait, `YIELD` or the hint's `NANOSLEEP.SYNCS` and a plain phase probe, and branches, and rejoining before the reader; `hnt` compiles to T1476's hinted loop (TRYWAIT, then an out-of-line TRYWAIT, `NANOSLEEP.SYNCS`, `SYNCS.PHASECHK.TRANS64` loop).

**Caveats.**
- Without the cluster-network flood the calibration fired only with the signal sent before the writes: a relaxed remote arrive sent after them never overtook an `st.async` or `red.async` (none of the flood-0 and flood-1 shapes fired at dly ≥ 0, in any build). With flood 2 every shape's calibration fired after the writes (all 160 shapes of each size over both passes), with mixed buffers (a read inside the landing) in every 1,024-word shape and 94 of the 160 32-word shapes; a one-word buffer cannot be mixed, so at one word the calibration shows stale reads only. So for N = 1, 32 and 1,024 words without flood 2 the zeros are calibrated only against reads issued before the writes, which shows the reader reads memory, not that it would catch a late word; that it would is an inference from the flood-2 rows of the same program, whose calibrations fired at the edge.
- The calibration catches words not yet written, not a lag in the generic view after the write (as T1476).
- Placement as T1476: at K = 2 every pair on one `smid >> 1`, at K = 4, 8 and 16 none (smid gaps in the table). Second pass on GPU 1 through `bus run` backfill: entries `user-20261210-005200-…` (`hnt`, K = 16) and `…-005737-…` (K = 8 and 4, 00:57:4x, whose files carry no GPU log of their own) (`outputs/pass2/bus-*.txt`, `*gpu-*.txt`); its receiver reads its partner's `%smid` after the cluster barrier.
- B300 only, as T1476 (same GPUs and entries for the first pass). The H200: `ARCH=90a run.sh build OUT`, then `run.sh run OUT GPU 20000 2000 st-red sr darh la` and `run.sh run OUT GPU 20000 2000 st-red sr dh la 1,32,1024 0,1,2 -512,-256,-128,-64,0,64,128,256,512,1024,2048,4096 16`.

**Meaning.** On the B300 a `.cta`-scoped wait on a CTA's own barrier (default, the kernels' hinted default, `.acquire.cta`, relaxed with `fence.acquire.cta`, and relaxed alone as compiled here), the writing peer on the same TPC or across a 16-CTA cluster, ordered its later loads and `.cta` atomics behind every word a peer CTA's `st.async` or `red.async.relaxed.cluster` wrote and completed on that barrier, 1 to 1,024 words, in six builds, while reads behind a signal sent ahead of the writes saw old words, down to the read's own time under network contention. PTX gives `red.async`'s complete-tx `.release` at `.cluster` scope and `st.async`'s weak one no stated semantics; both behaved alike. This supports T1476's reading for both: the write and its complete-tx performed in the destination CTA.

**Files.** `outputs/run-st-red-{13.3,12.9,13.0,13.1,13.2,jit}.txt`, `outputs/summary.txt`, `outputs/audit.txt`; the second pass in `outputs/pass2/` (`run-st-red-{hnt,k16}-<build>.txt`, `run-st-red-k{8,4}-13.3.txt`, `summary.txt`, `audit.txt`, `build.txt`, `jitsass.txt`, `*gpu-*.txt`) and `sass-excerpts-pass2.txt`; the third pass in `outputs/pass3/` (`run-st-red-rx-<build>.txt`, `run-st-red-rx-k16-<build>.txt`, the same companions) and `sass-excerpts-pass3.txt`; builds and GPUs in T1476's `outputs/build.txt` and `outputs/gpu-*.txt`; `sass-excerpts.txt`, `sha256.txt`. Raw outputs in `<hw-outputs>/t1476/` with T1476's.
