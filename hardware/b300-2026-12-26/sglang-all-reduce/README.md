# B300 pair, SGLang two-shot multicast pull

We ran the programs on GPUs 3 and 4 (1 and 3 for source), shared, one process, 26 December 2026. The [outputs](outputs) name the devices and give the controls, samples and exit codes. The [source patch](../../../Lachesis/Kernels/AllReduceSglOneFence/host.md) targets eight ranks. The timings and fault test below are for two.

## What costs time

`timing.cu` uses two host threads and CUDA events around 16 stream calls, with no internal timing or host waits. It reports the longer device interval divided by 16. Each batch reuses the workspace and semaphore words. Inputs and outputs are distinct per call. Exact bf16 sums and final zero words are checked outside the interval, after calibrating with zero outputs and poisoned words. Three warmup rounds precede the samples. The starting variant rotates and direction alternates. The two-rank JIT kernels use 128 threads per 4 KiB of copy, and 32 blocks of 512 for the sum, the same grids as the eight-rank claim. See `kernels.py` for source specializations and for the explicitly labeled PTX substitutions. The eight-rank `today` and `source` outputs match the two proved kernels' texts.

For a price, use `python3 quiet.py outputs/run-me-{short,price,publish1,publish2}.txt` from this folder. Per size and run take each variant's interpolated p10 across all 301 rounds, require its median within 1 µs of p10, then retain a round only if **every** variant in it lies within ±2% of its own p10. This selects a fast subset on a shared machine. It cannot establish absence of other work. Below are medians [p10, p90] in µs, differences formed within each retained round. The spreads describe the retained rounds only.

| 513 rows, 8,404,992 bytes | Time | Difference from shipped |
|---|---:|---:|
| Shipped | 55.432 [55.204, 55.776] | |
| Today's edits | 65.014 [64.570, 65.486] | 9.556 [9.028, 10.112] |
| Ordinary sum, no alias fence, late PDL handoff | 59.892 [59.582, 60.280] | 4.448 [3.992, 4.812] |
| Ordinary throughout | 60.288 [59.964, 60.652] | 4.782 [4.410, 5.202] |

[Short](outputs/run-me-short.txt) kept 121 rounds at 513 and zero at 1,024. The latter's unfiltered medians were 242.0, 250.9, 247.0 and 247.8 under load. No price there. Ordinary saves 4.736 [4.228, 5.234] over today's edits, about half the cost. Ordinary sum alone saves 5.062 [4.464, 5.694] by trading the alias fence for the ordinary sum boundary. Its 0.374 [−0.048, 0.780] advantage over ordinary throughout leaves no compelling reason to keep the PDL handoff. The [full sweep](outputs/run-me-timing.txt) includes the forced 8 MiB boundary and 513, 600, 768 and 1,024 rows. Its repeated shipped control has paired median within 1 µs of zero at each size but spreads of tens to hundreds of microseconds. It suggests little cost for today's late trigger, without resolving that cost or the isolated proxy fence in quiet rounds.

[Price](outputs/run-me-price.txt) kept 97 rounds at 513. The first wait uses the second wait's +4 word starting at `weak`. The entry-only ablations of release and acquire are unsafe controls. Ptxas 13.3 emits `MEMBAR.ALL.SYS` ahead of the release reduction and `CCTL.IVALL` for acquire. The release is the expensive part.

| Within a round | Median [p10, p90] |
|---|---:|
| Coherent copy − shipped | −0.008 [−0.408, 0.350] |
| Ordinary starts with relaxed entry − coherent | 1.440 [1.103, 1.828] |
| Weak − preceding, just move entry to +4 | −0.008 [−0.352, 0.278] |
| Release alone − weak | 3.628 [3.342, 4.018] |
| Acquire alone − weak | 0.074 [−0.294, 0.364] |
| Both − weak | 3.664 [3.326, 3.973] |
| Ordinary − shipped | 5.066 [4.651, 5.398] |
| Acquire fence on entry success − ordinary | −0.080 [−0.399, 0.320] |
| Acquire fence on success at both waits − ordinary | −0.046 [−0.414, 0.368] |

The last two use a relaxed returning atom or successful relaxed load followed by a single acquiring fence per wait (S:7184–7186, 7196–7205). A reduction cannot head this pattern. Moving the acquire buys little. Two ranks read halves instead of eighths, about four times the loop trips per thread. Eight contributors, fanout to eight destinations, waiting for eight ranks, process mappings, graph replay and real application contention are all outside this measurement.

## Can the first release be shared?

**Yes. Serial cuts the overhead in half on this pair.** Both `./timing 0 1 301 asm publish` runs at 513 rows exited 0. The zeroed-output and poisoned-flag controls detected all 67,239,936 halves and 1,024 words on each rank. All six variants had zero errors and left zero counters. The [first run](outputs/run-me-publish1.txt) had no quiet rounds and a maximum median-to-p10 gap of 142.032 µs. The [second](outputs/run-me-publish2.txt) kept 136/301 rounds under the same cut above, maximum gap 0.698 µs.

| Variant | µs per call [p10, p90] | Paired µs over shipped [p10, p90] |
|---|---:|---:|
| Shipped | 55.462 [55.167, 55.755] | |
| Weak, deliberately missing order | 56.099 [55.938, 56.325] | 0.643 [0.344, 1.003] |
| Warp | 57.609 [57.438, 57.880] | 2.170 [1.824, 2.550] |
| Serial | 57.744 [57.586, 58.015] | 2.310 [1.984, 2.587] |
| Gate | 57.957 [57.748, 58.182] | 2.485 [2.116, 2.824] |
| Ordinary | 60.169 [59.920, 60.447] | 4.728 [4.290, 5.116] |

Serial saves 2.403 [2.060, 2.744] µs relative to ordinary, reducing the cost from about 9% to 4% of shipped. Warp had the lowest ordered median. Serial minus warp was 0.124 [−0.132, 0.387] and gate minus warp 0.291 [0.050, 0.626]. No ordered median was below +2 µs. This comparison changes both the number of threads fencing and the way arrivals are issued. Serial issues 64 increments at two ranks and 256 at eight. The two-rank measurement cannot rank those designs at eight.

### From the source patch

[First](outputs/run-me-source1.txt), [second](outputs/run-me-source2.txt) and [third](outputs/run-me-source3.txt) runs of `source` on shared GPUs 1 and 3 all exited 0 with correct data and counters. Both calibration checks fired on both ranks. The ordinary-start variants differ at entry. Ordinary issues a release per slot, serial uses hand-edited unrolled PTX and source uses the compiler's two loops after applying the source patch. The 8-rank build of that patch matches both kernels' texts byte for byte.

**No quiet source price.** The counts within 2% of every p10 were 109, 0 and 13 of 301, but the largest median minus p10 was 133.878, 120.230 and 48.900 µs, respectively. All fail the 1 µs rule. To diagnose code generation only, applying just the per-round cut to the first run gives medians of 54.548, 60.396, 58.122 and 58.370 µs in shipped, ordinary, serial and source order. The paired increases over shipped were 5.826, 3.600 and 3.814 µs. Source minus hand serial was +0.250 [−0.057, 0.471] µs, and source minus ordinary was −2.038 [−2.358, −1.750]. The roughly 2 µs saving over ordinary recurs. The overhead relative to shipped is open between the observations of +2.31 µs (quiet hand serial) and +3.81 µs (this subset). These observations give no bound on the source price.

### What one fence publishes

An ordinary boundary alone is local to the stream (S:7286–7287, 7295–7296). It is absent from the list of release patterns (S:7147–7169). It does not connect an ordinary start on another device. A cross-stream event record and matching wait could do so (S:7289–7293, `peer-event`), but here every rank would have to receive every peer's matching record before each sum. No such events or per-call exchange are in this host.

Every copy thread's stores precede its end. The end of **each** thread synchronizes with the copy kernel's end. The ordinary same-stream launch orders this end before the sum starts and hence before its elected thread starts (S:7286–7287, 7295–7296). API synchronization carries the unicast-to-multicast alias crossing (S:7313–7316). By transitivity (S:7204–7205, 7325–7341), all this rank's copy stores precede thread 0 of sum CTA 0's system release fence. Each rank needs its own such path. The fence's program-order requirement applies to the elected thread's subsequent flag writes. It does not require that thread to have executed the copy.

A release on block 0's word followed by relaxed writes on other words fails S:7153–7155. A release fence in block 0 followed by writes from sibling threads fails S:7157–7160 and 7219–7222. Sharing a predecessor supplies neither program order nor observation of that release. `release-first-only`, `fence-other-thread` and `copy-in-relaxed` have checked race witnesses. The following alternatives are PTX experiments in `kernels.py`, subject to the [same assumptions](../../../Lachesis/Kernels/AllReduceSglOneFence/host.md), outside the Lean claim.

* **Serial.** After the ordinary start, one thread in CTA 0 per rank executes one `fence.release.sys`, then all 32 × 8 `red.relaxed.sys.add` arrivals on the ordinary +4 words. For **each** word this is a release pattern (S:7157–7160, 7171–7172), observed through the same returning atom or poll (S:7249–7256, 7278–7280). The acquiring taker reaches its whole CTA through the barrier at `custom_all_reduce.cuh:374` (S:7273–7274). [fence-many](../../../Lachesis/Kernels/AllReduceSglOneFence/litmus/fence-many.litmus) tests the second word. [serial-take](../../../Lachesis/Kernels/AllReduceSglOneFence/litmus/serial-take.litmus) uses two copy CTAs, two counter writes by one sender and an acquiring take with a poll on deficit. Either stale payload would clear the result bit. Both searches returned clean and forbidden (evtchk 9905d66b). The first wait no longer depends on 32 separately issued fences. The price is 256 serialized issues per rank at eight ranks. **Warp** instead assigns counter i to lane i in block 0. Each lane fences then issues eight arrivals, one warp executing the fence. This is still 32 PTX releases.
* The take and exit are unchanged. At pass number k on a given word, counting from 1, at least 8k arrivals precede the observed balance. If a required kth contribution is missing, a later one is counted. Its publisher already passed wait k on its own corresponding block. A second publisher comes after the CTA barrier, and a later call's **single** publisher comes after all blocks of its preceding sum, including this one. Follow such earlier passes backwards in base causality. A cycle is impossible. For serial the induction must carry the sender's **fence** to the acquire. The relaxed increment supplies the observation edge. No block needs to finish before the elected sender can issue. Progress still uses fair scheduling of the 32 sum blocks.
* **Gate.** Keep exits on +4. One thread per rank fences once, then adds one on each destination's single +0 entry word. One lane of **each** of its 32 local blocks polls this word with `ld.acquire.sys` until unsigned value ≥ R (rank count). It then adds 1 relaxed, except CTA 0 adds −(R+31), before the CTA barrier. Initially only R arrivals can open it. The earliest acknowledgement in coherence order needs a qualifying load earlier in the same word’s sequential order (S:7421–7437, 7538–7542). It cannot justify itself or read a later acknowledgement. The RMW chain preserves observation of every publishing increment for later readers (S:7249–7256). If j of the 31 ordinary readers have acknowledged, the value is R+j before CTA 0 acknowledges, j−31 modulo 2³² afterwards. Every proper subset of acknowledgements therefore leaves it open and the last returns it to zero. An old observation cannot reopen a new call. All local acknowledgements precede the next local sum by the ordinary stream. All acknowledgements also precede the next **remote** announcements through the corresponding released exit of every block, the same count argument on +4, and ordinary starts. Coherence and causality (S:7406–7407, 7571–7577) therefore keep the old observations out and prevent a new announcement from being lost to reset. See `one-gate` for a two-reader projection. This needs a separate counter argument.

**Why serial.** At SGLang 6d3b39e41e, both candidates retain the ordinary launch edits and change the entry at `custom_all_reduce.cuh:373`. Serial needs a way to increment the private `m_release` with `red_add_relaxed_sys` after the fence, and a loop in the elected thread over destinations and block indices. The existing `put_relaxed` addresses the wrong word. Keep `take_acquire` on every local block and the full exit barrier (`communicator.cuh:89–121, 227–255`, `ptx.cuh:206–208, 227–229`). That is the smaller protocol change. Gate can reuse `put_relaxed` for the send but replaces the take with a shared unsigned threshold, 32 acknowledgements and a reset rule. Serial preserves the per-block counts and the argument for later arrivals. The proof of the serial version separates the sending thread from the slot it supplies. Gate and the hand-edited timing kernels lie outside the proof.

Ptxas 13.3 still emits a system barrier on the issuing path in all three (`nvdisasm asm/gate2.cubin`, likewise `serial2` and `warp2`). The fence must complete before the remote acquisition can let the first reduction proceed. Counting issuers alone cannot predict the latency of that path. The approximately 5 µs ordinary price is a measurement. PTX gives no latency lower bound.

## First wait

In the old outbox `sglang-allreduce/faults.cu`, lines 44–65, each of 4,096 copy CTAs triggers just before making eight words per lane. PDL permits an early sum only once all CTAs have triggered or ended, with no guarantee of overlap (S:28635–28639). Even with its wait removed the sum still meets the other rank. The tail stores have very little competition from the sum's first loads. The old delay is **after** the last sum load, before its store. It widens the opportunity for a premature copy out, leaving the copy-in tail untouched. The old run recorded zero wrong in 3,355,443,200 words with no-wait-sum at each delay. It gave no calibration of the first wait.

`faults.cu` puts the 64 copy blocks supplying the first 256 KiB of rank 1's slice at the end of rank 0's 16 MiB grid and delays their stores after triggering. The reader saves the first bf16 multicast reduction directly. Old is 0 + 2, fresh is 1 + 2. No sum store or copy out can mask it. After both streams finish, check both sampled backing regions and all flag words. Live moves the relaxed arrivals inside that delayed copy. No-wait-sum removes only rank 0's grid wait. Both are deliberately broken. In particular S:28651–28652 requires the wait for functional execution with a triggering prerequisite. Zero delay leaves the copy layout unchanged.

[Fault record](outputs/run-me-faults.txt), exit 0. Reversed read 524,288 of 524,288 old. At 50,000 and 500,000 clocks live fired in 365 and 392 of 400 rounds, no-wait-sum in 345 and 321. At zero delay no-wait-sum was silent. Shipped, edited and ordinary each had zero stale halves out of 52,428,800 at **each** delay, with no other values, bad backing or residual counters. This pair showed no first-wait failure on this sampled bf16 reduction path even where the matched missing wait was observable. The samples are correlated and this does not prove order, test all interleavings, cover the second handoff or measure eight ranks.

## Launch tests

The original [peers.cu](../ours/peers.cu) switches from peer allocations to addresses returned by `cudaGetSymbolAddress` at lines 326–333. GPU 1's priming kernel dereferences GPU 0's symbol, and the asynchronous error surfaces at the synchronization on line 151. Peer allocation access does not provide that symbol mapping. The revised [record](outputs/run-me-peers2.txt) shows the query from GPU 1 returning 1 (invalid value) and no device pointer. The copy runs multicast first, tests independent module instances via a device copy from the symbol to peer-readable storage, and attempts direct access only with a distinct reported mapping. The relay passed, the direct case is **skipped**.

With shared time slices an entire reader can miss the producer's flag-to-data gap. The original timed atom control was silent in the [first rerun](outputs/run-me-peers.txt), exit 2 (0 of 294,912 qualified reads). The revised calibration orders flag, actual RMW reader and payload by events. Atom and red each saw all 4,194,304 old in both placements, with final flags 2. The independent live gap still fired for 4,128,768 and 4,194,304 respectively. No scheduling overlap is inferred from the deterministic control. In the experiment, zero stale among 2,700,480 qualifying atom and 2,633,216 red samples does not give red acquire semantics (S:7199–7202). All multicast event rows were fresh, reverse rows all old, with no partial sum. Exit 0.
