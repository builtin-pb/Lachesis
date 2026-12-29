# SGLang’s eight-rank multicast pull, its ranks meeting once for all blocks

The [original host note](../AllReduceSgl/host.md) gives the call, allocations, shapes, data, exclusions, result interval and source lines for the common clauses. K denotes `custom_all_reduce.cuh` and B denotes `distributed/communicator.cuh` in SGLang 6d3b39e41e6f0407e2e9f22c54f6130bfe18b447. The claims concern the two texts here, [kernel.ptx](kernel.ptx) and [copy.ptx](copy.ptx), which [edits.patch](edits.patch) and [tu.cu](tu.cu) give byte for byte. In a copy of SGLang’s tree at that commit, with TVM FFI v0.1.11 at `$F` and nvcc 13.3.73:

```
patch -p1 < edits.patch
J=python/sglang/kernels/jit
nvcc -ptx -Xcompiler -fPIC -gencode=arch=compute_103a,code=sm_103a -DSGL_CUDA_ARCH=1030 -std=c++20 -O3 --expt-relaxed-constexpr -I$F/include -I$F/3rdparty/dlpack/include -I$J/include -I$J/csrc tu.cu -o out.ptx
```

Then comments and blank lines are dropped, and each of the two entries stands behind the file’s first lines.

The contract admits the same data and sequences as the original's, including changes of size and reuse of tensors. The sample still runs three eager decode steps. We give up early starts. `Launch.ordinary` makes `inFlight` empty and `order` puts exactly the earlier launches on that rank among the prerequisites. A run with an early start is outside this contract, and with one this text is not safe: its entry has no `fence.proxy.alias` and its last wait hands nothing to a dependent.

## Source changes

* **For PTX ordering**, K:534 and K:569 disable the early launch attribute on multicast copies and the multicast two-shot sum. The grid dependency instructions can stay. No early dependent is designated (S:28632–28639). K:373 and K:391 select the new meetings, `open` and `close` in B, only for the two-shot multicast implementation; `std::is_same_v` tells it, by the header added at K:46.
  * `open`: in CTA 0, thread q adds one with release to rank q’s word at +4 of its first semaphore, for each rank q but its own. In every CTA the thread whose number is the rank polls its own rank’s word with acquire until it is 7 or more. The shipped arrivals here are relaxed.
  * `close`: that thread of every CTA adds one with release, at GPU scope, to its rank’s second semaphore, at +132. CTA 0’s polls that word until all 32 have come and takes 32 away. It then executes one system release fence, adds one to every rank’s first word, polls its own until it is 15 or more, and takes 15 away.
* **For speed**, K:378’s loop issues four loads before their four stores while four trips remain, then two and two, then one and one. Which thread takes which vector is as shipped. The meetings above are for speed too: a rank sends 7 arrivals and 8 instead of 256 and 256.
* **For PTX coverage**, K:395 drops the source's `__restrict__` in the kernel used by both copies. With it, nvcc 13.3 emits `ld.global.nc`, outside PTX’s memory consistency model (S:6801–6803, 18104–18107). Without it, the load is coherent. The signature is shared with other copy specializations outside the claim. There is **no edit solely for the model** here. D-NC would let ordinary launch boundaries order the non-coherent load too.

## What the edits cost

**Time.** This kernel's own time, not a served model's, on two B300s with nothing else running, against the library's build: the mean of 3 to 5 processes, with the least and the greatest.

| Load | As shipped, µs | The edits alone | The whole text |
|---|---:|---:|---:|
| 8.4 MB | 55.3 | +5.1 % (+5.0 to +5.1) | −23.1 % (−23.2 to −23.1) |
| 16.8 MB | 94.0 | +2.4 % (+2.3 to +2.9) | −29.3 % (−29.5 to −28.9) |
| 2.1 MB | 25.9 | +10.5 % (+10.4 to +10.5) | −6.5 % (−6.6 to −6.4) |

Most of the difference comes from the order of the loop's loads and stores, which is for speed; the edits' own cost is against the shipped kernels with that loop alone. These are times of two GPUs: with a quarter of the bytes each thread has the work that it has where eight GPUs share the sum. On eight, three of them shared with other people's jobs, the loop gained nothing, and the whole text took 1 to 4 % longer than the shipped one at 8.4 and 16.8 MB.

## Why the ordering suffices

S gives lines of `reference/ptx-isa-9.4.txt`, L of `kernel.ptx`. A kernel's threads end before the task ends. Its completion synchronizes with the next task in the same stream and the start reaches all that kernel's threads (S:7286–7287, 7295–7296). These API synchronizations carry ordering across proxies (S:7313–7316). Program order and synchronization compose (S:7325–7341). Each path between a unicast workspace access and a peer's multicast alias below has such a boundary. No separate alias instruction or special effect of `griddepcontrol.wait` is needed.

* **Copies in, before every rank’s rounds.** All stores of a rank’s copy precede its sum by the ordinary start. Threads of its CTA 0 release them to the peers (L42), and every CTA of a peer acquires for itself (L51), directly or through later additions to the word (S:7147–7151, 7174–7178, 7249–7256, 7278–7280). The CTA barrier (L55) passes that to all lanes (S:7273–7274).
* **Rounds, before the copy out and the next copy in.** The CTA barrier (L115) puts a block’s loads and stores before its release on the rank’s own word (L119). CTA 0’s thread acquires all 32 (L123), and its fence (L128) heads a release pattern with each of its eight relaxed additions (L132–153, S:7157–7160). Every rank’s same thread acquires them (L156), and the ordinary end and start carry them on.
* **Within a round**, each thread loads its 16 bytes before it stores them. No other thread of any rank touches them in that call, so the order among the trips of a group does not matter.
* **The counts name no senders.** In call j, counted from 0, the first wait needs 15j + 7 arrivals so far and the last 15j + 15, since a rank takes 15 away only after it has seen them. An arrival of a rank that is ahead may be among them in place of a slow rank’s. `Hist.heard` follows such arrivals back to the waits their senders passed, excluding cyclic justifications. `Hist.before_rounds` and `Hist.after_rounds` compose the two paths. The word at +132 is one GPU’s, and `Hist.joined` finds all 32 blocks behind its wait. `Stall` rules out a hang under the scheduling premise below.

The system-scope argument by the letter uses a single program, mutually operations and the same generic address for each semaphore (S:7038–7040, 7049–7053, 7099–7108). The proof, like the original, also admits different process mappings under D-VA. Neither the ordinary start nor an alias fence on the data establishes that assumption about flag atomics. Tensors must still be 32-byte aligned, though the host checks only 16.

The proof uses the same D-FAIR premise as before. This text gives it a particular job: if other CTAs occupy all available capacity spinning on the first wait while CTA 0 cannot start, no one on that rank will send, and CTA 0 waits for all the rank’s blocks at the end. The model assumes simultaneous residency, eventual execution of enabled steps and eventual visibility to waiters. PTX provides no such general guarantee across CTAs (S:1762–1766). The 32 sum blocks fit on a B300. A copy can have more blocks than fit, but none waits for another.

## Small checks

Run `.lake/build/bin/evtchk Kernels/AllReduceSglOneFence/litmus/*.litmus` from Lachesis. These reduce a path to one word, using a second backing for the multicast address. The launch tests deliberately leave the trigger early. Each positive test searches for a stale outcome and for a race. A clean search is evidence only. The proofs are `claim`, `results` and `real_is`.

| Pair or question | Litmus stems |
|---|---|
| Prior output to next input on one stream | `output-reused` |
| Hypothetical cross-device event edge to peer read | `peer-event` |
| Copy store to peer read and overwrite | `copy-in-to-load`, `copy-in-to-store` |
| Peer store to output read | `store-to-copy-out` |
| Peer read and store to next copy's overwrite | `load-to-next-copy`, `store-to-next-copy` |
| Arrival through a faster rank | `stand-in` |
| Missing release or missing acquire, both checked races | `copy-in-relaxed`, `copy-in-no-acquire` |
| One fence for several arrivals, and two checked wrong variants | `fence-many`, `release-first-only`, `fence-other-thread` |
| One first word for two CTAs | `one-gate` |
| An earlier form of the edits | `serial-take`, `acquire-take`, `acquire-exit` |

The [hardware record](../../../hardware/b300-2026-12-26/sglang-all-reduce/README.md) of an earlier form separates the costs of its orderings.
