# SGLang’s eight-rank multicast pull with one publisher per rank

The [original host note](../AllReduceSgl/host.md) gives the call, allocations, shapes, data, exclusions, result interval and source lines for the common clauses. K denotes `custom_all_reduce.cuh` and B denotes `distributed/communicator.cuh` in SGLang 6d3b39e41e6f0407e2e9f22c54f6130bfe18b447. The [generator](../../../hardware/b300-2026-12-26/sglang-all-reduce/kernels.py) applies [edits.patch](edits.patch) to copies, then uses nvcc 13.3, sm_103a and [tu.cu](tu.cu). It checks the two eight-rank PTX entries against this folder after removing comments and blank lines. The claims concern those texts.

The contract admits the same data and sequences as the original's, including changes of size and reuse of tensors. The sample still runs three eager decode steps. We give up early starts. `Launch.ordinary` makes `inFlight` empty and `order` puts exactly the earlier launches on that rank among the prerequisites. A run with an early start is outside this contract.

## Source changes

* **For PTX ordering**, K:534 and K:569 disable the early launch attribute on multicast copies and the multicast two-shot sum. The grid dependency instructions can stay. No early dependent is designated (S:28632–28639). K:373 selects the new barrier only for the two-shot multicast implementation. K:46 supplies the type test. The entry barrier in B:244 elects CTA 0 thread 0, executes one system release fence and sends one relaxed system increment to each destination's counter for each block. B:103 exposes that increment on `m_release` (+4). The existing `put_relaxed` addresses a different word. Every block's rank lane takes eight with acquire and polls with acquire if needed. The exit barrier stays as shipped.
* **For cost**, the two unroll directives keep the nested loops compact. They add no ordering. Using the existing grid dimension preserves the source's block selection. The proved sum uses 32 blocks of 512.
* **For PTX coverage**, K:395 drops the source's `__restrict__` in the kernel used by both copies. With it, nvcc 13.3 emits `ld.global.nc`, outside PTX’s memory consistency model (S:6801–6803, 18104–18107). Without it, the load is coherent. The signature is shared with other copy specializations outside the claim. There is **no edit solely for the model** here. D-NC would let ordinary launch boundaries order the non-coherent load too. The original early-start proof needs a coherent load even under D-NC because an in-kernel wait cannot order that load.

## Price and limits

At 513 rows (8,404,992 bytes), the [quiet comparison](../../../hardware/b300-2026-12-26/sglang-all-reduce/README.md#can-the-first-release-be-shared) put hand-edited serial at **+2.31 µs per call (4%)** above shipped’s 55.46 µs. Ordinary per-block release cost +4.73 µs. The first run gave no quiet price. In the second, 136 of 301 rounds had every variant within 2% of its own p10 and each variant’s overall median was within 1 µs of its p10. These are medians of paired differences over alternating batches of 16 calls on two shared B300s, GPUs 3 and 4, in one process.

The [recompiled loop](../../../hardware/b300-2026-12-26/sglang-all-reduce/README.md#from-the-source-patch) had no qualifying run on GPUs 1 and 3. In the first run’s 109 rounds meeting only the per-round cut, source was +3.81 µs over shipped, +0.25 µs over hand serial and −2.04 µs relative to ordinary. The price against shipped stays open between these observations of 2.3 and 3.8 µs. Neither is a bound. There is no quiet price at 1,024 rows or at eight ranks. One publisher issues 64 increments at two ranks, 256 at eight. Rank skew, topology, scheduling and any benefit forgone from overlap can all change the result.

## Why the ordering suffices

The line numbers are in `reference/ptx-isa-9.4.txt`. A kernel's threads end before the task ends. Its completion synchronizes with the next task in the same stream and the start reaches all that kernel's threads (S:7286–7287, 7295–7296). These API synchronizations carry ordering across proxies (S:7313–7316). Program order and synchronization compose (S:7325–7341). Each path between a unicast workspace access and a peer's multicast alias below has such a boundary. No separate alias instruction or special effect of `griddepcontrol.wait` is needed.

* All stores by all CTAs of the preceding copy precede the elected sum thread’s `fence.release.sys` on its rank. Every subsequent `red.relaxed.sys` by that thread forms a release pattern with that same fence (S:7157–7160). The fence heads each pattern, even for a word used by a different block. Either the returning `atom.acquire.sys` took enough, or an `ld.acquire.sys` saw the deficit cleared. These can observe through intervening atomic operations on that word (S:7147–7151, 7174–7178, 7199–7205, 7249–7256, 7278–7280). The CTA barrier passes the result to all lanes (S:7273–7274). Thus the copy precedes both the peer load and the peer store.
* After the last iteration the CTA barrier puts all the block's loads and stores before its releases. The second taker hears all peers. Now the ordinary end and start carry those effects to the copy out and through it to the next copy in. The instruction to launch dependents can stay in its old position.
* The two waits share the same word per destination and block. A nonnegative count alone does not identify eight senders. `Hist.heard` follows later arrivals back to the waits their senders passed, excluding cyclic justifications. `Hist.before_rounds` and `Hist.after_rounds` compose the two paths. `Stall` rules out a hang under the same scheduling premise.

The system-scope argument by the letter uses a single program, mutually operations and the same generic address for each semaphore (S:7038–7040, 7049–7053, 7099–7108). The proof, like the original, also admits different process mappings under D-VA. Neither the ordinary start nor an alias fence on the data establishes that assumption about flag atomics. Tensors must still be 32-byte aligned, though the host checks only 16.

The proof uses the same D-FAIR premise as before. Serial gives it a particular job. If other CTAs occupy all available capacity spinning on the first wait while CTA 0 cannot start, no one on that rank will send. The model assumes simultaneous residency, eventual execution of enabled steps and eventual visibility to waiters. PTX provides no such general guarantee across CTAs (S:1762–1766). The 32 sum blocks fit on a B300. A copy can have more blocks than fit, but none waits for another.

## Small checks

Run `.lake/build/bin/evtchk Kernels/AllReduceSglOneFence/litmus/*.litmus` from Lachesis. These reduce a path to one word, using a second backing for the multicast address. The launch tests deliberately leave the trigger early. Each positive test searches for a stale outcome and for a race. A clean search is evidence only. The proofs are `claim`, `results` and `real_is`. Four of the 17 tests show a race, each `checked`; so do five of the eight in `Kernels/AllReduceSgl/litmus/{first-barrier-*,copy-out-*,next-copy-in-*}.litmus`.

| Pair or question | Litmus stems |
|---|---|
| Prior output to next input on one stream | `output-reused` |
| Hypothetical cross-device event edge to peer read | `peer-event` |
| Copy store to peer read and overwrite | `copy-in-to-load`, `copy-in-to-store` |
| Peer store to output read | `store-to-copy-out` |
| Peer read and store to next copy's overwrite | `load-to-next-copy`, `store-to-next-copy` |
| Arrival through a faster rank | `stand-in` |
| Missing release or missing acquire, both checked races | `copy-in-relaxed`, `copy-in-no-acquire` |
| One acquire fence after a relaxed take or poll | `acquire-take`, `acquire-exit` |
| One publisher and its two checked wrong variants | `fence-many`, `serial-take`, `release-first-only`, `fence-other-thread` |
| One first word for two CTAs | `one-gate` |

The [hardware record](../../../hardware/b300-2026-12-26/sglang-all-reduce/README.md) separates the measured costs and discusses the last three experiments. The proof covers the source-built serial texts. The last rows also test alternatives and the counterexamples to weaker patterns.
