# Decoding, running and proving the backward pass

See [host.md](host.md) for the revision, selector, ABI and raw hashes, [algorithm.md](algorithm.md) for the gradient and bounds, and [ordering.md](ordering.md) for the storage, waits and edit sites. The execution failures and original counts refer to the unedited sm_103a captures. The assumptions and edit descriptions refer to the four texts proved here. B before a line number denotes the original main PTX.

## Decode versus execution

To check the versions in this directory from Lachesis, run

```sh
.lake/build/bin/evtchk Kernels/FA4Backward/*.ptx Kernels/FA4Backward/*.litmus
```

All four B300 originals decode. The unmarked floating-point counts on pre, kernel, postq and postkv are 33, 0, 64, 64. The main text has 47 guarded and 52 unconditional bra.uni sites. No new syntax is required. An accepted text need not execute. At B=1, H=8, M=N=8192, zero input bytes, cluster 0 on the single-block kernels and cluster 31 on the paired one, the original pre and both converters reach DONE. The converters here run in isolation. A walk of the original kernel reaches

```text
WRONG: 0 of 1024 threads ended, 30225 lines executed, 15417 ms
BAD line 116: mbarrier.init.shared.b64  [%r163], %r97
    CTA 62 thread 155: mbarrier.init over an object
```

The guard at 113 tests the warp. All 32 lanes in warp 4 execute 116 on the one word at shared offset 344, even before considering 117 and 119. S:28749–50,28875–76 forbid it. [init.litmus](init.litmus) gives the checked two-lane witness. The role branches also split the last warpgroup over four register-decrease instructions with unequal counts (S:46453–57). The checked [different-count witness](../../../litmus/collectives/setmaxnreg-warpgroup-role-local-sites-different-counts.litmus) and [one-site control](../../../litmus/collectives/setmaxnreg-warpgroup-one-site-before-role-dispatch.litmus) isolate this rule. Neither defect requires unusual data or depends on a late tile. These are violations in shipped PTX, with no inference about damage after assembly.

There is also a late lifetime risk. Original line 2088 (W:3556) commits asynchronously to offset 328 in both ranks. Its only parity check is an initial empty check. The closing exchange can finish before this commit reaches the peer (S:1666–69). For the ordinary call each pair runs the tail, so there is no shape guard to exclude the sequence. The edit removes this commit. Offset 328 now carries a local report of the last fills, heard before spilling dV. The [table](ordering.md#every-signal-and-its-consumer) gives the remaining peer signals and waits.

## One run in the model

On December 27 one cluster of the present main text was walked by the step rules of [Tools/Walk.lean](../../Tools/Walk.lean) until every compute lane had passed the wait on +104 (3298) in its second turn. That is the first turn in which the wait needs the two returns of the turn before.

* **Launch.** Fields as in `Call.Main` of [Contract.lean](Contract.lean), with one batch, one key head, 64 queries and 256 keys, so two query tiles and a grid of 2 × 2 × 1. `checkAdmits` accepts it. Both blocks ran, 1,024 threads, and nothing was supplied by hand.
* **Simplified.** Every input byte is zero, since products of other numbers take the model twenty times as long. No number here steers a branch or an address.
* **What it showed.** After 102 s all 512 compute lanes had passed the first turn's wait. At 173 s lanes stood at the second turn's wait with one of its two returns in. At 174 s the phase had changed in both blocks and all 512 were past. No line up to there had no step, failed or was undefined.
* **What it does not show.** It is one schedule, stopped there and not at the end, and judges no race. The lines after the second pass, among them the last dQ and the reductions, were not reached by all threads. No full run of two tiles has finished: `evtrun` on the same launch had printed no verdict after 17 minutes.

`evtrun` prints only when it ends, so the walk used a small driver around `World.start` and `World.walk`. Pre and both converters, one block each on the same call, ran to `DONE` with `evtrun`.

## Reductions are present

All twelve sites in the kernel use `cp.reduce.async.bulk.global.shared::cta.bulk_group.add.f32`. Neither a tensor reduction nor a generic atom instruction is needed. The decoder uses `cpReduce` (Front/Async.lean:245–265) and `atomOp` (Front/Memory.lean:237–247). Execution uses the `.cpReduce` case of `Instr.step` (Model/Step.lean:1054–1062) and `AtomOp.apply` (Model/Event.lean:264–265). For a transfer of n bytes it creates a weak read and n/4 system-scope relaxed atomic updates, preserving subnormals and rounding once per addition (S:21499–21503,21600–09). A read wait is for the shared source. The converter sees the global result after the launch ends. This avoids relying on the disputed completion at a bulk wait (D-RC). See D-FL for the NaN limitation. No reduction extension or ordering assumption on the caller is needed.

## Model assumptions at the instructions

The [model surface](../../SURFACE.md) describes these departures and their evidence. Line numbers in this list are in the edited `kernel.ptx`.

* **D15** supplies the MMA-Sim BF16 product and accumulation rule in `Mma.arith` for the 80 static paired product instructions at 949–1927.
* **D-BW** models the full-mask warp barriers at 2288, 3381, 3564, 3640 and 3757 as release and acquire within the warp. In particular the elected senders at 2296, 3389 and 3765 report all lanes' Tensor Memory accesses through the surrounding tensor fences. These are relaxed arrivals.
* **D-C1** keeps a single atomic history for each barrier object. On lines 318, 422, 526, 592, 628, 701 and 790 each loader arms its own tensor word with the default CTA release and the local byte count (S:29489–29501). The even word also receives one remote cluster vote. The statistic arms at 390, 505, 665 and 746 and their copies are local. The peer arm at 3435 is an explicit relaxed cluster arrive-expect for 16,384 bytes. The copy at 3444 supplies the bytes and signals completion. The local arrival at 3434 counts separately. [Port.protect](Main/PortProtect.lean) and **D-OBJ** use the history through intervening updates, including across scopes. Observation still needs morally strong endpoints. The rule gives no atomicity to the data being transferred.
* **D-FP** admits the initial empty test, for instance parity 1 at 380 on the newly initialized statistic return at offset 40. **D-TIME** orders a blocking relaxed read before a later arrival that also reads the object, and before an issue with a child event. See `Enables` and [Checked.heard](Main/PulseSeries.lean). The [phase induction](Ring/Induction.lean) uses that precedence, with acquisition required separately for synchronization.
* **D-ULP** allows up to two adjacent FP32 steps from the correctly rounded exponential at the 64 `ex2.approx.ftz.f32` sites at 2617–2896 (`Model/Approx.lean`, `Err`).
* **D-PLACE** locates both an async shared access and its paired MMA access at the block owning the bytes. The two async proxies agree there. The restricted release at 226 and those at 2001, 2015, 2062, 2076 and 2094 carry only accesses to the sender’s own shared memory (S:27046–54). The read of the other block’s outbound half takes the full release at 233. [Handoff.lean](Handoff.lean) keeps the specific payload access in this argument.

## Paired operands

For dK and dV, A is in Tensor Memory. Each of the two blocks supplies 128 of the 256 rows. [PairedLayout.reads](Main/Operands.lean) applies the Kit’s [lanes_all](../../Proofs/Kit/Matrix/Operands.lean) to that local panel. Each block reads all 128 lanes, eight packed cells per lane. The 64-row placement for a single block never applies here. The 128-row paired dQ product splits D between two halves of the lanes and takes A from shared memory.

The body and tail transpose a shared A (S:42516–34,42588–92,42970–80,43050–56). The [B300 record](../../../hardware/b300-2026-12-27/paired-transposed-a/README.md) covers both issuers, both homogeneous input formats, all supported N, both B orientations and all relative swizzles. Each of three runs checked 427,819,008 results. `Mma.ok` admits this unscaled paired form for kind f16 at M=128. [Descriptor.lean](Descriptor.lean) checks `dq_accepted` and retains the M=256 refusal as a control. The layout probe also passed at M=256.

For dQ both descriptors have 128-byte swizzle, base zero, leading zero, stride 1024 and 1024-byte aligned starts. There are 16 slices starting at offsets 181248 and 148480 with step 2048. The first descriptors in the walk have low fields 0x2c80 and 0x2480. Multiplying by 16 and subtracting sharedBase = 1024 (Front/Decode.lean:181,226) recovers those offsets. Edited lines 888–893 form the starts. Descriptor addressing, reads and placement are unchanged.

## Cost of the text edits

* Pre and both converters name the default round-to-nearest (.rn) on each otherwise unmarked addition and multiply. This fixes D-UNF without adding an operation. Pre's line 480 now tests the thread against 128. The existing branch now keeps thread 128 and above from storing into the next tile. See [the duplicate row](algorithm.md) and S:7116–25.
* Warp 0 elects one lane to initialize all 26 words, followed by one publication fence and cluster meeting at 167–69. This prevents repeated initialization and retires unused words. Use one register decrease before dispatch (S:46453–57), the unaligned spelling of 36 named barriers in split paths (S:26734–37), ordinary conditional branches on 60 polling exits (D-UNI) and omit 16 dead moves of unset registers (D82).
* The loaders now check their own previous fills as well as the multicast read returns. All 17 tensor loads drop `.cta_group::2` and signal in their own block. The odd issuer reports local fills to rank 0. The [two tests](ordering.md#every-signal-and-its-consumer) let the loader order each refill after the previous write and the last reader. The odd block’s restricted release covers its own shared writes. No GPU-wide release by the MMA lane is needed for refills. Inside the cluster, use cluster scope wherever two ranks communicate. Tensor fences bracket operations separated by a rendezvous (S:41255–65, D-ORD). The per-lane read waits and before-fences precede reuse. Only the tensor handoffs use relaxed returning polls.
* In the shipped text each reader or writer crosses proxies before barrier 3 (B2929, B3406). Here the fence follows the meeting. The loader crosses at 660 and 741 after hearing the statistic readers and before electing a lane to refill. For dS, thread 256 alone crosses at 3433 after barrier 3 at 3418, before its local release and outgoing copy. This uses the model’s reading that the fence composes with synchronization by other threads (S:27092–96). Separate the two dS reuse credits. One returns the peer copy source, the other the local dQ operand. Compute waits for both at 3298, after its two tensor stores and just before it first writes shared memory, and crosses proxies at 3303. The tensor work of a turn thus no longer waits for the shared bytes of the turn before ([why](ordering.md#shared-bytes-and-their-owners)). Drop credits with no later consumer, so each remote signal has a live recipient (S:1666–69). The tail’s score commit at B1808 has no further reader. On +128 and +136 the issuer only tests the initial empty phase (B1815, B1833). Neither late signal (B3552, B3636) has a consumer. The edit removes all three signals and both tests. Keep the full closing exchange on 296 for the peer's reset of the allocation byte.
* Count the 128 participants in each dV and dK rendezvous once. Four extra arrivals by an issuing warp could have it arrive twice before reset (S:26746–49). Read waits and proxy crossings protect the strips before overwrite. The final dK read drains at 3635. Each dQ strip has its own read wait and proxy fence. The stream orders the global updates (S:23033–50,7284–96). No extra launch, global allocation or synchronization between clusters is required.

[host.md](host.md#which-build) gives what the edits cost. The order of reductions is free. The [earlier comparison and soak](../../../hardware/b300-2026-12-27/paired-transposed-a/README.md#five-launch-backward-pass) identify the other texts used for numerical sampling and addition-order replay.

## Checking Lean

From Lachesis, the two build targets are `Kernels.FA4Backward.Claim` and `Kernels.FA4Backward.Examples`.

[Text.lean](Text.lean) reads all four PTX files and checks their dependent decodes. The Texts library tracks that dependency. [Claim.lean](Claim.lean) proves `real_is` for the sample, `claim` for safety and realizability across the contract, and `results` for every valid gradient word in every completed admitted execution. Each prints only `propext`, `Classical.choice` and `Quot.sound`. [Examples.lean](Examples.lean) checks the arithmetic witnesses for cancellation and overflow separately.

### How to follow one word

* [Bulk.lean](Bulk.lean) keeps the transfer size symbolic. `Bulk.events` relates the single source read to a family of updates. `Bulk.add_value` identifies the addend at a four-byte slice of that read. The proof works for 16 KiB without constructing a distinct proof for each of 4096 words.
* [Delivered.lean](Main/Delivered.lean) selects each producer. [Covers.lean](Covers.lean) classifies every possible writer. [Contribution.lean](Contribution.lean) combines these directions. [Collect.lean](Collect.lean) derives a permutation from coherence on this word. Atomicity forces every byte read by an update to come from the preceding update or the initial zero. [Sum.lean](Sum.lean) distinguishes the clearing store for dQ from host zeros for dK and dV. Adjacent words can have different permutations.
* [Main/Verified.lean](Main/Verified.lean) uses the same instruction positions for shared memory safety and value delivery. [ExchangeTimeline.lean](Main/ExchangeTimeline.lean) separates the local spill, the outgoing copy and the incoming peer write. [ForwardProgress.lean](Main/ForwardProgress.lean) rules out a stalled wait by proving all required arrivals on synchronized prefixes. [StreamSafe.lean](StreamSafe.lean) brings these arguments through the launch dependencies.
* `Main.accounted` proves [Accounted](Accounting.lean), including confinement on prefixes, exact accumulation on completion and the bound for every order. [Stable.lean](Stable.lean) uses a sum of absolute values to control overflow even during cancellation. [Numbers.lean](Numbers.lean) obtains the needed range and error estimates under the individual word's `Moderate` condition. [Results.lean](Results.lean) exposes only the final word and the caller's error guarantee.

## Measurements

`git apply --check` succeeds on the four raw files. evtchk reports DECODED for all four edited texts. The only warning is the 66 unconditional bra.uni sites. It reports `bad [race, invalid]` checked for [init.litmus](init.litmus) and `bad [race]` checked for [lse.litmus](lse.litmus). The latter compares tile 0 thread 128 with tile 1 thread 0. It uses the latitude in PTX to choose different NaNs after the multiply. No claim of different NaN payloads observed on hardware.

With CUDA 13.4.59 `ptxas -v -arch=sm_103a`, all eight PTX 9.4 files assemble with zero spills and no stack frame. Before and after, register counts are 74, 128, 89, 87 for pre, kernel, postq, postkv and barrier counts are 0, 16, 9, 1. Each converter binary is identical to its original. The respective .text sizes of pre and kernel from `readelf -SW` change from 0x2100 to 0x2080 and from 0xcb80 to 0xd280.
