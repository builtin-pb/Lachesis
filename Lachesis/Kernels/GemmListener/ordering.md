# Who may touch a place, and when

Every shared place of a cluster is used again and again, and nearly all arrivals are relaxed. This page says for each place what puts one use before the next. A bare number is a line of [kernel.ptx](kernel.ptx), `S:` a line of PTX's text; names such as D-CR are readings of ours, collected for this kernel in [model.md](model.md). The proof follows the same steps; the last section says where.

A cluster is four blocks of ranks 0 to 3. Ranks 0 and 1 are a pair, and 2 and 3: the even one leads, and its warp 0 multiplies for both. In each block warp 2 loads, warps 4 to 7 store; warp 1 of rank 0 asks for the squares; in the odd blocks one lane of warp 3, elected once at the opening (2435-2441), listens. The other lanes of warp 3 leave at once.

## The stages

Eight stages of 24,576 bytes a block hold the operands in turn. The `g`-th filling of the launch, counted over all squares without a break, goes to stage `g % 8`. Rank `r` holds the rows of its pair's half in two pieces, one loaded by rank `r % 2` and one by `r % 2 + 2`, and its own columns. So ranks 0 and 2 fill each other's memory, and 1 and 3 theirs. Each stage has two barriers in each block:

| Barrier | Phase ends after | Who waits |
|---|---|---|
| full, at `8 s` | the loader's arrive and 24,576 bytes landed here; in an even block also the word of the listener next to it (2478) | even: the multiplying warp (1270, 1279); odd: the listener (2470) |
| free, at `64 + 8 s` | the commits of both pairs (1426); in an odd block also the words of the listeners of ranks 1 and 3 (2486, 2495) | the loading warp (616, 693, and once more for each stage at the end, 875-987) |

**A landing before the next copy into the same bytes.** A copy's signal orders that copy alone, and only for who hears it, so somebody must hear each landing in its own block and tell both blocks that write there.

- *In an odd block* the listener's wait acquires at the scope of its block (2470), then it runs `fence.release.sync_restrict::shared::cta.cluster` (2475), then arrives at the free barriers of ranks 1 and 3, the two that write here.
- *In an even block* the multiplying warp does the same with what it does anyway. It waits twice for the same phase: first relaxed at cluster scope, with an acquire fence for shared memory behind (1270, 1275), which takes in the listener's word; then acquiring at the scope of its block (1279), which takes in its own block's landings. The same release fence follows (1284), then the products and the commit (1426), which arrives at all four free barriers. A release fence before an asynchronous operation of its thread that writes strongly heads a release pattern (S:7162-7165), so who hears the commit has heard the landings. The commit by itself would, in our model, hand on only the products' reads (D-CR); PTX leaves that open.

A copy's signal is a release in PTX's own words (S:21326-21328), and the wait that reads it an acquire (S:7278-7280). Half of the rows that land in a block are copied by the like block of the other pair; the model counts their signals as given in the block where they land, so a wait at the scope of that block hears them (D-PLACE).

The multiplying warp's first wait must stay. The listener's word comes from another block, so by PTX a wait at `.cta` alone does not take it in, and it may be the last arrival of the phase. With the first wait a strong read followed by an acquire on the same barrier is one acquire pattern (S:7180). The second wait returns at once: the phase that the first saw end is still the last one, since the next cannot end before this warp's own commit.

The release fence carries only what lies in the shared memory of its own block (S:27048-27050). That is enough for the even block's own landings and not for those in the odd one, which is why the odd block keeps a listener.

The loading warp's wait is relaxed at cluster scope, with an acquire fence for shared memory behind it (621, 698); then come its arrive for the new phase and its copies.

**A read before the next copy.** The four products of a step read the stage in both blocks of the pair. Their commit reports them to all four loading warps.

**A landing before the read.** The even block's landings are heard by the multiplying warp itself, with its second wait. For the odd block's it hears the listener's arrive on its own full barrier, behind that listener's fence, with its first. `tcgen05.fence::after_thread_sync` (1285) stands between the wait and the products.

**The early queries order nothing.** Seven times a warp asks a barrier once, without a loop, about the phase that it will wait for next: the loading warp at the free barriers (598, 637, 677, 714), the multiplying warp at the full ones (1237, 1299), the storing warps at the accumulators (1907). Nobody reads the answers. Every wait loops whatever the query said, and no step above uses one (D-Q1).

## The other places

| Place | One use before the next |
|---|---|
| an answer, 16 bytes, two slots | The asking lane arms the slot's barrier in all blocks (1046) and requests (1064). Who waits for the signal (755, 1081, 1197, 1622, 2516) reads, and arrives at rank 0 behind a proxy fence and a release fence. After 802 arrivals, 25 warps and the two listeners, the asking warp goes on (1034) and may ask again. |
| Tensor Memory, four accumulators | Four products a step in the order of their issue, a commit a square to both blocks (1450), loads behind the wait for it (1959, 1964), a fence and the arrive of 256 threads of the pair (2313, 2317), the wait before the next square there (1250). |
| the byte where a pair's address lies, and the allocation | The even block frees only after the odd one's release arrive (1534) and its own wait for it (1545), and tells the odd one after that (1558). |
| store buffers and scales | The block's own barrier 1 stands before and behind each use, with a wait for the store's read of the buffer (2061) between. |
| the barriers' own words | Set up by one lane each and published before the cluster first meets (406, 520); afterwards changed atomically only. |

## No wait lasts, no block leaves too early

Give each entry of each list a time that grows with the square, the step and the place in it. For filling `g` the loading warp waits for the uses of `g - 8`; the listener for the copies of `g`; the multiplying warp for the copies and the listener of `g`; the commit follows. So every wait needs only entries of an earlier time, and of the waits of a stall the one of least time has all it needs. This holds at the first turn too, where the barrier answers at once, and across squares, since `g` runs on.

What one block does to another ends within the other's life. The last eight waits of the loading warp hear every commit and every listener's word on a free barrier. The waits at the full barriers hear every copy and the word from the odd block. The last two waits of the asking warp hear the returns, and the hand-shake before the free the rest.

## Where it stands in Lean

- `Trace.lean` has the lists: `hear1` for the listener's step, `mul1` for the multiplying warp's. `Words.lean` has the seats: which entry fills which place of which phase.
- `StagesEvs.lean`: `Back.sent` is the hand-over, from the release fence to who hears a commit or an arrive behind it. `waited_full` gives the acquiring wait and the release fence of the two warps that hear landings, `waited_first` the multiplying warp's first wait and its fence, `told` joins the two ways, `heard_landed` says it of the free barriers.
- `Stages.lean`: `refill` (landing before landing), `Takes.fills` (read before landing), `Fills.takes` (landing before read).
- `Answers.lean`, `TmemHeld.lean`, `QuarterHeap.lean`, `HeldWords.lean`: the other places in the order of the table.
- `Goes.lean` and `GoesTime.lean`: the times. `Life.lean`: the ends.
