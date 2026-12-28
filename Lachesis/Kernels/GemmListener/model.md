# What the claim takes from our reading of PTX

A bare number is a line of [kernel.ptx](kernel.ptx), `S:` one of PTX's text (`reference/ptx-isa-9.4.txt`), and a name such as D-CR an entry of [SURFACE.md](../../SURFACE.md), which gives the evidence. The table in [DETAILS.md](../../../DETAILS.md#twenty-six-production-kernels) names all departures that the claim rests on. [ordering.md](ordering.md) has the argument, [host.md](host.md#the-text) the edits.

## What the model orders and PTX's letter does not

All of these are in the kernel as shipped, but for the listener's wait.

- **Waits at `.cta` scope for what another block set going**: for the answer to a request that one block of the cluster made for all (755, 1081, 1197, 1622, 2516), in a pair's second block for the commit that the first made for both (1959), and at the full barriers for the half of a block's rows that the like block of the other pair copies there (the multiplying warp's second wait, 1279, and the listener's, 2470). PTX asks each side's scope to take in the other's thread (S:7102-7104); the model counts a signal as given in the block whose barrier it reaches (D-PLACE).
- **Products and copies of different blocks.** A multiply reads a stage that another block's copy filled, and a stage is filled anew by another block than the one whose multiplies read it, where PTX's rule asks for one block (S:7349-7351): the model counts such work as done in the block whose memory it reaches (D-PLACE).
- **Equal stores.** The 32 lanes of a warp store the same bytes of the result (2059), by PTX's letter a race (S:7116-7119), in our model none (D-SAME).
- **The answer to a request** is read behind the wait for it with no proxy fence, as in PTX's own example (S:30441-30449; D-CLCF).
- **What a commit hands on.** Its signal hands on the products that it reports (D-CR).
- **Setting up.** A barrier's setting up comes before the signal of a copy issued behind it (D-INIT).

## The commit behind a release fence

The order of an even block's landings rests on a rule of PTX's own: a release fence, then an asynchronous operation of the same thread that writes strongly, is a release pattern (S:7162-7165). Here the fence is 1284 and the operation the commit at 1426. That it is asynchronous PTX says (S:45128), and that its arrive has cluster scope (S:45145-45148); that this makes the arrive a strong write is a reading, a small one. In the model it is the last arm of `Exec.RelPattern` (`Model/Model.lean`). A B300 was seen to publish stores to global memory so (`hardware/index/async.md`), not told apart from mere delay; no test covers the fence for shared memory alone. Were the reading refused, a listener in each pair's first block would mend it, for some time more.

D-RACQ, the reading of an acquire fence for shared memory alone, is used at the loading warp's waits (621, 698), at the asking warp's (1039) and at the multiplying warp's first (1275). Each time what must come after it is the thread's own work on shared memory, as PTX's words have it (S:27052-27054); no step here needs such a fence to hand on, through a later release, what it took in.

## The proof

`Claim.lean` proves `claim`, `Results.lean` `results`, `Real.lean` that the contract admits the recorded launch; each prints only `propext`, `Classical.choice` and `Quot.sound`. `Text.lean` decodes the text. The walks through its 1,958 lines are written by `scripts/`, one script for each role.
