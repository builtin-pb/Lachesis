import Kernels.GemmSgl.FinishSafe
import Kernels.GemmSgl.FinishReal

/-!
# A layer's matrix product in FP8, SGLang's: the claim, proved

`Text.lean` has the text, `Contract.lean` the contract and one call, `Computes.lean` what the product computes. Below is why the kernel is right, and where each part of it stands.

**What there is to fear.** A cluster of four blocks does one square of the result after another. Its places in memory are used over and over: two slots of answers, eight stages of operands, four accumulators in Tensor Memory, two places for results on their way out. Everybody waits at `mbarrier`s, most arrivals are relaxed, and which square comes next is an answer of the GPU's that each of the cluster's 928 threads reads for itself. A thread that read an old answer, or a new one too early, would do another square than the rest: its copies would go astray, its meetings would be with nobody.

1. **A thread does what a list says, whatever it is told.** The text is followed once for each role: warp 0 multiplies, warp 1 of the first block asks, warp 2 loads, warp 3 listens, warps 4 to 7 store. For any answers `a` that a thread is told it does the list `acts … a` (`Trace.lean`; the actions and their records: `Acts.lean`), to its end or up to a parameter or a meeting of the opening that is not as it should be (`Sim.lean`, `Follow.lean`: `follows`). Every wait, every arrival and every write to shared memory is at a fixed place on the list, whatever the answer; what an answer moves is only from where a tile is loaded and to where a result is stored. The rules for single lines are in `Rules`, `Meets`, `Copies` and `Products`; the walks through the 1,783 lines are written by `scripts/`.
2. **All are told the same** (`BuildSame.lean`; its parts are `Build…`). Take the answers that a thread was in fact told, and its list for them. The opening is right, by the first meeting that is not. Then the slots: *nobody uses a slot anew before all have read it* (`Late.lean`). For this nothing need be known of the answers. A thread's waits at one barrier see its phases rise, so a wait for `m` phases reads at least `m`; and a phase takes 928 arrivals of 928 threads, each once in each use. So the first thing that is done in use `m + 1` of a slot can only be an asking lane's wait that has seen all 928 returns of use `m`. So a thread's load of an answer comes before the next request in the same slot is made, by the fences beside the relaxed arrivals, and behind its own request, whose signal it has waited for: it reads that answer and no other. From then on all lists of a cluster are for the same answers: a `World` (`World.lean`; `WorldAll.lean` makes one of every admitted execution, whole or the done part of a stall).
3. **The barriers count right.** `Words.lean` says for each barrier which entry of which list takes which seat of which phase. `Laws.lean` shows the few rules that such a plan must keep: each seat is taken once; who arrives for a later phase has waited for the earlier one, if by a way through other barriers (a stage is filled anew after its two listeners and both multiplying warps have said that it is free, and each of these has first waited until it was full: `from_empty`, `from_full`, `from_mate`). The theorem of `Ring/` gives the rest: who comes back from a wait has heard every arrival that the plan has for it.
4. **Each place is used in turns**, and one turn's last use causes the next one's first, by a way that the barriers give:
   answers: written by a request, read by all, returned (`Answers.lean`);
   stages: filled by copies, the block's own and the like block's of the other pair, whose signals arrive where they land. The listener there waits for them and hands them on, behind a fence that covers its own block's memory: to the two loaders, so a stage's last filling lands before its next (`Stages.lean`, `refill`); and from a pair's second block to the warp that multiplies, which waits for its own block's copies itself (`Fills.takes`). The four products' reads are carried to the loaders by the commit (`Takes.fills`);
   accumulators: four products a step, in the order of their issue; a commit; loads by four warps; an arrival behind a fence that ends their Tensor Memory work (`TmemHeld.lean`, with the allocation, the byte by which a pair hands the address on, and the free);
   scales, staged by each thread for its column: the block's own barrier between the staging and the loads, and between a square's last meetings and the next one's staging (`QuarterScales.lean`);
   results on their way out: a square's four quarters take turns at two places. A quarter is put at its place by all 128 threads, and copied out behind their next meeting. A thread that copies waits for all its copies but the last, so quarter `q`'s copy is known to be over only when quarter `q + 1`'s has been waited for: then a proxy fence, a meeting, and quarter `q + 2` is put at the same place (`QuarterBuffers.lean`, `next` and `Buf.lt`). There is no turn to spare. The 32 lanes that copy a quarter out make the same copy, so it does not matter whose lands last (`QuarterHeap.lean`); two squares of the result never meet, since a cancelled cluster's square is given out once;
   the barriers' own words, which are updated atomically and are set up before the cluster first meets (`HeldWords.lean`).
5. **What one block does to another falls within that block's life**, for its last waits are for just that (`Life.lean`).
6. **No wait is stuck.** The entries of all lists have a time; of the waits of a stall take one with the least. All that it needs has an earlier time, so it is done, and nothing of the next phase is: the barrier answers it (`Goes.lean`).
7. So every run is safe, and since the kernel is safe some run comes to its end, by the library's theorem (`FinishRight`, `FinishSafe`, `FinishReal`).

**Where the model orders what PTX's letter leaves open** (as shipped, in every such kernel; the model counts a copy's, a request's or a product's work on a block's shared memory as done in that block, D-PLACE):
the wait at `.cta` scope of blocks 1 to 3 for an answer that block 0 asked for hears the answer's signal, and so orders the answer before its load: `heard_ans` (`Answers.lean`) and `wrote_seen` (`BuildValue.lean`), and by them all of 2;
a stage is filled anew behind the products that read it, though they were issued in the pair's other block or the filling was: `Takes.fills` (`Stages.lean`), by `Lc.cta`.
a product reads a stage that another block's copy filled: `Fills.takes` (`Stages.lean`);
a pair's second block waits at `.cta` scope for the commit that the first block's warp made for both, and loads the sums behind it: `summed` (`TmemPaths.lean`);
the 32 lanes of a warp copy a quarter out to one place with nothing to order them, and two writes of the same bytes do not race (D-SAME): `Out.same` (`QuarterHeap.lean`).
The rest is in `host.md`, What the model orders.

**The results** (`Results.lean`): a stage's bytes are the arrays', zero past their ends; each product adds 32 terms to 128 rows and columns, so an accumulator ends as `sum` (`Sums.lean`); a thread scales its own row's numbers and packs them by two (`Put.lean`); the squares cover the result (`Out.lean`); the distance from the exact number is a matter of rounding alone (`Bound.lean`).
-/

namespace Lachesis.GemmSgl
open Front

variable {k : KLaunch} {d : KDecoded}

theorem realizable (h : Setup k d) (hd : decodeKernelText text = .ok d) : Realizable (k.prog d) := realizable_of h hd (safe h)

/-- **Every launch that the contract admits is safe, and some run of it comes to its end.** -/
theorem claim : KernelClaim text fun k _ => Contract k := by
  obtain ⟨d, hd, hs⟩ := sample_admits
  have dec := Decoded.of hd
  exact ⟨d, hd, ⟨dec.unfused, dec.uni⟩, ⟨sample, hs, sample_contract⟩, fun k ha hc => ⟨safe ⟨hc, ha, dec⟩, realizable ⟨hc, ha, dec⟩ hd⟩⟩

end Lachesis.GemmSgl
#print axioms Lachesis.GemmSgl.claim
