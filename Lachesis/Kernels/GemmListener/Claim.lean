import Kernels.GemmListener.FinishSafe
import Kernels.GemmListener.FinishReal

/-!
# A layer's matrix product in FP8: the claim, proved

`Text.lean` has the text, `Contract.lean` the contract and one call, `Computes.lean` what the product computes. Below is why the kernel is right, and where each part of it stands.

**What there is to fear.** A cluster of four blocks does one square of the result after another. Its places in memory are used over and over: two slots of answers, eight stages of operands, four accumulators in Tensor Memory, four store buffers. Everybody waits at `mbarrier`s, most arrivals are relaxed, and which square comes next is an answer of the GPU's that each of 802 of the cluster's threads reads for itself. A thread that read an old answer, or a new one too early, would do another square than the rest: its copies would go astray, its meetings would be with nobody.

1. **A thread does what a list says, whatever it is told.** The text is followed once for each role: warp 0 multiplies, warp 1 of the first block asks, warp 2 loads, a thread of warp 3 in a pair's second block listens, warps 4 to 7 store. For any answers `a` that a thread is told it does the list `acts … a` (`Trace.lean`; the actions and their records: `Acts.lean`), to its end or up to a parameter or a meeting of the opening that is not as it should be (`Sim.lean`, `Follow.lean`: `follows`). Every wait, every arrival and every write to shared memory is at a fixed place on the list, whatever the answer; what an answer moves is only from where a tile is loaded and to where a result is stored. The rules for single lines are in `Rules`, `Meets`, `Copies` and `Products`; the walks through the 1,958 lines are written by `scripts/`.
2. **All are told the same** (`BuildSame.lean`; its parts are `Build…`). Take the answers that a thread was in fact told, and its list for them. The opening is right, by the first meeting that is not. Then the slots: *nobody uses a slot anew before all have read it* (`Late.lean`). For this nothing need be known of the answers. A thread's waits at one barrier see its phases rise, so a wait for `m` phases reads at least `m`; and a phase takes 802 arrivals of 802 threads, each once in each use. So the first thing that is done in use `m + 1` of a slot can only be an asking lane's wait that has seen all 802 returns of use `m`. So a thread's load of an answer comes before the next request in the same slot is made, by the fences beside the relaxed arrivals, and behind its own request, whose signal it has waited for: it reads that answer and no other. From then on all lists of a cluster are for the same answers: a `World` (`World.lean`; `WorldAll.lean` makes one of every admitted execution, whole or the done part of a stall).
3. **The barriers count right.** `Words.lean` says for each barrier which entry of which list takes which seat of which phase. `Laws.lean` shows the few rules that such a plan must keep: each seat is taken once; who arrives for a later phase has waited for the earlier one, if by a way through other barriers (a stage is filled anew after both multiplying warps, and in a pair's second block two listeners, have said that it is free, and each of these has first waited until it was full: `from_empty`, `from_full`, `from_mate`). The theorem of `Ring/` gives the rest: who comes back from a wait has heard every arrival that the plan has for it.
4. **Each place is used in turns**, and one turn's last use causes the next one's first, by a way that the barriers give:
   answers: written by a request, read by all, returned (`Answers.lean`);
   stages: filled by copies, the block's own and the like block's of the other pair, whose signals arrive where they land. Who waits for them there hands them on, behind a fence that covers its own block's memory, to the two loaders, so a stage's last filling lands before its next (`Stages.lean`, `refill`): in a pair's first block the warp that multiplies, by its commit; in the second the listener, by its arrivals, which also tell the warp that multiplies (`Fills.takes`). The four products' reads are carried to the loaders by the commit too (`Takes.fills`);
   accumulators: four products a step, in the order of their issue; a commit; loads by four warps; an arrival behind a fence that ends their Tensor Memory work (`TmemHeld.lean`, with the allocation, the byte by which a pair hands the address on, and the free);
   store buffers and scales: the block's own barrier before and behind each use; the 32 lanes that copy a buffer out make the same copy, so it does not matter whose lands last (`QuarterHeap.lean`); two squares of the result never meet, since a cancelled cluster's square is given out once;
   the barriers' own words, which are updated atomically and are set up before the cluster first meets (`HeldWords.lean`).
5. **What one block does to another falls within that block's life**, for its last waits are for just that (`Life.lean`).
6. **No wait is stuck.** The entries of all lists have a time; of the waits of a stall take one with the least. All that it needs has an earlier time, so it is done, and nothing of the next phase is: the barrier answers it (`Goes.lean`).
7. So every run is safe, and since the kernel is safe some run comes to its end, by the library's theorem (`FinishRight`, `FinishSafe`, `FinishReal`).

**The results** (`Results.lean`): a stage's bytes are the arrays', zero past their ends; each product adds 32 terms to 128 rows and columns, so an accumulator ends as `sum` (`Sums.lean`); a thread scales its own row's numbers and packs them by two (`Put.lean`); the squares cover the result (`Out.lean`); the distance from the exact number is a matter of rounding alone (`Bound.lean`).
-/

namespace Lachesis.GemmListener
open Front

variable {k : KLaunch} {d : KDecoded}

theorem realizable (h : Setup k d) (hd : decodeKernelText text = .ok d) : Realizable (k.prog d) := realizable_of h hd (safe h)

/-- **Every launch that the contract admits is safe, and some run of it comes to its end.** -/
theorem claim : KernelClaim text fun k _ => Contract k := by
  obtain ⟨d, hd, hs⟩ := sample_admits
  have dec := Decoded.of hd
  exact ⟨d, hd, ⟨dec.unfused, dec.uni⟩, ⟨sample, hs, sample_contract⟩, fun k ha hc => ⟨safe ⟨hc, ha, dec⟩, realizable ⟨hc, ha, dec⟩ hd⟩⟩

end Lachesis.GemmListener
#print axioms Lachesis.GemmListener.claim
