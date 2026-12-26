import Kernels.TopkMask.Real
import Kernels.TopkMask.Exist
import Kernels.TopkMask.Safety
import Kernels.TopkMask.Launch
import Kernels.TopkMask.LaneRespond

/-! # FlashInfer's top-k mask, any number of calls on one stream

`host.md` has the call, the edit and what the kernel does; `Contract.lean` the calls admitted; `Spec.lean` what each leaves. `claim` and `safe` are here, `results` in `Results.lean`.

1. **What a thread does.** Its actions form a tree, in which what comes next may hang on what a load returned; one induction shows that the text follows it, on both ways of the test on k (`Rounds.simulate`). Loops of the same shape share a lemma: the vector passes (`RangeVector`), the eight stages of the suffix sum (`RadixScan`). `Thread` finds each event of an execution in its thread's tree. Nothing is assumed of the numbers read.
2. **The meetings of three blocks.** Each add to the counter has a block and a phase by its place in the tree (`Tickets`), and the coherence order of the adds is the order of the phases (`TicketGroup`): no block makes its next mark before it has seen all three of the last. So a poll that returns has heard all three blocks, and the last mark of all is behind every other. The meetings order the uses of each word of a histogram: added to, read, cleared (`Publication`, `Acquisition`, `BinHistory`). In a run of copied rows a clear may be made known one meeting later than elsewhere (`RadixClearing`).
3. **Safe.** All this holds of a run stopped anywhere (`Launch`), so no race and no failed step is in it (`Safety`). In a stall take the first call that has not ended and in it the wait of least rank: what it waits for has come (`LaneProgress`, `LaneRespond`). A safe stream has a run that comes to its end (`Exist`). `Real` has two calls at a driver's addresses.
4. **What it computes.** The four bytes chosen are those of the k-th largest key (`RadixSelection`), the output is the mask by it (`RangeResults`), the last block's clears are the last writes of the buffer (`RangeGroups`), and so on through the calls, each beginning from what the ones before left. `NoNaN` reads the mask as a comparison of numbers. -/

namespace Lachesis.TopkMask
open Front

theorem decoded : [text].mapM (decodeKernelText · (dependent := true)) = .ok [text.program] := by
  simp only [List.mapM_cons, List.mapM_nil, text.decoded]
  rfl

theorem safe (S : Launches) (ha : S.Admits [text.program]) (hc : Contract S [text.program]) :
    S.prog.Safe :=
  safe_of_histories hc ha (fun H => H.race_free)
    (no_hang hc ha (Lane.progress hc ha fun H clean T F κ => H.inherited clean T F κ))

theorem claim : LaunchesClaim [text] Contract := by
  obtain ⟨ds, hd, ha, hc⟩ := real_is
  rw [decoded] at hd
  cases hd
  refine ⟨[text.program], decoded, ?_, ⟨_, ha, hc⟩, fun S h c => ?_⟩
  · intro d hm
    obtain rfl := List.mem_singleton.mp hm
    exact ⟨rfl, rfl⟩
  · have hs := safe S h c
    exact ⟨hs,runs_of_safe h c hs⟩

end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.claim
