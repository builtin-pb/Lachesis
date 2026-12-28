import Kernels.SpeculativeTree.Stream
import Proofs.Exist.Ended

/-! # A complete execution from safety, for any admitted stream -/

namespace Lachesis.SpeculativeTree
open Front

theorem runs_of_safe {S : Launches} {ds : List KDecoded}
    (hc : Contract S ds) (ha : S.Admits ds)
    (decoded : ∀ d ∈ ds, ∃ text, decodeKernelText text (dependent := true) = .ok d)
    (bodies : ∀ d ∈ ds, checks d ∧
      d.body.all (fun p => match p.2 with | .cpBulk .. => false | _ => true) = true)
    (safe : S.prog.Safe) : Realizable S.prog := by
  obtain ⟨n, calls, stream⟩ := hc
  refine Launches.realizable ha decoded (fun d hd => (bodies d hd).1) ?_ ?_ ?_ safe
  · intro g hg p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    rw [(stream.at_index hi).2.2.2.1] at hp
    cases hp
  · intro g hg
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    rw [(stream.at_index hi).2.2.2.2.2.1]
    exact fun _ _ _ _ h => memory_inj _ h
  · intro _ _ _ _ _ _ t s _ _ _ _ guard dw sw dst src sz mb cm two n line
    have noBulk := (bodies _ (ha.2.1 _ (List.getElem_mem t.1.isLt)).1).2
    exact False.elim (Bool.false_ne_true (List.all_eq_true.mp noBulk _ (List.mem_of_getElem? line)))

end Lachesis.SpeculativeTree
#print axioms Lachesis.SpeculativeTree.runs_of_safe
