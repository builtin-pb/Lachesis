import Kernels.DeepSeekRouter.Real
import Proofs.Exist.Ended

/-! # Realizability from safety

Both kernels are ordinary compute with no tensor maps. Each launch uses the identity allocation map. -/

namespace Lachesis.Router
open Front

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4800000 in
private theorem bodies (g : Gate) :
    ∀ d ∈ programs g, checks d ∧
      d.body.all (fun p => match p.2 with | .cpBulk .. => false | _ => true) = true := by
  intro d hd
  cases g <;> simp only [programs, List.mem_cons, List.not_mem_nil, or_false] at hd <;>
    rcases hd with rfl | rfl <;> decide +kernel

theorem runs_of_safe {g : Gate} {S : Launches} (hc : Contract g S (programs g))
    (ha : S.Admits (programs g)) (safe : S.prog.Safe) : Realizable S.prog := by
  obtain ⟨a,b,hl,_,call⟩ := hc
  refine Launches.realizable ha ?_ (fun d hd => (bodies g d hd).1) ?_ ?_ ?_ safe
  · intro d hd
    cases g <;> simp only [programs, List.mem_cons, List.not_mem_nil, or_false] at hd <;>
      rcases hd with rfl | rfl
    exacts [⟨_,fp32.decoded⟩, ⟨_,cluster.decoded⟩, ⟨_,bf16.decoded⟩, ⟨_,cluster.decoded⟩]
  · intro j hj p hp
    rw [hl] at hj
    rw [(call.blocks j hj).2.2] at hp
    cases hp
  · intro j hj
    rw [hl] at hj
    rw [(call.device j hj).2.2.2]
    exact fun _ _ _ _ h => h
  · intro _ _ _ _ _ _ t s _ _ _ _ guard dw sw dst src sz mb cm two n line
    have noBulk := (bodies g _ (ha.2.1 _ (List.getElem_mem t.1.isLt)).1).2
    exact False.elim (Bool.false_ne_true (List.all_eq_true.mp noBulk _ (List.mem_of_getElem? line)))

end Lachesis.Router
#print axioms Lachesis.Router.runs_of_safe
