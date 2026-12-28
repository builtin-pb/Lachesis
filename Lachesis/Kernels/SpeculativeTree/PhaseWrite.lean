import Kernels.SpeculativeTree.PhaseState
import Kernels.SpeculativeTree.PhaseTargets

/-! # Every issued shared write before the next barrier fits its interval

Earlier answers can be arbitrary here. In particular the argument never
assumes the result of the read whose possible sources are under study. -/

namespace Lachesis.SpeculativeTree
open Front Flow
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  (H : History S programs n calls) {t : S.Thread}
  {s z : State} {r : Record} {κ b o pc i j m : Nat} {name : String} {v : Told}

namespace Phase
variable (ht : t.1.val%3 = 2)
include H ht

private theorem classify (state : StateAt t s) (gate : pc ∈ zone s.pc)
    (val : Valid (S.prog.env t) s r z) (hw : Written r (some κ,.byte name (some (b,none)) o)) :
    Range t pc κ b name o := by
  obtain ⟨lo,hi,reg⟩ := state
  have txt := H.final_text (t:=t) ht
  rcases hi.lt_or_eq with hi|eq
  case inr =>
    rw [(exit H ht (.inl val) eq).1] at hw
    simp [Written] at hw
  have code := txt.code (pc:=s.pc) (Nat.blt_eq.mpr (by omega))
  obtain ⟨g',inst,line⟩ : ∃ g' inst, finalText.line s.pc = (g',inst) := ⟨_,_,rfl⟩
  rw [line] at code
  rcases (certificate lo hi line).2.1 with (h|q)|store
  · simp [zone,h] at gate
  · exact (quiet_miss H code q val hw).elim
  · exact target H ht reg gate store val hw

theorem restrict (state : StateAt t s) (gate : pc ∈ zone s.pc)
    (step : Next (S.prog.env t) s r z) (hw : Written r (some κ,.byte name (some (b,none)) o)) :
    Range t pc κ b name o := by
  rcases step with val|f
  · exact classify H ht state gate val hw
  cases f with
  | error => simp [Written,StepOut.fail] at hw
  | @unset _ _ _ _ full _ _ _ fill val _ =>
    exact classify H ht (s:={s with regs := full})
      ⟨state.1,state.2.1,fun d hd => fill _ _ (state.2.2 d hd)⟩ gate val (unfail hw)

end Phase

theorem History.phase_write {e : H.E} {k y} (ht : t.1.val%3=2)
    (he : H.X.ev e = .own t (t,i) k y)
    (hb : (H.runs t)[j]? = some (Dispatch.Bar.arrival (S.prog.env t) pc m v))
    (hji : j < i) (hi : H.barIndex t i = H.barIndex t j + 1)
    (hr : (H.runs t)[i]? = some r)
    (ha : ∃ st ∈ r.own, ∃ a : Access Location Empty .thread, .acc a ∈ st ∧ a.op.writes ∧
      (some κ,.byte name (some (b,none)) o) ∈ a.fp) :
    κ=t.1.val ∧ b=t.2.1.val ∧ History.Possible pc t.2.2.val name o := by
  obtain ⟨_,_,state,gate,step⟩ := Phase.state_at H ht he hb hji hi hr
  obtain ⟨st,hs,a,ha,hw,hm⟩ := ha
  exact Phase.restrict H ht state gate step ⟨a,List.mem_flatten.mpr ⟨st,hs,ha⟩,hw,hm⟩

end Lachesis.SpeculativeTree
#print axioms Lachesis.SpeculativeTree.History.phase_write
