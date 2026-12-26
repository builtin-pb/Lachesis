import Kernels.MegaMoeEightGpus.Plain
import Kernels.MegaMoeEightGpus.Moves

/-! # What a thread's numbers change by: a line's answer, a head's own -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- A number changes at the line that gives it. -/
theorem ans_change (W : World k C) {t : Thread k} {j v : Nat} (hj : j < (W.runs t).length) (hv : v < 100000) (hc : W.ρ t (j + 1) v ≠ W.ρ t j v) : ans (W.pc t j) 0 ≤ v ∧ v < ans (W.pc t j) 8 ∧ W.ρ t (j + 1) v = (((Instr.dsts (line (W.pc t j)).2)[v - ans (W.pc t j) 0]?).bind (W.st t (j + 1)).regs).getD 0 := by
  have h : ¬(v < ans (W.pc t j) 0 ∨ ans (W.pc t j) 8 ≤ v) := fun h => hc (keep_ans W hj hv h)
  have h1 : ans (W.pc t j) 0 ≤ v ∧ v < ans (W.pc t j) 8 := by omega
  refine ⟨h1.1, h1.2, ?_⟩
  have T := W.way t
  have e : W.ρ t (j + 1) v = bump (W.pc t j) (W.st t (j + 1)) (W.ρ t j) v := by
    rw [T.move hj, enter_other fun B hB => ?_]
    by_contra ho
    have ho : ownBy (W.pc t (j + 1)) v = true := by unfold ownBy; rw [show cutOf (W.pc t (j + 1)) = some B from hB]; exact Bool.eq_true_of_not_eq_false ho
    rcases T.goes hj with h2 | ⟨h2, -⟩
    · rw [T.ownBy_end h2] at ho; cases ho
    · have := T.owned ho ((T.nx hj).on.1.next h2).2.1; omega
  rw [e]; simp only [bump, h1, and_self, ite_true]

/-- A head's own number changes only on coming to it. -/
theorem head_change (W : World k C) {t : Thread k} {j v q : Nat} (hj : j < (W.runs t).length) (hv : 100000 ≤ v) (ho : ((List.range len).all fun p => !ownBy p v || Nat.beq p q) = true) (hc : W.ρ t (j + 1) v ≠ W.ρ t j v) : W.pc t (j + 1) = q := by
  have T := W.way t
  have h : ownBy (W.pc t (j + 1)) v = true := by
    by_contra h
    have h : ownBy (W.st t (j + 1)).pc v = false := Bool.eq_false_iff.2 h
    refine hc (T.keep hj (fun h => ?_) h)
    have := (T.nx hj).lt; unfold ans at h; unfold len at this; omega
  rcases T.goes hj with h1 | ⟨h1, -⟩
  · rw [T.ownBy_end h1] at h; cases h
  · have h2 := List.all_eq_true.1 ho _ (List.mem_range.2 ((T.nx hj).on.1.next h1).2.1)
    change (!ownBy (W.pc t (j + 1)) v || Nat.beq (W.pc t (j + 1)) q) = true at h2
    rw [h] at h2; simpa using h2

namespace World
/-- What a line of arithmetic gave. -/
theorem alu_gives {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) {o : AluOp} {x : Nat} {xs : List (Src Nat)} (hl : line (W.pc t i) = (none, .alu o x xs)) :
    ∃ n vs, (W.st t (i + 1)).regs x = some n ∧ xs.mapM ((W.st t i).val (env k t)) = some vs ∧ o.gives vs n = true := by
  have hv := plain_valid hi hp (by rw [hl]; rfl)
  obtain ⟨told, pick, hs⟩ := (W.nx (List.getElem?_eq_getElem hi)).step_of hl hv
  simp only [Instr.step] at hs
  replace hs := bind_iff.1 hs; obtain ⟨vs, h1, hs⟩ := hs
  replace hs := bind_iff.1 hs; obtain ⟨_, h2, hs⟩ := hs
  have h2 := (guard_iff.1 h2).2
  have hs := (Prod.mk.inj (Option.some.inj hs)).2
  exact ⟨pick.num 0, vs, by rw [← hs]; simp [TState.adv, TState.set], h1, h2⟩

end World
end Lachesis.MegaMoeEightGpus
