import Kernels.MegaMoeEightGpus.Truth

/-! # The lane that a warp elects

`elect.sync` gives the lane that the launch fixes for the warp (`Env.elected`), so each time the same, and every mate the same. -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World

variable {k : Job} {C : Calls} {W : World k C}

/-- The lane that a thread's warp elects. -/
def chosen {k : Job} (t : Thread k) : Nat := (((env k t).elected full).map (·.val)).getD 0

theorem chosen_eq (h : Setup k C) (t : Thread k) : ∃ l : Fin 32, (env k t).elected full = some l ∧ chosen t = l := by
  obtain ⟨l, h⟩ := elects_one (h.lanes t); exact ⟨l, h, by rw [chosen, h]; rfl⟩
theorem chosen_lt (h : Setup k C) (t : Thread k) : chosen t < 32 := by obtain ⟨l, -, h⟩ := chosen_eq h t; rw [h]; exact l.isLt
theorem chosen_same (W : World k C) {t u : Thread k} (hm : Mate t u) : chosen t = chosen u := by unfold chosen; rw [(W.mates hm).elects]

/-- **What an election gives**: the warp's lane, and whether it is the thread's own. -/
theorem elect_both {t : Thread k} {j : Nat} {rc : Rec} (hr : (W.runs t)[j]? = some rc) (hf : rc.fails = false) {a p : Nat} {m : Src Nat} (hl : line (W.pc t j) = (none, .elect a p m)) (hne : a ≠ p) :
    (W.st t (j + 1)).regs a = some (chosen t) ∧ (W.st t (j + 1)).regs p = some (if chosen t = ln t then 1 else 0) := by
  have N := W.nx hr
  obtain ⟨told, pick, hs⟩ := N.took hl hf
  obtain ⟨-, m', v, h1, h2, h3⟩ := N.masks hl rfl
  cases h1
  obtain ⟨l, h4, h5⟩ := chosen_eq W.set t
  simp only [Instr.step, h2, h3, h4, Option.bind_eq_bind, Option.bind_some] at hs
  obtain ⟨u, h6, h7, -⟩ := meet_gives hs hf
  cases h6
  rw [h7, h5]
  have h8 : ((env k t).lane : Fin 32).val = ln t := Setup.lane t
  exact ⟨by simp only [TState.set, hne, ite_false, ite_true], by simp only [TState.set, ite_true, Fin.ext_iff, h8]⟩
end Lachesis.MegaMoeEightGpus.Epi
