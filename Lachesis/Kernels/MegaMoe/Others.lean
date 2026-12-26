import Kernels.MegaMoe.OthersY

/-! # Who halts, halts at a task -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem stand_all : ∀ p ∈ standLs, p ∈ taskLs ∨ p ∈ 119 :: 146 :: 241 :: 1127 :: 1135 :: 1137 :: dLs ∨ p ∈ [1141, 1159, 1165, 1168, 1199, 5473, 5626, 5923] ∨ p ∈ barLs 9 ∨ p = 5419 ∨ p = 5430 ∨ p ∈ 119 :: 146 :: 241 :: 2758 :: 5399 :: 5403 :: 5406 :: 5414 :: 5416 :: taskLs := by decide +kernel

namespace World
/-- **Every warp of the first part has made all its pulls and adds**, wherever a run has stopped for good. -/
theorem pulls_done (S : W.Stopped) : ∀ t : Thread k, wp t < 4 → ∃ F ≤ (W.runs t).length, W.Past t F ∧ 1 ≤ cnt (W.st t) 575 F :=
  pulls_over S
/-- **Where a run has stopped for good, somebody halts at a task's wait.** -/
theorem only_tasks (S : W.Stopped) : ∃ t i j a, W.Halts t i j a ∧ ¬W.AtMeet t i a ∧ W.pc t i ∈ taskLs := by
  by_contra hc
  have T : ∀ {t : Thread k} {i : Nat}, W.pc t i ∈ taskLs → ¬W.Rests t i := fun hp ⟨j, a, h, hno⟩ => hc ⟨_, _, j, a, h, hno, hp⟩
  obtain ⟨t, i, h⟩ : ∃ t i, W.Rests t i := by
    obtain ⟨t, i, j, a, h⟩ := S.some_
    by_cases hat : W.AtMeet t i a
    · obtain ⟨u, iu, ju, au, -, g2, g3, -⟩ := mate_halts S told_all_right _ h hat rfl
      exact ⟨u, iu, ju, au, g2, g3⟩
    · exact ⟨t, i, j, a, h, hat⟩
  rcases stand_all _ (stands_in (.inl h)) with hp | hp | hp | hp | hp | hp | hp
  · exact T hp h
  · exact not_eve S T hp h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp | hp
    · exact no_1141 S T hp h
    · exact no_1159 S T hp h
    · exact no_signal S hp h
    · exact no_1168 S T hp h
    · exact no_1199 S told_all_right hp h
    · exact no_5473 S T hp h
    · exact no_5626 S hp h
    · obtain ⟨j, a, h, hno⟩ := h
      have := (h.wait hno).1
      rw [hp] at this; cases this
  · exact no_nine S T hp h
  · exact no_5419 S T hp h
  · exact no_577 S T (.inr hp) h
  · exact no_late S T hp h
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.only_tasks
