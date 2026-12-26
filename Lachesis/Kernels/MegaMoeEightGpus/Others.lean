import Kernels.MegaMoeEightGpus.OthersW
import Kernels.MegaMoeEightGpus.OthersY

/-! # Nobody halts, if nobody halts at a task and all ranks have said their last words -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem stand_all : ∀ p ∈ standLs, p ∈ taskLs ∨ p ∈ 119 :: 146 :: 278 :: 1044 :: 1050 :: dLs ∨ p ∈ [1054, 1076, 1082, 1086, 2721, 2743, 5857, 6060, 6486] ∨ p ∈ barLs 9 ∨ p = 5787 ∨ p = 5803 ∨ p ∈ 119 :: 146 :: 278 :: 3278 :: 5771 :: 5774 :: 5777 :: 5784 :: taskLs := by decide +kernel

namespace World
/-- **In a kernel that has stopped nobody halts**, if nobody halts at a task's wait, and every rank has told it that its products are there and that it leaves. -/
theorem nobody (S : W.Stuck) (T : ∀ {t : Thread k} {i : Nat}, W.pc t i ∈ taskLs → ¬W.Rests t i) (D : ∀ s, ∃ a, W.X.ranks.done k.j s W.me a) (Lv : ∀ s, ∃ a, W.X.ranks.leave k.j s W.me a) {t : Thread k} {i j : Nat} {a : Access Loc Empty .thread} : ¬W.Halts t i j a := fun h => by
  obtain ⟨t, i, h⟩ : ∃ t i, W.Rests t i := by
    by_cases hat : W.AtMeet t i a
    · obtain ⟨u, iu, ju, au, -, g2, g3, -⟩ := mate_halts S.toStopped _ h hat rfl
      exact ⟨u, iu, ju, au, g2, g3⟩
    · exact ⟨t, i, j, a, h, hat⟩
  rcases stand_all _ (stands_in (.inl h)) with hp | hp | hp | hp | hp | hp | hp
  · exact T hp h
  · exact not_eve S T hp h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp
    · exact no_1141 S T hp h
    · exact no_1159 S T hp h
    · exact no_1082 S Lv hp h
    · exact no_1168 S T Lv hp h
    · exact no_fore S (by simp [hp]) h
    · exact no_fore S (by simp [hp]) h
    · exact no_5857 S D hp h
    · exact no_5626 S hp h
    · obtain ⟨j, a, h, hno⟩ := h
      have := (h.wait hno).1
      rw [hp] at this; cases this
  · exact no_nine S T hp h
  · exact no_5419 S T hp h
  · exact no_577 S T (.inr hp) h
  · exact no_late S T hp h
end World
end Lachesis.MegaMoeEightGpus
