import Kernels.MegaMoeEightGpus.OthersH
import Kernels.MegaMoeEightGpus.OwnTold

/-! # Nobody halts at the first barrier of the pulls

`World.Stuck` is a kernel that has stopped for good when all ranks have told it what they have for it, with what is known of every run. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i j K n : Nat} {a : Access Loc Empty .thread}

/-- **What is known of a kernel in any run**, wherever it has stopped. -/
structure Knows (W : World k C) : Prop where
  tot : Totals W
  told : ToldAll W
  opened : Opened W
  uses : W.X.Each Uses
  experts : Experts W
  lone : W.X.Lone
  countsP : W.X.Posted (Run.counts C)
  slotsP : W.X.Posted (Run.slots C)
theorem Knows.begins {W : World k C} (h : Knows W) : Begins W := h.opened.begins

/-- **A kernel that has stopped for good** when all ranks have told it their counts and rows. -/
structure World.Stuck (W : World k C) : Prop extends W.Stopped, Knows W, Spoken W

theorem tog1 : together 530 = true ∧ (line 530).2.mask.isSome ∧ together 3278 = true ∧ (line 3278).2.mask.isSome ∧ together 784 = true ∧ (line 784).2.mask.isSome := by decide +kernel

namespace World
theorem in1 : wp t ∈ barW (1 : Fin 16) ↔ wp t < 4 ∨ 8 ≤ wp t ∧ wp t < 16 := by
  change wp t ∈ [0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15] ↔ _; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
theorem mask_ep (W : World k C) (hw : 8 ≤ wp t) : (4294901760 : Nat).testBit (2 * wp t + rk t) = true := by
  have := rk_lt t; have := W.wp_lt t
  exact (by decide : ∀ j < 32, 16 ≤ j → (4294901760 : Nat).testBit j = true) _ (by omega) (by omega)
/-- How many of barrier 1's phases a lane of the first part, or of the epilogue, has been through. -/
theorem lap1 {m : Nat} (hw : wp t < 4) (hi : i < (W.runs t).length) (hp : W.Past t i) (h : tab b1D (W.pc t i) = some (m : Int)) (hl : W.pc t i < 6503 := by omega) : cntL (barLs 1) (W.st t) i = m :=
  lapX (b := 1) t1.1 (by decide) (mask_low hw) shuns_nil hi hp h hl
theorem lap1' {m : Nat} (hw : 8 ≤ wp t) (hi : i < (W.runs t).length) (hp : W.Past t i) (h : tab b1E (W.pc t i) = some (m : Int)) (hl : W.pc t i < 6503 := by omega) : cntL (barLs 1) (W.st t) i = m :=
  lapX (b := 1) t1.2 (by decide) (mask_ep W hw) shuns_nil hi hp h hl
/-- Who stands at a line of barrier 1 is of the first part at 530 and 784, of the epilogue at 3278 and 5803. -/
theorem bar1_part (hs : W.Stands t i) : (W.pc t i = 530 ∨ W.pc t i = 784 → wp t < 4) ∧ (W.pc t i = 3278 ∨ W.pc t i = 5803 → 8 ≤ wp t) := by
  have hr := role hs.lt hs.past (stand_lt hs)
  have h1 := W.wp_lt t; have h2 := rk_lt t
  have key : ∀ j < 32, ∀ p ∈ [530, 784, 3278, 5803], (roleAt p).testBit j = true → (p = 530 ∨ p = 784 → j < 8) ∧ (p = 3278 ∨ p = 5803 → 16 ≤ j) := by decide +kernel
  constructor <;> intro h
  · have := (key _ (by omega) _ (by simp only [List.mem_cons]; tauto) hr).1 h; omega
  · have := (key _ (by omega) _ (by simp only [List.mem_cons]; tauto) hr).2 h; omega

variable (S : W.Stuck)
include S

/-- **Nobody halts before the first barrier of the pulls.** -/
theorem no_fore (hpc : W.pc t i ∈ [119, 146, 278, 319, 440, 491, 512, 588, 623, 981, 2721, 2743]) : ¬W.Rests t i := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc
  rcases hpc with h | h | h | h | h | h | h | h | h | h | h | h
  · exact not_open S.toStopped (by simp [h])
  · exact not_open S.toStopped (by simp [h])
  · exact not_open S.toStopped (by simp [h])
  · exact no_280 S.toStopped h
  · exact no_310 S.toStopped h
  · exact no_sum S.lone S.toSpoken (by simp [h])
  · exact no_sum S.lone S.toSpoken (by simp [h])
  · exact no_588 S.lone S.countsP S.toSpoken h
  · exact no_623 S.tot S.lone S.slotsP S.toSpoken h
  · exact no_981 S.lone S.countsP S.toSpoken h
  · exact no_sum S.lone S.toSpoken (by simp [h])
  · exact no_sum S.lone S.toSpoken (by simp [h])

theorem come_364 (hw : wp t < 4) : W.Comes t 530 0 :=
  all_come S.toStopped (P := fun t => wp t < 4) (fun h h' => h.2 ▸ h') tog1.1 tog1.2.1 (fun {t i} hw hs => stand_ahead a364 (mask_low hw) shuns_nil hs fun hr h => no_fore S (by simp only [List.mem_cons] at h ⊢; tauto) hr) (by decide) t hw
theorem come_2758 (hw : 8 ≤ wp t) : W.Comes t 3278 0 :=
  all_come S.toStopped (P := fun t => 8 ≤ wp t) (fun h h' => h.2 ▸ h') tog1.2.2.1 tog1.2.2.2.1 (fun {t i} hw hs => stand_ahead a2758 (mask_ep W hw) shuns_nil hs fun hr h => no_fore S (by simp only [List.mem_cons] at h ⊢; tauto) hr) (by decide) t hw
/-- **Nobody halts at the first barrier of the pulls.** -/
theorem no_first (hpc : W.pc t i = 530 ∨ W.pc t i = 3278) : ¬W.Rests t i := fun h => by
  have hs : W.Stands t i := .inl h
  have hw : wp t ∈ barW (1 : Fin 16) := bar_warp (b := 1) hs (by rcases hpc with h | h <;> rw [h] <;> decide) (by rcases hpc with h | h <;> rw [h] <;> decide +kernel)
  refine no_bar S.toStopped (b := 1) (m := 0) (fun u hu hw => ?_) h (by rcases hpc with h | h <;> rw [h] <;> decide) hw (by
    rcases hpc with h | h
    exacts [lap1 ((bar1_part hs).1 (.inl h)) hs.lt hs.past (by rw [h]; decide), lap1' ((bar1_part hs).2 (.inl h)) hs.lt hs.past (by rw [h]; decide)])
  rcases in1.1 hw with hw | ⟨hw, -⟩
  · obtain ⟨i', h1, h2, h3, -, h5⟩ := come_364 S hw
    exact ⟨i', h1, h2, by rw [h3]; decide, lap1 hw h1 h2 (by rw [h3]; decide), h5⟩
  · obtain ⟨i', h1, h2, h3, -, h5⟩ := come_2758 S hw
    exact ⟨i', h1, h2, by rw [h3]; decide, lap1' hw h1 h2 (by rw [h3]; decide), h5⟩

end World
end Lachesis.MegaMoeEightGpus
