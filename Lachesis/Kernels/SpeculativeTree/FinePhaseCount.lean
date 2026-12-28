import Kernels.SpeculativeTree.FinePhaseSites

/-! # The barrier count in terms of the warp meeting number

Shuffle and redux consume meeting numbers but no barrier phases. Warp
zero has ten additional meetings. On a miss each warp has a final
redux and the block takes one additional barrier. -/

namespace Lachesis.SpeculativeTree.Fine
open Front
open CoarseStage (crossing)

def countBars (x : Batch) (b w m : Nat) :=
  let z := if w = 0 then 32 else 22
  if m ≤ 2 ∨ crossing x b = none then m
  else if m ≤ 7 then 2
  else if m ≤ 8 then 3
  else if m ≤ 20 then 4
  else if m < z then 5
  else if z+3 < m ∧ index x b = x.vocab then 5+(m-z)
  else 6+(m-z)

def barrierSite (x : Batch) (b p : Nat) :=
  if p = 0 then 145
  else if p = 1 then 291
  else if crossing x b = none then 661
  else if p = 2 then 389
  else if p = 3 then 434
  else if p = 4 then 495
  else if p = 5 then 549
  else if p = 6 then 572
  else if p = 7 then 581
  else if p = 8 then 594
  else if p = 9 ∧ index x b = x.vocab then 615
  else if p = 9 ∨ (p = 10 ∧ index x b = x.vocab) then 660
  else 661

set_option maxHeartbeats 1000000

variable {x : Batch} {b w m : Nat}

theorem count_step (x : Batch) (b w m : Nat) :
    countBars x b w (m+1) = countBars x b w m + if (sends x b w m).isSome then 0 else 1 := by
  by_cases hc : crossing x b = none
  · simp [countBars,sends,hc]
  rcases lt_or_ge m 21 with h|h
  · interval_cases m <;> simp [countBars,sends,hc]
    split <;> omega
  have a : ¬m < 2 ∧ ¬m < 7 ∧ ¬m < 9 ∧ ¬m < 15 ∧ ¬m < 20 ∧ m ≠ 20 := by omega
  obtain ⟨e₂,e₇,e₉,e₁₅,e₂₀,e⟩ := a
  have k : ∀ j, 21 ≤ j → ¬j ≤ 2 ∧ ¬j ≤ 7 ∧ ¬j ≤ 8 ∧ ¬j ≤ 20 := by intros; omega
  obtain ⟨a,b',c,d⟩ := k m h
  obtain ⟨a',b'',c',d'⟩ := k (m+1) (by omega)
  by_cases hw : w = 0
  · rcases lt_or_ge m 26 with lt|le
    · simp [sends,countBars,hc,hw,e₂,e₇,e₉,e₁₅,e₂₀,e,a,b',c,d,a',b'',c',d',lt]
      simp [show m+1 < 32 by omega, show m < 32 by omega]
    by_cases l : m < 31
    · simp [sends,countBars,hc,hw,e₂,e₇,e₉,e₁₅,e₂₀,e,a,b',c,d,a',b'',c',d',l,not_lt.mpr le]
      simp [show m+1 < 32 by omega, show m < 32 by omega]
    by_cases miss : index x b = x.vocab <;> by_cases u : m = 35 <;>
      simp [sends,countBars,hc,hw,miss,e₂,e₇,e₉,e₁₅,e₂₀,e,a,b',c,d,a',b'',c',d',l,not_lt.mpr le,u] <;>
      split_ifs <;> omega
  by_cases miss : index x b = x.vocab <;> by_cases u : m = 25 <;>
    simp [sends,countBars,hc,hw,miss,e₂,e₇,e₉,e₁₅,e₂₀,e,a,b',c,d,a',b'',c',d',u] <;>
    split_ifs <;> omega

theorem count_mono (x : Batch) (b w : Nat) : Monotone (countBars x b w) :=
  monotone_nat_of_le_succ fun m => by rw [count_step]; omega

theorem site_of_bar {S : Launches} {t : S.Thread} (hm : m < lastMeet x t + 1)
    (h : sends x t.2.1.val (t.2.2.val/32) m = none) :
    meetingPC x t.2.1.val (t.2.2.val/32) m =
      barrierSite x t.2.1.val (countBars x t.2.1.val (t.2.2.val/32) m) := by
  by_cases hc : crossing x t.2.1.val = none
  · simp [lastMeet,hc] at hm
    interval_cases m <;> simp [meetingPC,barrierSite,countBars,hc]
  rcases lt_or_ge m 21 with lt|ge
  · interval_cases m <;> simp [sends,hc] at h <;> simp [meetingPC,barrierSite,countBars,hc]
  by_cases hw : t.2.2.val < 32
  · have hw' : t.2.2.val/32 = 0 := by omega
    have lo : 31 ≤ m := by
      by_contra! q
      interval_cases m <;> simp [sends,hc,hw'] at h
    by_cases miss : index x t.2.1.val = x.vocab <;>
      simp [lastMeet,warpMeets,hc,hw,miss] at hm <;>
      interval_cases m <;> simp [sends,hc,hw',miss] at h <;>
      simp [meetingPC,barrierSite,countBars,hc,hw',miss]
  have hw' : t.2.2.val/32 ≠ 0 := by omega
  by_cases miss : index x t.2.1.val = x.vocab <;>
    simp [lastMeet,warpMeets,hc,hw,miss] at hm <;>
    interval_cases m <;> simp [sends,hc,hw',miss] at h <;>
    simp [meetingPC,barrierSite,countBars,hc,hw',miss]

end Lachesis.SpeculativeTree.Fine
