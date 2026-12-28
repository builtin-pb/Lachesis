import Kernels.SpeculativeTree.FinePhaseSites
import Kernels.SpeculativeTree.ChunkCompare

/-! # The sites with a value to send are not barrier sites -/

namespace Lachesis.SpeculativeTree.Fine
open Front

private def operandSites : List Nat :=
  [363,367,371,375,379,
   442,447,452,457,462,467,471,476,481,486,491,
   512,515,518,521,524,528,532,536,540,544,611]

set_option maxHeartbeats 650000

private theorem operand_site {x : Batch} {b w m : Nat} {f : Nat → Nat}
    (h : sends x b w m = some f) : meetingPC x b w m ∈ operandSites := by
  by_cases hc : CoarseStage.crossing x b = none
  · simp [sends,hc] at h
  rcases lt_or_ge m 21 with lt|ge
  · interval_cases m <;> simp [sends,hc] at h <;> simp [meetingPC,hc] <;> decide
  have elim : ¬m < 2 ∧ ¬m < 7 ∧ ¬m < 9 ∧ ¬m < 15 ∧ ¬m < 20 ∧ m ≠ 20 := by omega
  obtain ⟨e₂,e₇,e₉,e₁₅,e₂₀,e⟩ := elim
  by_cases hw : w = 0
  · by_cases less : m < 31
    · interval_cases m <;> simp [meetingPC,hc,hw] <;> decide
    have q : ¬m < 26 := by omega
    simp [sends,hc,hw,e₂,e₇,e₉,e₁₅,e₂₀,e,less,q] at h
    obtain ⟨⟨he,rfl⟩,_⟩ := h
    simp [meetingPC,hc,hw,he]; decide
  · simp [sends,hc,hw,e₂,e₇,e₉,e₁₅,e₂₀,e] at h
    obtain ⟨⟨he,rfl⟩,_⟩ := h
    simp [meetingPC,hc,hw,he]; decide

theorem free {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread}
    (H : History S programs n calls) (ht : t.1.val%3 = 2)
    {x : Batch} {b w m : Nat} {f : Nat → Nat} (h : sends x b w m = some f) :
    ¬ Meet.IsBar (S:=S) t (meetingPC x b w m) := by
  have p := operand_site h
  generalize meetingPC x b w m = pc at p ⊢
  simp only [operandSites,List.mem_cons,List.not_mem_nil,or_false] at p
  have hp : Nat.blt pc 681 = true := by rw [Nat.blt_eq]; omega
  rw [Meet.IsBar,(H.final_text (t:=t) ht).code hp]
  intro eq
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases eq

end Lachesis.SpeculativeTree.Fine
