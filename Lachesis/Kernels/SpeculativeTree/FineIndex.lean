import Kernels.SpeculativeTree.FineResult

/-! # From changes to the first hit

The comparison sequence need not be monotone. No change can precede
the first true bit, and that first true bit itself proposes an index. -/

namespace Lachesis.SpeculativeTree.Fine
open CoarseStage (crossing)
variable {x : Batch} {b c z : Nat}

private theorem earlier (hc : crossing x b = some c)
    (ha : 4096*c ≤ z) (hb : z < 4096*(c+1)) (hz : z < index x b) : ¬hit x b c z := by
  have hv := hz.trans_le (index_le x b)
  have hm : z ∈ List.range' (4096*c) (min x.vocab (4096*(c+1))-4096*c) :=
    List.mem_range'_1.mpr ⟨ha,by omega⟩
  rw [index,hc,Option.bind_some] at hz
  cases h : first x b c with
  | none => exact List.find?_eq_none.mp h _ hm
  | some i =>
    rw [h,Option.getD_some] at hz
    unfold first at h
    obtain ⟨_,xs,ys,hs,hno⟩ := List.find?_eq_some_iff_append.mp h
    have ord : (List.range' (4096*c) (min x.vocab (4096*(c+1))-4096*c)).Pairwise (· < ·) :=
      List.pairwise_lt_range' 1
    rw [hs] at hm ord
    rcases List.mem_append.mp hm with hh | hh
    · simpa using hno z hh
    rcases List.mem_cons.mp hh with he | he
    · omega
    have := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 z he
    omega

private theorem prev_false (hc : crossing x b = some c)
    (hb : z < 4096*(c+1)) (hz : z ≤ index x b) :
    (decide (4096*c < z) && hit x b c (z-1)) = false := by
  by_cases h : 4096*c < z
  · simp [earlier hc (z:=z-1) (by omega) (by omega) (by omega)]
  · simp [h]

theorem index_minimal (hc : crossing x b = some c)
    (ha : 4096*c ≤ z) (hb : z < 4096*(c+1)) (hz : changeAt x b c z) : index x b ≤ z := by
  by_contra! he
  simp [changeAt,earlier hc ha hb he,prev_false hc hb he.le] at hz

theorem index_attained (hc : crossing x b = some c) (hi : index x b ≠ x.vocab) :
    4096*c ≤ index x b ∧ index x b < 4096*(c+1) ∧ changeAt x b c (index x b) := by
  have h : first x b c = some (index x b) := by
    rw [index,hc,Option.bind_some] at hi ⊢
    cases he : first x b c with
    | none => rw [he,Option.getD_none] at hi; contradiction
    | some z => rfl
  have hm := List.mem_range'_1.mp (List.mem_of_find?_eq_some h)
  have hb : index x b < 4096*(c+1) := by omega
  refine ⟨hm.1,hb,?_⟩
  rw [changeAt,prev_false hc hb le_rfl,List.find?_some h]
  rfl

end Lachesis.SpeculativeTree.Fine
