import Kernels.MoeDispatch.Launch.Address

/-! # The four payloads, at launch stride and at capacity

A live row has a positive address even in a workspace mapped at zero.
The payload arrays for this call end before the first combine flag. -/

namespace Lachesis.Dispatch
open Front

theorem width_cases {p : Nat} (hp : p < 4) :
    width p = 7168 ∨ width p = 224 ∨ width p = 32 := by
  interval_cases p <;> decide

theorem width_block {p : Nat} (hp : p < 4) : 32 ∣ width p := by
  rcases width_cases hp with h|h|h <;> rw [h] <;> decide

namespace At
variable {c m p : Nat}

theorem control_le (c : Nat) : 256 ≤ indices c := by
  unfold indices align ranks
  omega

theorem ranks_le (c : Nat) : ranks + 32*c ≤ indices c := by
  unfold indices align
  omega

theorem indices_le (c : Nat) : indices c + 32*c ≤ payload c := by
  unfold payload align
  omega

theorem payload_le (c m p : Nat) : payload c ≤ array c m p := Nat.le_add_right _ _

theorem array_end (hp : p < 4) : array c m p + 8*m*width p = array c m (p+1) := by
  have len : p < widths.length := hp
  rw [array, array, List.take_add_one, List.getElem?_eq_getElem len, List.sum_append, Option.toList_some, List.sum_singleton]
  simp [width,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem len,Nat.mul_add,Nat.add_assoc]

theorem array_le {p q : Nat} (h : p ≤ q) (hq : q ≤ 4) : array c m p ≤ array c m q := by
  induction q, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [← array_end (show k < 4 by omega)]
    exact le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem payload_end (m c : Nat) : array c m 4 = payload c + 8*m*7456 := by rfl

theorem array_before (hm : m ≤ c) (hp : p < 4) :
    array c m p + 8*m*width p ≤ combine c 0 := by
  rw [array_end hp]
  refine le_trans (array_le hp le_rfl) ?_
  unfold combine
  rw [payload_end,payload_end]
  omega

theorem combine_le (c : Nat) : combine c 8 ≤ contributions c := by
  unfold contributions align
  omega

theorem array_size (hm : m ≤ c) (hp : p < 4) :
    array c m p + 8*m*width p ≤ size c := by
  have := combine_le c
  have z := array_before hm hp
  unfold combine at *
  unfold size
  omega

theorem ranks_size (c : Nat) : indices c + 32*c ≤ size c := by
  have h := array_size (c := c) (m := 0) (by omega) (p := 0) (by decide)
  exact le_trans (indices_le c) (by simpa [array] using h)

theorem array_aligned (c m p : Nat) : 16 ∣ array c m p := by
  have : 32 ∣ (widths.take p).sum := by
    by_cases hp : p ≤ 4
    · interval_cases p <;> decide
    · rw [List.take_of_length_le (show widths.length ≤ p from by change 4 ≤ p; omega)]
      decide
  obtain ⟨k,hk⟩ := this
  unfold array payload align
  rw [hk,Nat.mul_left_comm (8*m) 32]
  omega

end At
end Lachesis.Dispatch
