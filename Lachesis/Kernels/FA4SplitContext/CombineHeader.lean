import Kernels.FA4SplitContext.CombineGroups

/-! # No other transfer in the prefetch prologue -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p a : Launched} {t : S.Thread}
  {i j n d b k m : Nat} {R : Replies} {x : Entry Location} {r : Record}

private def earlyEnd (d : Nat) : Nat → Nat
  | 0 => 3
  | 1 => 4+(if 1 < d then 1 else 0)
  | _+2 => 5+(if 1 < d then 1 else 0)+(if 2 < d then 1 else 0)

private theorem early_eq (hk : k < 3) :
    close R t c p a b k = (CScan.front t c p a b).length + earlyEnd (c.count b) k := by
  interval_cases k <;> simp only [close,earlyEnd,first_eq] <;> omega

set_option maxHeartbeats 1100000 in
private theorem from_first {src dst : Nat → List Location}
    (hx : (commit 185 :: first_groups d src dst)[i]? = some x)
    (shape : x.shape m r) (unit : r.unit ≠ []) :
    ∃ k < 3, i+2 = earlyEnd d k ∧ ∃ v, r = copiedBytes (src k) (dst k) v := by
  simp only [first_groups,candidate] at hx
  split_ifs at hx
  all_goals
    have small := (List.getElem?_eq_some_iff.mp hx).1
    simp only [List.length_append,List.length_cons,List.length_nil] at small
    interval_cases i <;> simp at hx <;> subst x
  all_goals
    first
    | solve | cases shape; exact (unit rfl).elim
    | skip
  all_goals
    obtain ⟨v,rfl⟩ := shape
    first
    | exact ⟨0,by decide,rfl,v,rfl⟩
    | exact ⟨1,by decide,by simp [earlyEnd, *],v,rfl⟩
    | exact ⟨2,by decide,by simp [earlyEnd, *],v,rfl⟩

theorem header_copy (hi : i < firstBar t c p a b)
    (hx : (trace t c p a b R)[i]? = some x) (shape : x.shape m r) (unit : r.unit ≠ []) :
    (∃ v, r = copiedBytes (log_source c p.ℓ b t.2.2.val (startRow c t b))
      (localBytes t (4*slot t.2.2.val) 4) v) ∨
    ∃ k < 3, i+1 = close R t c p a b k ∧
      ∃ v, r = copiedBytes ((blocks R c p t b).src k) (stage t k) v := by
  rcases Nat.lt_trichotomy i (CScan.front t c p a b).length with small|rfl|large
  · rw [trace,List.getElem?_append_left small] at hx
    obtain ⟨_,_,_,_,bad⟩ := CScan.front_perm (P:=fun _ _ => False) x
      (List.mem_of_getElem? hx) shape unit
    exact bad.elim
  · cases Option.some.inj (log_index.symm.trans hx)
    unfold initialLog logs at shape
    split at shape
    · exact .inl shape
    cases shape
    exact (unit rfl).elim
  right
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show (CScan.front t c p a b).length+1 ≤ i from large)
  rw [firstBar,early,beginning,List.length_append,List.length_cons] at hi
  rw [trace,Nat.add_assoc,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    Nat.add_comm 1] at hx
  let src := (blocks R c p t b).src
  let ys := commit 185 :: first_groups (c.count b) src (stage t)
  change ((initialLog c p t b :: ys) ++ _)[j+1]? = some x at hx
  have bound : j < ys.length := by
    change _ < (CScan.front t c p a b).length + (ys.length+1) at hi
    omega
  rw [List.cons_append,List.getElem?_cons_succ,List.getElem?_append_left bound] at hx
  obtain ⟨k,hk,eq,v,hr⟩ := from_first hx shape unit
  exact ⟨k,hk,by rw [early_eq hk]; omega,v,hr⟩

end Lachesis.FA4SplitContext.Combine
