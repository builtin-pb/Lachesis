import Kernels.FA4SplitContext.CombineGroups

/-! # Matching the consumer with its own fill and four group commits -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare
open Dispatch (Location)

variable {S : Launches} {c : Call} {p a : Launched} {t : S.Thread}
  {i j n d b k : Nat} {R : Replies}

theorem closed (small : R.trips (c.count b) ≤ 9) (hi : i < R.trips (c.count b)+3) :
    ∃ pc, (trace t c p a b R)[close R t c p a b i]? = some (commit pc) := by
  rcases lt_or_ge i 3 with low|high
  · exact initial_commit _ _ _ _ _ _ low
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le high
  rw [Nat.add_comm 3] at hi ⊢
  exact ⟨_,from_strip small (strip_commit (show k < R.trips (c.count b) by omega)).1⟩

theorem scheduled (small : R.trips (c.count b) ≤ 9) (hi : i < R.trips (c.count b)) :
    Commits (trace t c p a b R) (close R t c p a b i-1) (close R t c p a b (i+3)+2) := by
  obtain ⟨p₁,c₁⟩ := closed (t:=t) (p:=p) (a:=a) small (by omega : i < R.trips (c.count b)+3)
  obtain ⟨p₂,c₂⟩ := closed (t:=t) (p:=p) (a:=a) small (by omega : i+1 < R.trips (c.count b)+3)
  obtain ⟨p₃,c₃⟩ := closed (t:=t) (p:=p) (a:=a) small (by omega : i+2 < R.trips (c.count b)+3)
  obtain ⟨p₄,c₄⟩ := closed (t:=t) (p:=p) (a:=a) small (by omega : i+3 < R.trips (c.count b)+3)
  have strict := close_strict R t c p a b
  have pos := strict.monotone (Nat.zero_le i)
  rw [close] at pos
  refine ⟨_,_,_,_,close R t c p a b (i+3)+1,p₁,p₂,p₃,p₄,(site (which (R.trips (c.count b)) i)).close+1,
    ?_,?_,?_,?_,?_,?_,c₁,c₂,c₃,c₄,?_⟩
  · omega
  · exact strict (Nat.lt_succ_self _)
  · exact strict (Nat.lt_succ_self _)
  · exact strict (Nat.lt_succ_self _)
  · omega
  · omega
  rw [close,Nat.add_assoc]
  exact from_strip small (strip_commit hi).2

theorem vector_entry (small : R.trips (c.count b) ≤ 9)
    (hi : i < R.trips (c.count b)) (live : i < c.count b) :
    ∃ pc, (trace t c p a b R)[close R t c p a b i-1]? =
      some (transfer pc ((blocks R c p t b).src i) (stage t i)) := by
  rcases lt_or_ge i 3 with low|high
  · interval_cases i <;> rw [close]
    · refine ⟨223,?_⟩
      rw [trace,show (CScan.front t c p a b).length+3-1 =
          (CScan.front t c p a b).length+2 by omega,
        List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
      rfl
    · refine ⟨231,?_⟩
      rw [trace,if_pos live,Nat.add_sub_cancel,List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      simp only [Replies.suffix,beginning,first_groups,candidate,if_pos live]
      rfl
    refine ⟨240,?_⟩
    have one : 1 < c.count b := by omega
    rw [trace,first_eq,if_pos live,if_pos one]
    rw [show (CScan.front t c p a b).length+7+1+1-2-1 =
        (CScan.front t c p a b).length+6 by omega,
      List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    simp only [Replies.suffix,beginning,first_groups,candidate,if_pos live,if_pos one]
    rfl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le high
  rw [Nat.add_comm 3] at hi ⊢
  let B := blocks R c p t b
  let n := R.trips (c.count b)
  have eq : close R t c p a b (k+3)-1 = secondBar t c p a b+2+(closeAt B n k-1) := by
    rw [close]
    change secondBar t c p a b+2+closeAt B n k-1 = _
    unfold closeAt
    omega
  rw [eq]
  exact ⟨_,from_strip small (strip_copy (by omega : k < R.trips (c.count b)) hi)⟩

theorem after_start (hi : 3 ≤ i) :
    secondBar t c p a b < close R t c p a b i-1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm 3,close]
  omega

end Lachesis.FA4SplitContext.Combine
