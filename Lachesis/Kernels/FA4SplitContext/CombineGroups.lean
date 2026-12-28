import Kernels.FA4SplitContext.CombineBetween
import Kernels.FA4SplitContext.CombinePosts
import Kernels.FA4SplitContext.CombineStrip
import Kernels.FA4SplitContext.CombineCommits

/-! # Group numbers in the vector ring

Groups 0 through 2 are the unconditional commits in the prologue.
Thereafter group k+3 is closed in iteration k.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare
open Dispatch (Location)

variable {S : Launches} {c : Call} {p a : Launched} {t : S.Thread}
  {i j n d b k : Nat} {R : Replies}

def blocks (R : Replies) (c : Call) (p : Launched) (t : S.Thread) (b : Nat) :=
  R.loop c p.ℓ t (token c t b) (head c t b)

noncomputable def close (R : Replies) (t : S.Thread) (c : Call) (p a : Launched) (b : Nat) :
    Nat → Nat
  | 0 => (CScan.front t c p a b).length+3
  | 1 => (CScan.front t c p a b).length+4+(if 1 < c.count b then 1 else 0)
  | 2 => firstBar t c p a b-2
  | k+3 => secondBar t c p a b+2+closeAt (blocks R c p t b) (R.trips (c.count b)) k

theorem first_eq :
    firstBar t c p a b = (CScan.front t c p a b).length + 7 +
      (if 1 < c.count b then 1 else 0) + (if 2 < c.count b then 1 else 0) := by
  simp only [firstBar,early,beginning,first_groups,candidate]
  split_ifs <;> simp <;> omega

theorem close_strict (R : Replies) (t : S.Thread) (c : Call) (p a : Launched) (b : Nat) :
    StrictMono (close R t c p a b) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have eq := first_eq (t:=t) (c:=c) (p:=p) (a:=a) (b:=b)
  have later := second_gt t c p a b
  cases i with
  | zero => rw [close,close]; omega
  | succ i =>
    cases i with
    | zero => rw [close,close]; omega
    | succ i =>
      cases i with
      | zero => rw [close,close]; omega
      | succ k =>
        rw [close,close]
        simp only [closeAt,spot_next]
        omega

theorem close_gap {s : Nat} (live : s < R.trips (c.count b)) (lt : k < s-3) :
    close R t c p a b (k+3)+2 < close R t c p a b s - 1 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ s by omega)
  rw [Nat.add_comm 3] at live lt ⊢
  have next := (close_strict R t c p a b).monotone (show k+1+3 ≤ s+3 by omega)
  have eq (j : Nat) : close R t c p a b (j+3) = secondBar t c p a b+2+
      closeAt (blocks R c p t b) (R.trips (c.count b)) j := rfl
  rw [eq (k+1)] at next
  simp only [closeAt,spot_next,if_pos (by omega : k+1+3 < R.trips (c.count b))] at next
  rw [eq k,closeAt]
  omega

theorem pipeline_drop (small : R.trips (c.count b) ≤ 9) :
    (trace t c p a b R).drop (secondBar t c p a b + 2) =
      strip (blocks R c p t b) (R.trips (c.count b)) (R.trips (c.count b)) ++
      closing (blocks R c p t b) (R.trips (c.count b))
        (outputBytes c p.ℓ t.2.2.val (token c t b) (head c t b) 0)
        (outputBytes c p.ℓ t.2.2.val (token c t b) (head c t b) 4) := by
  rw [← List.drop_drop,after_posts]
  simp only [List.drop_succ_cons,List.drop_zero,Replies.ending,pipeline_eq _ small,blocks]

theorem from_strip {x : Entry Location} (small : R.trips (c.count b) ≤ 9)
    (hi : (strip (blocks R c p t b) (R.trips (c.count b)) (R.trips (c.count b)))[i]? = some x) :
    (trace t c p a b R)[secondBar t c p a b+2+i]? = some x := by
  rw [← List.getElem?_drop,pipeline_drop small,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1,hi]

theorem initial_commit (R : Replies) (t : S.Thread) (c : Call) (p a : Launched) (b : Nat) (hi : i < 3) :
    ∃ pc, (trace t c p a b R)[close R t c p a b i]? = some (commit pc) := by
  interval_cases i <;> rw [close]
  · refine ⟨224,?_⟩
    rw [trace,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    rfl
  · refine ⟨232,?_⟩
    rw [trace,Nat.add_assoc,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
    simp only [Replies.suffix,beginning,first_groups,candidate]
    split <;> rfl
  refine ⟨241,?_⟩
  rw [trace,first_eq]
  rw [show (CScan.front t c p a b).length + 7 + (if 1 < c.count b then 1 else 0) +
      (if 2 < c.count b then 1 else 0) - 2 = (CScan.front t c p a b).length +
      (5 + (if 1 < c.count b then 1 else 0) + (if 2 < c.count b then 1 else 0)) by omega]
  rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  simp only [Replies.suffix,beginning,first_groups,candidate]
  split_ifs <;> rfl

end Lachesis.FA4SplitContext.Combine
