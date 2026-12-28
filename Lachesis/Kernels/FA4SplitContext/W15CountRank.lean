import Kernels.FA4SplitContext.CombinePoint

/-! # The ordinal of each actual meeting up to a waiting record

The action at the boundary may have offered without obtaining a reply.
The preceding actions have ordinals fixed by the same simulated prefix.
-/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Prepare
open Dispatch (Record Location)

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {xs : List (Entry Location)} {n i j k m : Nat}
  {z : State} {x : Entry Location} {r : Record}
  {P : Combine.Path H t xs z n}

theorem meetings_append (es xs : List (Entry Location)) :
    meetings (es ++ xs) = meetings es + meetings xs := by simp [meetings]

theorem before_meet (h : xs[i]? = some x) (ix : i < j) :
    meetings (xs.take i) + x.meets ≤ meetings (xs.take j) := by
  have eq : xs.take j = xs.take i ++ (xs.take j).drop i := by
    have same : (xs.take j).take i = xs.take i := by rw [List.take_take,Nat.min_eq_left ix.le]
    exact (List.take_append_drop i _).symm.trans (congrArg (· ++ (xs.take j).drop i) same)
  rw [eq,meetings_append]
  have ok : (xs.take j)[i]? = some x := by rwa [List.getElem?_take_of_lt ix]
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp ok
  rw [List.drop_eq_getElem_cons hi]
  simp [meetings]

theorem ordinal {m : Nat} (one : ∀ x ∈ xs, x.meets ≤ 1) (hlt : m < meetings xs) :
    ∃ j x, xs[j]? = some x ∧ meetings (xs.take j) = m ∧ x.meets = 1 := by
  induction xs generalizing m with
  | nil => simp [meetings] at hlt
  | cons x xs ih =>
    have head := one x (by simp)
    have eq : meetings (x::xs) = x.meets + meetings xs := rfl
    rw [eq] at hlt
    by_cases pre : m < x.meets
    · exact ⟨0,x,rfl,by rw [show m=0 by omega]; rfl,by omega⟩
    obtain ⟨j,y,hy,rank,yes⟩ :=
      ih (m:=m-x.meets) (fun z hz => one z (List.mem_cons_of_mem _ hz)) (by omega)
    refine ⟨j+1,y,hy,?_,yes⟩
    change x.meets + meetings (xs.take j) = m
    omega

end Lachesis.FA4SplitContext.W15
