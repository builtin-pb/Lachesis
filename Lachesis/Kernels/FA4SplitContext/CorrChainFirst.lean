import Kernels.FA4SplitContext.CorrChainBlank

/-! # The first product on either half starts with a zero accumulator
This holds also on the last-pair path used for one key tile. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Guard
open Front Flow Prepare Tile Matrix
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f : Launched} {t : S.Thread}
  {e : Env Reg Location} {x u n b : Nat}
  {y : Entry Location} {xs ys : List (Entry Location)}

def First (x u : Nat) (xs : List (Entry Location)) :=
  ∃ i pc, xs[i]?=some (Matrix.sum pc x u 1 0 false) ∧ Free x u (xs.take i)

namespace First

theorem before (pre : Free x u xs) (first : First x u ys) : First x u (xs++ys) := by
  obtain ⟨i,pc,at_,blank⟩ := first
  refine ⟨xs.length+i,pc,?_,?_⟩
  · rwa [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  rw [List.take_append,List.take_of_length_le (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  exact Free.append.mpr ⟨pre,blank⟩

theorem tail (first : First x u xs) : First x u (xs++ys) := by
  obtain ⟨i,pc,at_,blank⟩ := first
  have bound := (List.getElem?_eq_some_iff.mp at_).1
  exact ⟨i,pc,by rwa [List.getElem?_append_left bound],
    by rwa [List.take_append_of_le_length bound.le]⟩

private theorem wait {pc o odd} (h : o<128+8*u) :
    Blank x u (observe pc (shared x o 8) odd) := Blank.check (by omega)

attribute [local simp] Free.append Free.cons Free.nil Free.scores Free.give Blank.swap Blank.fence
  Blank.low Blank.post

private theorem scores (hu : u<2) :
    Free x u (initialScores e e.lane x 0 0 ++ nextScores e e.lane x 0 0) := by
  simp [initialScores,nextScores,wait (o:=0) (u:=u) (by omega),wait (o:=8) (u:=u) (by omega),
    wait (o:=fullOff 0) (u:=u) (by unfold fullOff;omega)]

set_option maxHeartbeats 800000 in
private theorem rounds (hu : u<2) : First x u (Matrix.rounds e e.lane x 0 0 n) := by
  have ordinary {pc odd} (o : Nat) (small : o<128) :
      Blank x u (observe pc (shared x o 8) odd) := wait (by omega)
  rcases show u=0 ∨ u=1 by omega with rfl|rfl
  · cases n with
    | zero =>
      refine ⟨12,2095,by simp only [Matrix.rounds,lastPair,give,Matrix.sums,only,if_true];rfl,?_⟩
      simp [Matrix.rounds,lastPair,Matrix.sums,only,give,ordinary (fullOff 1) (by decide),
        ordinary 112 (by decide)]
    | succ n =>
      refine ⟨7,1827,by simp only [Matrix.rounds,lower,Matrix.sums,only,if_true];rfl,?_⟩
      simp [Matrix.rounds,lower,Matrix.sums,only,ordinary (fullOff 1) (by decide),ordinary 112 (by decide)]
  cases n with
  | zero =>
    refine ⟨25,2125,by simp only [Matrix.rounds,lastPair,give,Matrix.sums,only,if_true];rfl,?_⟩
    simp [Matrix.rounds,lastPair,Matrix.sums,only,give,ordinary (fullOff 1) (by decide),
      ordinary 112 (by decide),ordinary 120 (by decide),wait (u:=1) (o:=128) (by decide)]
  | succ n =>
    rw [Matrix.rounds]
    apply tail
    apply before
    · simp [lower,Matrix.sums,only,ordinary (fullOff 1) (by decide),ordinary (fullOff 2) (by decide),
        ordinary 112 (by decide),wait (u:=1) (o:=128) (by decide)]
    refine ⟨5,1950,by simp only [Matrix.upper,Matrix.sums,only,if_true];rfl,?_⟩
    simp [Matrix.upper,Matrix.sums,only,ordinary 120 (by decide)]

theorem working (hu : u<2) (won : Soft.lead f t=(S.prog.env t).lane) :
    First t.2.1.val u (Matrix.working c p f t b) := by
  unfold Soft.lead at won
  rw [Matrix.working,won,Matrix.visit]
  exact ((before Free.lead (before (scores hu) (rounds hu))).tail).tail

end First
end Lachesis.FA4SplitContext.Corr.Fix.Guard
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Guard.First.working
