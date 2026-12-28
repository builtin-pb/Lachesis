import Kernels.FA4SplitContext.MatrixOrder
import Kernels.FA4SplitContext.MatrixWalk

/-! # Both query waits precede F2568 and both final matrix commits

Output half zero spans all of query zero and the start of query one.
The protection must include query one even at the first commit. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Overlay
open Front Flow Prepare Tile
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f : Launched} {t : S.Thread}
  {b : Nat}

private theorem embed {α : Type} {xs ys : List α} (h : List.Sublist xs ys) :
    ∃ ι : Nat → Nat, StrictMono ι ∧ ∀ i a, xs[i]?=some a → ys[ι i]?=some a := by
  induction h with
  | slnil => exact ⟨id,strictMono_id,by simp⟩
  | cons _ _ ih =>
    obtain ⟨ι,lt,h⟩ := ih
    exact ⟨fun i => ι i+1,fun _ _ k => Nat.succ_lt_succ (lt k),
      fun i a hx => by rw [List.getElem?_cons_succ]; exact h i a hx⟩
  | cons_cons _ _ ih =>
    obtain ⟨ι,lt,h⟩ := ih
    refine ⟨fun | 0 => 0 | i+1 => ι i+1,?_,?_⟩
    · rintro (_|i) (_|j) h
      · cases h
      · exact Nat.zero_lt_succ _
      · cases h
      exact Nat.succ_lt_succ (lt (Nat.lt_of_succ_lt_succ h))
    rintro (_|i) a ha
    · exact ha
    exact h i a ha

def sites (x : Nat) : List (Entry Location) :=
  [observe 1608 (shared x 0 8) false,
   observe 1702 (shared x 8 8) false,
   fenceAt 2062 (.thread .release .cta),
   Matrix.signal 2066 x 16, Matrix.signal 2070 x 24,
   Matrix.signal 2110 x 160, Matrix.signal 2140 x 168]

def Schedule (c : FA4SplitContext.Call) (p f : Launched) (t : S.Thread)
    (b : Nat) (ι : Nat → Nat) : Prop :=
  StrictMono ι ∧ ∀ i a, (sites t.2.1.val)[i]?=some a →
    (Matrix.working c p f t b)[ι i]?=some a

theorem schedule
    (win : Fin.ofNat 32 (f.ℓ.leader t.2.1.val (t.2.2.val/32) full) = (S.prog.env t).lane) :
    ∃ ι, Schedule c p f t b ι := by
  have h := Matrix.order (e:=S.prog.env t) (winner:=(S.prog.env t).lane)
    (x:=t.2.1.val) (i:=0) (k:=0) (t:=Matrix.iterations c t.2.1.val b)
  simp only [Matrix.only,↓reduceIte,List.cons_append,List.nil_append] at h
  apply embed (xs:=sites t.2.1.val) (ys:=Matrix.working c p f t b)
  rw [Matrix.working,win]
  refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
  refine List.Sublist.trans ?_ (List.sublist_append_left _ _)
  exact List.Sublist.append (List.nil_sublist _) h

end Lachesis.FA4SplitContext.Corr.Fix.Overlay

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Overlay.schedule
