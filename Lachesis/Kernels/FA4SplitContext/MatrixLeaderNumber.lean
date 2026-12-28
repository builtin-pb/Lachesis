import Kernels.FA4SplitContext.MatrixLeader
import Kernels.FA4SplitContext.MatrixIndexScore
import Kernels.FA4SplitContext.MatrixIndexValue

/-! # Static tile number agrees with the dynamic sequence number

A strictly increasing list of n marked records in a trace with exactly n
marks accounts for all of them, including any silent instruction gaps. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Exec Prepare
open Dispatch (Location Record)
open Corr.Fix (Block)
open Soft.Feed (MatrixLane Commit Received Port)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c} {x u j k i d : Nat}

namespace Leader
variable (L : Leader H B t)

private theorem rank {n : Nat} (f : Nat → Nat)
    (sorted : ∀ j k, j<k → k<n → f j < f k) (bound : ∀ j<n, f j < n)
    (hj : j<n) : f j = j := by
  have low : j≤f j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (sorted j _ (by omega) hj))
  have high (i : Nat) (hi : i<n) (le : j ≤ i) : f j + i ≤ f i + j := by
    induction i,le using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih =>
      have := ih (by omega)
      have := sorted i (i+1) (Nat.lt_succ_self _) hi
      omega
  have := high (n-1) (by omega) (by omega)
  have := bound (n-1) (by omega)
  omega

private theorem ordinal (test : Record → Bool) (place : Nat → Nat)
    (inc : ∀ j k, j<k → k<Soft.size B → place j < place k)
    (hit : ∀ j<Soft.size B, ∃ r, (H.runs t)[L.pos (place j)]? = some r ∧ test r ∧
      base c p t B.b + place j < (working c p f t B.b).length)
    (total : ((H.runs t).take (L.along.pos (working c p f t B.b).length)).countP test=Soft.size B)
    (hj : j<Soft.size B) :
    ((H.runs t).take (L.pos (place j))).countP test=j := by
  let cnt := fun i => ((H.runs t).take i).countP test
  have mono : Monotone cnt := by
    refine monotone_nat_of_le_succ ?_
    intro i
    unfold cnt
    rw [List.take_add_one,List.countP_append]
    exact Nat.le_add_right _ _
  have step (i : Nat) (hi : i<Soft.size B) (k : Nat) (lt : L.pos (place i)<k) :
      cnt (L.pos (place i)) < cnt k := by
    obtain ⟨r,hr,yes,_⟩ := hit i hi
    refine lt_of_lt_of_le ?_ (mono (show L.pos (place i)+1 ≤ k from lt))
    simp [cnt,List.take_add_one,hr,List.countP_append,yes]
  refine rank (fun i => cnt (L.pos (place i))) ?_ ?_ hj
  · intro i k lt hk
    exact step i (by omega) _ (L.strict (inc i k lt hk))
  intro i hi
  obtain ⟨_,_,_,lt⟩ := hit i hi
  exact (step i hi _ (L.along.strict lt)).trans_eq total

theorem post_number (hu : u<2) (hj : j<Soft.size B) :
    Soft.Feed.number H t (shared t.2.1.val (96+8*u) 8) (L.pos (Index.post u j))=j := by
  refine L.ordinal (Soft.Feed.commits (Soft.Feed.Port.score.fp t.2.1.val u)) (Index.post u)
    (fun _ _ h _ => Index.post_mono hu h) ?_
    (congrArg Prod.snd (L.number hu (w:=.lower) (by intro e; cases e))) hj
  intro i hi
  obtain ⟨_,at_⟩ := Index.post_at (S.prog.env t) t.2.1.val hu (L.fits hi)
  obtain ⟨_,r,hr,v,rfl⟩ := L.step at_
  exact ⟨_,hr,by simp [Soft.Feed.commits,Access.signal,Soft.Feed.Port.fp,Soft.Feed.Port.base],
    (List.getElem?_eq_some_iff.mp (L.get at_)).1⟩

def port (hi : Bool) : Soft.Feed.Port := if hi then .upper else .lower

theorem wait_number (hu : u<2) (hj : j<Soft.size B) (h : Bool) :
    Soft.Link.sequence H t 1 ((port h).fp t.2.1.val u)
      (L.pos (Index.wait (iterations c t.2.1.val B.b) u j h))=j := by
  refine L.ordinal (Soft.Link.mark 1 ((port h).fp t.2.1.val u)) (fun i => Index.wait (iterations c t.2.1.val B.b) u i h)
    (fun _ _ lt hk => Index.wait_mono hu (L.fits hk) lt h) ?_
    (congrArg Prod.fst (L.number hu (w:=port h) (by cases h <;> intro e <;> cases e))) hj
  intro i hi
  obtain ⟨_,at_⟩ := Index.wait_at (S.prog.env t) t.2.1.val hu (L.fits hi) h
  obtain ⟨_,r,hr,v,w,rfl⟩ := L.step at_
  exact ⟨_,hr,by cases h <;> simp [Soft.Link.mark,Soft.Link.indexed,port,Soft.Feed.Port.fp,Soft.Feed.Port.base],
    (List.getElem?_eq_some_iff.mp (L.get at_)).1⟩

end Leader
end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Leader.wait_number
