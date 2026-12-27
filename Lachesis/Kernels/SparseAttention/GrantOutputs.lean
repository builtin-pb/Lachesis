import Kernels.SparseAttention.GrantTransfer

/-! # Four output barriers, with or without accumulator reads -/

namespace Lachesis.SparseAttention.Grant.Checks
open Front

variable {k : KLaunch} {t : Thread k} {q : Tree} {n i j a r x y z : Nat}
    {s : Stage} {live : Bool}

private theorem send (more : Checks t.1 n s q) :
    Checks t.1 n s (Tree.oSend t r i j q) := by
  unfold Tree.oSend
  split
  · refine elect ?_
    split
    · refine record (fun h => (h rfl).elim) ?_ more
      intro _
      refine .short rfl ?_
      rintro b ⟨l,h⟩
      cases b <;> cases l <;> cases h
    · exact more
  · exact more

private theorem chunks {f : Nat → Nat} (more : Checks t.1 n s q) :
    Checks t.1 n s (Tree.oWrite t i j a f q) := by
  refine batch (f := fun _ => n) (st := fun _ => s) ?_ more
  intro v _ _ rest
  refine idle (fun h => (h rfl).elim) ?_ (fun _ _ => rest)
  rintro _ _ _ _ ⟨_,_,rfl⟩
  exact .short rfl (by rintro _ ⟨l,h⟩; cases l <;> cases h)

private def stage (live : Bool) (j : Nat) : Stage :=
  if live ∧ 0 < j ∧ j < 4 then .ready else .clean

private theorem barrier (hj : j < 4)
    (more : Checks t.1 (n+(4-(j+1))) (stage live (j+1)) q) :
    Checks t.1 (n+(4-j)) (if live then .ready else .clean) (Tree.oBarrier t j q) := by
  rw [show n+(4-j) = n+(4-(j+1))+1 by omega]
  refine fence ?_
  by_cases eq : j = 3
  · subst j
    rw [ite_eq_left (rfl : (3 : Nat) = 3)]
    cases live
    · exact fence (bar (fun _ => rfl) more)
    · exact finish (bar (fun _ => rfl) more)
  · rw [ite_eq_right eq]
    have eq : stage live (j+1) = if live then .ready else .clean := by
      simp [stage,show j+1 < 4 by omega]
    rw [eq] at more
    exact bar (by omega) more

private theorem outBatch (hj : j < 4)
    (more : Checks t.1 (n+(4-(j+1))) (stage live (j+1)) q) :
    Checks t.1 (n+(4-j)) (stage live j) (Tree.oBatch t r i j live a q) := by
  have tail := barrier (t := t) hj (send (r := r) (i := i) (j := j) more)
  cases live with
  | false =>
    simp only [Tree.oBatch,Bool.false_eq_true,↓reduceIte]
    exact chunks tail
  | true =>
    simp only [Tree.oBatch,↓reduceIte]
    exact load (by omega) (by intro x; unfold stage; split <;> nofun)
      (fun _ _ => complete (chunks tail))

theorem output (more : Checks t.1 n .clean q) :
    Checks t.1 (n+4) .clean (Tree.output t r i live a q) := by
  refine wait (fence (fence ?_))
  have ini : stage live 0 = .clean := by simp [stage]
  have fin : stage live 4 = .clean := by simp [stage]
  rw [← ini]
  refine batch (f := fun j => n+(4-j)) (st := stage live)
    (fun _ h _ rest => outBatch h rest) ?_
  rw [fin]
  refine record (fun h => (h rfl).elim) ?_ more
  intro _
  exact .short rfl (by rintro _ ⟨l,h⟩; cases l <;> cases h)

end Lachesis.SparseAttention.Grant.Checks
#print axioms Lachesis.SparseAttention.Grant.Checks.output
