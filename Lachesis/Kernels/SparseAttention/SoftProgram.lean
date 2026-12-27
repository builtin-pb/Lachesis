import Kernels.SparseAttention.SoftPositions
import Kernels.SparseAttention.Soft

/-! # Entering the row loop on a complete trace -/

namespace Lachesis.SparseAttention.Tree
open Front

def Traced (rs : List Rec) (mark : Nat → MbOp → Prop) (m : Nat) (q : Tree) : Prop :=
  ∃ xs f n, Tracked rs mark xs f ∧ Trace m q xs n .done

namespace Traced

variable {mark : Nat → MbOp → Prop} {k : KLaunch} {t : Thread k} {rs : List Rec} {m n : Nat}
  {q : Tree} {e : Env Nat Loc} {ts : List (Option Tree.Item)} {a : Action}

theorem of_path (path : (plan e).Path m q rs ts n .done)
    (tick : ∀ i x, ts[i]? = some (some x) → ∀ op, x.act.tick = some op → mark i op) :
    Traced rs mark m q := by
  obtain ⟨f,h,tagAt⟩ := positions path
  exact ⟨_,f,n,⟨h,fun i x hx => tick _ x (tagAt i x hx)⟩,trace path⟩

/-- Omit an action whose continuation ignores the reply. -/
theorem next (tr : Traced rs mark m (.ask a fun _ _ => q)) : Traced rs mark (m+a.meets) q := by
  obtain ⟨xs,f,n,p,tr⟩ := tr
  obtain ⟨x,ys,rfl,_,tr⟩ := tr.uncons
  change Tracked rs mark ([x] ++ ys) f at p
  exact ⟨ys,_,n,p.right,tr⟩

private theorem prepared {pc : Nat} {words : List (Nat × MbCount)}
    (tr : Traced rs mark m (publish t pc words q)) : Traced rs mark (m+1) q := by
  have electedStep : Traced rs mark (m+1) (if elected t then Tree.initialize t.1 words q else q) :=
    tr.next
  clear tr
  split at electedStep
  · induction words with
    | nil => exact electedStep.next
    | cons x xs ih => exact ih electedStep.next
  · exact electedStep

set_option maxRecDepth 4096
set_option maxHeartbeats 500000

theorem startup (tr : Traced rs mark 0 (Tree.prologue t q)) :
    Traced rs mark (initialMeetings t-1) (bar t 125 .start q) := by
  have v : Traced rs mark 2 (prepare t (bar t 125 .start q)) := tr.next.next
  unfold prepare at v
  unfold initialMeetings
  by_cases h2 : wp t = 2
  · rw [ite_eq_left h2] at v ⊢
    exact v.next.next.next.next
  rw [ite_eq_right h2] at v ⊢
  by_cases h1 : wp t = 1
  · rw [ite_eq_left h1] at v
    rw [ite_eq_left (by omega : wp t < 2)]
    exact v.prepared
  rw [ite_eq_right h1] at v
  by_cases h0 : wp t = 0
  · rw [ite_eq_left h0] at v
    rw [ite_eq_left (by omega : wp t < 2)]
    exact v.prepared
  rw [ite_eq_right h0] at v
  rw [ite_eq_right (by omega : ¬wp t < 2)]
  exact v

theorem prologue (tr : Traced rs mark 0 (Tree.prologue t q)) : Traced rs mark (initialMeetings t) q := by
  have count : initialMeetings t-1+1 = initialMeetings t := by
    unfold initialMeetings
    split_ifs <;> decide
  exact count ▸ (show Traced rs mark (initialMeetings t-1+1) q from tr.startup.next)

theorem program {jobs : List Nat} (tr : Traced rs mark 0 (Tree.program t jobs)) (hw : wp t < 4) :
    Traced rs mark (initialMeetings t) (softRows t t.1 0 0 jobs) := by
  unfold Tree.program at tr
  have h := tr.prologue
  rw [dispatch,ite_eq_left hw] at h
  exact h.next

end Traced
end Lachesis.SparseAttention.Tree
#print axioms Lachesis.SparseAttention.Tree.Traced.program
