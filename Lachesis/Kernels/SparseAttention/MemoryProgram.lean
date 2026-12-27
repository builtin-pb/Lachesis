import Kernels.SparseAttention.MemoryOrdinal
import Kernels.SparseAttention.MemorySoft
import Kernels.SparseAttention.MemoryOther
import Kernels.SparseAttention.MemoryIssuer
import Kernels.SparseAttention.MemoryGather
import Kernels.SparseAttention.MemoryRotary

/-! # Static coverage of every prefix of the program

A pending reply has no check hypothesis. Only the prefix leading
to it has to be a path. -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec} {t : Thread k}
    {q last : Tree} {P Q : Sites} {s : Cursor} {m n : Nat}
    {e : Env Nat Loc} {rs : List Rec} {ts : List (Option Tree.Item)}

def Data (runs : Thread k → List Rec) (t : Thread k) : Sites := fun s tick r =>
  Issued runs t s tick r ∨ Gathered runs t s tick r ∨ Copied runs t s tick r ∨
  Consumed runs t s tick r

namespace Checks

theorem lift (imp : ∀ s tick r, P s tick r → Q s tick r) (h : Checks P s q) :
    Checks Q s q := by
  induction h with
  | done => exact .done
  | step pay site _ ih => exact .step pay (fun m u v r e => (site m u v r e).imp_right (imp _ _ _)) ih

theorem program (h : Setup k d) (jobs : Jobs k t.1 (tasks k runs t.1)) :
    Checks (Data runs t) s (Tree.program t (tasks k runs t.1)) := by
  refine prologue ?_
  unfold Tree.dispatch
  split
  · exact lift (fun _ _ _ x => .inr (.inr (.inr x))) (soft h jobs (by assumption))
  split
  · exact lift (fun _ _ _ x => .inr (.inl x)) (gather h jobs (by omega))
  unfold Tree.producers
  split
  · exact warpNine h jobs
  split
  · exact lift (fun _ _ _ x => .inl x) (issuer h jobs (by assumption))
  · exact lift (fun _ _ _ x => .inr (.inr (.inl x))) (rotary h jobs (by omega))

theorem after (hc : Checks P s q) (path : (Tree.plan e).Path m q rs ts n last) :
    Checks P (s.scan ts) last := by
  induction path generalizing s with
  | nil => exact hc
  | skip h _ _ => cases h
  | @does _ _ _ tag _ _ _ _ _ _ h _ ih =>
    cases tag with
    | none =>
      obtain ⟨_,_,rfl⟩ := h
      exact ih hc
    | some x =>
      obtain ⟨a,child,rfl,⟨_,act,rec_,effect⟩,_,_,rfl⟩ := h
      cases hc with
      | step _ _ more =>
        change Checks P (Cursor.scan (s.step x.act.tick x.recd) _) _
        rw [act,rec_]
        exact ih (more _ _ _ _ effect)

end Checks

theorem classify (h : Setup k d) (jobs : Jobs k t.1 (tasks k runs t.1))
    {a : Action} {next : Told → Pick → Tree} {x : Tree.Item} {rec_ : Rec}
    (path : (Tree.plan (env k d t)).Path 0 (Tree.program t (tasks k runs t.1)) rs ts m (.ask a next))
    (here : x.AtNode m a rec_) :
    Quiet rec_ ∨ Data runs t (Cursor.scan ⟨none,0,0,false⟩ ts) a.tick rec_ := by
  cases (Checks.program (s := ⟨none,0,0,false⟩) h jobs).after path with
  | step _ site _ => exact site _ _ _ _ here.2.2.2

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.classify
