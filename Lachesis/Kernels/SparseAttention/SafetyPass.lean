import Kernels.SparseAttention.StartPath
import Kernels.SparseAttention.CancelRetry
import Kernels.SparseAttention.Walked

/-! # Issued executions have no failing record and no cancellation retry -/
namespace Lachesis.SparseAttention.History
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {e : H.E} {c p : Nat} {l : Loc}

private theorem clean {t : Thread k} {m n : Nat} {tree last : Tree}
    {rs : List Rec} {ts : List (Option Tree.Item)}
    (path : (Tree.plan (env k d t)).Path m tree rs ts n last) :
    ∀ r ∈ rs, r.fails = false := by
  induction path with
  | nil => simp
  | skip bad _ _ => cases bad
  | @does _ _ r tag _ _ _ _ _ _ step _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · cases tag with
      | none => obtain ⟨rfl,_⟩ := step; rfl
      | some x =>
        obtain ⟨_,_,_,node,good,_⟩ := step
        rw [← node.2.2.1]
        exact good.1
    exact ih _ h

theorem pass (he : (k.prog d).Executes H.runs H.X) : ¬H.X.Failed ∧ ¬H.X.RetryCancel := by
  have front (t : Thread k) : ∃ ts n q,
      (Tree.plan (env k d t)).Path 0 (Tree.program t (tasks k H.runs t.1))
        (H.runs t) ts n q := by
    obtain ⟨_,issued⟩ := H.issued.1 t
    obtain ⟨_,script⟩ := H.scripts t
    obtain ⟨_,_,_,_,path,_⟩ := script.walk (fun _ _ => .all he _ _) issued
    exact ⟨_,_,_,path⟩
  constructor
  · rw [he.failed_iff]
    rintro ⟨t,r,hr,evs,hst,fail⟩
    obtain ⟨_,_,_,p⟩ := front t
    exact Bool.false_ne_true ((clean p r hr).symm.trans (StepOut.fails_iff.mpr ⟨_,hst,fail⟩))
  apply H.setup.no_retry H.started
  intro t _ _
  obtain ⟨ts,n,q,p⟩ := front t
  exact ⟨0,Tree.soft t _,ts,n,q,p⟩

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.pass
