import Kernels.SparseAttention.SafetyStart
import Kernels.SparseAttention.SafetyTile
import Kernels.SparseAttention.SafetyOutput
import Kernels.SparseAttention.SafetyGather
import Kernels.SparseAttention.SafetyIssuer
import Kernels.SparseAttention.SafetyOther
import Kernels.SparseAttention.SafetyRotary
import Kernels.SparseAttention.Soft

/-! # Every role is confined on global reads and empty accesses -/

namespace Lachesis.SparseAttention.Safety.Checks
open Front

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {q : Tree}
    {r p I : Nat} {xs : List Nat}

private theorem drain (more : Checks k q) : Checks k (Tree.drain q) :=
  record (fun _ => ⟨by simp [Stages],by simp⟩) more

private theorem softExit : Checks k (Tree.softExit t) := by
  rw [Tree.softExit]
  refine drain ?_
  split
  · exact dealloc exit
  · exact exit

private theorem softRow (hr : r < rows k) (more : Checks k q) :
    Checks k (Tree.softRow t r p I q) :=
  param (count hr (drain (arrive (softTiles fun _ _ _ => finish fun _ _ => output more))))

private theorem soft (h : Setup k d) (jobs : Jobs k t.1 xs) : Checks k (Tree.soft t xs) := by
  refine param ?_
  suffices ∀ r xs p I, Jobs k r xs → r < rows k →
      Checks k (Tree.softRows t r p I xs) from this _ _ _ _ jobs (h.cta t)
  intro r xs p I js
  induction js generalizing p I with
  | stop =>
    intro hr
    rw [Tree.softRows]
    exact softRow hr (response softExit)
  | next _ ans valid _ ih =>
    intro hr
    rw [Tree.softRows,ans]
    exact softRow hr (response (ih _ _ valid))

theorem program (h : Setup k d) (jobs : Jobs k t.1 xs) :
    Checks k (Tree.program t xs) := by
  refine prologue ?_
  unfold Tree.dispatch
  split
  · exact soft h jobs
  split
  · exact gather h jobs (by omega)
  unfold Tree.producers
  split
  · exact warpNine h jobs
  split
  · exact issuer h jobs
  · exact rotary h jobs

theorem safe {rs : List Rec} {q' : Tree} {m n : Nat} {ts : List (Option Tree.Item)}
    {e : Env Nat Loc}
    (h : Checks k q) (path : (Tree.plan e).Path m q rs ts n q') :
    ∀ r ∈ rs, Safe k r := by
  induction path with
  | nil => simp
  | skip bad _ _ => cases bad
  | @does m q r tag _ _ _ _ _ _ step _ ih =>
    rw [List.forall_mem_cons]
    cases tag with
    | none =>
      obtain ⟨rfl,rfl,rfl⟩ := step
      exact ⟨⟨by simp [Stages],by simp⟩,ih h⟩
    | some u =>
      obtain ⟨_,_,rfl,node,_,rfl,rfl⟩ := step
      cases h with
      | step site next => exact ⟨site _ _ _ _ node.2.2.2,ih (next _ _)⟩

end Lachesis.SparseAttention.Safety.Checks
#print axioms Lachesis.SparseAttention.Safety.Checks.program
