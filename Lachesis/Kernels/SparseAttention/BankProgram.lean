import Kernels.SparseAttention.BankStamp
import Kernels.SparseAttention.BankStart
import Kernels.SparseAttention.BankGather
import Kernels.SparseAttention.BankIssuer
import Kernels.SparseAttention.BankOther
import Kernels.SparseAttention.BankOutput
import Kernels.SparseAttention.BankTile
import Kernels.SparseAttention.Soft

/-! # Every record in a prefix, including the pending action -/

namespace Lachesis.SparseAttention.Bank
open Front

variable {boot : Prop} {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec} {t : Thread k}
    {r p i m n : Nat} {xs : List Nat} {q last : Tree} {e : Env Nat Loc}
    {rs : List Rec} {ts : List (Option Tree.Item)}

namespace Checks

private theorem drain (more : Checks boot runs t q) : Checks boot runs t (Tree.drain q) :=
  record (fun _ => .idle ⟨by simp [Stages],by simp⟩) more

private theorem softRows (hw : wp t < 4) : Checks boot runs t (Tree.softRows t r p i xs) := by
  induction xs generalizing r p i with
  | nil =>
    rw [Tree.softRows,Tree.softExit]
    refine drain ?_
    split
    · exact dealloc exit
    · exact exit
  | cons x xs ih =>
    rw [Tree.softRows,Tree.softRow,Tree.softCount]
    exact param (nc (drain (plain (by unfold Word; decide) rfl (softTiles hw fun _ _ _ =>
      finish hw fun _ _ => output hw (response ih)))))

theorem work (h : Setup k d) (jobs : Jobs k t.1 (tasks k runs t.1)) :
    Checks boot runs t (Tree.dispatch t (tasks k runs t.1) (Tree.soft t (tasks k runs t.1))) := by
  unfold Tree.dispatch
  split
  · exact param (softRows (by assumption))
  split
  · exact gather jobs (by assumption)
  unfold Tree.producers
  split
  · exact warpNine (by assumption)
  split
  · exact issuer
  · exact rotary h

theorem program (h : Setup k d) (jobs : Jobs k t.1 (tasks k runs t.1)) :
    Checks True runs t (Tree.program t (tasks k runs t.1)) :=
  prologue (work h jobs)

end Checks

theorem packet {H : History k d} (h : Setup k d) (jobs : Jobs k t.1 (tasks k H.runs t.1))
    {a : Action} {next : Told → Pick → Tree} {x : Tree.Item} {rec_ : Rec}
    (path : (Tree.plan (env k d t)).Path 0 (Tree.program t (tasks k H.runs t.1)) rs ts m (.ask a next))
    (node : x.AtNode m a rec_) :
    Packet True t a.tick rec_ ∧ Origin H.runs t.1 a.tick rec_ := by
  cases (Checks.program h jobs).suffix path with
  | step site _ => exact site _ _ _ _ node.2.2.2

end Lachesis.SparseAttention.Bank
#print axioms Lachesis.SparseAttention.Bank.packet
