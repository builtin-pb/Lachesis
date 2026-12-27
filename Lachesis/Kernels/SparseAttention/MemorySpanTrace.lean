import Kernels.SparseAttention.MemorySpan
import Kernels.SparseAttention.MmaProfileSync

/-! # A sequence of matrix instructions after the wait and fences -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j m n u v x : Nat} {a : MbOp} {f : Fence} {xs : List Tree.Item}
    {pos : Nat → Nat} {r : Rec} {z : H.E} {op : AsyncOp}

theorem Dry.matrix (head : r.own = [[.issue op]]) (done : op.committed) : Dry r := by
  intro c a tag
  cases tag <;> simp [Shield.waitRec,Shield.arriveRec,tileRec,Shield.askRec] at head
  all_goals subst op; cases done

theorem Dry.fence (head : r.own = [[.fence f]]) : Dry r := by
  intro c a tag
  cases tag <;> simp [Shield.waitRec,Shield.arriveRec,tileRec,Shield.askRec] at head

theorem Span.fence (s : Span H t (pos i+1) a n)
    (placed : Tree.Positions (H.runs t) xs pos)
    (site : Soft.Site xs (i+1) m (Tree.fence f .done)) :
    Span H t (pos (i+1)+1) a n := by
  obtain ⟨_,hx,hr,obs,_⟩ := site.record placed
  rw [obs.effect] at hr
  exact (s.move placed (List.getElem?_eq_some_iff.mp hx).1).advance hr (.fence rfl) rfl

def Sequence (rs : List Rec) (pos : Nat → Nat) (i : Nat) :=
  ∃ r op, rs[pos i]? = some r ∧ r.own = [[.issue op]] ∧ op.committed

theorem Span.run (s : Span H t (pos i+1) a 0)
    (placed : Tree.Positions (H.runs t) xs pos)
    (len : i+1+n < xs.length)
    (steps : ∀ j < n, Sequence (H.runs t) pos (i+1+j)) :
    Span H t (pos (i+1+n)) a n := by
  induction n with
  | zero => exact s.move placed len
  | succ n ih =>
    obtain ⟨r,_,hr,head,done⟩ := steps n (by omega)
    have prior := ih (by omega) (fun j hj => steps j (by omega))
    have next := prior.advance (m := n+1) hr (.matrix head done) (by rw [Cursor.isIssue,head]; rfl)
    exact next.move placed len

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Span.run
