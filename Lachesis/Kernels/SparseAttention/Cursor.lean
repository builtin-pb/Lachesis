import Kernels.SparseAttention.Performed
import Kernels.SparseAttention.Soft
import Kernels.SparseAttention.CancelRoute

/-! # Locating the next action along an issued tape

The cursor is at a semantic action rather than a program counter.
The first attempted action on a nonempty suffix may still have a
failed test. Advancing past it requires both tests, including any
postcondition on the word returned. -/

namespace Lachesis.SparseAttention.History
open Front Warp

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
  {i j n m : Nat} {r : Rec} {a : Action} {next : Told → Pick → Tree}

structure Cursor (H : History k d) (t : Thread k) (i m : Nat) (q : Tree) : Prop where
  count : (H.st t i).meets = m
  follows : ∃ fuel, Tree.Follows (env k d t) fuel (H.st t i) q

theorem program (H : History k d) (t : Thread k) :
    H.Cursor t 0 0 (Tree.program t (tasks k H.runs t.1)) := by
  constructor
  · rw [(H.st_tape t).zero]; rfl
  · rw [(H.st_tape t).zero]
    exact ⟨_,Walk.kernel H.setup (H.setup.tasks_jobs H.issued.2.2 t.1)
      (H.setup.tasks_bound H.issued.2.2 t.1)⟩

theorem Cursor.step (h : H.Cursor t i m (.ask a next)) (hr : (H.runs t)[i]? = some r) :
    (r = ⟨[],[]⟩ ∧ H.Cursor t (i+1) m (.ask a next)) ∨
    ∃ x : Tree.Item, x.AtNode m a r ∧
      (x.Good → H.Cursor t (i+1) (m+a.meets) (next x.told x.pick)) := by
  obtain ⟨cm,fuel,sim⟩ := h
  cases fuel with
  | zero => exact sim.elim
  | succ fuel =>
    rcases sim with ⟨⟨e,_⟩,_⟩|⟨_,skip,_⟩|⟨⟨r',z',can⟩,step⟩
    · cases e
    · exact False.elim skip
    rcases (H.st_tape t).next hr with hv | hf
    · specialize step _ _ hv trivial
      rw [cm] at step
      rcases step with ⟨tag,q,does,sim⟩ | ⟨tag,stop⟩
      · cases tag with
        | none =>
          obtain ⟨eq,mt,rfl⟩ := does
          exact .inl ⟨eq,mt,_,sim⟩
        | some x =>
          obtain ⟨_,_,e,hx,_,mt,rfl⟩ := does
          cases e
          exact .inr ⟨x,hx,fun _ => ⟨mt,_,sim⟩⟩
      · obtain ⟨_,_,x,e,_,hx,bad⟩ := stop
        cases e
        exact .inr ⟨x,hx,fun g => (bad g).elim⟩
    · exact (hf.noStep.2 _ _ can).elim

/-- Find the next action before or at any designated visible record. -/
theorem Cursor.seek (h : H.Cursor t i m (.ask a next)) (le : i ≤ n)
    (hr : (H.runs t)[n]? = some r) (visible : r ≠ ⟨[],[]⟩) :
    ∃ j, ∃ x : Tree.Item, i ≤ j ∧ j ≤ n ∧
      (∀ k, i ≤ k → k < j → (H.runs t)[k]? = some ⟨[],[]⟩) ∧
      (H.st t j).meets = m ∧ (H.runs t)[j]? = some x.recd ∧ x.AtNode m a x.recd ∧
      (x.Good → H.Cursor t (j+1) (m+a.meets) (next x.told x.pick)) := by
  generalize eq : n - i = gap
  induction gap generalizing i with
  | zero =>
    obtain rfl : i = n := by omega
    obtain ⟨e,_⟩|⟨x,hx,cont⟩ := h.step hr
    · exact (visible e).elim
    rw [← hx.2.2.1] at hr
    exact ⟨_,x,le_rfl,le_rfl,fun _ _ _ => by omega,h.count,hr,by rw [hx.2.2.1]; exact hx,cont⟩
  | succ gap ih =>
    have lt : i < n := by omega
    have hi := List.getElem?_eq_getElem (l := H.runs t) (i := i)
      (lt.trans (List.getElem?_eq_some_iff.mp hr).1)
    obtain ⟨e,after⟩|⟨x,hx,cont⟩ := h.step hi
    · obtain ⟨j,x,l,r,quiet,cm,at_,node,more⟩ := ih after lt (by omega)
      refine ⟨j,x,by omega,r,?_,cm,at_,node,more⟩
      intro k le hk
      rcases le.eq_or_lt with rfl|lk
      · rw [hi,e]
      · exact quiet k lk hk
    · exact ⟨i,x,le_rfl,lt.le,fun _ _ _ => by omega,h.count,by rw [hx.2.2.1]; exact hi,
        by rw [hx.2.2.1]; exact hx,cont⟩

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.Cursor.seek
