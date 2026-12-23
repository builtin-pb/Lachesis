import Proofs.Snapshot.Shared.Project.Join
import Proofs.Snapshot.Shared.Project.Meeting

/-!
# Force a common control point without lockstep

The frontier supplies a meeting count at the control point. A peer
already past it may be stalled in a later loop or have exited.
-/
namespace Lachesis.Project.Stall
open Front Warp Flow

variable {ℓ : KLaunch} {d : KDecoded} {c : Stall (ℓ.prog d)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i j m n p q : Nat}
  {x : Trace ((ℓ.prog d).env t) (c.runs t)}

/-- A lane at a meeting has made its offer there. -/
theorem Joining.offers (stuck : c.Joining t i) : ∃ r o ins, (c.runs t)[i]? = some r ∧
    Valid ((ℓ.prog d).env t) ((c.tape t).st i) r ((c.tape t).st (i+1)) ∧
      MeetR r (((ℓ.prog d).env t).meet (c.clock t i)) o ins := by
  obtain ⟨_,b,k,sm,v,_,ev⟩ := stuck
  obtain ⟨n,j,r,eq,row,st⟩ := c.events.upTo.own_at ev
  cases eq
  have val := (c.tape t).step row
  obtain ⟨pre,y,ord,mt,tail,shape,_⟩ := meet_word val st (List.mem_singleton_self _)
  exact ⟨r,⟨((c.tape t).st i).pc,y⟩,mt.1,row,val,pre.length,0,by simp [shape,syncEvs,meetEv,clock]⟩

theorem Joining.ticks (stuck : c.Joining t i) :
    i < (c.runs t).length ∧
      c.clock t i < c.clock t (i+1) + ((c.tape t).st (i+1)).fault.toNat := by
  obtain ⟨_,_,_,row,val,msg⟩ := stuck.offers
  exact ⟨(List.getElem?_eq_some_iff.mp row).choose,((valid_meets val).2 _ _ _ msg).2⟩

theorem Joining.lt (stuck : c.Joining t i) (actual : x.st = (c.tape t).st)
    (g : Frontier x j p m q) (earlier : i < j) : c.clock t i < m := by
  obtain ⟨live,lt⟩ := stuck.ticks
  by_cases last : (c.runs t).length ≤ j
  · have top := g.stopped last
    rw [actual] at top
    rcases (show i+1 ≤ (c.runs t).length from live).eq_or_lt with eq|h
    · rw [eq] at lt
      exact lt.trans_le top
    rw [(c.tape t).fault_free h] at lt
    exact lt.trans_le ((mono (Nat.le_of_lt h) le_rfl).trans (Nat.le_add_right _ _ |>.trans top))
  have len := Nat.lt_of_not_ge last
  have eq := (g.active len).2.word
  rw [actual] at eq
  rw [(c.tape t).fault_free (Nat.lt_of_le_of_lt earlier len)] at lt
  exact lt.trans_le ((mono earlier len.le).trans_eq eq)

def Reached (c : Stall (ℓ.prog d)) (t : Fin ℓ.nctas × Fin ℓ.nthreads) (i p : Nat) : Prop :=
  ∃ k ≤ i, p ≤ ((c.tape t).st k).pc

theorem Reached.past (actual : x.st = (c.tape t).st)
    (g : Frontier x j p m q) (cut : c.Cursor t i) (h : c.Reached t i p) : j ≤ i := by
  obtain ⟨k,ki,pc⟩ := h
  by_contra! lt
  have lo := g.before (ki.trans_lt lt) (ki.trans cut.bound)
  rw [actual] at lo
  exact lo.not_ge pc

theorem Cursor.live (cut : c.Cursor t i) (actual : x.st = (c.tape t).st)
    (g : Frontier x j p m q) (len : p < d.body.length) (le : j ≤ i) :
    j < (c.runs t).length := by
  rcases (le.trans cut.bound).eq_or_lt with e|l
  · have eq := g.last e
    rw [actual,e] at eq
    rcases cut.why with wait | ⟨_,exit⟩
    · have := c.record wait; omega
    have small : ((c.tape t).st (c.runs t).length).pc < d.body.length := eq.trans_lt len
    exact False.elim ((List.getElem?_eq_none_iff.mp exit).not_gt small)
  exact l

theorem Cursor.next (cut : c.Cursor t i) (actual : x.st = (c.tape t).st)
    (g : Frontier x j p m q) (len : p < d.body.length) :
    c.Reached t i p ↔ j ≤ i := by
  refine ⟨Reached.past actual g cut,fun le => ⟨j,le,?_⟩⟩
  have h := (g.active (cut.live actual g len le)).1
  rw [actual] at h
  exact h.symm.le

end Lachesis.Project.Stall
