import Kernels.MoeDispatch.Choice.Records
import Kernels.MoeDispatch.Send.Bar
import Kernels.MoeDispatch.Exchange.Record

/-! # The two map instructions of a dispatch lane

Read the two entries by one offset expression. Either is present
whenever this thread has reached its exit. -/

namespace Lachesis.Dispatch
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {o j r n z u : Nat}

def MapBase (C : Calls) (o : Nat) := o=At.ranks ∨ o=At.indices C.capacity

theorem Calls.Valid.different {C : Calls} (h : C.Valid) : At.indices C.capacity ≠ At.ranks := by
  have bound := At.ranks_le C.capacity
  obtain ⟨lo,hi,_⟩ := h.step 0 h.calls
  omega

namespace Send.Plan
variable {P : H.Prefix t (Router.PairSupplied (S:=S) t.1)} (p : Plan P j r n z u)

def line (o : Nat) := if o=At.ranks then p.mapStep+6 else p.mapStep+10
def mapped (o : Nat) := if o=At.ranks then p.a.lane.peer u else p.a.lane.ticket u

theorem map_record_at (hn : n ≠ 0) (hu : u < 8) (ho : MapBase C o) :
    P.recd (p.line o) = ⟨[[.acc ⟨heapBytes t.1.val r (o+(32*z+4*u)) 4,
      .write .weak (p.mapped o%2^32)⟩]],[]⟩ := by
  rcases ho with rfl|rfl
  · exact p.rank_record hn hu
  · rw [line,mapped,ite_eq_right H.contract.valid.different,ite_eq_right H.contract.valid.different]
    exact p.index_record hn hu

theorem line_bounds (hu : u < 8) (o : Nat) : p.mapStep < p.line o ∧ p.line o < p.gate := by
  have := p.map_gate hu
  unfold line; split <;> omega

end Send.Plan

namespace History.Sends
variable (D : H.Sends) {ht : t.1.val/8%6=1}

theorem before_exit {e : H.E} {i k : Nat}
    (ev : H.X.ev e = .own t (t,i) k .exit) (ht : t.1.val/8%6=1)
    (hn : C.rows (t.1.val/48) (t.1.val%8) ≠ 0) : (D.plan t ht).sent ≤ i := by
  let p := D.plan t ht
  have h : p.triggerAt ≤ i+1 := Prefix.exit_lower (D.aligned t ht) ev (p.enter.join p.send)
  rw [Send.Plan.triggerAt,Send.Batch.triggerAt,ite_eq_right hn] at h
  exact Nat.le_of_succ_le_succ h

def Recorded (t : S.Thread) (ht : t.1.val/8%6=1) (o : Nat) (e : H.E) : Prop :=
  let p := D.plan t ht
  H.X.ev e = .own t (t,p.line o) 0 (.acc ⟨heapBytes t.1.val (t.1.val%8)
    (o+(32*t.2.1.val+4*t.2.2.val)) 4,.write .weak (p.mapped o%2^32)⟩)

theorem recorded (ht : t.1.val/8%6=1) (hn : C.rows (t.1.val/48) (t.1.val%8) ≠ 0)
    (hu : t.2.2.val < 8) (ho : MapBase C o) (ex : ∃ q k e, H.X.ev e = .own t q k .exit) :
    ∃ e, D.Recorded t ht o e := by
  obtain ⟨q,k,e,he⟩ := ex
  obtain ⟨i,_,rfl,_⟩ := H.own he
  let p := D.plan t ht
  have lt := ((p.line_bounds hu o).2.trans (p.gate_lt hn)).trans_le (D.before_exit he ht hn)
  exact (D.path t).earlier (D.aligned t ht) he (p.map_record_at hn hu ho) ⟨0,rfl⟩ (.inl lt)

end History.Sends
end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.History.Sends.recorded
