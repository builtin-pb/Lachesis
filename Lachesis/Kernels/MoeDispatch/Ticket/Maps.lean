import Kernels.MoeDispatch.Ticket.Unique
import Kernels.MoeDispatch.Done.Last

/-! # Values carried from the allocation into the map and pointer paths

When this lane was elected, the reply was the number of coherence
predecessors of its increment. Without election it produced two
sentinels and did not execute the increment.
-/

namespace Lachesis.Dispatch.History.Sends.Counter
open Front Exec Send
variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends} {t : S.Thread}
    {e : H.E} {x : Ev Location} {i k : Nat} (B : D.Counter) (ids : H.IDReads)
    (hk : t.1.val/8%6 = 1) (hn : C.rows (t.1.val/48) (t.1.val%8) ≠ 0)
    (hu : t.2.2.val < 8) (ev : H.X.ev e = .own t (t,i) k x) (le : (D.plan t hk).mapStep ≤ i)
include B ids hn hu ev le

private theorem reserved_value (won : (D.plan t hk).elected) :
    let p := D.plan t hk
    let q := rank (p.a.lane.expert t.2.2.val)
    p.a.lane.counter.get 0 = H.slot (t.1.val/48) (t.1.val%8) q t.2.1.val ∧
      H.slot (t.1.val/48) (t.1.val%8) q t.2.1.val < H.count (t.1.val/48) (t.1.val%8) q := by
  intro p q
  have hr : t.1.val%8 < 8 := by omega
  have hq : q < 8 := rank_lt won.1
  obtain ⟨a,ha⟩ := (D.path t).earlier (D.aligned t hk) ev (p.add_record hn hu won)
    (b:=0) (y:=.acc ⟨heapBytes t.1.val (t.1.val%8) (At.sent q) 4,
      .rmw (.strong (.relaxed,.relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4)
        (some .ret) (p.a.lane.counter.told.own 0)⟩)
    ⟨0,rfl⟩ (.inl ((p.add_map won).trans_le le))
  have inc : Increment H (t.1.val/48) (t.1.val%8) (At.sent q) .relaxed a :=
    ⟨t,_,_,by unfold Dispatch.launch; omega,D.past hk (H.on_heap ha),ha⟩
  have pos := D.position ids hr inc
  rw [H.own_block ha] at pos
  rw [pos]
  refine ⟨?_,inc.ticket_lt⟩
  have read : p.a.lane.counter.told.own 0 =
      .num (Dispatch.ticket H (t.1.val/48) (t.1.val%8) (At.sent q) .relaxed a % 2^32) := by
    simpa [rv,acc?,ha,Op.rv?] using ((B.sentWord hr hq).value inc).1
  have size := inc.ticket_lt.trans (B.fits ids hr hq (H.contract.bound t.1)).2
  rw [AllReduce.VectorRead.get,AllReduce.reply,read,Val.loaded,Nat.mod_mod,Nat.mod_eq_of_lt size]

theorem values :
    let p := D.plan t hk
    let j := t.1.val/48
    let r := t.1.val%8
    let z := t.2.1.val
    let u := t.2.2.val
    (Dispatch.first C j r z u → ∃ q, owner C j r z u = some q ∧ p.a.lane.peer u = q ∧
        p.a.lane.ticket u = H.slot j r q z ∧ H.slot j r q z < H.count j r q) ∧
    (¬Dispatch.first C j r z u → p.a.lane.peer u = invalid ∧ p.a.lane.ticket u = invalid) := by
  intro p j r z u
  obtain ⟨lead,who⟩ := D.elected ids hk hn hu ev (p.offer_map.trans_le le)
  constructor
  · intro yes
    have won := lead.mpr yes
    obtain ⟨ticket,lt⟩ := B.reserved_value ids hk hn hu ev le won
    refine ⟨_,who won,?_,?_,lt⟩
    · exact ite_eq_left won
    exact (ite_eq_left won).trans ticket
  intro no
  have skip := mt lead.mp no
  exact ⟨ite_eq_right skip,ite_eq_right skip⟩

end Lachesis.Dispatch.History.Sends.Counter
#print axioms Lachesis.Dispatch.History.Sends.Counter.values
