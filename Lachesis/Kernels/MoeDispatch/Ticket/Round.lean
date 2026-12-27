import Kernels.MoeDispatch.Ticket.Maps
import Kernels.MoeDispatch.Finish.Winner

/-! # The permutation seen by one source and destination

Completeness is needed only to show every visiting token got a slot.
Every slot already returned by an atomic has a unique row, even in
an incomplete call. A pair with no visits has an empty permutation.
-/

namespace Lachesis.Dispatch.History.Sends.Counter
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends}
    {j r q z y : Nat} (B : D.Counter) (ids : H.IDReads) (hj : j < C.count)
    (hr : r < 8) (hq : q < 8)
include B ids hr hq

omit hq in
include hj in
theorem into (_hq : q < 8)
    (exits : ∀ t : S.Thread, t.1.val = Dispatch.launch j 1 r → ∃ q k e, H.X.ev e = .own t q k .exit)
    (hz : z < C.rows j r) (visit : visits C j r z q) :
    H.slot j r q z < H.count j r q := by
  obtain ⟨u,⟨hu,first,own⟩,_⟩ := first_of_visits visit
  obtain ⟨t,idx,block,lane⟩ := H.contract.lane hj (s:=1) (by decide) hr (x:=z) (u:=u)
    (by change z < max (C.rows j r) 1; omega) (by change u < 256; omega)
  have hk : t.1.val/8%6 = 1 := by unfold Dispatch.launch at idx; omega
  have call : t.1.val/48 = j := by unfold Dispatch.launch at idx; omega
  have rank : t.1.val%8 = r := by unfold Dispatch.launch at idx; omega
  have live : C.rows (t.1.val/48) (t.1.val%8) ≠ 0 := by rw [call,rank]; omega
  obtain ⟨k,m,e,ev⟩ := exits t idx
  obtain ⟨i,rfl,_⟩ := H.exit_pos ev
  let p := D.plan t hk
  have tail : p.endStep ≤ i+1 := D.after_exit (hk:=hk) ev
  have past := (p.map_gate (by omega)).trans (p.gate_step live).1
  have val := (B.values ids hk live (by omega) ev (show p.mapStep ≤ i by omega)).1
  obtain ⟨v,who,_,_,lt⟩ := val (by rw [call,rank,block,lane]; exact first)
  rw [call,rank,block,lane,own] at who
  obtain rfl := Option.some.inj who
  rwa [call,rank,block] at lt

theorem onto (ht : y < H.count j r q) :
    ∃! z, z < C.rows j r ∧ visits C j r z q ∧ H.slot j r q z = y := by
  obtain ⟨a,h,pos⟩ := (B.sentWord hr hq).ticket_surj ht
  have token := D.token ids hr h
  refine ⟨_,⟨token.1,token.2,(D.position ids hr h).trans pos⟩,?_⟩
  rintro z ⟨_,_,same⟩
  obtain ⟨b,inc,block,eq⟩ := H.booked (same.trans_lt ht)
  obtain rfl := (B.sentWord hr hq).ticket_inj h inc (pos.trans (eq.trans same).symm)
  exact block.symm

include hj in
theorem sent_leaves
    (exits : ∀ t : S.Thread, t.1.val = Dispatch.launch j 0 r → ∃ q k e, H.X.ev e = .own t q k .exit) :
    leaves H.X j r (At.sent q) (H.count j r q) := by
  have final := (B.sentWord hr hq).leaves hj exits
  change leaves H.X j r (At.sent q) (H.count j r q % 2^32) at final
  rwa [Nat.mod_eq_of_lt (B.fits ids hr hq hj).2] at final

end Lachesis.Dispatch.History.Sends.Counter
#print axioms Lachesis.Dispatch.History.Sends.Counter.into
#print axioms Lachesis.Dispatch.History.Sends.Counter.onto
#print axioms Lachesis.Dispatch.History.Sends.Counter.sent_leaves
