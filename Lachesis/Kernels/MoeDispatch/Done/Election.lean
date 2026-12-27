import Kernels.MoeDispatch.Done.Blocks

/-! # The election predicate names exactly the last block

The ticket is smaller than the number of increments currently present.
This number is at most the number of rows, hence addition cannot wrap.
If the test succeeds, the currently present set already spans all rows.
-/

namespace Lachesis.Dispatch.History.Sends.Counter
open Front Exec Exchange Classical
variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends}
    {j r x : Nat} {t : S.Thread} {hk : t.1.val/8%6 = 1} {e : H.E}
    (B : D.Counter) (hr : r < 8) (hj : j < C.count) (live : C.rows j r ≠ 0)
include B

include hr hj live in
private theorem test (idx : t.1.val = Dispatch.launch j 1 r) (lane : t.2.2.val = 0)
    (step : AtStep H t ((D.plan t hk).triggerAt+9) 0 e) :
    ((D.plan t hk).last.bid.done.get 0+1)%2^32 = ticket H j r At.done .release e+1 := by
  obtain ⟨inc,ev,_⟩ := arrival (D := D) (hk := hk) hr idx lane live step
  have eq : (D.plan t hk).last.bid.done.told.own 0 =
      .num (ticket H j r At.done .release e % 2^32) := by
    simpa [rv,acc?,ev,Op.rv?] using ((B.doneWord hr).value inc).1
  have cap := (H.contract.valid.step j hj).2
  have small := (cap.2.1 r hr).trans (cap.1.trans H.contract.valid.room)
  have lt := inc.ticket_lt.trans_le (B.size hr j)
  rw [AllReduce.VectorRead.get,AllReduce.reply,eq,Val.loaded,Nat.mod_mod,
    Nat.mod_eq_of_lt (show ticket H j r At.done .release e < 2^32 by omega),Nat.mod_eq_of_lt (by omega)]

include hr hj live in
theorem maximum (last : D.Last j r x) :
    ∃ t : S.Thread, ∃ hk e, t.1.val = Dispatch.launch j 1 r ∧ t.2.1.val = x ∧
      t.2.2.val = 0 ∧ AtStep H t ((D.plan t hk).triggerAt+9) 0 e ∧
      ticket H j r At.done .release e+1 = C.rows j r ∧
      (adds H j r At.done .release).card = C.rows j r := by
  obtain ⟨t,hk,idx,block,lane,⟨e,step⟩,eq⟩ := last
  rw [B.test hr hj live idx lane step] at eq
  have inc := (arrival (D := D) (hk := hk) hr idx lane live step).1
  exact ⟨t,hk,e,idx,block,lane,step,eq,(B.size hr j).antisymm (by have := inc.ticket_lt; omega)⟩

theorem election : D.Election := by
  constructor
  · intro j r x y hj hr live a b
    obtain ⟨t,hk,e,it,ct,ut,step,eq,_⟩ := B.maximum hr hj live a
    obtain ⟨u,ok,f,iu,cu,uu,path,eq',_⟩ := B.maximum hr hj live b
    obtain ⟨he,_,be⟩ := arrival (D := D) (hk := hk) hr it ut live step
    obtain ⟨hf,_,bf⟩ := arrival (D := D) (hk := ok) hr iu uu live path
    obtain rfl := (B.doneWord hr).ticket_inj he hf (Nat.add_right_cancel (eq.trans eq'.symm))
    exact ct.symm.trans ((Prod.mk.inj (be.symm.trans bf)).2.trans cu)
  intro j r hj hr live all
  have size := B.for_all hr hj (fun t hk idx u _ => all t hk idx u)
  obtain ⟨e,h,rank⟩ := (B.doneWord hr).ticket_surj
    (show C.rows j r-1 < (adds H j r At.done .release).card by omega)
  obtain ⟨t,hk,idx,lane,_,step⟩ := B.from_block hr h
  refine ⟨_,t,hk,idx,rfl,lane,⟨e,step⟩,?_⟩
  rw [B.test hr hj live idx lane step,rank]
  omega

end Lachesis.Dispatch.History.Sends.Counter
#print axioms Lachesis.Dispatch.History.Sends.Counter.election
