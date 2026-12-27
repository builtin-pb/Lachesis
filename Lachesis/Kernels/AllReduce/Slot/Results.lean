import Kernels.AllReduce.Slot.Build
import Kernels.AllReduce.TransferShard

/-! # The send, reduce and receive witnesses for a completed execution -/

namespace Lachesis.AllReduce.History.Buffers
open Front

variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control} (B : Buffers A)
  {j n x : Nat} (complete : ∀ t : S.Thread, ∃ q k e, H.X.ev e = .own t q k .exit)

include complete in
theorem unicasts (hn : C.rows[j]? = some n) (hx : x < n) :
    ∀ i < 896, ∀ q < 8, ∀ d < 4, Unicast B.slots j x i q d := by
  intro i hi q hq d hd
  obtain ⟨t,⟨launch,bx,ln⟩,-⟩ := H.contract.push_thread hn hq hx hi
  obtain ⟨p,k,e,exit⟩ := complete t
  obtain ⟨hp,call,rank,_,block,thread⟩ := push_index hn hq launch bx ln
  obtain ⟨a,read,val⟩ := B.shard_read hp exit hd
  obtain ⟨w,posted,word⟩ := B.shard_exit hp exit hd
  rw [call,rank,block,thread] at read posted
  have pair := Push.pair_value (B.plan t hp).v d
  exact ⟨a,w,_,_,read,val,posted,word,pair.2.2⟩

include complete in
theorem reduced (hn : C.rows[j]? = some n) (hx : x < n) :
    ∀ i < 896, ∃ R, Broadcast B.slots j x i R := by
  intro i hi
  have hr : x%8 < 8 := by omega
  obtain ⟨t,⟨launch,bx,ln⟩,-⟩ := H.contract.push_thread hn hr hx hi
  obtain ⟨p,k,e,exit⟩ := complete t
  obtain ⟨hp,call,rank,_,block,thread⟩ := push_index hn hr launch bx ln
  obtain ⟨tests,V,R,emit,res,data,narrow,pack,links,sent⟩ :=
    B.sum_exit hp exit (by rw [block,rank])
  have loc := B.locations (B.end_push hp exit).1
  refine ⟨R,?_,data,narrow,pack,?_⟩
  · intro q hq d hd
    rw [links q hq d hd,←call,←rank,←block,←thread]
    exact res.lastRead loc hq hd emit (B:=B.slots) (tagged (A.path t) tests _)
  · rw [←call,←block,←thread]
    exact sent

theorem received {t : S.Thread} {e : H.E} {q k d}
    (hn : 8 ≤ t.1.val%16) (exit : H.X.ev e = .own t q k .exit) (hd : d < 4) :
    B.slots.LastRead (t.1.val/16) (t.1.val%8)
      (C.sumSlot (t.1.val/16) t.2.1.val t.2.2.val + 4*d) ((B.norm t hn).V d) := by
  obtain ⟨emit,loc⟩ := B.end_norm hn exit
  exact (B.norm t hn).result.lastRead loc (show 0 < 1 by decide) hd emit (B:=B.slots)
    (tagged (A.path t) _ _)

end Lachesis.AllReduce.History.Buffers
#print axioms Lachesis.AllReduce.History.Buffers.reduced
