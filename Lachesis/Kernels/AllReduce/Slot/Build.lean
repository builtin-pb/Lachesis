import Kernels.AllReduce.Slot.Exit
import Kernels.AllReduce.Slot.Uses

/-! # The slot history induced by the two thread paths -/

namespace Lachesis.AllReduce.History.Buffers
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control} (B : Buffers A)
  {t : S.Thread} {j n r x l : Nat}

theorem push_index (hn : C.rows[j]? = some n) (hr : r < 8)
    (launch : t.1.val = push j r) (block : t.2.1.val%n = x)
    (thread : 128*(t.2.1.val/n)+t.2.2.val = l) :
    t.1.val%16 < 8 ∧ t.1.val/16 = j ∧ t.1.val%8 = r ∧
    rows (S:=S) C t = n ∧ row (S:=S) C t = x ∧ lane (S:=S) C t = l := by
  unfold push at launch
  have size : rows (S:=S) C t = n := by
    rw [rows,show t.1.val/16 = j by omega,List.getD_eq_getElem?_getD,hn]
    rfl
  exact ⟨by omega,by omega,by omega,size,by rw [row,size,block],by rw [lane,size,thread]⟩

include B in
theorem cleared (hp : t.1.val%16 < 8) {q k e} (exit : H.X.ev e = .own t q k .exit)
    {p d m : Nat} (active : p < (C.prior (t.1.val/16)).parts) (hd : d < 4)
    (lt : Calls.stride (rows (S:=S) C t) (row (S:=S) C t) (lane (S:=S) C t) m <
      ((C.prior (t.1.val/16)).due p + 15)/16) :
    ∃ a, H.slotClear (t.1.val/16) (t.1.val%8) ((C.prior (t.1.val/16)).clearBase p +
      4*Calls.word (((C.prior (t.1.val/16)).due p + 15)/16)
        (Calls.stride (rows (S:=S) C t) (row (S:=S) C t) (lane (S:=S) C t) m) d) a := by
  have := H.contract.prior_parts_le (t.1.val/16)
  obtain ⟨part,rfl⟩ : ∃ part : Bool, p = part.toNat := by
    obtain rfl|rfl : p = 0 ∨ p = 1 := by omega
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  have given := (B.end_push hp exit).1
  obtain ⟨i,v,mem⟩ := (B.swept t hp part).cover (k:=m) H.contract given active lt hd
  have lift : ∀ a ∈ B.sweep t hp part, a ∈ (B.plan t hp).payload := by
    intro a ha
    cases part
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ha))
    · exact List.mem_append_right _ ha
  have all := lift _ mem
  obtain ⟨z,ev⟩ := B.present hp exit all (m:=0) ⟨0,rfl⟩
  exact ⟨z,by omega,t,i,0,v,rfl,ev⟩

def slots : H.Slots where
  released := A.released
  send := H.slotSend
  read := H.slotRead
  clear := H.slotClear
  uses hr _ := B.uses hr
  sends := B.sends
  reads := B.seen
  clears := B.clears
  send_once := B.send_once
  clear_once := B.clear_once
  shard_test := by
    intro j n x l s w t e q k hn _ _ hs hw id tx ty exit
    obtain ⟨hp,call,rank,_,bx,ln⟩ := push_index hn (by omega) id tx ty
    obtain ⟨tests,V,R,emit,res,-⟩ := B.sum_exit hp exit (by rw [bx,rank])
    have read := res.sample (B.locations (B.end_push hp exit).1) hs hw emit
      (tagged (A.path t) tests _)
    rw [call,rank,bx,ln] at read
    exact read
  sum_test := by
    intro j n r x l w t e q k hn hr _ _ hw id tx ty exit
    unfold AllReduce.norm at id
    have mode : 8 ≤ t.1.val%16 := by omega
    obtain ⟨emit,loc⟩ := B.end_norm mode exit
    have read := (B.norm t mode).result.sample loc (show 0 < 1 by decide) hw emit
      (tagged (A.path t) _ _)
    rw [show t.1.val/16 = j by omega,show t.1.val%8 = r by omega,tx,ty] at read
    exact read
  cleared := by
    intro j n r x l p w m t e q k hn hr _ _ active hw lt id tx ty exit
    obtain ⟨hp,call,rank,size,bx,ln⟩ := push_index hn hr id tx ty
    rw [←call,←rank,←size,←bx,←ln]
    exact B.cleared hp exit (by rwa [call]) hw (by rwa [size,bx,ln,call])

end Lachesis.AllReduce.History.Buffers
#print axioms Lachesis.AllReduce.History.Buffers.slots
