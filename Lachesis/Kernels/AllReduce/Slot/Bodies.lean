import Kernels.AllReduce.CountOfPlans
import Kernels.AllReduce.Slot.Order
import Kernels.AllReduce.Slot.Records

/-! # Recovering the guarded sends and the polling addresses -/

namespace Lachesis.AllReduce.History.Buffers
open Front Push
variable {S : Launches} {C : Calls} {H : History S C} {A : H.Control} (B : Buffers A)
  {t : S.Thread} {i : Nat} {hp : t.1.val%16 < 8}

theorem shard (given : (B.worker t hp).Given (t.1.val/16)) :
    let K := B.plan t hp
    let x := row (S:=S) C t
    let r := t.1.val%8
    let l := lane (S:=S) C t
    let o := C.shardSlot (t.1.val/16) x r l
    send t.1.val C r x (K.w.shard x r l) K.z K.v =
      [(K.z+15,Push.unicast t.1.val (x%8) o K.v)] := by
  obtain ⟨turn,size⟩ := Control.turn_size H
    (List.getElem?_eq_some_iff.mp (H.contract.row_at t.1)).1 given.first
  dsimp only [worker] at turn size
  obtain ⟨_,hx,_,_,hl⟩ := dims H hp
  have hr : t.1.val%8 < 8 := by omega
  have valid : row (S:=S) C t/8*8+t.1.val%8 < 2048 := by omega
  have bound := H.contract.slot_in (j:=t.1.val/16) (p:=0) (by decide) valid hl
  have := H.contract.aligned.1 (t.1.val%8) (row (S:=S) C t%8)
  dsimp only
  rw [Turn.shard_eq H turn size hx hr hl, send, Calls.shardSlot,
    ite_eq_left bound.1,ite_eq_left (by omega)]

theorem publish (given : (B.worker t hp).Given (t.1.val/16)) (k value : Nat) :
    let x := row (S:=S) C t
    let l := lane (S:=S) C t
    let o := C.sumSlot (t.1.val/16) x l
    publishSum t.1.val C ((B.plan t hp).w.sum x l) k value =
      [(k+20,Push.broadcast t.1.val o value)] := by
  obtain ⟨turn,size⟩ := Control.turn_size H
    (List.getElem?_eq_some_iff.mp (H.contract.row_at t.1)).1 given.first
  dsimp only [worker] at turn size
  obtain ⟨_,hx,_,_,hl⟩ := dims H hp
  have bound := H.contract.slot_in (j:=t.1.val/16) (p:=1) (by decide) hx hl
  dsimp only
  rw [Turn.sum_eq H turn size hx hl, publishSum, Calls.sumSlot,ite_eq_left bound.1,
    groupStore,ite_eq_left (Nat.dvd_iff_mod_eq_zero.mp bound.2)]

def shards (C : Calls) (t : S.Thread) : Poll.Bytes := fun q w =>
  heapBytes t.1.val (t.1.val%8)
    (C.shardSlot (t.1.val/16) (row (S:=S) C t) q (lane (S:=S) C t) + 4*w) 4

def sums (C : Calls) (t : S.Thread) : Poll.Bytes := fun _ w =>
  heapBytes t.1.val (t.1.val%8)
    (C.sumSlot (t.1.val/16) t.2.1.val t.2.2.val + 4*w) 4

theorem locations (given : (B.worker t hp).Given (t.1.val/16)) :
    Poll.Located (S.prog.env t) 8
      ((B.plan t hp).w.ptr C (t.1.val%8) (row (S:=S) C t) (lane (S:=S) C t))
      (shards (S:=S) C t) := by
  obtain ⟨turn,size⟩ := Control.turn_size H
    (List.getElem?_eq_some_iff.mp (H.contract.row_at t.1)).1 given.first
  dsimp only [worker] at turn size
  obtain ⟨_,hx,_,_,hl⟩ := dims H hp
  exact Push.located H (H.contract.call t.1) (by omega) hx hl turn size

theorem summing (given : (B.worker t hp).Given (t.1.val/16))
    (grid : entry t.1.val+11 < i) {rc : Record} (mem : (i,rc) ∈ (B.plan t hp).sums) :
    B.Only t i rc := by
  let x := row (S:=S) C t
  have hx : x < C.rows.getD (t.1.val/16) 0 := (dims H hp).1
  have hl := (dims H hp).2.2.2.2
  by_cases owner : x%8 = t.1.val%8
  · obtain ⟨k,tests,V,R,eq,_,res,_,narrow,pack,_⟩ := (B.plan t hp).sum.owner owner
    replace eq := eq.trans (congrArg (tests ++ ·) (B.publish given k (R 595)))
    rw [eq] at mem
    rcases List.mem_append.mp mem with poll|post
    · have act := res.actions (B.locations given) _ _ poll
      refine B.read (off:=fun q w => C.shardSlot (t.1.val/16) x q (lane (S:=S) C t) + 4*w)
        (r:=t.1.val%8) (by omega) (fun _ => grid) act ?_
      intro q hq w hw
      have : t.1.val = AllReduce.push (t.1.val/16) (t.1.val%8) := by
        unfold AllReduce.push; omega
      exact ⟨q,t.1.val%8,Eq.mp (congrArg (Route C (t.1.val/16) (t.1.val%8)
        (C.shardSlot (t.1.val/16) x q (lane (S:=S) C t) + 4*w) q (t.1.val%8)) this.symm)
        (Route.shard hx hq hl hw owner rfl)⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp post)
      exact B.broadcast hp grid (by rw [eq]; simp) owner narrow pack
  · rw [(B.plan t hp).sum.skip owner] at mem
    contradiction

end Lachesis.AllReduce.History.Buffers
