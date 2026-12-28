import Kernels.MoeDispatch.Payload.Choice
import Kernels.MoeDispatch.Area.Input
import Kernels.MoeDispatch.Area.Control
import Kernels.MoeDispatch.Launch.Writer

/-! # Every booked token sends all four payloads

A byte selects its copying lane, vector, register and byte
in that register. Look back from the lane's exit to its destination
load and vector read, then to the corresponding word store. -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Send
variable {S : Launches} {C : Calls} {H : History S C} (D : H.Sends) (R : H.Ready)
    {t : S.Thread} {j r z u q d v a b : Nat}
include D R

private theorem copy_word (ht : t.1.val/8%6=1) (hn : Row (S:=S) C t)
    (hu : u < 8) (first : Dispatch.first C (t.1.val/48) (t.1.val%8) t.2.1.val u)
    (own : owner C (t.1.val/48) (t.1.val%8) t.2.1.val u = some q)
    (hd : d < 4) (hv : Owns d t.2.2.val v) (ha : a < 4) (hb : b < 4)
    (exit : ∃ p k e, H.X.ev e = .own t p k .exit) :
    let j := t.1.val/48
    let r := t.1.val%8
    let z := t.2.1.val
    let y := H.slot j r q z
    let off := byteAt t.2.2.val v
    ∃ e, H.X.ctaOf e=(t.1.val,z) ∧ ¬H.X.IsInit e ∧
      puts H.X e q (Send.offset C j r d y+off+4*a+b)
        (C.data (localMem j r d) (z*width d+off+4*a+b)).val := by
  obtain ⟨_,_,f,ev⟩ := exit
  obtain ⟨i,rfl,_⟩ := H.exit_pos ev
  let p := D.plan t ht
  have pa := D.aligned t ht
  have sent := D.before_exit ev ht hn
  obtain ⟨w,idx,block,lane⟩ := H.send_lane (t:=t) ht (u:=u) (by omega)
  have hw : w.1.val/8%6=1 := by rw [idx]; exact ht
  subst u
  have next : p.colStep w.2.2.val < p.colStep (w.2.2.val+1) :=
    col_grows (u:=t.2.2.val) w.2.2.val (p.colStep w.2.2.val) (p.a.ptr w.2.2.val)
  have lt := next.trans_le ((p.column_end hv hu).trans sent)
  obtain ⟨f',read⟩ := D.loaded (ht:=ht) hn hv hu ev lt
  have dest := (D.counters R).destination (D.ids R) hn hd hu read idx block hw
  have go := dest.1.mpr first
  obtain ⟨peer,ticket,_⟩ := dest.2 go
  have eq := Option.some.inj (peer.symm.trans own)
  have addr := (D.place hn hd hv hu read idx block rfl hw go).2.2
  rw [ticket,eq] at addr
  have store := (p.store_record hn hv hu go).trans addr
  have before := (p.before_sent hv hu go).trans_le sent
  have field : (quad (p.a.inputs.atVec v))[a]? = some ((p.a.inputs.atVec v).get a) := by
    interval_cases a <;> rfl
  obtain ⟨e,he⟩ := H.earlier ev (.inl before) (Prefix.write4 (before.trans (pa.seen ev)) store ha field)
  obtain ⟨g,hg,_⟩ := Prefix.before4 pa ev ((p.before_col (a:=w.2.2.val) hv).trans lt) (p.source_record hn hv) ha
  obtain ⟨x,hx,bound,parts⟩ := D.input_value R ht hd hg
  have val := put_word (owner_lt own) hb he
  rw [AllReduce.VectorRead.get,AllReduce.reply,hx,Val.loaded,Nat.mod_eq_of_lt bound,
    Nat.mod_eq_of_lt bound,parts b hb] at val
  exact ⟨e,by rw [ctaOf_own he,H.cta_location],not_init_own he,val⟩

theorem payload_write (hj : j < C.count) (hr : r < 8) (hz : z < C.rows j r)
    (visit : visits C j r z q) (hd : d < 4) (hb : b < width d)
    (exits : ∀ t : S.Thread, t.1.val = Dispatch.launch j 1 r → ∃ p k e, H.X.ev e = .own t p k .exit) :
    ∃ e, H.X.ctaOf e=(Dispatch.launch j 1 r,z) ∧ ¬H.X.IsInit e ∧
      puts H.X e q (Send.offset C j r d (H.slot j r q z)+b)
        (C.data (localMem j r d) (z*width d+b)).val := by
  obtain ⟨u,⟨hu,first,own⟩,_⟩ := first_of_visits visit
  obtain ⟨small,owns⟩ := Send.covers hd hb
  obtain ⟨t,idx,row,lane⟩ := H.contract.lane hj (s:=1) (by decide) hr (x:=z) (u:=firstLane d+b%3584/16)
    (by change z < max (C.rows j r) 1; omega) small
  have hk : t.1.val/8%6=1 := by unfold Dispatch.launch at idx; omega
  have call : t.1.val/48=j := by unfold Dispatch.launch at idx; omega
  have rank : t.1.val%8=r := by unfold Dispatch.launch at idx; omega
  have hn : Row (S:=S) C t := by unfold Row; rw [call,rank]; omega
  have hv : Owns d t.2.2.val (b/3584) := by rwa [lane]
  have h := D.copy_word R hk hn hu (by rw [call,rank,row]; exact first)
    (q:=q) (by rw [call,rank,row]; exact own) hd hv (a:=b%16/4) (by omega)
    (b:=b%4) (by omega) (exits t idx)
  dsimp only at h
  rw [call,rank,row,lane,idx] at h
  have eq (x : Nat) : x+byteAt (firstLane d+b%3584/16) (b/3584)+4*(b%16/4)+b%4 = x+b := by
    rw [byteAt, ← owns.1]
    omega
  simpa only [eq] using h

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.payload_write
