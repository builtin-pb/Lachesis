import Kernels.MoeDispatch.Send.TableAccess
import Kernels.MoeDispatch.Send.Publish

/-! # Resolving a destination

A pointer read follows the first barrier. Its wait accounts for
the thread in the chosen column and hence for the store to this
cell. Every byte of the read has that single possible source. -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Send
open AllReduce (sharedBytes)
variable {S : Launches} {C : Calls} {H : History S C} (D : H.Sends)
    {t w : S.Thread} {ht : t.1.val/8%6 = 1} {hw : w.1.val/8%6 = 1}
    {d k a : Nat} {e f g : H.E}

theorem only_publisher (small : w.2.2.val < 8) (pub : D.Published w hw d f)
    (l : Location) (hl : l ∈ H.X.fp f) (ni : ¬H.X.IsInit g) (write : H.X.Writes g)
    (hit : H.X.In g l) : g=f := by
  unfold Published at pub
  rw [(fp_own pub).trans sharedBytes.mapped] at hl
  obtain ⟨s,hs,rfl⟩ := sharedBytes.mem.mp hl
  obtain ⟨v,hv,p,hn,sm,hp,post,idx,cta,b,hb,eq⟩ := D.table_write hw ni write hit
  have lane : v.2.2.val=w.2.2.val := by omega
  obtain rfl : v=w := thread_ext idx cta lane
  obtain rfl : d=p := by omega
  unfold Published at post
  apply Prefix.same_event (D.aligned v hv) post pub
  exact (D.plan v hv).cell_record hn sm hp

theorem supplied (hn : Row (S:=S) C t) (hd : d < 4) (ha : a < 8)
    (read : D.Loaded t ht d k a e)
    (idx : w.1=t.1) (cta : w.2.1.val=t.2.1.val) (lane : w.2.2.val=a) :
    ∃ f, D.Published w (by rw [idx]; exact ht) d f ∧ H.X.Cause f e ∧ H.X.fp f=H.X.fp e := by
  have hw : w.1.val/8%6 = 1 := by rw [idx]; exact ht
  unfold Loaded at read
  have later := (D.plan t ht).past_gate hn (D.plan t ht).after_gate ((D.aligned t ht).seen read)
  obtain ⟨i,q,x,g,atB,hg⟩ := H.arrival_before read idx cta later
  have small : w.2.2.val < 8 := lane.symm ▸ ha
  have live : Row (S:=S) C w := by unfold Row at *; rw [idx]; exact hn
  obtain ⟨f,hf⟩ := (D.plan w hw).past_cell (D.aligned w hw) live small hd atB hg
  obtain ⟨zero,no⟩ := (D.plan w hw).initial_phase live ((D.plan w hw).before_gate small d hd)
    ((D.aligned w hw).seen hf)
  refine ⟨f,hf,H.bar_cause hf read idx cta (zero.symm ▸ later) no (ad:=?_),?_⟩
  · rw [address_own hf,address_own read]
    simp only [Ev.fp,idx,cta,lane]
  · rw [(fp_own hf).trans sharedBytes.mapped,(fp_own read).trans sharedBytes.mapped,congrArg Fin.val idx,cta,lane]

theorem resolve (hn : Row (S:=S) C t) (hd : d < 4) (ha : a < 8)
    (read : D.Loaded t ht d k a e)
    (idx : w.1=t.1) (cta : w.2.1.val=t.2.1.val) (lane : w.2.2.val=a) :
    ((D.plan t ht).ptr d k a).told.own 0 =
      .num ((D.plan w (by rw [idx]; exact ht)).cellValue d%2^64) := by
  obtain ⟨f,pub,before,same⟩ := D.supplied hn hd ha read idx cta lane
  unfold Loaded at read
  unfold Published at pub
  have lt := Nat.mod_lt ((D.plan w (by rw [idx]; exact ht)).cellValue d) (by decide : 0 < 2^64)
  have eq := H.shared_value (κ:=t.1) ((fp_own read).trans sharedBytes.mapped) same
    (by rw [Reads,acc?,read]; rfl) (by simp [Writes,acc?,read,Op.writes])
    (by rw [Writes,acc?,pub]; rfl) (not_init_own pub) (by rw [wv,acc?,pub]; rfl) lt before
    (fun l hl _ hi hw hm => D.only_publisher (by omega) pub l (same.symm ▸ hl) hi hw hm)
  exact (show H.X.rv e = _ by rw [rv,acc?,read]; rfl).symm.trans eq

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.resolve
