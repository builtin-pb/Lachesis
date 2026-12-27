import Kernels.MoeDispatch.Send.Local
import Kernels.MoeDispatch.LocalAccess
import Kernels.MoeDispatch.SharedValue
import Kernels.MoeDispatch.Launch.Lanes

/-! # Destination cells indexed by block, payload and column -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Send
open AllReduce (sharedBytes)
variable {S : Launches} {C : Calls} {H : History S C} (D : H.Sends)
    {t : S.Thread} {i k c b κ d : Nat} {name : String} {e : H.E}

theorem local_step (hk : κ/8%6 = 1) (ni : ¬H.X.IsInit e) (mem : H.X.IsMemOp e)
    (hit : H.X.In e (some κ,.byte name (some (c,none)) b)) :
    ∃ t : S.Thread, ∃ hk i k op, t.1.val=κ ∧ H.X.ev e=.own t (t,i) k (.acc op) ∧
      (some t.1.val,Loc.byte name (some (c,none)) b) ∈ op.fp ∧ (D.plan t hk).Local i k op := by
  obtain ⟨t,i,k,op,eq,he,m⟩ := H.local_access ni mem hit
  subst κ
  obtain ⟨rc,h⟩ := (D.path t).observed (D.aligned t hk) he (D.plan t hk).walk
  exact ⟨t,hk,i,k,op,rfl,he,m,(D.plan t hk).classify ((D.plan t hk).find rc) h m⟩

def Published (t : S.Thread) (hk : t.1.val/8%6 = 1) (d : Nat) (e : H.E) : Prop :=
  let p := D.plan t hk
  H.X.ev e = .own t (t,p.cellStep d) 0
    (.acc ⟨sharedBytes t.1.val t.2.1.val destName (8*t.2.2.val+64*d) 8,
      .write .weak (p.cellValue d%2^64)⟩)

def Loaded (t : S.Thread) (hk : t.1.val/8%6 = 1) (d k a : Nat) (e : H.E) : Prop :=
  let p := D.plan t hk
  H.X.ev e = .own t (t,p.colStep d k a) 0
    (.acc ⟨sharedBytes t.1.val t.2.1.val destName (8*a+64*d) 8,
      .read .weak .ret ((p.ptr d k a).told.own 0)⟩)

def Row (C : Calls) (t : S.Thread) := C.rows (t.1.val/48) (t.1.val%8) ≠ 0

theorem table_write (hk : κ/8%6 = 1) (ni : ¬H.X.IsInit e) (mem : H.X.Writes e)
    (hit : H.X.In e (some κ,.byte destName (some (c,none)) b)) :
    ∃ t : S.Thread, ∃ ht d, Row (S:=S) C t ∧ t.2.2.val < 8 ∧ d < 4 ∧ D.Published t ht d e ∧
      t.1.val=κ ∧ t.2.1.val=c ∧ ∃ s < 8, b = 8*t.2.2.val+64*d+s := by
  obtain ⟨t,ht,i,k,op,eq,he,m,v⟩ := D.local_step hk ni (.inr mem) hit
  cases v with
  | scratchQ | scratchY => simp [sharedBytes,Send.apart] at m
  | read => simp [Writes,acc?,he,Op.writes] at mem
  | @publish d hn hu hd =>
    obtain ⟨s,hs,h⟩ := sharedBytes.mem.mp m
    simp only [Prod.mk.injEq,Loc.byte.injEq,Option.some.injEq] at h
    exact ⟨t,ht,d,hn,hu,hd,he,eq,by tauto,_,hs,by tauto⟩

theorem table_read (hk : κ/8%6 = 1) (ni : ¬H.X.IsInit e) (mem : H.X.Reads e)
    (hit : H.X.In e (some κ,.byte name (some (c,none)) b)) :
    ∃ t : S.Thread, ∃ ht d k a, Row (S:=S) C t ∧ d < 4 ∧ a < 8 ∧ D.Loaded t ht d k a e ∧
      t.1.val=κ ∧ t.2.1.val=c ∧ name=destName ∧ ∃ s < 8, b=8*a+64*d+s := by
  obtain ⟨t,ht,i,k,op,eq,he,m,v⟩ := D.local_step hk ni (.inl mem) hit
  cases v with
  | scratchQ | scratchY | publish => simp [Reads,acc?,he,Op.reads] at mem
  | @read d v a hn hd _ ha =>
    obtain ⟨s,hs,h⟩ := sharedBytes.mem.mp m
    simp only [Prod.mk.injEq,Loc.byte.injEq,Option.some.injEq] at h
    exact ⟨t,ht,d,v,a,hn,hd,ha,he,eq,by tauto,by tauto,_,hs,by tauto⟩

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.table_read
