import Kernels.FA4SplitContext.SoftAdvance
import Kernels.FA4SplitContext.SoftLocal
import Kernels.FA4SplitContext.SoftCross

/-! # The actual posts in an active softmax prefix -/
namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare Tile
open Dispatch (Location Record)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c}
  {D : Transcript} {j i k u d n : Nat} {r : Record}
  {fp : List Location} {op : Op Empty .thread}

theorem Link.visible_stage (vis : H.Visible t i r) (hr : (H.runs t)[i]? = some r)
    (one : r.own[k]? = some [.acc ⟨fp,op⟩]) : ∃ b, Link.Stage H t i k fp op b := by
  obtain ⟨b,hb⟩ := vis (k:=k) (j:=0) (x:=.acc ⟨fp,op⟩) (by rw [one]; rfl)
  exact ⟨b,hb,by simp [hr,one]⟩

theorem Prefix.sent (pre : Prefix H t (trace p f t B D) d)
    (ht : t.1.val=1) (hw : t.2.2.val<256) (hj : j<size B+1)
    (prior : gateAt p f t B j < d) :
    ∃ e, Link.arrives H t.2.1.val (stage t.2.2.val) (Link.sub t) j (Link.seat t) e := by
  have pos := (extent B H.contract).1
  obtain ⟨_,_,_,i,r,pt,hr,hs,reply,vis⟩ := pre.entry prior (gate_get pos hj)
  have num := (Link.gates ht hw pos).number hj pt
  obtain ⟨_,V,_,_,rfl⟩ := Prepare.named_done hs reply
  rw [syncId,Link.row_id ht] at hr vis
  obtain ⟨e,E⟩ := Link.visible_stage (k:=2) (op:=Link.bar (V.own 2))
    (fp:=[Link.row t.2.1.val (stage t.2.2.val) (Link.sub t)]) vis hr rfl
  exact ⟨e,t,i,_,.inl ⟨ht,rfl,rfl⟩,rfl,rfl,num,E⟩

def Signal (H : History c S p f a) (t : S.Thread) (B : Block c) (j off d : Nat) :=
  ∃ n z, ∃ P : Combine.Path H t (trace p f t B (actual H t B)) z n, ∃ i e v,
    Combine.Point P i (atBlock p f t B j+d) ∧
      Link.Stage H t i 0 (event t off) (Link.update v) e

theorem Prefix.lower (pre : Prefix H t (trace p f t B (actual H t B)) d)
    (hj : j < size B) (prior : atBlock p f t B j+11 < d) :
    Signal H t B j 112 11 := by
  obtain ⟨_,_,P,i,r,pt,hr,hs,_,vis⟩ := pre.entry prior (lower_signal hj)
  obtain ⟨v,rfl⟩ := hs
  obtain ⟨e,h⟩ := Link.visible_stage (k:=0) (op:=Link.update v) (fp:=event t 112) vis hr rfl
  exact ⟨_,_,P,i,e,v,pt,h⟩

theorem Prefix.upper (pre : Prefix H t (trace p f t B (actual H t B)) d)
    (hj : j < size B) (won : lead f t = (S.prog.env t).lane)
    (prior : atBlock p f t B j+17 < d) :
    Signal H t B j 128 17 := by
  obtain ⟨_,_,P,i,r,pt,hr,hs,_,vis⟩ := pre.entry prior (upper_signal hj won)
  obtain ⟨v,rfl⟩ := hs
  obtain ⟨e,h⟩ := Link.visible_stage (k:=0) (op:=Link.update v) (fp:=event t 128) vis hr rfl
  exact ⟨_,_,P,i,e,v,pt,h⟩

end Lachesis.FA4SplitContext.Soft
#print axioms Lachesis.FA4SplitContext.Soft.Prefix.sent
