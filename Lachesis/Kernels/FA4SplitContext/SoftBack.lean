import Kernels.FA4SplitContext.SoftCross

/-! # The paired correction release and softmax wait -/
namespace Lachesis.FA4SplitContext.Soft.Link
open Front Flow Prepare Exec Ring2
open Dispatch (Location)
open Corr.Fix (Block turns)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t s : S.Thread} {D : Transcript}
  {i j k m n u x d : Nat}

theorem post_ack (Q : Along 0 (B.itinerary H t) (H.runs t)) (pt : H.Present t)
    (ht : t.1.val=1) (hw : t.2.2.val/128=2) (hu : u<2) (hj : j<turns c B.b B.s+2) :
    ∃ e v, Stage H t (Q.pos (B.ackAt H t j u)) 0 (bell t.2.1.val u) (update v) e ∧
      (plan H t.2.1.val u).arr none j (t.2.2.val%128) e := by
  have num := (returns hw hu).along Q hj
  obtain ⟨r,hr,⟨v,rfl⟩,_⟩ := Q.visit (B.ack_get H t hj hu)
  obtain ⟨e,E⟩ := present_stage (k:=0) (op:=update v) (fp:=bell t.2.1.val u) pt hr rfl
  exact ⟨e,v,E,t,_,v,⟨ht,rfl,hw⟩,rfl,num,E⟩

theorem get_ack (P : Along 0 (trace p f s B D) (H.runs s)) (ps : H.Present s)
    (hs : s.1.val=1) (hu : u<2) (same : t.2.1.val=s.2.1.val)
    (who : s.2.2.val=t.2.2.val%128 + 128*u) (hj : j < size B+2) :
    ∃ q v, Stage H s (P.pos (wakeAt p f s B j)) 1 (bell t.2.1.val u) (listen j v) q ∧
      (plan H t.2.1.val u).wait none j q := by
  have hw : s.2.2.val < 256 := by omega
  have pos := (extent B H.contract).1
  have num := (wakes hw pos).along P hj
  obtain ⟨r,hr,⟨y,v,rfl⟩,_⟩ := P.visit (wake_get pos hj)
  obtain ⟨g,lane⟩ := same_lane who
  obtain ⟨q,E⟩ := present_stage (k:=1) (op:=listen j v)
    (fp:=bell s.2.1.val (stage s.2.2.val)) ps hr rfl
  rw [g,←same] at num E
  exact ⟨q,v,E,s,_,v,⟨hs,same.symm,g⟩,num,E⟩

end Lachesis.FA4SplitContext.Soft.Link
#print axioms Lachesis.FA4SplitContext.Soft.Link.post_ack
#print axioms Lachesis.FA4SplitContext.Soft.Link.get_ack
