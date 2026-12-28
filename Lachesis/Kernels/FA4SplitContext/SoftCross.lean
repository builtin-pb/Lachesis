import Kernels.FA4SplitContext.SoftLaw
import Kernels.FA4SplitContext.SoftCorrNums
import Kernels.FA4SplitContext.SoftEarlier
import Kernels.FA4SplitContext.SoftOnly

/-! # Every answered handoff includes the contributing seat

The observation can be later than required. The prefix recovered
by Ring2 then contains the required phase as well. -/
namespace Lachesis.FA4SplitContext.Soft.Link
open Front Flow Prepare Exec Ring2
open Dispatch (Location)
open Corr.Fix (Block turns)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t s : S.Thread} {D : Transcript}
  {i j k m n u x d : Nat} {g : Fin 4} {e q : H.E} {l : Word}

theorem carries (A : (plan H x u).Rules H.X)
    (give : (plan H x u).arr l m d e) (get : (plan H x u).wait l n q) (earlier : m<n)
    (strong : H.X.MorallyStrong e q) (send : H.X.rel e) (accept : H.X.acq q) : H.X.Sync e q := by
  have heard := ((A.good H.ok q).wait get).reached
  obtain ⟨w,arrival,_,edge⟩ := heard m earlier _ (A.bounds give)
  cases A.unique arrival give
  exact (edge strong).2 send accept

theorem same_lane (who : s.2.2.val=t.2.2.val%128 + 128*u) :
    stage s.2.2.val=u ∧ sub s=sub t := by
  unfold stage sub
  refine ⟨by omega,Fin.ext ?_⟩
  dsimp
  omega

theorem post_gate (P : Along 0 (trace p f s B D) (H.runs s)) (ps : H.Present s)
    (hs : s.1.val=1) (hu : u<2) (same : t.2.1.val=s.2.1.val)
    (who : s.2.2.val=t.2.2.val%128 + 128*u) (hj : j < size B+1) :
    ∃ e v, Stage H s (P.pos (gateAt p f s B j)) 2 [row t.2.1.val u (sub t)] (bar v) e ∧
      (plan H t.2.1.val u).arr (some (sub t)) j (seat s) e := by
  have hw : s.2.2.val < 256 := by omega
  have pos := (extent B H.contract).1
  have num := (gates hs hw pos).along P hj
  obtain ⟨r,hr,shape,reply⟩ := P.visit (gate_get pos hj)
  obtain ⟨_,V,_,_,rfl⟩ := Prepare.named_done shape reply
  obtain ⟨g,lane⟩ := same_lane who
  rw [syncId,row_id hs,g,lane,←same] at hr
  rw [g,lane,←same] at num
  obtain ⟨e,E⟩ := present_stage (k:=2) (op:=bar (V.own 2))
    (fp:=[row t.2.1.val u (sub t)]) ps hr rfl
  exact ⟨e,_,E,s,_,_,.inl ⟨hs,same.symm,g⟩,lane,rfl,num,E⟩

theorem get_gate (Q : Along 0 (B.itinerary H t) (H.runs t)) (pt : H.Present t)
    (ht : t.1.val=1) (hw : t.2.2.val/128=2) (hu : u<2) (hj : j<turns c B.b B.s+2) :
    ∃ q v w, Stage H t (Q.pos (B.slotAt H t j u)) 3 [row t.2.1.val u (sub t)] (check v w) q ∧
      (plan H t.2.1.val u).wait (some (sub t)) (j+1) q := by
  have num := (slots ht hw hu).along Q hj
  obtain ⟨r,hr,shape,reply⟩ := Q.visit (B.slot_get H t hj hu)
  obtain ⟨_,V,_,_,rfl⟩ := Prepare.named_done shape reply
  rw [row_id ht] at hr
  obtain ⟨w,W⟩ := present_stage (k:=2) (op:=bar (V.own 2))
    (fp:=[row t.2.1.val u (sub t)]) pt hr rfl
  obtain ⟨q,E⟩ := present_stage (k:=3) (op:=check (V.own 2) (V.own 3))
    (fp:=[row t.2.1.val u (sub t)]) pt hr rfl
  exact ⟨q,_,_,E,t,_,w,_,_,⟨ht,rfl,hw⟩,rfl,congrArg Nat.succ num,W,E⟩

end Lachesis.FA4SplitContext.Soft.Link
#print axioms Lachesis.FA4SplitContext.Soft.Link.post_gate
#print axioms Lachesis.FA4SplitContext.Soft.Link.get_gate
