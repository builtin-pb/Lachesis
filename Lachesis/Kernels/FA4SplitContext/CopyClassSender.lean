import Kernels.FA4SplitContext.CopyClassFind
import Kernels.FA4SplitContext.CopyClassName
import Kernels.FA4SplitContext.CopyClassOpen

/-! # Every arrival at a full slot is a credit or a completed strip
The index on a payment counts transfers, before reducing modulo four.
This distinguishes slots reused many times in a long context. -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Runner
open Front Flow Prepare Exec Corr.Fix
open Partial (high low)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c}
  {e : H.E} {k j : Nat}

theorem rounds (hj : j<Soft.size B) : j ≤ high c B.b B.s - 1 - low c B.b B.s := by
  unfold Soft.size at hj
  omega

theorem ordinary (R : Runner H B t) : B.b≠4294967295 := by
  have := R.lane.host
  have := H.contract.batch_le
  omega

set_option maxHeartbeats 1200000 in
theorem sender (R : Runner H B t) (U : H.Units) (hk : k<4)
    (send : Low.Sender H t.2.1.val (fullOff k) e) :
    ∃ j<Soft.size B,
      (2*j%4=k ∧ (R.Credit (Index.key j+3) (2*j) 24576 e ∨
        ∃ d<3, R.Report (Index.key j+(5+2*d)) (2*j) e)) ∨
      ((2*j+1)%4=k ∧ (R.Credit (Index.value j+3) (2*j+1) 16384 e ∨
        ∃ d<2, R.Report (Index.value j+(5+2*d)) (2*j+1) e)) := by
  rcases regions R.lane.frame R.lane.inputs R.lane.setup R.lane.receipts
      (by unfold fullOff;omega) (by unfold fullOff;omega) (by unfold fullOff;omega) send with
      ⟨_,s,i,hs,same,hw,pay⟩|⟨lo,_⟩
  swap
  · unfold fullOff at lo
    omega
  obtain ⟨z,y,r,ev,hr,need⟩ := pay.visible
  have equal := R.selected hs same hw ev hr need
  subst s
  obtain ⟨l,pt,place⟩ := R.find ev hr need
  cases place with
  | @k_open j hj =>
    obtain ⟨_,hit⟩ := Index.k_charge (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      R.ordinary (rounds hj)
    obtain ⟨eq,credit⟩ := credit_at pt hr pay hk hit
    exact ⟨j,hj,.inl ⟨eq,.inl credit⟩⟩
  | @k_copy j d hj hd =>
    obtain ⟨_,hit⟩ := Index.k_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      (rounds hj) hd R.ordinary
    obtain ⟨eq,report⟩ := report_at (idx:=2) (o:=2*j) pt hr pay hk (packet pt hr hit) (by omega)
    exact ⟨j,hj,.inl ⟨eq,.inr ⟨d,hd,report⟩⟩⟩
  | @q_copy u d hu hd =>
    obtain ⟨_,hit⟩ := Index.q_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      (low c B.b B.s) (high c B.b B.s) B.b hu hd
    exact (query_away hr pay (packet pt hr hit) hu).elim
  | @v_open j hj =>
    obtain ⟨_,hit⟩ := Index.v_charge (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      R.ordinary (rounds hj)
    obtain ⟨eq,credit⟩ := credit_at pt hr pay hk hit
    exact ⟨j,hj,.inr ⟨eq,.inl credit⟩⟩
  | @v_copy j d hj hd =>
    obtain ⟨_,lo,hi,hit⟩ := Index.v_at (S.prog.env t) c p.ℓ f.ℓ t.2.1.val B.m B.h
      R.ordinary (rounds hj) hd
    obtain ⟨eq,report⟩ := report_at (idx:=3) (o:=2*j+1) pt hr pay hk (mapped U pt hr ev lo hi hit) (by omega)
    exact ⟨j,hj,.inr ⟨eq,.inr ⟨d,hd,report⟩⟩⟩

end Lachesis.FA4SplitContext.Tile.Loader.Runner
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Runner.sender
