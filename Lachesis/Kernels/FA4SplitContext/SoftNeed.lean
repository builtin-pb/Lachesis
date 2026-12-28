import Kernels.FA4SplitContext.SoftHalt
import Kernels.FA4SplitContext.SoftTestIndex
import Kernels.FA4SplitContext.SoftPending
import Kernels.FA4SplitContext.StartAdjust

/-! # Dependencies of a stalled softmax lane

The scheduler's publication is available on every live ticket.
A wait on a correction return can only be for a positive generation. -/
namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare Exec Tile
open Dispatch (Location Record)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {σ : Stall c S p f a} {b : σ.E}
  {B : Block c} {T : Transcript} {i j k n d : Nat} {xs : List (Entry Location)}

theorem published (D : W15.Domains σ.H) (G : W15.Setup σ.H) (R : W15.Returns σ.H)
    (rnd : σ.Round 1) (ht : t.1.val=1) (live : t.2.1.val < c.tickets c.batch) :
    W15.Posted σ.H t.2.1.val := by
  obtain ⟨u,hu,ux,hw,_⟩ := W15.chosen σ.H ht
  rw [← ux]
  exact ((W15.settled D G R rnd hu hw (Tile.adjusting rnd hu (by omega))).1
    (by rw [ux]; exact live)).1

theorem waiting_return (C : Certified σ.H) (R : Corr.Fix.Certified σ.H)
    (rnd : σ.Round 1) (ht : t.1.val=1) (hw : t.2.2.val<256)
    (wait : σ.Waiting t b)
    (test : Testing σ t b i (event t 208) (n%2 == 0))
    (idx : Link.sequence σ.H t 1 (event t 208) i = n) :
    ∃ j, n=j+1 ∧ ∃ d < 128, ¬ ∃ a, Link.returned σ.H t.2.1.val (stage t.2.2.val) j d a := by
  obtain ⟨v,y,ev,raw⟩ := test
  exact Link.blocked_wake σ.frame C R ht (u:=stage t.2.2.val) rfl (by unfold stage; omega)
    wait.1 (rnd.blocked t ht b wait) ev raw idx

theorem idle_needs (C : Certified σ.H) (R : Corr.Fix.Certified σ.H)
    (rnd : σ.Round 1) (ht : t.1.val=1) (hw : t.2.2.val<256)
    (stuck : Stalled σ t (standby c p f t) d) :
    ¬(Matrix.Gate.phases σ.H).Filled t.2.1.val 0 := by
  rcases stuck with ⟨_,lack⟩|⟨_,_,P,i,pc,fp,odd,b,h,pt,wait,test⟩
  · exact lack
  obtain ⟨rfl,rfl,rfl⟩ := idle_index h
  obtain ⟨j,no,_⟩ := waiting_return C R rnd ht hw wait (n:=0) test
    ((Link.wake_standby hw).number (by decide : 0<1) pt)
  omega

def AwaitingScore (σ : Stall c S p f a) (t : S.Thread) (xs : List (Entry Location))
    (d j : Nat) :=
  ∃ n z, ∃ P : Combine.Path σ.H t xs z n, ∃ i b,
    Combine.Point P i d ∧ σ.Waiting t b ∧ Testing σ t b i (event t 96) (Phase.odd .parity (j%2))

def Need (σ : Stall c S p f a) (t : S.Thread) (B : Block c) (d : Nat) :=
  (¬(Matrix.Gate.phases σ.H).Filled t.2.1.val 0) ∨
  (∃ j < size B, d=scoreAt p f t B j ∧
    AwaitingScore σ t (trace p f t B (actual σ.H t B)) d j) ∨
  ∃ j < size B+1, d=wakeAt p f t B (j+1) ∧
    ∃ k < 128, ¬ ∃ a, Link.returned σ.H t.2.1.val (stage t.2.2.val) j k a

theorem active_needs (C : Certified σ.H) (R : Corr.Fix.Certified σ.H)
    (D : W15.Domains σ.H) (G : W15.Setup σ.H) (returns : W15.Returns σ.H)
    (rnd : σ.Round 1) (ht : t.1.val=1) (hw : t.2.2.val<256)
    (owner : c.owner B.b (256*B.m) B.h B.s = t.2.1.val)
    (stuck : Stalled σ t (trace p f t B (actual σ.H t B)) d) :
    Need σ t B d := by
  rcases stuck with ⟨_,lack⟩|⟨_,_,P,i,pc,fp,odd,b,h,pt,wait,test⟩
  · exact .inl lack
  have pos := (extent B σ.H.contract).1
  rcases test_at pos h with ⟨j,hj,eq,rfl,rfl⟩|⟨n,hn,rfl,rfl,rfl⟩|⟨_,rfl,rfl⟩
  · exact .inr (.inl ⟨j,hj,eq,_,_,P,i,b,pt,wait,test⟩)
  · obtain ⟨j,rfl,lack⟩ := waiting_return C R rnd ht hw wait test
      ((Link.wakes hw pos).number hn pt)
    exact .inr (.inr ⟨j,by omega,rfl,lack⟩)
  obtain ⟨_,_,ev,raw⟩ := test
  exact (W15.full_answer D G ht (rnd.blocked t ht b wait) wait.1 ev raw
    (published D G returns rnd ht (live_of_owner σ.H owner))).elim

end Lachesis.FA4SplitContext.Soft
#print axioms Lachesis.FA4SplitContext.Soft.active_needs
