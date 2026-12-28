import Kernels.FA4SplitContext.SoftProgress
import Kernels.FA4SplitContext.SoftRank
import Kernels.FA4SplitContext.SoftPosts

/-! # A missing producer in an unfinished forward block

If a gate has no contribution from this lane, some peer still needs
its score, or needs an earlier return. This holds also for the last
gate, whose two scalars replace the two score loads. -/
namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare Tile
open Dispatch (Location Record)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {σ : Stall c S p f a} {u : S.Thread}
  {B : Block c} {j i k n d : Nat}

def EarlierNeed (σ : Stall c S p f a) (t : S.Thread) (B : Block c) (j : Nat) :=
  (¬ (Matrix.Gate.phases σ.H).Filled t.2.1.val 0) ∨
  (∃ k < size B, k ≤ j ∧
    AwaitingScore σ t (trace p f t B (actual σ.H t B)) (scoreAt p f t B k) k) ∨
  ∃ k < j, ∃ l < 128, ¬ ∃ a, Link.returned σ.H t.2.1.val (stage t.2.2.val) k l a

theorem Need.earlier (hu : u.1.val=1) (same : u.2.2.val/32=t.2.2.val/32)
    (hj : j < size B+1) (need : Need σ u B d)
    (before : meetings ((trace p f u B (actual σ.H u B)).take d) ≤
      ordinal t B j + (if j=size B then 0 else 9)) :
    EarlierNeed σ u B j := by
  rcases need with start|⟨k,hk,rfl,test⟩|⟨k,hk,rfl,lack⟩
  · exact .inl start
  · rw [score_rank σ.H hu hk,ordinal,ordinal,same] at before
    exact .inr (.inl ⟨k,hk,by split at before <;> omega,test⟩)
  rw [wake_rank σ.H hu hk,ordinal,ordinal,same] at before
  exact .inr (.inr ⟨k,by split_ifs at before <;> omega,lack⟩)

variable (C : Certified σ.H) (R : Corr.Fix.Certified σ.H)
  (D : W15.Domains σ.H) (G : W15.Setup σ.H) (returns : W15.Returns σ.H)
  (rnd : σ.Round 1) (ht : t.1.val=1) (hw : t.2.2.val<256)
  (owner : c.owner B.b (256*B.m) B.h B.s = t.2.1.val)
include C R D G returns rnd ht hw owner

theorem missing_gate (hj : j < size B+1) (lack :
    ¬ ∃ e, Link.arrives σ.H t.2.1.val (stage t.2.2.val) (Link.sub t) j (Link.seat t) e) :
    ∃ u : S.Thread, u.1.val=1 ∧ u.2.1.val=t.2.1.val ∧ u.2.2.val/32=t.2.2.val/32 ∧
      EarlierNeed σ u B j := by
  rcases rnd.peers t ht with fin|⟨b,wait⟩
  · have pre := finished_prefix (C.active ht hw B owner) fin
    have lt := (List.getElem?_eq_some_iff.mp
      (gate_get (p:=p) (f:=f) (t:=t) (D:=actual σ.H t B) (extent B σ.H.contract).1 hj)).1
    exact (lack (pre.sent ht hw hj lt)).elim
  obtain ⟨i,pre,u,hu,hx,same,d,_,need,le⟩ :=
    progress C R rnd ht hw D G returns owner wait
  have upper : i ≤ gateAt p f t B j := by
    by_contra! lt
    exact lack (pre.sent ht hw hj lt)
  have rank := le.trans (meetings_mono _ upper)
  rw [gate_rank σ.H ht hj] at rank
  refine ⟨u,hu,hx,same,need.earlier hu same hj ?_⟩
  split_ifs at rank ⊢ <;> omega

end Lachesis.FA4SplitContext.Soft
#print axioms Lachesis.FA4SplitContext.Soft.missing_gate
