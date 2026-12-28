import Kernels.FA4SplitContext.SoftFeedTerminal
import Kernels.FA4SplitContext.SoftFeedEmitter
import Kernels.FA4SplitContext.SoftFeedLack
import Kernels.FA4SplitContext.SoftFeedHalt
import Kernels.FA4SplitContext.SoftFeedSync
import Kernels.FA4SplitContext.CorrFeedCycle

/-! # Score and probability exchange on the recorded path

The last matrix commit closes the correction cycle. During a stall the
current score and the preceding correction returns suffice for the next
softmax contributions, including the four elected releases. -/
namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Tile
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t : S.Thread} {B : Block c}
  {x u j : Nat} {w : Port}

theorem protocol (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (C : Certified H) (K : Corr.Fix.Certified H) (hu : u<2) :
    (plan H x u).Rules H.X := by
  have M := driver (x:=x) (schedule F D G R hu)
  exact rules F C hu (producers F D G R K hu) M
    (recycled F C K hu M (terminal F D G R hu))

theorem ready (C : Certified σ.H) (K : Corr.Fix.Certified σ.H)
    (D : W15.Domains σ.H) (G : W15.Setup σ.H) (returns : W15.Returns σ.H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt σ.H t)
    (rnd : σ.Round 1) (ht : t.1.val=1)
    (owner : c.owner B.b (256*B.m) B.h B.s=t.2.1.val)
    (hu : u<2) (hw : w≠.score) (hj : j<size B)
    (start : (Matrix.Gate.phases σ.H).Filled t.2.1.val 0)
    (scores : ∀ k ≤ j, ∃ e, Commit σ.H t.2.1.val u k e)
    (answered : ∀ k < j, ∀ d < 128, ∃ a, Link.returned σ.H t.2.1.val u k d a)
    (released : w=.lower → ∀ s : S.Thread, Link.Lane t.2.1.val 2 s →
      ∃ e, CorrPost σ.H s u j e) : (plan σ.H t.2.1.val u).Filled w j := by
  by_contra no
  rcases missing C K D G returns rnd ht owner hu hw hj no with
    ⟨s,⟨hs,hx,hg⟩,need⟩|⟨lower,s,lane,lack⟩
  · have small : s.2.2.val<256 := by omega
    have group : stage s.2.2.val=u := hg
    rcases need with initial|⟨k,bound,le,pending⟩|⟨k,lt,d,hd,lack⟩
    · rw [hx] at initial
      exact initial start
    · have M := driver (x:=t.2.1.val) (schedule σ.frame D G R hu)
      exact score_absent C rnd hs small hx group bound (producers σ.frame D G R K hu)
        M (recycled σ.frame C K hu M (terminal σ.frame D G R hu)) pending (scores k le)
    rw [hx,group] at lack
    exact lack (answered k lt d hd)
  exact lack (released lower s lane)

end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.protocol
#print axioms Lachesis.FA4SplitContext.Soft.Feed.ready
