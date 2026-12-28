import Kernels.FA4SplitContext.CorrFeedCycle
import Kernels.FA4SplitContext.SoftExchange
import Kernels.FA4SplitContext.SoftFeedSync

/-! # Paths through the softmax lane and the matrix receipt
For an accumulator read the causal path follows a score observation
then the named gate. For the next product the path follows one of the
128 correction credits included in the matrix warp's lower wait. -/
namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Prepare Tile Exec Ring2
open Corr.Fix (Block turns)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t : S.Thread} {g : Fin 4}
  {e q : H.E} {x j u k : Nat}

theorem outgoing (F : Frame H) (hu : u<2) (A : (plan H x u).Rules H.X)
    (lane : Link.Lane x 2 t) (send : CorrPost H t u j e) (wait : Received H x u .lower k q)
    (le : j≤k) : H.X.BasePath e q := by
  have give : Offer H x u j (128+t.2.2.val%128) e .lower := .corrected lane rfl send
  have seen : Take H x u (k+1) q .lower := .matrix (by intro h; cases h) rfl wait
  have sync := carried F hu A give seen (Nat.lt_succ_of_le le)
  obtain ⟨_,_,_,E⟩ := send
  obtain ⟨_,_,_,_,_,W⟩ := wait
  exact sync.base (not_restrictedFence_acc E.event) (not_restrictedFence_acc W.event)

theorem score_gate (C : Certified H) (hu : u<2) (A : (Link.plan H x u).Rules H.X)
    (owner : c.owner B.b (256*B.m) B.h B.s=x)
    (hj : j<size B) (slot : Link.accepted H x u g (j+1) q) :
    ∃ e, Take H x u (j+1) e .score ∧ H.X.BasePath e q := by
  have heard := ((A.good H.ok q).wait (w:=some g) (m:=j+1) slot).reached
  obtain ⟨a,give,_,edge⟩ := heard j (Nat.lt_succ_self _) 0 (by change 0<64; decide)
  obtain ⟨e,take,_,first⟩ := score_at_gate C hu owner hj give
  obtain ⟨s,_,_,lane,_,_,_,E⟩ := give
  obtain ⟨ht,hx⟩ : s.1.val=1 ∧ s.2.1.val=x := by
    rcases lane with h|h <;> exact ⟨h.launch,h.cta⟩
  obtain ⟨t,_,_,_,_,⟨hs,same,_⟩,_,_,_,W⟩ := slot
  have strong : H.X.MorallyStrong a q := MorallyStrong.of_cta E.event W.event
    (by rw [ctaOf_own E.event,ctaOf_own W.event,H.cta_location,H.cta_location,ht,hs,hx,same]) rfl rfl
  have sync := (edge strong).2 (by rw [rel,acc?,E.event]; rfl) (by rw [acq,acc?,W.event]; rfl)
  exact ⟨e,take,first.trans (sync.base (not_restrictedFence_acc E.event)
    (not_restrictedFence_acc W.event))⟩

theorem incoming (F : Frame H) (C : Certified H) (hu : u<2)
    (A : (Link.plan H x u).Rules H.X) (law : (plan H x u).Rules H.X)
    (owner : c.owner B.b (256*B.m) B.h B.s=x)
    (hj : j<size B) (slot : Link.accepted H x u g (j+1) q)
    (post : Commit H x u k e) (le : k≤j) : H.X.BasePath e q := by
  obtain ⟨s,take,edge⟩ := score_gate C hu A owner hj slot
  have sync := carried F hu law (.commit rfl post) take (Nat.lt_succ_of_le le)
  obtain ⟨_,_,_,_,_,_,_,E⟩ := post
  have no : ¬H.X.IsRestrictedFence e := by
    rintro ⟨_,_,_,_,bad⟩; cases E.event.symm.trans bad
  cases take with
  | matrix impossible _ _ => exact (impossible rfl).elim
  | soft _ _ got =>
    obtain ⟨_,_,_,W⟩ := got
    exact (sync.base no (not_restrictedFence_acc W.event)).trans edge

end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.incoming
#print axioms Lachesis.FA4SplitContext.Soft.Feed.outgoing
