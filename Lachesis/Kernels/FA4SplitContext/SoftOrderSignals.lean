import Kernels.FA4SplitContext.SoftFeedSync
import Proofs.Kit.Matrix.Handoff

/-! # The observed score and lower-word generations
Each heard score has a unique matrix commit. Each lower wait implies
posts from every softmax lane, each with its own earlier heard score. -/
namespace Lachesis.FA4SplitContext.Soft.Order.Route
open Front Flow Exec Prepare Tile Feed
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x j k u : Nat} {q : H.E}

theorem got_score (F : Frame H) (hu : u<2) (law : (plan H x u).Rules H.X)
    (h : Link.Lane x u t) (heard : Heard H t j q) :
    ∃ s, Commit H x u j s ∧ H.X.BasePath s q := by
  have got : Take H x u (j+1) q .score := .soft h rfl heard
  obtain ⟨s,offer,_,_⟩ :=
    ((law.good H.ok q).wait (w:=.score) (m:=j+1) got).reached j (Nat.lt_succ_self _) 0
      (by rw [Feed.Port.slots]; exact Nat.zero_lt_succ 0)
  change Feed.Offer _ _ _ _ _ _ _ at offer
  cases offer with
  | commit _ post =>
    have sync := carried F hu law (.commit rfl post) got (Nat.lt_succ_self _)
    refine ⟨s,post,sync.base ?_ ?_⟩
    · obtain ⟨_,_,_,_,_,_,_,E⟩ := post
      rintro ⟨_,_,_,_,bad⟩
      cases E.event.symm.trans bad
    obtain ⟨_,_,_,W⟩ := heard
    exact not_restrictedFence_acc W.event

theorem take_low (F : Frame H) (hu : u<2) (law : (plan H x u).Rules H.X)
    (got : Received H x u .lower k q) (lt : j≤k) (d : Nat) (hd : d<128) :
    ∃ s : S.Thread, ∃ e, Link.Lane x u s ∧ d=s.2.2.val%128 ∧ Post H s 112 j e ∧
      H.X.BasePath e q := by
  have accepted : Take H x u (k+1) q .lower := .matrix (by nofun) rfl got
  obtain ⟨e,offer,_,_⟩ := ((law.good H.ok q).wait (w:=.lower) (m:=k+1) accepted).reached j
    (Nat.lt_succ_of_le lt) d (by rw [Feed.Port.slots]; change d<256;omega)
  change Feed.Offer _ _ _ _ _ _ _ at offer
  cases offer with
  | @low s h eq post =>
    have sync := carried F hu law (.low h rfl post) accepted (Nat.lt_succ_of_le lt)
    refine ⟨s,e,h,eq,post,sync.base ?_ ?_⟩
    · obtain ⟨_,_,_,E⟩ := post
      exact not_restrictedFence_acc E.event
    obtain ⟨_,_,_,_,_,W⟩ := got
    exact not_restrictedFence_acc W.event
  | corrected _ eq _ => omega

theorem returned (F : Frame H) (C : Soft.Certified H) (hu : u<2)
    (law : (plan H x u).Rules H.X) (got : Received H x u .lower k q) :
    ∃ s, Commit H x u k s ∧ H.X.BasePath s q := by
  obtain ⟨t,e,h,_,post,after⟩ := take_low F hu law got le_rfl 0 (by decide)
  have hw : t.2.2.val<256 := by have := h.group; omega
  obtain ⟨r,heard,po,_⟩ := post.earlier C h.launch hw (k:=11) (.inl ⟨rfl,rfl⟩)
  obtain ⟨s,sent,first⟩ := got_score F hu law h heard
  obtain ⟨_,_,_,R⟩ := heard
  obtain ⟨_,_,_,E⟩ := post
  have mid := path_plain po (.inl (by rw [tcgen05,R.event] <;> rfl))
    (by rw [tcgen05,E.event] <;> rfl)
  exact ⟨s,sent,(first.trans mid).trans after⟩

end Lachesis.FA4SplitContext.Soft.Order.Route
#print axioms Lachesis.FA4SplitContext.Soft.Order.Route.returned
