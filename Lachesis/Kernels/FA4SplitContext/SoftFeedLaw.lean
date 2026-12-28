import Kernels.FA4SplitContext.SoftFeedReuse
import Proofs.Kit.Cut

/-! # The three probability-pipeline barriers are unit-count mbarriers -/
namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Tile Exec Ring2
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x u j i k m n o d : Nat}
  {e q : H.E} {w : Port}

private theorem unit_upd (lt : d < k) :
    (Mode.ring (List.replicate k 0) []).upd d = .mb 1 0 := by
  simp only [Mode.upd,List.length_replicate,if_pos lt,List.getD_eq_getElem?_getD,
    List.getElem?_replicate,Option.getD_some]
  rfl

theorem Offer.upd (h : Offer H x u j d e w) :
    Update H.X e (((plan H x u).mode w j).upd d) := by
  change Update _ _ ((Mode.ring (List.replicate w.seats 0) []).upd d)
  rw [unit_upd h.bounds]
  cases h with
  | commit _ r =>
    obtain ⟨_,_,v,_,_,_,_,a⟩ := r
    exact ⟨.unit,.release,.cluster,none,v,by rw [acc?,a.event]; rfl,trivial⟩
  | low _ _ r | high _ _ _ r | corrected _ _ r =>
    obtain ⟨_,v,_,a⟩ := r
    exact ⟨.thread,.release,.cta,some .ret,v,by rw [acc?,a.event]; rfl,trivial⟩

theorem Take.test (h : Take H x u n q w) : (plan H x u).Test H.X w n q := by
  refine .inl ⟨rfl,?_⟩
  cases h with
  | @soft t j _ next heard =>
    obtain ⟨i,v,_,a⟩ := heard
    subst n
    exact ⟨t,(t,i),1,event t 96,.acquire,.cta,v,a.event⟩
  | matrix _ next got =>
    obtain ⟨t,i,v,_,_,a⟩ := got
    subst n
    exact ⟨t,(t,i),1,_,.acquire,.cta,v,a.event⟩

theorem law (C : Certified H) (hu : u < 2) (M : Driver H x u) (R : Recycled H x u)
    (words : ∀ w, (plan H x u).Active w → ∃ z, (plan H x u).Word H.X w z) :
    (plan H x u).Rules H.X where
  finite := H.graph.finite_noninitial
  valid w _ := by
    change (Mode.ring (List.replicate w.seats 0) []).Valid
    have pos : 0 < w.seats := by cases w <;> decide
    simp [Mode.Valid,pos]
  next _ _ := rfl
  word := words
  bounds {w _ _ _} h := by rw [Port.slots]; exact Offer.bounds h
  unique a b := Offer.unique a b
  seat a b := Offer.seat hu a b
  update h := Offer.upd h
  test h := Take.test h
  reuse h past := Feed.reuse C hu M R h past
  floor h _ := Feed.floor C hu M h

end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.law
