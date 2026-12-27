import Kernels.DeepSeekRouter.Election
import Kernels.DeepSeekRouter.Producer.Link

/-! # Every chosen index follows a completed reduction

The writer of a private slot can see a peer's final low offer at a
boundary, but does not depend on the peer's reply to that offer. -/

namespace Lachesis.Router.Producer.Election
open Front Lachesis.Flow Meet

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t : S.Thread} {i n m k : Nat} {P : Tracks H}
    (E : Election P) (F : Frame H)

include F in
theorem sources (ht : t.1.val = 0) (hm : m < rounds t) (lt : m < n)
    (past : ∀ u, Peers (S := S) t u → Through (P u) n)
    (below : (E.laneTrace t ht).meetAt m < (P t).cut)
    (seen : ∀ ⦃z⦄, ownAt H.runs t ((E.laneTrace t ht).meetAt m) 1 0 = some z →
      ∃ e, H.X.ev e = .own t (t,(E.laneTrace t ht).meetAt m) 1 z) :
    Sources P t m ((E.laneTrace t ht).told m).ins :=
  answered F (E.visit ht hm) (E.ready ht hm lt past) below seen

include F in
theorem gathered (ht : t.1.val = 0) (hm : m < rounds t) (lt : m < n)
    (past : ∀ u, Peers (S := S) t u → Through (P u) n)
    (below : (E.laneTrace t ht).meetAt m < (P t).cut)
    {e : H.E} {x} (ev : H.X.ev e = .own t (t,i) k x)
    (earlier : (E.laneTrace t ht).meetAt m < i) :
    (E.laneTrace t ht).Joined m := by
  intro j lo le even q
  have jlt : j < rounds t := le.trans_lt hm
  have before : (E.laneTrace t ht).meetAt j ≤ (E.laneTrace t ht).meetAt m := by
    rcases le.eq_or_lt with rfl|less
    · exact le_rfl
    exact ((E.visit ht jlt).earlier (E.visit ht hm) less).le
  obtain ⟨u,y,v,peer,laneEq,sent,off⟩ :=
    E.sources F ht jlt (le.trans_lt lt) past (before.trans_lt below)
      (fun _ h => H.earlier ev (.inl (before.trans_lt earlier)) h) q
  have hu := peer.1.trans ht
  have bound : j < rounds u := by rwa [width peer]
  have first : group u = 0 := by
    by_contra ne
    rw [rounds,ite_eq_right ne] at bound
    omega
  obtain ⟨rfl,rfl⟩ := (E.visit hu bound).from_sent sent
  refine ⟨u,E.laneTrace u hu,first,laneEq,?_,off,?_⟩
  · intro a _ ha
    have one := E.visit ht (ha.trans jlt)
    have two := E.visit hu (ha.trans bound)
    have hi := one.earlier (E.visit ht jlt) ha
    have hj := two.earlier (E.visit hu bound) ha
    exact one.same two peer (hi.trans_le (before.trans below.le)) (hj.trans_le sent.le)
  · have h := E.visit hu (m := j-1) (by omega)
    have hl := h.earlier (E.visit hu bound) (by omega)
    have h' := E.visit ht (m := j-1) (by omega)
    have hl' := h'.earlier (E.visit ht jlt) (by omega)
    have at_ := h.actual (hl.trans_le sent.le)
    rw [peer.at_place] at at_
    exact (H.issued.2.1 _ _ _ _ _ _ _
      (h'.actual (hl'.trans_le (before.trans below.le))) q _).mpr
      ⟨_,_,_,_,_,at_,Fin.ext (by simpa [Env.lane,History.env_tid] using laneEq)⟩

end Lachesis.Router.Producer.Election
