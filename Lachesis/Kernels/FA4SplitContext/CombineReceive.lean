import Kernels.FA4SplitContext.CombineBetween

/-! # Every producer's posts precede a consumer past the second barrier -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {t u : S.Thread}
  {H : History c S p f a} {i j k n l m b pc x : Nat} {z : State}
  {R : Replies} {r : Record} {Q : Path H u (trace u c p a b R) z 790} {e : H.E}

theorem receive {fp : List Location} {v : Val} {entry : Entry Location}
    (ht : t.1.val = 2) (same : u.1 = t.1) (ux : u.2.1.val = t.2.1.val)
    (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨fp,.read .weak .ret v⟩))
    (epoch : 1 < H.barIndex t i) (checked : Checked Q (secondBar u c p a b))
    (lt : j < secondBar u c p a b) (hx : (trace u c p a b R)[j]? = some entry) :
    j < Q.done.length ∧ ∃ r, (H.runs u)[Q.along.pos j]? = some r ∧
      entry.shape (meetings ((trace u c p a b R).take j)) r ∧ H.Visible u (Q.along.pos j) r ∧
      ∀ ⦃d : H.E⦄ ⦃k xs w⦄, H.X.ev d = .own u (u,Q.along.pos j) k (.acc ⟨xs,.write .weak w⟩) → H.X.BasePath d e := by
  obtain ⟨a,arr,ord,reach⟩ := H.prior_arrival (barriers H) ht ev same ux epoch
    (by simp [tcgen05,ev])
  obtain ⟨h,_,bar,tag,_,atA⟩ := H.bar_arrival t (barriers H) ht arr
  have positive : 0 < H.barIndex u h := by rw [← tag,ord]; decide
  have done := second_through checked atA bar positive
  obtain ⟨small,r,hr,shape,_⟩ := done.visit lt hx
  refine ⟨lt.trans_le done.1,r,hr,shape,H.visible_before atA small hr,?_⟩
  intro d k xs w event
  have edge := CausalPo.ordinary (H.po event atA (.inl small))
    (by simp [tcgen05,event]) (by simp [tcgen05,atA])
  exact edge.base.trans reach

theorem visible_epoch {t : S.Thread} (ht : t.1.val = 2)
    {P : Path H t (trace t c p a b R) z 790} (pt : Point P i j)
    (lt : secondBar t c p a b < j) : 1 < H.barIndex t i := by
  have done := pt.through le_rfl
  exact after_second ht (lt.trans_le done.1) (done.2 _ lt)

end Lachesis.FA4SplitContext.Combine
