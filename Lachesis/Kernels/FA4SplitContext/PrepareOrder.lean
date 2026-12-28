import Kernels.FA4SplitContext.PrepareSites

/-! # An issued meeting cannot be a second copy of an earlier one

The order lemma uses counts on the actual thread, which keep increasing
past a refusal. A meeting seen in the path has the site's stated offer,
even at the first mismatched reply. -/

namespace Lachesis.FA4SplitContext.Prepare
open Front
open AllReduce.Meet (advance through)

variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {m n i j : Nat} {x : Entry (Option Nat × Loc)}
  {r : StepOut (Option Nat × Loc)} {o : Offer} {ins : Offers}

theorem ordered (H : History c S p f a) {k b k' b' x y}
    (left : ownAt H.runs t i k b = some (.meet (place m) o ins))
    (right : ownAt H.runs t j k' b' = some (.meet (place n) x y)) (lt : i < j) :
    m < n := by
  obtain ⟨_,hz⟩ := H.issued.1 t
  obtain ⟨u,hu,hx⟩ := Option.bind_eq_some_iff.mp left
  obtain ⟨v,hv,hy⟩ := Option.bind_eq_some_iff.mp right
  obtain ⟨_,_,_,step,tail⟩ := issues_at hz hu
  have at_j : ((H.runs t).drop (i+1))[j-(i+1)]? = some v := by
    rw [List.getElem?_drop,Nat.add_sub_of_le lt]
    exact hv
  obtain ⟨_,_,pre,step',_⟩ := issues_at tail at_j
  obtain ⟨_,h₁,eq⟩ := advance step (l:=place m) (o:=o) (ins:=ins) ⟨k,b,hx⟩
  obtain ⟨_,h₂,_⟩ := advance step' (l:=place n) (o:=x) (ins:=y) ⟨k',b',hy⟩
  simp only [place,History.meet,Prod.mk.injEq,Loc.meet.injEq] at h₁ h₂
  have := through pre
  omega

theorem Role.one (R : Role H t m x) : x.meets ≤ 1 := by
  cases R with
  | plain hz => rw [hz]; decide
  | shfl eq | bar eq => rw [eq]; exact le_rfl

theorem Role.speaks (R : Role H t m x) (hx : x.meets ≠ 0)
    (shape : x.shape m r) :
    Report (S.prog.env t) m (site m) (operand c m) r ∧
      x.reply r = heard (site m) (operand c m) r := by
  cases R with
  | plain hz => contradiction
  | shfl eq =>
    subst x
    exact ⟨reported shape,rfl⟩
  | bar eq zero =>
    subst x
    rw [zero]
    exact ⟨reported_bar shape,rfl⟩

theorem Role.answer (R : Role H t m x) (ht : t.1.val = 0) (F : Frame H)
    (inputs : Inputs H m) (selected : Selected H m (site m) (operand c m))
    (at_ : (H.runs t)[i]? = some r) (shape : x.shape m r) (vis : H.Visible t i r) :
    x.reply r := by
  cases R with
  | plain _ _ forced => exact forced inputs at_ shape vis
  | shfl eq =>
    subst x
    exact reply F ht selected at_ (reported shape) vis
  | bar eq zero =>
    subst x
    rw [zero] at selected
    exact reply F ht selected at_ (reported_bar shape) vis

theorem Role.identify (R : Role H t m x) (ht : t.1.val = 0)
    (shape : x.shape m r) (hit : Ev.meet (place n) o ins ∈ r.own.flatten) :
    n = m ∧ o = ⟨site m,operand c m (tid t)⟩ := by
  cases R with
  | plain _ quiet => exact (quiet _ shape _ _ _ hit).elim
  | shfl eq =>
    subst x
    obtain ⟨s,u,hs,hm,h⟩ := shape
    rcases h with rfl|⟨rfl,_⟩|⟨rfl,_⟩ <;>
      simp [StepOut.fail,syncEvs,meetEv,hs,hm,meeting H ht,lane H ht,place] at hit <;>
      exact ⟨hit.1,hit.2.1⟩
  | bar eq zero =>
    subst x
    rw [zero]
    obtain ⟨s,u,hs,hm,h⟩ := shape
    rcases h with rfl|⟨rfl,_⟩ <;>
      simp [StepOut.fail,syncEvs,barEvs,meetEv,hs,hm,meeting H ht,place] at hit <;>
      exact ⟨hit.1,hit.2.1⟩

end Lachesis.FA4SplitContext.Prepare
