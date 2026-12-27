import Kernels.DeepSeekRouter.Producer.Classify

/-! # No hidden meeting or partial stage in a certified trace -/

namespace Lachesis.Router.Producer.Trace
open Front Flow

variable {g : Gate} {k : KLaunch} {S : Launches} {a b : Launched} {t : S.Thread}
  {i j z : Nat} {r : Record} {l : Location} {x : Offer} {ins : Offers}

private theorem unique (d : Trace g k t) (m : Nat)
    (hm : (((d.meetRecord m).own[j]?).bind (·[z]?)) = some (.meet l x ins)) :
    j = 0 ∧ z = 0 ∧ l = (S.prog.env t).meet full m ∧
      x = ⟨site g m,d.offer m⟩ ∧ ins = (d.told m).ins := by
  unfold meetRecord at hm
  split at hm
  next e =>
    subst m
    rcases j with _|(_|(_|(_|j))) <;> rcases z with _|(_|z) <;> cases hm
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  next =>
    rcases j with _|(_|j) <;> rcases z with _|(_|z) <;> cases hm
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem is_meet (H : History g S a b) (ht : t.1.val = 0) (d : Trace g a.ℓ t)
    (he : (i,r) ∈ d.events)
    (hm : ((r.own[j]?).bind (·[z]?)) = some (.meet l x ins)) :
    ∃ m, m < rounds t ∧ i = d.meetAt m ∧ j = 0 ∧ z = 0 ∧
      l = (S.prog.env t).meet full m ∧ x = ⟨site g m,d.offer m⟩ ∧
      ins = (d.told m).ins ∧ r = d.meetRecord m := by
  cases d.classified H ht he with
  | meet m hb =>
    obtain ⟨hj,hz,hl,hx,hi⟩ := unique d m hm
    exact ⟨m,hb,rfl,hj,hz,hl,hx,hi,rfl⟩
  | _ => cases j <;> rcases z with _|(_|z) <;> cases hm

#print axioms is_meet
end Lachesis.Router.Producer.Trace
