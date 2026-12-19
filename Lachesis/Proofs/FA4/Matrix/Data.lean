import Proofs.FA4.Matrix.Touch
import Proofs.Kit.Matrix.Data

/-! # All matrix accesses, including empty footprints -/

namespace Lachesis.FA4.Matrix

open Lachesis.Front

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {p : Point} {e i : E} {k j : Nat} {r : StepOut Loc} {w : Bool}

theorem Touch.data (h : Touch f G t p i e) : G.Data e := by
  obtain ⟨a,he,h⟩ := h.2
  rcases h with ⟨_,_,⟨_,_,_,hr,rfl⟩ | ⟨_,rfl⟩⟩ | ⟨_,_,_,_,h⟩
  · exact .unit_read he fun _ h => by subst h; simp [reads, inputFP] at hr; split at hr <;> simp at hr
  · exact .unit_write he
  · split at h <;> obtain ⟨_,rfl⟩ := h
    · exact .unit_write he
    · exact .unit_read he

theorem Records.touch_own {x : Access Loc Empty .thread}
    (h : Records ℓ t w p r) (hx : (r.own[k]?).bind (·[j]?) = some (.acc x)) :
    ∃ m, x.fp = [.meet t.1 (t.2.val/32) m] ∧ x.op.obj := by
  rcases h with ⟨_,ho,_⟩ | ⟨_,⟨_,s,_,ho⟩,_⟩
  · rw [ho] at hx
    cases k <;> cases j <;> simp at hx
  rw [ho] at hx
  rcases k with _|_|_|k <;> rcases j with _|_|j <;> simp [syncEvs,meetEv] at hx
  all_goals subst x; exact ⟨s.meets,rfl,rfl⟩

end Lachesis.FA4.Matrix
