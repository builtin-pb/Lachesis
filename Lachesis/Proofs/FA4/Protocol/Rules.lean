import Proofs.FA4.Protocol.Chain
import Proofs.FA4.Protocol.Previous

/-!
# Instantiating the induction

An older query of the same lane supplies the lower bound on parity
waits. Observation followed by ordinary program order gives causality
from each required contribution, including asynchronous operations.
-/

namespace Lachesis.FA4.Protocol

open Lachesis.Front Lachesis.Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {p : Point} {s : Site} {w : Word} {m j b : Nat} {a q : E} {c : Fin ℓ.nctas}

theorem Context.floor (h : Context d f G) (hq : (All f G).wait (c,w) (j+2) q)
    (hn : w.mode.named = false) (ih : (All f G).Earlier G q)
    (seat : Nat) (hb : seat < w.mode.slots) :
    ∃ a, (All f G).arr (c,w) j seat a ∧ G.Cause a q := by
  obtain ⟨_,t,p,s,hc,hl,hs,hq⟩ := hq
  change t.1 = c at hc
  change s.returns = some (w,j+2) at hs
  subst c
  cases s <;> simp only [Site.returns, Option.some.injEq, Prod.mk.injEq] at hs <;> try contradiction
  case bar id n wait m seat =>
    cases wait <;> simp at hs
    obtain ⟨rfl,_⟩ := hs
    simp [Word.bar_named] at hn
  case wait b m =>
    obtain ⟨rfl,rfl⟩ := hs
    have ht : t.2.val < 512 := by rw [← h.block]; exact t.2.isLt
    obtain ⟨p',hp',hl'⟩ := previous_query (keys_range ℓ).1 ht hl
    change Label f t p' (.wait b (j+1)) at hl'
    obtain ⟨r,hr,hrq⟩ := At.wait_before hq h.trace h.cut.events hl' rfl hp'
    obtain ⟨a,ha,_,ho,_⟩ := ih _ _ _ (wait hl' rfl hr) hrq j (Nat.lt_succ_self _) seat hb
    have hpath := hr.path hl' rfl hq hl rfl h hp'
    have ho' := hr.ordinary hl' rfl h
    have hpr := (hq.ordinary hl rfl h).2.2
    exact ⟨a,ha,.inr (.inl ⟨r,ho,hpath.reach.one_proxy (h.admitted.base_ne hpath)
      (ho'.2.2.trans hpr.symm) (.inl ho'.2.2)⟩)⟩

theorem Context.all_rules (h : Context d f G) (hm : Matrix.Trace d f)
    (reuses : ∀ {t : Thread ℓ} {p s w m j}, Label f t p s → s.sends = some (w,m+1,j) →
      Reuse (passes ℓ t.1.val) (keys ℓ) w (m+1) j) : (All f G).Rules G := by
  apply h.rules (unique f)
  · intro c w ha
    obtain ⟨_,a,ha⟩ := active_touch ha
    cases w with
    | bar => exact h.bar_word c ha.valid trivial
    | mb =>
      obtain ⟨z,hw,_⟩ := h.mb_word hm ha
      exact ⟨z,hw⟩
  · intro c w m j a ha ih
    apply h.reuse ha ih
    obtain ⟨_,t,_,_,hc,hl,hs,_⟩ := ha
    change t.1 = c at hc
    subst c
    exact reuses hl hs
  · exact fun hq hn ih => h.floor hq hn ih

end Lachesis.FA4.Protocol
