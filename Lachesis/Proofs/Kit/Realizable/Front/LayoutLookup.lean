import Proofs.Kit.Realizable.Front.Layout
import Proofs.Kit.Kit

/-!
# Locations reached by a decoded instruction

A lookup in Tensor Memory reaches a cell. In any other window
it reaches a byte of a variable or an allocation.
-/

namespace Lachesis.Realizable.Layout

open Front

/-- What lookup needs from the layout, including at dynamic shared size. -/
structure Placed (V : Vars) : Prop where
  base : ∀ v ∈ V.vars, ∀ u ∈ V.vars, v.name = u.name → v.space = u.space → v.base = u.base
  aligned : ∀ v ∈ V.vars, ∀ k, k = 4 ∨ k = 8 → v.align % k = 0 → v.base % k = 0

variable {ℓ : KLaunch} {d : KDecoded} {c t n al : Nat} {w : Win} {l : Loc}

/-- Shared matrix addresses in a CTA do not depend on the requesting lane. -/
theorem matrix_tid {c' u : Nat} (n : Nat) (ins : Offers) (ct : c = c') :
    (ℓ.env d c t).matrixOk n ins = (ℓ.env d c' u).matrixOk n ins := by
  have loc (al m) : (ℓ.env d c t).locate (.sp .shared) al m =
      (ℓ.env d c' u).locate (.sp .shared) al m := by
    simp only [KLaunch.env,Front.threadEnv,KLaunch.locate,Vars.locateIn,ct]
    rw [Vars.locate_shared_tid _ _ t u]
  simp only [Env.matrixOk,Env.bytes,loc]

theorem varInfo {V : Vars} {sp : Space} (h : V.locate c t sp al n = some l) :
    ∃ v ∈ V.vars, v.space = sp ∧ v.align % al = 0 ∧ ∃ i, i % al = 0 ∧ n = v.base + i ∧
      l = .byte v.name (match v.space with
        | .local => some (c,some t) | .shared => some (c,none) | _ => none) i := by
  obtain ⟨v,hv,h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨hm,hs⟩ := List.mem_filter.mp hv
  split at h
  · rename_i hh
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
    exact ⟨v,hm,eq_of_beq hs,hh.1.2,n-v.base,hh.2,by omega,(Option.some.inj h).symm⟩
  · cases h

/-- A lookup reaches a cell through the Tensor Memory window and a byte through any other, at any cluster size. -/
theorem locate (h : (ℓ.env d c t).locate w al n = some l) : Data w l := by
  have byte {c' t' : Nat} {sp : Space} {al' n' : Nat} (h : (d.vars ℓ.dyn).locate c' t' sp al' n' = some l) :
      Byte l := by
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := varInfo h
    exact ⟨_,rfl⟩
  have var {w' : Win} (hw : w' ≠ .sp .tmem) (h : (d.vars ℓ.dyn).locateIn (ℓ.clusters d) c t w' al n = some l) :
      Byte l := by
    by_cases hg : w' = .generic
    · subst hg
      rw [Vars.locateIn_generic] at h
      split_ifs at h <;> exact byte h
    unfold Vars.locateIn at h
    split at h
    all_goals first
      | exact absurd rfl hg
      | exact absurd rfl hw
      | exact byte h
      | (split_ifs at h; exact byte h)
  change ℓ.locate d c t w al n = some l at h
  unfold Data
  split_ifs with hw
  · subst hw
    simp only [KLaunch.locate,Vars.locateIn] at h
    split at h
    · exact ⟨_,_,_,(Option.some.inj h).symm⟩
    · cases h
  · simp only [KLaunch.locate] at h
    split at h
    all_goals first
      | exact var hw h
      | (split at h
         · rename_i hl
           obtain rfl := Option.some.inj h
           exact var hw hl
         · obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte h
           exact ⟨none,rfl⟩)

end Lachesis.Realizable.Layout
