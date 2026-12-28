import Kernels.SpeculativeTree.Buffer
import Kernels.SpeculativeTree.Sites
import Kernels.SpeculativeTree.Prefix

/-! # A successful data address

A symbolic pointer in a generic load may point to the shared
window. The launch has one CTA per cluster so this is always the
issuer's CTA. Only chunk and final have shared variables. -/

namespace Lachesis.SpeculativeTree.Private
open Front
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {t : S.Thread} {l : Loc}

inductive Place (t : S.Thread) : Loc → Prop where
  | heap {a b} : Place t (.heap a b)
  | param {v : Var} {b} (p : v ∈ S.launches[t.1].d.params) : Place t (.byte v.name none b)
  | shared {name b} (kind : t.1.val%3 = 1 ∨ t.1.val%3 = 2) :
      Place t (.byte name (some (t.2.1.val,none)) b)

private def allowed (s : Nat) (v : Var) : Bool :=
  v.space == .param || v.space == .shared && (s == 1 || s == 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem vars {k : Nat} {d : KDecoded} (hk : k < 3)
    (h : programs[k]? = some d) : d.V.vars.all (allowed k) = true := by
  interval_cases k <;> simp only [programs,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.some.injEq] at h <;> subst d <;> decide +kernel

variable (H : History S programs n calls)
include H

private theorem cluster (κ : Fin S.launches.length) : S.launches[κ].ℓ.cluster = (1,1,1) :=
  (H.stream.at_index κ.isLt).2.2.2.2.1

private theorem declares {κ : Fin S.launches.length} {v : Var}
    (hv : v ∈ S.launches[κ].d.V.vars) :
    v.space = .param ∨ v.space = .shared ∧ (κ.val%3 = 1 ∨ κ.val%3 = 2) := by
  have ok : S.launches[κ].d.V.vars.all (allowed (κ.val%3)) = true := by
    exact vars (Nat.mod_lt _ (by decide)) (H.stream.at_index κ.isLt).2.2.2.2.2.2.2.2
  simpa [allowed] using List.all_eq_true.mp ok v hv

private theorem declared {dyn a x : Nat} {sp : Space}
    (h : (S.launches[t.1].d.vars dyn).locate t.2.1 t.2.2 sp a x = some l) :
    Place (S := S) t l := by
  unfold Vars.locate at h
  obtain ⟨v,hv,h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨hv,_⟩ := List.mem_filter.mp hv
  simp only [KDecoded.vars,List.mem_map] at hv
  obtain ⟨u,hu,eq⟩ := hv
  have keep : v.name = u.name ∧ v.space = u.space := by rw [← eq]; split <;> simp
  split at h
  case isFalse => cases h
  cases h
  rw [keep.1,keep.2]
  rcases declares H hu with p|⟨s,kind⟩
  · rw [p]
    exact .param (List.mem_filter.mpr ⟨hu,by simp [p]⟩)
  · rw [s]
    exact .shared kind

private theorem window {w : Win} {a n : Nat} (hw : w ≠ .sp .tmem)
    (h : (S.launches[t.1].d.vars S.launches[t.1].ℓ.dyn).locateIn
      S.launches[t.1].ℓ.clusters t.2.1 t.2.2 w a n = some l) : Place (S := S) t l := by
  have size : S.launches[t.1].ℓ.clusters.shape = (1,1,1) := cluster H _
  have same : S.launches[t.1].ℓ.clusters.cta t.2.1 0 = t.2.1 := by
    rw [KLaunch.clusters,cluster H]
    exact Clusters.cta_one _ _
  cases w with
  | generic =>
    rw [Vars.locateIn_generic,size] at h
    split at h
    · rename_i hs
      have lt : n - sharedGeneric < PTX.ctaSharedWindow := hs.2
      rw [Nat.div_eq_of_lt lt,same] at h
      exact declared H h
    split at h <;> exact declared H h
  | cluster =>
    simp only [Vars.locateIn,cluster H] at h
    split at h
    · rename_i hs
      have zero : n / PTX.ctaSharedWindow = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hs)
      rw [zero,same] at h
      exact declared H h
    cases h
  | sp sp =>
    cases sp <;> first
      | exact declared H h
      | exact (hw rfl).elim
      | (simp only [Vars.locateIn] at h; split at h; exact declared H h; cases h)

theorem resolve {w : Win} {a n : Nat} (hw : w ≠ .sp .tmem)
    (h : S.launches[t.1].ℓ.locate S.launches[t.1].d t.2.1 t.2.2 w a n = some l) :
    Place (S := S) t l := by
  have alloc (ha : S.launches[t.1].ℓ.allocLoc a n = some l) : Place (S := S) t l := by
    obtain ⟨_,_,_,_,_,rfl⟩ := allocLoc_byte ha
    exact .heap
  simp only [KLaunch.locate] at h
  split at h
  all_goals first
    | exact window H hw h
    | (split at h
       · cases h; exact window H hw ‹_›
       · exact alloc h)

end Lachesis.SpeculativeTree.Private
#print axioms Lachesis.SpeculativeTree.Private.resolve
