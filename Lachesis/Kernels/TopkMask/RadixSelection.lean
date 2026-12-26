import Kernels.TopkMask.RadixGlobalPhase
import Kernels.TopkMask.RadixSelect
import Kernels.TopkMask.Between

/-! # Selecting the row requested by the host

Divide by the number of groups to identify the turn. Every lane
of its three blocks reads the same k from the launch. The complete
trace then supplies all four histograms and the pivot actually read
by the masking pass. -/

namespace Lachesis.TopkMask.Radix.Team
open Front
set_option Elab.async false

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t} {F : ∀ t, (T t).Finish}
  {κ : Fin S.launches.length} {g i : Nat}

theorem exists_of (exec : S.prog.Executes H.runs H.X)
    (whole : ∀ t, (T t).path.count = (T t).seq.full.length)
    (hg : g < groups S.launches[κ].ℓ) (live : row S.launches[κ].ℓ g i < rows S.launches[κ].ℓ)
    (active : Sites.ordinary S.launches[κ].ℓ g i) :
    Nonempty (Team T κ g i) := by
  obtain ⟨_,call⟩ := H.call κ
  have all (a : Nat) : Nonempty (Crew T κ (3*g+a%3) i) := by
    apply Crew.exists_of _ (by rw [call.nctas]; omega)
    intro t ht hc
    have group : t.2.1.val/3 = g := by omega
    have hi : i < (T t).seq.count := by
      rw [(T t).seq.valid_iff,assigned,group]
      exact (congrArg (fun k : Fin S.launches.length =>
        row S.launches[k].ℓ g i < rows S.launches[k].ℓ) ht).mpr live
    have seen : (T t).seq.kPos i < (T t).path.count := by
      rw [whole]
      exact (List.getElem?_eq_some_iff.mp ((T t).seq.k_get hi)).1
    have limit := (T t).limit exec hi seen
    constructor
    · apply Row.exists_of _ hi
      rw [((T t).value hi limit).2,group]
      exact (congrArg (fun k : Fin S.launches.length => Sites.ordinary S.launches[k].ℓ g i)
        ht.symm) ▸ active
    · rw [limit,assigned,group,show (3*g+a%3)/3 = g by omega]
      exact congrArg (fun b : Fin S.launches.length =>
        Val.num (k S.launches[b].ℓ (row S.launches[b].ℓ g i))) ht
  exact ⟨fun a => Classical.choice (all a)⟩

theorem selection (exec : S.prog.Executes H.runs H.X)
    (whole : ∀ t, (T t).path.count = (T t).seq.full.length)
    (clean : ¬H.X.Failed) (κ : Fin S.launches.length) (prior : ∀ j < κ.val, Ready H.X j)
    (plans : ∀ g < groups S.launches[κ].ℓ, ∀ u < 256, ∀ s < 3, ∃ N D, Timeline T F κ g u s N D) :
    let l := S.launches[κ].ℓ
    ∀ r < rows l, k l r < vocab l →
      ∃ p, Kth (vocab l) (logit l r) (k l r) p ∧
        ∀ t : S.Thread, t.1 = κ → ∀ i < (T t).seq.count, assigned t i = r →
          ((T t).seq.atRow i).Pivot t r p := by
  intro l r hr small
  obtain ⟨_,call⟩ := H.call κ
  obtain ⟨hg,_,eq⟩ := call.row_cover hr
  obtain ⟨A⟩ := exists_of exec whole hg (i := r / groups l)
    (by rw [eq]; exact hr) (by rw [Sites.ordinary,eq]; exact decide_eq_true small)
  have ordered (d : Nat) (_ : d < 4) (a : Nat) (ha : a < 3) (u : Nat) (hu : u < 256) :
      A.Ordered a d u := by
    obtain ⟨_,_,plan⟩ := plans _ hg u hu ((4*(r/groups l)+d)%3) (by omega)
    exact plan.ordered exec prior A ha
  have pivot := A.pivot exec whole clean (fun a _ => (A a).between clean) ordered
  dsimp only at pivot
  rw [eq] at pivot
  exact pivot

end Lachesis.TopkMask.Radix.Team
#print axioms Lachesis.TopkMask.Radix.Team.selection
