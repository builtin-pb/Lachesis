import Kernels.SpeculativeTree.FinePhaseTrace

/-! # Every reply test is idle outside meetings and returned values -/

namespace Lachesis.SpeculativeTree.Fine
open Front
open CoarseStage (crossing)
variable {r : Record} {S : Launches} {t : S.Thread} {x : Batch} {y c : Nat}

def Quiet (r : Record) :=
  (∀ l o ins, (r.own[0]?).bind (·[0]?) ≠ some (.meet l o ins)) ∧
  (∀ fp v, (r.own[0]?).bind (·[0]?) ≠ some (.acc ⟨fp,.read .weak .ret v⟩))

namespace Quiet
variable (h : Quiet r)
include h

theorem scalar {f} : scalarAllow f r := by
  unfold scalarAllow
  split
  · rename_i he
    have bad := h.2
    rw [he] at bad
    exact (bad _ _ rfl).elim
  trivial

theorem checked {a} {b : Record → Prop} (ok : b r) : checkOffers a b r := by
  unfold checkOffers
  split
  · rename_i he
    have bad := h.1
    rw [he] at bad
    exact (bad _ _ _ rfl).elim
  exact ok

theorem coarse : CoarseStage.allow (S:=S) x t r := by
  unfold CoarseStage.allow
  split
  · rename_i he
    have bad := h.2
    rw [he] at bad
    exact (bad _ _ rfl).elim
  exact h.scalar

theorem front : frontAllow (S:=S) x t c y r := by
  apply h.checked
  unfold frontLoad
  dsimp only
  split
  · rintro _ _ _ rfl
    exact (h.2 _ _ rfl).elim
  exact h.scalar

theorem one {name off val} : oneRead (S:=S) t name off val r := by
  rintro _ rfl
  exact (h.2 _ _ rfl).elim

theorem gather {f} : gatherAllow (S:=S) t f r := by
  rintro g _ _ rfl
  match g with
  | 0 | 1 | _+2 => exact (h.2 _ _ rfl).elim

end Quiet

def QuietPlan (r : Record) (p : Plan) := ∀ i, p.allow i r

theorem QuietPlan.add {p : Plan} {ok : Record → Prop} {l rs}
    (h : QuietPlan r p) (yes : ok r) : QuietPlan r (p.add l ok rs) := by
  intro i
  simp only [Plan.add,History.Route.extend]
  split
  · exact h i
  exact yes

theorem Trace.quiet (d : Trace) (h : Quiet r) : QuietPlan r (d.plan x t) := by
  refine QuietPlan.add ?_ (h.checked h.scalar)
  unfold Trace.beforeExit
  dsimp only
  have start : QuietPlan r (coarsePlan d.coarse x t) := fun _ => h.coarse
  cases crossing x t.2.1.val with
  | none => exact start.add h.front
  | some c =>
    have lower : QuietPlan r (proposed (d.detail.beforeMin (coarsePlan d.coarse x t) x t c d.y)
        x t c d.detail.proposals) := by
      refine QuietPlan.add ?_ trivial
      refine QuietPlan.add ?_ (h.checked ?_)
      · refine QuietPlan.add ?_ trivial
        refine QuietPlan.add ?_ h.one
        refine QuietPlan.add ?_ (h.checked h.one)
        refine QuietPlan.add ?_ (h.checked trivial)
        refine QuietPlan.add ?_ h.one
        refine QuietPlan.add ?_ (h.checked h.gather)
        exact start.add h.front
      rintro _ rfl
      exact (h.2 _ _ rfl).elim
    simp only [fallbackPlan]
    split
    · exact (lower.add (h.checked h.one)).add (h.checked h.gather)
    exact lower.add (h.checked h.one)

end Lachesis.SpeculativeTree.Fine
