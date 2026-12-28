import Kernels.SpeculativeTree.FinePhaseSlot

/-! # The first nine meetings of final -/

namespace Lachesis.SpeculativeTree.Fine
open Front

variable {S : Launches} {t : S.Thread} {p : Plan} {x : Batch} {c y : Nat}
  {d : Reduction} {u : Told}

private theorem receive.coarse {pc : Nat} :
    receive pc none (CoarseStage.allow (S:=S) x t) := by
  intro r l o a hr _
  unfold CoarseStage.allow scalarAllow
  cases e : r.own with
  | nil => simp [e] at hr
  | cons s xs =>
    cases s with
    | nil => simp [e] at hr
    | cons v ys =>
      simp only [e,List.getElem?_cons_zero,Option.bind_some,Option.some.injEq] at hr
      subst v
      intro _ _
      trivial

theorem copySlot {d : CoarseStage.Trace} (h : d.Fits x t) :
    Slot (S:=S) t (coarsePlan d x t) (CoarseStage.first x t) 0 145 none := by
  refine ⟨Nat.lt_succ_of_lt h.order,⟨d.copied,?_⟩,receive.coarse⟩
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))

theorem publishSlot (d : CoarseStage.Trace) :
    Slot (S:=S) t (coarsePlan d x t) d.second 1 291 none :=
  ⟨Nat.lt_succ_self _,⟨d.published,List.mem_append_right _ List.mem_cons_self⟩,receive.coarse⟩

theorem subtotalSlot {k : Nat} (h : k < 5) :
    let u' := t.2.2.val
    Slot (S:=S) t (reduced p x t c y d u)
      (p.count+(16+cost x t.2.1.val c u'+38+4*k)) (2+k) (363+4*k)
      (some fun l => subtotal (Chunk.weights x t.2.1.val) c k (32*(u'/32)+l)) := by
  intro u'
  apply Slot.earlier
  apply Slot.earlier
  apply Slot.new _ (d.sent k)
  · unfold frontEvents
    apply List.mem_append_right
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨k,List.mem_range.mpr h,?_⟩
    simp only [transmission]
    rw [show 32*(u'/32)+t.2.2.val%32 = t.2.2.val by unfold u'; omega]
  · apply receive.checked (sites:=reduceSites x t.2.1.val c (t.2.2.val/32))
    interval_cases k <;> rfl
  · unfold frontSteps reduceSteps u'
    omega

theorem subtotalBar :
    Slot (S:=S) t (reduced p x t c y d u) (p.count+(frontSteps x t c-1)) 7 389 none := by
  apply Slot.earlier
  apply Slot.earlier
  apply Slot.new _ d.wait
  · unfold frontEvents
    apply List.mem_append_right
    apply List.mem_append_right
    simp only [List.mem_singleton,Prod.mk.injEq,frontSteps,reduceSteps]
    exact ⟨by omega,rfl⟩
  · exact receive.checked (sites:=reduceSites x t.2.1.val c (t.2.2.val/32)) rfl
  · unfold frontSteps reduceSteps; omega

theorem totalBar :
    Slot (S:=S) t (reduced p x t c y d u)
      (p.count+frontSteps x t c+(totalSteps t-1)) 8 434 none := by
  apply Slot.earlier
  apply Slot.new _ u
  · exact List.mem_append_right _ (by rw [zero_add]; exact List.mem_cons_self)
  · exact receive.checked (sites:=fun _ => none) rfl
  · unfold totalSteps; split <;> decide

end Lachesis.SpeculativeTree.Fine
