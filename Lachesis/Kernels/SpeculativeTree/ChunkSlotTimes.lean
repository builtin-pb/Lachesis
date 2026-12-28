import Kernels.SpeculativeTree.ChunkSlotWindow

/-! # The exact phase of each publication -/
namespace Lachesis.SpeculativeTree.Fine.Window
open Front
open CoarseStage (crossing)
variable {S : Launches} {x : Batch} {t : S.Thread} {p : Plan}
    {u v : Told} {c i y : Nat} {a : CoarseStage.Trace} {d : Reduction}
    {l : LaneScan} {w : WarpScan} {r : Proposals} {f : Candidate}

theorem copy (fit : a.Fits x t) (hc : t.2.2.val < x.chunks) (hi : i ≤ 65) :
    Window x t (coarsePlan a x t) 0 i :=
  ⟨.inl rfl,_,by simp only [CoarseStage.first,ite_eq_left hc];omega,Ends.copy fit⟩

theorem publish (fit : a.Fits x t) (ht : t.2.2.val = 0) (hi : i < 4) :
    Window x t (coarsePlan a x t) 1 (a.second-4+i) := by
  have := fit.coin ht
  exact between (Ends.copy fit) Ends.publish (by omega) (by omega)

theorem sum (hc : crossing x t.2.1.val = some c) :
    Window x t (reduced (coarsePlan a x t) x t c y d u) 2
      ((coarsePlan a x t).count+(0+16+cost x t.2.1.val c t.2.2.val+38+24)) :=
  between Ends.publish.earlier.earlier.earlier (Ends.subtotal hc)
    (by simp only [coarsePlan]; omega)
    (by unfold frontSteps reduceSteps; omega)

theorem total (hc : crossing x t.2.1.val = some c) (ht : t.2.2.val = 0) :
    Window x t (reduced p x t c y d u) 3 (p.count+frontSteps x t c+43) :=
  between (Ends.subtotal hc) (Ends.total hc) (by omega)
    (by simp only [totalSteps,ite_eq_left ht]; omega)

theorem lane (hc : crossing x t.2.1.val = some c) :
    Window x t (scanned (reduced p x t c y d u) x t c l w) 4
      ((reduced p x t c y d u).count+55) :=
  between (Ends.total hc).earlier.earlier.earlier (Ends.lane hc)
    (by simp only [reduced,Plan.add]; omega) (by omega)

theorem warp (hc : crossing x t.2.1.val = some c) (ht : t.2.2.val < 32) :
    Window x t (scanned p x t c l w) 5 (p.count+57+51) :=
  between (Ends.lane hc) (Ends.warp hc) (by omega)
    (by simp only [warpSteps,ite_eq_left ht]; omega)

theorem flag (hc : crossing x t.2.1.val = some c) :
    Window x t (compared (scanned p x t c l w) x t c u v) 6
      ((scanned p x t c l w).count+19) :=
  between (Ends.warp hc).earlier.earlier (Ends.flag hc)
    (by simp only [scanned,Plan.add]; omega) (by omega)

theorem atomic (hc : crossing x t.2.1.val = some c) (hi : i < minSteps x t c-1) :
    Window x t (proposed (compared p x t c u v) x t c r) 8
      ((compared p x t c u v).count+i) :=
  between (Ends.edge hc).earlier (Ends.proposal hc)
    (by simp only [compared,Plan.add,edgeSteps]; split <;> omega)
    (by omega)

theorem candidate (hc : crossing x t.2.1.val = some c) (miss : index x t.2.1.val = x.vocab) :
    Window x t (fallbackPlan (proposed p x t c r) x t c f u) 9
      ((proposed p x t c r).count+13) := by
  have h : Ends x t (fallbackPlan (proposed p x t c r) x t c f u) 8
      (p.count+(minSteps x t c-1)) := by
    rw [fallbackPlan,ite_eq_left miss]
    exact (Ends.proposal hc).earlier.earlier
  exact between h (Ends.candidate hc miss) (by simp only [proposed,Plan.add];omega)
    (by unfold candidateSteps;omega)

theorem maximum (hc : crossing x t.2.1.val = some c) (miss : index x t.2.1.val = x.vocab)
    (ht : t.2.2.val = 0) :
    Window x t (fallbackPlan p x t c f u) 10 (p.count+candidateSteps t+43) :=
  between (Ends.candidate hc miss) (Ends.maximum hc miss) (by omega)
    (by simp only [totalSteps,ite_eq_left ht];omega)

end Lachesis.SpeculativeTree.Fine.Window
