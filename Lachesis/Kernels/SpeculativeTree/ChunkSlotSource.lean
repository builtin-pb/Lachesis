import Kernels.SpeculativeTree.ChunkSlotIssued
import Kernels.SpeculativeTree.ChunkSlotWrites
import Kernels.SpeculativeTree.ChunkPath

/-! # Delivery of an earlier phase's shared store to the graph -/
namespace Lachesis.SpeculativeTree.Fine
open Front Exec
open CoarseStage (crossing)
variable {S : Launches} {x : Batch} {t u : S.Thread} {p : Plan} {s i j v c b y k : Nat}
    {d : Trace} {w : Cell} {ℓ : KLaunch}

theorem Put.placed (hx : x.Inputs ℓ) (h : Put x b y s w v) :
    ∃ l < 1024, ∀ t : S.Thread, t.2.1.val = b → t.2.2.val = l →
      ∀ d : Trace, d.Fits x t → (t.2.2.val = 0 → d.coarse.y = y) → Placed x t (d.plan x t) s w v := by
  have hv := hx.chunks.2.2.2
  have hl := hx.chunks.2.1
  cases h with
  | @copy s c hs hc =>
    refine ⟨c,by omega,?_⟩
    rintro t rfl rfl d fit _
    exact (Placed.copy fit.coarse hc hs).coarse
  | scaled =>
    refine ⟨0,by decide,?_⟩
    rintro t rfl hz d fit hy
    rw [← hy hz]
    exact (Placed.publish fit.coarse hz hv).1.coarse
  | aggregate =>
    refine ⟨0,by decide,?_⟩
    rintro t rfl hz d fit _
    exact (Placed.publish fit.coarse hz hv).2.1.coarse
  | selected =>
    refine ⟨0,by decide,?_⟩
    rintro t rfl hz d fit _
    exact (Placed.publish fit.coarse hz hv).2.2.1.coarse
  | init =>
    refine ⟨0,by decide,?_⟩
    rintro t rfl hz d fit _
    exact (Placed.publish fit.coarse hz hv).2.2.2.1.coarse
  | previous =>
    refine ⟨0,by decide,?_⟩
    rintro t rfl hz d fit _
    exact (Placed.publish fit.coarse hz hv).2.2.2.2.coarse
  | @sum c w hc hw =>
    refine ⟨32*w,by omega,?_⟩
    rintro t rfl hu d _ _
    rw [show w = t.2.2.val/32 by omega]
    apply Placed.after hc
    exact (Placed.sum hc (by omega)).earlier.earlier.earlier.earlier.earlier.earlier
  | total hc =>
    refine ⟨0,by decide,?_⟩
    rintro t rfl hz d _ _
    apply Placed.after hc
    exact (Placed.total hc hz).earlier.earlier.earlier.earlier.earlier.earlier
  | @warp c w hc hw =>
    refine ⟨32*w,by omega,?_⟩
    rintro t rfl hu d _ _
    rw [show w = t.2.2.val/32 by omega]
    apply Placed.after hc
    exact (Placed.warp hc).earlier.earlier.earlier
  | @carry c w hc hw =>
    refine ⟨w,by omega,?_⟩
    rintro t rfl rfl d _ _
    apply Placed.after hc
    exact (Placed.carry hc hw).earlier.earlier.earlier
  | @flag c u hc hu =>
    refine ⟨u,hu,?_⟩
    rintro t rfl rfl d _ _
    apply Placed.after hc
    exact (Placed.flag hc).earlier
  | @latest c w hc miss hw =>
    refine ⟨32*w,by omega,?_⟩
    rintro t rfl hu d _ _
    rw [show w = t.2.2.val/32 by omega]
    apply Placed.earlier
    simp only [Trace.beforeExit,hc]
    exact Placed.latest hc miss (by omega)
  | maximum hc miss =>
    refine ⟨0,by decide,?_⟩
    rintro t rfl hz d _ _
    apply Placed.earlier
    simp only [Trace.beforeExit,hc]
    exact Placed.maximum hc miss hz

end Lachesis.SpeculativeTree.Fine
