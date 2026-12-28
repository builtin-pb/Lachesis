import Kernels.FA4Backward.Main.ComputeValueAcross
import Kernels.FA4Backward.Main.ComputeValueAlign
import Kernels.FA4Backward.Main.ComputeValueSeries
import Kernels.FA4Backward.Main.LoadReadSelected

/-! # The logged dQ read belongs to the same product in the synchronization proof -/

namespace Lachesis.Backward.Main.Compute.Logged
open Front Setup Script Exec Issuer
open FA4Causal (sm spot)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S}
  {pos : S.Thread → Nat → Nat} {t u : S.Thread} {b : Nat → Nat}
  {i j k q n r c y a : Nat} {w o e f z : H.E}

theorem derivative_read (path : Load.Evidence D H pos) (hc : S.prog.Complete H.runs)
    (h : Elected D H t b) (hj : j < 2) (hi : i < work D t) (hq : q < 2) (hn : n < 8)
    (read : let x := h.query path.runs hj hi hq hn
            H.X.ev e = .unit x.o ⟨x.p.rows j,.read .weak (.feed .src) (x.u.unit j 0)⟩) :
    Load.DerivativeRead D H pos t i q n j e := by
  obtain ⟨_,left⟩ := h.index
  obtain ⟨_,_,right⟩ := (path.emb h.active).finish (Main.complete path.runs hc h.active)
  have eq := h.active.align_mma left right (h.action (dq_at h.elect hi hq hn))
  let x := h.query path.runs hj hi hq hn
  refine ⟨h.selected,hi,hq,hn,hj,x.o,x.p.x.issue,x.u.unit j 0,?_,rfl,rfl,rfl,read⟩
  rw [← eq]
  exact x.seen.issue

end Lachesis.Backward.Main.Compute.Logged
#print axioms Lachesis.Backward.Main.Compute.Logged.derivative_read
