import Kernels.FA4Backward.Main.LoadReadStartTag
import Kernels.FA4Backward.Main.LoadReadStepTag
import Kernels.FA4Backward.Main.LoadReadDrainTag
import Kernels.FA4Backward.Main.LoadReadIssuerTag
import Kernels.FA4Backward.Main.LoadReadComputeTag
import Kernels.FA4Backward.Main.LoadReadTail

/-! # Every role action either avoids the six streams or has its position label -/

namespace Lachesis.Backward.Main.Load
open Front Setup Script

set_option maxHeartbeats 1100000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}

private theorem program_tag (h : Active D t) (hw : warp t = 13) :
    Labeled D t (lead D t).length (program D t) := by
  have positive := h.tiles.1
  have through :
      Labeled D t (loadBook D t).pre.length ((loadBook D t).page (work D t-1+2)) := by
    refine Tagged.loop (b:=loadBook D t) ?_
    rintro (_|i) hi
    · exact label_start h hw
    dsimp only [loadBook,Book.sandwich]
    by_cases mid : i < work D t-1
    · rw [ite_eq_left mid]
      exact label_step h hw i (show i+1 < work D t by omega)
    rw [ite_eq_right mid]
    have eq : i = work D t-1 := by omega
    subst i
    exact label_drain h hw _ (show work D t-1+1 = work D t by omega)
  simpa only [loadBook,Book.page,Book.span,program,actions] using through

private theorem stat_tag (h : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12) :
    Labeled D t (lead D t).length (Compute.program D t) := by
  unfold Compute.program
  refine Tagged.append (Tagged.clear Helper.before)
    (Tagged.append ?_ (Tagged.clear (Off.epilogue (by decide) (by decide) (by decide) (by decide))))
  have loop : Labeled D t (statBook D t).pre.length ((statBook D t).page (work D t)) :=
    Tagged.loop (b:=statBook D t) fun i hi => label_compute h hw hi
  simpa only [Labeled,Book.page,statBook,Compute.iterations,List.length_append] using loop

theorem tagged (h : Active D t) :
    Tagged offsets t (Label D t) (lead D t).length (role D t) := by
  unfold role
  split
  · exact Tagged.clear (Off.reduction (by decide) (by decide))
  split
  · exact stat_tag h ⟨by omega,by assumption⟩
  split
  · exact issuer_tag h (by assumption)
  split
  · exact Tagged.append (program_tag h (by assumption)) (Tagged.clear (Off.one .exit))
  split
  · exact Tagged.clear (Off.append (Off.relay (by decide) (by decide) (by decide) (by decide)) (Off.one .exit))
  exact Tagged.clear (Off.one .exit)

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.tagged
