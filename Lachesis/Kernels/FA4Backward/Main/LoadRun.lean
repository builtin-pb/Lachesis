import Kernels.FA4Backward.Main.LoadLoop

/-! # Loader exit through PC 1610 -/

namespace Lachesis.Backward.Main.Load
open Front Setup Script Lachesis.Flow

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {n m i k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}

variable {u : S.Thread}

theorem body (h : Active D t) (hw : warp t = 13) :
    Body D t (7+46+142*(work D t-1)+28+347) 194 (program D t ++ [fixed exitRecord])
      (fun _ => True) := by
  intro l
  refine walk (n:=7) (m:=roleSlot t+1) (f:=[fixed exitRecord]) (log:=l)
    (done:=fun _ => True) h ?_
  intro m l'
  exact leave h (by omega) trivial


end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.body
