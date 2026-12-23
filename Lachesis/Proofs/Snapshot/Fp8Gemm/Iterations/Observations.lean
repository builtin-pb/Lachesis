import Proofs.Snapshot.Shared.Slice.Extract
import Proofs.Snapshot.Shared.Slice.Signals
import Proofs.Snapshot.Shared.Slice.Crossing
import Proofs.Snapshot.Shared.Slice.Predict
import Proofs.Snapshot.Fp8Gemm.Iterations.Parameters

/-!
# The same observations for both transfer loops

Use the election result as a parameter, checked separately on this
very trace. The conditional branches and word addresses then follow
from the same register slice, even if no copy was issued.
-/

namespace Lachesis.Gemm.Iterations.Load
open Project Flow

def inspect (_ : Nat) (l : Line) : List (Src Nat) :=
  match l with
  | (some (d,_),.bra _) => [.reg d]
  | (_,.cpBulk _ _ _ _ _ (some m) ..) => [m]
  | _ => Slice.signals l

set_option maxRecDepth 64000
set_option maxHeartbeats 8000000

noncomputable def firstPass : Slice.Fragment := by_elab
  Slice.extract text 439 489 [] inspect limits [(456,387,.var 2)]
noncomputable def nextPass : Slice.Fragment := by_elab
  Slice.extract text 495 542 [] inspect limits [(512,425,.var 2)]

theorem firstChecked : firstPass.check limits program.body := by by_reduction
theorem nextChecked : nextPass.check limits program.body := by by_reduction

end Lachesis.Gemm.Iterations.Load
