import Proofs.Snapshot.Shared.Project.Derive
import Proofs.Snapshot.Shared.Project.Rotation
import Proofs.Snapshot.Shared.Slice.Extract
import Proofs.Snapshot.Fp8Gemm.Iterations.Parameters
import Proofs.Snapshot.Shared.Slice.Predict

/-! # One output visit of an epilogue lane as a slice of the program

After the reply the code only moves forward, so each instruction runs at most once a visit. The
slice names the operands of every barrier, wait, matrix load, staging store and copy, and the decisions that select
them, as functions of the lane, the accumulator's ordinal and whether the column scales are a vector. -/
namespace Lachesis.Gemm.Output
open Front Project Flow Iterations

set_option maxHeartbeats 8000000
set_option maxRecDepth 64000

/-- Registers computed once before the first visit, from the thread's number, its lane, the parameter block's address
and the allocation's address read from shared memory. -/
def fixed := [925,929,930,935,940,943,945,947]

noncomputable def setup : Slice.Fragment := by_elab
  Slice.extract text 1088 1130 [941,948,925,929,930,935,940,943,945,947] (fun _ _ => []) limits

trace_registers tick from text in program.body at 1130 => 1852 with [941,948] => [941,948]

theorem final : intact 1852 1852 [941,948] program.body := by by_reduction

/-- Operands of the observed instructions, and the registers of the branches that skip some of them. -/
def inspect (_ : Nat) (l : Flow.Line) : List (Src Nat) :=
  match l with
  | (_,.bar a b _) => [a,b]
  | (_,.waitLoop _ _ _ a _ q _ _ _ (some hint)) => [a,q,hint]
  | (_,.arrive _ _ _ a n k) => [a,n,k]
  | (_,.tcLd _ _ _ a _ _) => [a]
  | (_,.st _ _ _ a _) => [a]
  | (_,.cpBulk _ _ m s _ _ _ _) => [m,s]
  | (some (d,_),.bra q) => if q ∈ [1352,1395,1498,1511,1609,1622,1720,1733,1837] then [.reg d] else []
  | _ => []

noncomputable def body : Slice.Fragment := by_elab Slice.extract text 1154 1852 [] inspect limits

end Lachesis.Gemm.Output
