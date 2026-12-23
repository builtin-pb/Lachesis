import Proofs.Snapshot.Fp4Gemm.HandleGate

/-! # What a thread knows past the gate, whatever its loads return

For each kind of thread a table of worlds (`Worlds.lean`) from its gate on. It keeps the registers that hold shared addresses:
the array's start and the barriers', the epilogue's stage and its rows, the MMA warp's place in the ring. -/
namespace Lachesis.Fp4
open Lean Front Static Project Warp Lachesis.TextProof
open Flow (Term Valuation State)

def Role.setting (r : Role) : Setting := ⟨885,r.rank * PTX.ctaSharedWindow,mapaOf 2⟩

/-- The registers followed. -/
def Role.followed (r : Role) : List Nat :=
  if r.w = 5 then [50,344,590] else if r.w = 4 then [35,50,87,417,418,427,428,574,575,590]
  else [35,46,47,74,76,97,102,110,596,597,598,599,600,601,635,636,637,638,639,641,642,643,644,645,646,647,648,649,650,651,652,676,802,803,804,805,806,815,816,844]

/-- Run the exploration as a compiled program and write each kind's table down, from its gate's line on. -/
def explored (r : Role) : Elab.Term.TermElabM (List (List World)) := do
  let .ok d := decodeKernelText text | throwError "the text does not decode"
  let code := d.body.toArray
  -- The parity that starts as the ring's place is followed no further than that.
  let alive := (live code).mapIdx fun p l => if 449 < p then l.erase 417 else l
  return (explore r.setting code r.followed alive r.gate r.stands).toList.drop r.gate

set_option maxRecDepth 100000 in
/-- The tables of warp 0, of the epilogue's other warps and of the MMA warp, by rank, and that of the loaders. -/
noncomputable def tables : List (List (List World)) := by_elab do
  return toExpr (← [⟨0,0,true⟩,⟨0,1,true⟩,⟨0,4,true⟩,⟨1,0,true⟩,⟨1,1,true⟩,⟨1,4,true⟩,⟨0,5,true⟩].mapM explored)

/-- The worlds of a line. -/
noncomputable def Role.worlds (r : Role) (p : Nat) : List World :=
  if p < r.gate then [] else (tables.getD (if r.w = 5 then 6 else 3 * r.rank + min r.w 2) []).getD (p - r.gate) []

end Lachesis.Fp4
