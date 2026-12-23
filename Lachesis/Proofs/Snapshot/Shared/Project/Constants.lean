import Proofs.Kit.Realizable
import Lean

/-! # Restrict constant discovery to the operands needed for existence

A backward pass proposes the lines feeding barrier counts or tensor
maps. Missing an indirect definition, or retaining a wrong definition
across a back edge, can only make the check fail. The existing
`mapsAt` check examines every writer in the original program.
-/

namespace Lachesis.Project

open Front Exist.PlacedMaps

private def dependencies (code : List (Guard Nat × Instr Nat)) : List Nat :=
  code.foldr (fun (_,i) ks =>
    match i with
    | .bar _ x _ => x.reg?.toList ++ ks
    | .cpBulk _ _ _ _ (.bytes _) .. => ks
    | .cpBulk _ sw dst src .. =>
      (if sw = .sp .global then src else dst).reg?.toList ++ ks
    | .alu _ r xs => if ks.contains r then xs.filterMap Src.reg? ++ ks else ks
    | _ => ks) []

def fixed (text : String) : Lean.Elab.Term.TermElabM Lean.Expr := do
  let .ok d := decodeKernelText text | throwError "cannot decode input"
  let need := dependencies d.body
  let candidates := d.body.filter fun (_,i) => (Instr.dsts i).any need.contains
  return Lean.toExpr (constants candidates)

end Lachesis.Project
