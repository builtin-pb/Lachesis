import Proofs.Snapshot.Fp4Gemm.Roles
import Proofs.Snapshot.Fp4Gemm.Static.Quote
import Proofs.Snapshot.Shared.Decode.Parse

/-! # The legs of a role, proposed by running the walk as a compiled program -/
namespace Lachesis.Fp4
open Lean Front Static Project Warp Lachesis.TextProof

deriving instance ToExpr for Outs
deriving instance ToExpr for Legs

/-- The registers a role keeps at its cuts: those its own path still reads. -/
def outs (code : Array Flow.Line) (alive : Array (List Nat)) (r : Role) : Option Outs := do
  let l := lasts r.w
  let pick (p : Nat) := alive.getD p []
  let o : Outs := ⟨pick (l.head+1),pick (l.before+1),pick (l.body+1),pick (l.after+1)⟩
  let g ← derive (code[·]?) r o
  let lines := [g.head,g.before,g.more,g.final,g.early,g.after,g.last,g.tail].flatMap fun x => x.log.map (·.pc)
  let regs := (List.range 8 ++ code.toList.flatMap fun l => Instr.dsts l.2).eraseDups
  let used := (lines.eraseDups.flatMap fun p => (code[p]?).toList.flatMap (reads regs)).eraseDups
  let keep := fun xs : List Nat => xs.filter used.contains
  return ⟨keep o.top,keep o.inner,keep o.mid,keep o.bottom⟩

def propose (r : Role) : Elab.Term.TermElabM (Expr × Expr) := do
  let .ok d := decodeKernelText text | throwError "the text does not decode"
  let code := d.body.toArray
  let some o := outs code (live code) r | throwError "no registers for {repr r}"
  let some g := derive (code[·]?) r o | throwError "no legs for {repr r}"
  return (toExpr o,toExpr g)

end Lachesis.Fp4
