import Proofs.Snapshot.Fp4Gemm.Static.Tape
import Proofs.Snapshot.Shared.Decode.Quote

/-! # Proposing legs

A leg is found by running the walk as a compiled program and is then written down as data; that the walk gives it is checked
by the kernel. The registers a cut keeps are the ones the code may still read there. -/
namespace Lachesis.Static
open Lean Flow Warp Project Lachesis.TextProof

deriving instance ToExpr for Flow.Term
deriving instance ToExpr for Entry
deriving instance ToExpr for Owed
instance : ToExpr Fields := inferInstanceAs (ToExpr (List (Nat × Option Flow.Term)))
deriving instance ToExpr for Leg
deriving instance ToExpr for Cut

/-- The registers whose value a line reads. -/
def reads (regs : List Nat) (l : Line) : List Nat :=
  let own := match l.2 with
    | .alu _ _ xs => xs.filterMap Src.reg?
    | .unpack _ _ a => a.reg?.toList
    | .bra _ => []
    | i => regs.filter fun d => (carry id (fun a => if a.reg? = some d then none else some a) i).isNone
  match l.1 with
  | some (d,_) => d :: own
  | none => own

/-- The registers that may be read from each line on before they are written. -/
def live (code : Array Line) : Array (List Nat) := Id.run do
  let regs := (code.toList.flatMap fun l => Instr.dsts l.2).eraseDups
  let use := code.map (reads regs)
  let mut out : Array (List Nat) := .replicate (code.size+1) []
  for _ in [0:8] do
    for p in (List.range code.size).reverse do
      let some l := code[p]? | continue
      let next := (succs p l.1 l.2).flatMap (out.getD · [])
      let kept := if l.1.isNone then next.filter (!(Instr.dsts l.2).contains ·) else next
      out := out.set! p (use.getD p [] ++ kept).eraseDups
  return out

end Lachesis.Static
