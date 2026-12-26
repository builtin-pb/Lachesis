import Kernels.GemmFp4.Roles
import Kernels.GemmFp4.Tape
import Tools.Decode.Quote

/-! # Proposing legs

A leg is found by running the walk as a compiled program and is then written down as data; that the walk gives it is checked
by the kernel. The registers a cut keeps are the ones the code may still read there. -/
namespace Lachesis.Static
open Lean Flow Warp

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



/-! # The legs of a role, proposed by running the walk as a compiled program -/
namespace Lachesis.GemmFp4
open Lean Front Static Warp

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

end Lachesis.GemmFp4
open Lean in
elab "by_reduction" : tactic => do
  let g ← Elab.Tactic.getMainGoal
  let some (_,_,value) := (← g.getType).eq? | throwError "expected equation"
  g.assign (← Meta.mkEqRefl value)
  Elab.Tactic.replaceMainGoal []
