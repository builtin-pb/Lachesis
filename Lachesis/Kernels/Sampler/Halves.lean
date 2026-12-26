import Kernels.Sampler.Facts

/-! # The scan's two halves, proved once

The scan loop is unrolled twice: the same lines with other registers, `323` lines later. `both … both_end` runs the declarations
between once for each half, in the namespaces `First` and `Second`, reading `l!p` as line `p` of the first half or its
counterpart, and `r!x` as register `x` or the one that takes its place, found by laying the halves' lines side by side. -/

namespace Lachesis.Sampler
open text (program decoded)
open Lean Elab Command Meta Front

/-- The registers an instruction names, in order: those it writes, then its operands'. -/
private def names (l : Flow.Line) : List Nat :=
  l.1.toList.map (·.1) ++ Instr.dsts l.2 ++ (Instr.srcs l.2).filterMap fun
    | .reg x | .disp x .. => some x
    | _ => none

/-- Line `p` of the first half is line `p + 323` of the second, and the registers they name take each other's place. -/
private def pairs : CoreM (List (Nat × Nat)) := do
  let .ok d := decodeKernelText text | throwError "the text does not decode"
  let code := d.body.toArray
  let mut out := []
  for p in [332:643] do
    let (xs, ys) := (names (code.getD p (none, .exit)), names (code.getD (p + 323) (none, .exit)))
    unless xs.length = ys.length do throwError "lines {p} and {p + 323} differ"
    for (x, y) in xs.zip ys do
      match out.lookup x with
      | some z => unless y = z do throwError "register {x} is both {y} and {z}"
      | none => out := (x, y) :: out
  return out

syntax "both " command* "both_end" : command

/-- What `l!p` and `r!x` stand for in a half. -/
private def standsFor (regs : List (Nat × Nat)) (second : Bool) (s : Syntax) : CoreM (Option Syntax) := do
  let .ident _ _ (.str .anonymous x) _ := s | return none
  let (line, some n) := (x.startsWith "l!", (x.drop 2).toString.toNat?) | return none
  unless line || x.startsWith "r!" do return none
  if !second then return some (Syntax.mkNumLit (toString n)).raw
  if line then return some (Syntax.mkNumLit (toString (n + 323))).raw
  let some m := regs.lookup n | throwErrorAt s "register {n} is not of the first half"
  return some (Syntax.mkNumLit (toString m)).raw

elab_rules : command
  | `(both $cs* both_end) => do
    let regs ← liftCoreM pairs
    for (name, second) in [(`First, false), (`Second, true)] do
      elabCommand (← `(namespace $(mkIdent name)))
      for c in cs do
        elabCommand (← liftCoreM (c.raw.replaceM (standsFor regs second)))
      elabCommand (← `(end $(mkIdent name)))

end Lachesis.Sampler
