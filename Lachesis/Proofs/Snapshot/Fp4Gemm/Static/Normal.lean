import Lean

/-! # Equations with a normal form

`normal% e` is `e` computed by the kernel's reduction, all the way down; `e = normal% e` then holds by `by_reduction`. -/
namespace Lachesis.Static
open Lean Meta Elab Term

/-- Reduce the head, then the arguments, and leave types, functions and proofs as they are. -/
partial def normal (e : Expr) : MetaM Expr := do
  let e ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) (← instantiateMVars e))
  if e.isRawNatLit then return mkNatLit e.rawNatLit?.get!
  let f := e.getAppFn
  let some n := f.constName? | return e
  let some (.ctorInfo c) := (← getEnv).find? n | return e
  if n = ``Nat.succ then return e
  if n = ``Nat.zero then return mkNatLit 0
  let args := e.getAppArgs
  let mut out := args
  for i in [c.numParams:args.size] do
    unless ← isProof args[i]! <||> isType args[i]! do out := out.set! i (← normal args[i]!)
  return mkAppN f out

elab "normal% " t:term : term => do
  let e ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  normal (← instantiateMVars e)

/-- Reduce to constructors, down to the numbers, which stay as they are. -/
partial def frame (e : Expr) : MetaM Expr := do
  let ty ← whnfR (← inferType e)
  if ty.isConstOf ``Nat || ty.isConstOf ``Int then return e
  let e' ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) (← instantiateMVars e))
  let some n := e'.getAppFn.constName? | return e
  let some (.ctorInfo c) := (← getEnv).find? n | return e
  let args := e'.getAppArgs
  let mut out := args
  for i in [c.numParams:args.size] do
    unless ← isProof args[i]! <||> isType args[i]! do out := out.set! i (← frame args[i]!)
  return mkAppN e'.getAppFn out

/-- Show the two sides of an equation as constructors around numbers. -/
elab "frames" : tactic => Tactic.withMainContext do
  let g ← Tactic.getMainGoal
  let some (_,l,r) := (← instantiateMVars (← g.getType)).eq? | throwError "expected equation"
  Tactic.replaceMainGoal [← g.change (← mkEq (← frame l) (← frame r))]

end Lachesis.Static
