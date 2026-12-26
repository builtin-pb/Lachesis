import Kernels.TopK.Calm

/-! # Where nothing changes before the next barrier -/

namespace Lachesis.TopK
open Front

/-- An act that changes nothing. -/
def Act.idle : Act → Bool | .ld .. | .coll .. | .pick .. | .mapa .. | .poll .. | .bar _ | .arr _ | .await _ => true | _ => false
/-- The tree changes nothing up to its next barrier. -/
def Idle (e : Env Reg Loc) : Tree → Prop := fun T => ∀ M0 Inp R A x B r, Free e M0 Inp R A x B r T

theorem Idle.br' {e : Env Reg Loc} {w : Nat} {T0 T1 : Tree} (h0 : Idle e T0) (h1 : Idle e T1) : Idle e (br w T0 T1) := by
  unfold br; split <;> assumption
theorem Idle.ends' {e : Env Reg Loc} {a : Act} {K : List Nat → Tree} (ha : a.ends = true) : Idle e (.act a K) := fun _ _ _ _ _ _ _ => .inl ha
theorem Idle.act' {e : Env Reg Loc} {a : Act} {K : List Nat → Tree} (ha : a.idle = true) (h : ∀ as : List Nat, Idle e (K as)) : Idle e (.act a K) :=
  fun M0 Inp R A x B r => .inr (.inl ⟨(by cases a <;> first | exact trivial | cases ha), fun as _ => h as M0 Inp R A x B r⟩)
theorem Idle.tau' {e : Env Reg Loc} {T : Tree} (h : Idle e T) : Idle e (.tau T) := h
theorem Idle.done' {e : Env Reg Loc} : Idle e .done := fun _ _ _ _ _ _ _ => trivial
theorem Idle.more' {e : Env Reg Loc} : Idle e .more := fun _ _ _ _ _ _ _ => trivial

open Lean Elab Tactic Meta in
/-- The proof that a tree is idle, node by node, by the theorems of the cut points at its leaves. -/
partial def idleTerm (k t e T : Expr) : MetaM Expr := do
  let T := T.headBeta
  match T.getAppFn, T.getAppArgs with
  | .const ``br _, #[w, A, B] => return mkAppN (mkConst ``Idle.br') #[e, w, A, B, ← idleTerm k t e A, ← idleTerm k t e B]
  | .const ``Tree.done _, _ => return mkApp (mkConst ``Idle.done') e
  | .const ``Tree.more _, _ => return mkApp (mkConst ``Idle.more') e
  | .const ``Tree.tau _, #[A] => return mkApp3 (mkConst ``Idle.tau') e A (← idleTerm k t e A)
  | .const ``Tree.act _, #[a, K] =>
    let rf (x : Expr) := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) x
    if a.getAppFn.isConstOf ``Act.bar || a.getAppFn.isConstOf ``Act.arr then return mkAppN (mkConst ``Idle.ends') #[e, a, K, rf (mkConst ``true)]
    let p ← withLocalDeclD `as (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) fun x => do mkLambdaFVars #[x] (← idleTerm k t e (K.beta #[x]))
    return mkAppN (mkConst ``Idle.act') #[e, a, K, rf (mkConst ``true), p]
  | .const (.str _ s) _, args =>
    unless s.startsWith "T" || s.startsWith "B" do throwError "leaf {T}"
    let nm : Lean.Name := .str (.str (.str .anonymous "Lachesis") "TopK") ("id" ++ (if s.startsWith "T" then "" else "B") ++ (s.drop 1).toString)
    let mut ys := #[k, t, e, args[2]!]
    for a in args[3:] do
      if (← inferType a).isForall || (← inferType a).isConstOf ``Tree then ys := ys.push a |>.push (← known a) else ys := ys.push a
    return mkAppN (mkConst nm) ys
  | f, args => return mkAppN (← known f) args
where known (f : Expr) : MetaM Expr := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let c := d.type.getForallBody
    if c.isApp && c.getAppArgs.back!.getAppFn == f then return d.toExpr
  throwError "nothing known of {f}"

open Lean Elab Tactic Meta in
/-- The goal says that a cut point's tree is idle. -/
elab "idle" : tactic => withMainContext do
  let g ← getMainGoal
  let #[e, T] := (← instantiateMVars (← g.getType)).consumeMData.getAppArgs | throwError "goal"
  let #[k, t] := T.getAppArgs[:2].toArray | throwError "tree"
  let some T ← unfoldDefinition? T | throwError "tree"
  g.assign (← instantiateMVars (← idleTerm k t e T))
end Lachesis.TopK
