import Kernels.TopK.Whole

/-! # Where copies are issued -/

namespace Lachesis.TopK
open Front

/-- The tree issues no copy. -/
def Calm (e : Env Reg Loc) : Tree → Prop := fun T => ∀ M0 Inp D b c, Once e M0 Inp D b c T

theorem Calm.br' {e : Env Reg Loc} {w : Nat} {T0 T1 : Tree} (h0 : Calm e T0) (h1 : Calm e T1) : Calm e (br w T0 T1) := by
  unfold br; split <;> assumption
theorem Calm.act' {e : Env Reg Loc} {a : Act} {K : List Nat → Tree} (ha : a.isCopy = false) (h : ∀ as : List Nat, Calm e (K as)) : Calm e (.act a K) :=
  fun M0 Inp D b c => ⟨fun h' => (by rw [ha] at h'; cases h'), fun as _ => h as M0 Inp D _ _⟩
theorem Calm.tau' {e : Env Reg Loc} {T : Tree} (h : Calm e T) : Calm e (.tau T) := h
theorem Calm.done' {e : Env Reg Loc} : Calm e .done := fun _ _ _ _ _ => trivial
theorem Calm.more' {e : Env Reg Loc} : Calm e .more := fun _ _ _ _ _ => trivial

open Lean Elab Tactic Meta in
/-- The proof that a tree is calm, node by node, by the theorems of the cut points at its leaves. -/
partial def calmTerm (k t e T : Expr) : MetaM Expr := do
  let T := T.headBeta
  match T.getAppFn, T.getAppArgs with
  | .const ``br _, #[w, A, B] => return mkAppN (mkConst ``Calm.br') #[e, w, A, B, ← calmTerm k t e A, ← calmTerm k t e B]
  | .const ``Tree.done _, _ => return mkApp (mkConst ``Calm.done') e
  | .const ``Tree.more _, _ => return mkApp (mkConst ``Calm.more') e
  | .const ``Tree.tau _, #[A] => return mkApp3 (mkConst ``Calm.tau') e A (← calmTerm k t e A)
  | .const ``Tree.act _, #[a, K] =>
    let p ← withLocalDeclD `as (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) fun x => do mkLambdaFVars #[x] (← calmTerm k t e (K.beta #[x]))
    return mkAppN (mkConst ``Calm.act') #[e, a, K, mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``false), p]
  | .const (.str _ s) _, args =>
    unless s.startsWith "T" || s.startsWith "B" do throwError "leaf {T}"
    let nm : Lean.Name := .str (.str (.str .anonymous "Lachesis") "TopK") ("ca" ++ (if s.startsWith "T" then "" else "B") ++ (s.drop 1).toString)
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
/-- The goal says that a cut point's tree is calm. -/
elab "calm" : tactic => withMainContext do
  let g ← getMainGoal
  let #[e, T] := (← instantiateMVars (← g.getType)).consumeMData.getAppArgs | throwError "goal"
  let #[k, t] := T.getAppArgs[:2].toArray | throwError "tree"
  let some T ← unfoldDefinition? T | throwError "tree"
  g.assign (← instantiateMVars (← calmTerm k t e T))
end Lachesis.TopK
