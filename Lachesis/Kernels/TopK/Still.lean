import Kernels.TopK.Calm

/-! # Where the cluster's barrier never comes -/

namespace Lachesis.TopK
open Front

/-- The meetings to come after each barrier's line, where the cluster's barrier never comes. -/
noncomputable def Gb (s : Nat) : Option (List Nat) := match (line s).2 with | .bar .. => some [] | _ => none

/-- The tree never comes to the cluster's barrier. -/
def Still (e : Env Reg Loc) : Tree → Prop := fun T => ∀ M0 Inp R, Whole e R T → Stay e M0 Inp R Gb [] T

theorem Still.br' {e : Env Reg Loc} {w : Nat} {T0 T1 : Tree} (h0 : Still e T0) (h1 : Still e T1) : Still e (br w T0 T1) := by
  unfold br; split <;> assumption
/-- An act at which no one meets. -/
def Act.lonely : Act → Bool | .coll .. | .bar _ | .arr _ | .await _ => false | _ => true
theorem Still.act' {e : Env Reg Loc} {a : Act} {K : List Nat → Tree} (ha : a.lonely = true) (h : ∀ as : List Nat, Still e (K as)) : Still e (.act a K) :=
  fun M0 Inp R hw => by
    have key : a.into e R ∧ ∀ as, a.told e M0 Inp as → Stay e M0 Inp R Gb [] (K as) := ⟨hw.2.1, fun as ht => h as M0 Inp R (hw.2.2 as ht.1)⟩
    cases a <;> first | exact key | cases ha
theorem Still.coll' {e : Env Reg Loc} {s x : Nat} {f} {K : List Nat → Tree} (hs : Gb s = none) (h : ∀ as : List Nat, Still e (K as)) : Still e (.act (.coll s x f) K) :=
  fun M0 Inp R hw => ⟨hs, [], .inr ⟨rfl, rfl⟩, fun x => h [x] M0 Inp R (hw.2.2 [x] rfl)⟩
theorem Still.bar' {e : Env Reg Loc} {s : Nat} {K : List Nat → Tree} (hs : Gb s = some []) (h : ∀ as : List Nat, Still e (K as)) : Still e (.act (.bar s) K) :=
  fun M0 Inp R hw => ⟨rfl, [], hs, h [] M0 Inp R (hw.2.2 [] rfl)⟩
theorem Still.tau' {e : Env Reg Loc} {T : Tree} (h : Still e T) : Still e (.tau T) := h
theorem Still.done' {e : Env Reg Loc} : Still e .done := fun _ _ _ _ => trivial
theorem Still.more' {e : Env Reg Loc} : Still e .more := fun _ _ _ _ => trivial

open Lean Elab Tactic Meta in
/-- The proof that a tree is still, node by node, by the theorems of the cut points at its leaves. -/
partial def stillTerm (k t e T : Expr) : MetaM Expr := do
  let T := T.headBeta
  match T.getAppFn, T.getAppArgs with
  | .const ``br _, #[w, A, B] => return mkAppN (mkConst ``Still.br') #[e, w, A, B, ← stillTerm k t e A, ← stillTerm k t e B]
  | .const ``Tree.done _, _ => return mkApp (mkConst ``Still.done') e
  | .const ``Tree.more _, _ => return mkApp (mkConst ``Still.more') e
  | .const ``Tree.tau _, #[A] => return mkApp3 (mkConst ``Still.tau') e A (← stillTerm k t e A)
  | .const ``Tree.act _, #[a, K] =>
    let p ← withLocalDeclD `as (mkApp (mkConst ``List [.zero]) (mkConst ``Nat)) fun x => do mkLambdaFVars #[x] (← stillTerm k t e (K.beta #[x]))
    let rf (ty x : Expr) := mkApp2 (mkConst ``Eq.refl [.succ .zero]) ty x
    let as := a.getAppArgs
    let lt := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
    let ot := mkApp (mkConst ``Option [.zero]) lt
    match a.getAppFn.constName! with
    | ``Act.coll => return mkAppN (mkConst ``Still.coll') #[e, as[0]!, as[1]!, as[2]!, K, rf ot (mkApp (mkConst ``Option.none [.zero]) lt), p]
    | ``Act.bar => return mkAppN (mkConst ``Still.bar') #[e, as[0]!, K, rf ot (mkApp2 (mkConst ``Option.some [.zero]) lt (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat))), p]
    | _ => return mkAppN (mkConst ``Still.act') #[e, a, K, rf (mkConst ``Bool) (mkConst ``true), p]
  | .const (.str _ s) _, args =>
    unless s.startsWith "T" || s.startsWith "B" do throwError "leaf {T}"
    let nm : Lean.Name := .str (.str (.str .anonymous "Lachesis") "TopK") ("sl" ++ (if s.startsWith "T" then "" else "B") ++ (s.drop 1).toString)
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
/-- The goal says that a cut point's tree is still. -/
elab "still" : tactic => withMainContext do
  let g ← getMainGoal
  let #[e, T] := (← instantiateMVars (← g.getType)).consumeMData.getAppArgs | throwError "goal"
  let #[k, t] := T.getAppArgs[:2].toArray | throwError "tree"
  let some T ← unfoldDefinition? T | throwError "tree"
  g.assign (← instantiateMVars (← stillTerm k t e T))
end Lachesis.TopK
