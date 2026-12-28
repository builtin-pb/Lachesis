import Lean.AddDecl
import Lean.Meta.AppBuilder
/-! `twin N roots c [h₁, h₂, …]`: a copy `N.c` of the definition `c` in which each closed term on the left of an equation `hᵢ` is
replaced by its right, through every definition of the namespaces `roots` below `c`; and `N.c.eq : c = N.c`, by congruence. -/
namespace Lachesis
open Lean Meta

/-- A replacement: a constant at any levels, or one closed term. -/
private structure Rule where
  source : Expr
  target : Expr
  proof : Expr

private abbrev TwinM := StateRefT (NameMap Rule × NameSet) MetaM

private def swap (body : Expr) (h : Rule) : MetaM (Option (Expr × Expr)) := do
  let some src := body.find? fun e => if h.source.isConst then e.isConstOf h.source.constName! else e == h.source | return none
  let at_ := fun (e : Expr) => if e.isConst then .const e.constName! src.constLevels! else e
  let sub := fun (y : Expr) => body.replace fun e => if e == src then some y else none
  withLocalDeclD `op (← inferType src) fun x => do
    let proof := if src.isConst then at_ h.proof else h.proof
    let target := if src.isConst then at_ h.target else h.target
    return some (sub target, ← mkCongrArg (← mkLambdaFVars #[x] (sub x)) proof)

private partial def visit (pre : Name) (roots : List Name) (c : Name) : TwinM Unit := do
  let (rules, seen) ← get
  if rules.contains c || seen.contains c || !roots.any (·.isPrefixOf (privateToUserName c)) then return
  set (rules, seen.insert c)
  let .defnInfo d ← getConstInfo c | return
  let used := d.value.getUsedConstants
  for u in used do visit pre roots u
  let mut body := d.value
  let mut proof : Option Expr := none
  for u in used do
    let some r := (← get).1.find? u | continue
    while true do
      let some (b, h) ← swap body r | break
      proof ← mkEqTrans? proof (some h); body := b
  let some h := proof | return
  let name := pre ++ privateToUserName c
  let us := d.levelParams.map mkLevelParam
  unless (← getEnv).contains name do
    addDecl (.defnDecl { d with name, value := body, all := [name], safety := .safe })
    let ty ← inferType (mkConst c us)
    let .sort u ← whnf (← inferType ty) | throwError "sort"
    addDecl (.thmDecl { name := name ++ `eq, levelParams := d.levelParams, value := h, type := mkApp3 (mkConst ``Eq [u]) ty (mkConst c us) (mkConst name us) })
  modify fun (r, s) => (r.insert c ⟨mkConst c, mkConst name, mkConst (name ++ `eq)⟩, s)

def twin (pre : Name) (roots : List Name) (c : Name) (hs : List Name) : MetaM Unit := do
  let mut rules : NameMap Rule := {}
  for h in hs do
    let some (_, a, b) := (← getConstInfo h).type.eq? | throwError "{h}: no equation"
    rules := rules.insert a.getAppFn.constName! ⟨a, b, mkConst h⟩
  let (_, r, _) ← (visit pre roots c).run (rules, {})
  unless r.contains c do throwError "nothing to replace below {c}"
end Lachesis
