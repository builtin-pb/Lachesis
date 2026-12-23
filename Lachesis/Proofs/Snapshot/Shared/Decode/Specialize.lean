import Lean

/-!
# Specializing a closed computation along equations

An equation about a leaf, for instance a string operation, is useful
even when the call occurs inside a higher-order fold several layers
below the function in the goal. Abstract the leaf in every affected
definition, and apply congruence to its equation. Unaffected definitions
are shared. Neither evaluation nor a theorem about the result of the
computation is a trusted input.
-/

namespace Lachesis.TextProof

open Lean Meta

private structure Change where
  source : Expr
  target : Expr
  proof : Expr

private def equation (name : Name) : MetaM Change := do
  let e := mkConst name
  let some (_,source,target) := (← inferType e).eq? |
    throwError "expected an equality of closed terms at {name}"
  return ⟨source,target,e⟩

private structure Scan where
  visited : NameSet := {}
  changes : NameMap (Array Change) := {}

private def Scan.add (s : Scan) (e : Change) : Scan :=
  let c := e.source.getAppFn.constName!
  {s with changes := s.changes.insert c ((s.changes.find? c).getD #[] |>.push e)}

private def replace (body x y : Expr) : Expr :=
  body.replace fun e => if e == x then some y else none

private def applyChange (body : Expr) (h : Change) : MetaM (Expr × Expr) := do
  withLocalDeclD `op (← inferType h.source) fun x => do
    let f ← mkLambdaFVars #[x] (replace body h.source x)
    return (replace body h.source h.target, ← mkCongrArg f h.proof)

private def derive (n : Name) (d : DefinitionVal) (rules : Array Change) : MetaM (Option Change) := do
  let mut body := d.value
  let mut proof := none
  for h in rules do
    if (body.find? (· == h.source)).isSome then
      let (changed,reason) ← applyChange body h
      proof ← mkEqTrans? proof (some reason)
      body := changed
  let some h := proof | return none
  unless d.levelParams.isEmpty do
    throwError "the specialization of {d.name} needs universe parameters"
  let name := n ++ (privateToUserName d.name)
  let eq := name ++ `correct
  let x := mkConst d.name
  let y := mkConst name
  let type ← mkEq x x
  let type := mkApp type.appFn! y
  addDecl (.defnDecl { d with name, value := body, all := [name], safety := .safe })
  addDecl (.thmDecl { name := eq, levelParams := [], type, value := h })
  return some ⟨x,y,mkConst eq⟩

/-- Traverse definitions in the requested namespaces only. The depth
limit is a bound on the size of the definition graph visited by the
elaborator. Exceeding it abandons the tactic, never a proof obligation. -/
private def visit (n : Name) (roots : List Name) (s : Scan) (d : Name) :
    Nat → MetaM Scan
  | 0 => throwError "dependency graph too deep at {d}"
  | fuel+1 => do
    if s.visited.contains d || !roots.any (·.isPrefixOf (privateToUserName d)) then return s
    let mut s := {s with visited := s.visited.insert d}
    let .defnInfo defn ← getConstInfo d | return s
    let used := defn.value.getUsedConstants
    for c in used do
      s ← visit n roots s c fuel
    let rules := used.flatMap fun c => (s.changes.find? c).getD #[]
    if rules.isEmpty then return s
    let some h ← derive n defn rules | return s
    return s.add h

def specialize (n : Name) (roots : List Name) (source : Name) (equations : Array Name) : MetaM Unit := do
  let mut s : Scan := {}
  for name in equations do
    s := s.add (← equation name)
  let result ← visit n roots s source 512
  unless result.changes.contains source do
    throwError "no affected calls found below {source}"

end Lachesis.TextProof
