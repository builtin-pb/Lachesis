import Front.Prog
import Tools.Decode.Strings
import Tools.Decode.Twin
/-! The reader's questions as a parameter. -/
namespace Lachesis.Shape
open Lean Meta Front

/-- What the statement reader asks of a word, an id or a register's number: each a function a statement's form calls. -/
structure Ask where
  litAt : PTX.Ty → String → Option (Except String Nat)
  int : String → Option Int
  varying : String → Option Nat
  launched : String → Option PTX.SReg
  runtime : String → Option (List (Instr Reg))
  regOf : Nat → DM Reg
  freshReg : DM Reg
  once : List Reg → Bool
  disp : Int → R Int
  varAt : Var → Int → R (Src Reg)
  pick : List (String × Form) → List String → Option (Form × List String)

def real : Ask where
  litAt := Front.litAt
  int := parseIntLit?
  varying := (Front.varying.lookup ·)
  launched := (PTX.launched.lookup ·)
  runtime := (Front.runtime.lookup ·)
  regOf := Front.regOf
  freshReg := Front.freshReg
  once l := l.eraseDups.length != l.length
  disp := Front.disp
  varAt := Front.varAt
  pick := lookupForm

/-- The calls replaced: a constant, or an application by its head and last argument. -/
private def ask? (o e : Expr) : Option Expr :=
  let p := fun n => mkApp (mkConst n) o
  match e with
  | .const n _ => if n == ``Front.litAt then p ``Ask.litAt else if n == ``parseIntLit? then p ``Ask.int
      else if n == ``Front.regOf then p ``Ask.regOf else if n == ``Front.freshReg then p ``Ask.freshReg
      else if n == ``Front.disp then p ``Ask.disp else if n == ``Front.varAt then p ``Ask.varAt else if n == ``lookupForm then p ``Ask.pick else none
  | _ =>
    if e.isAppOfArity ``List.lookup 5 then
      let l := e.appArg!; let s := e.appFn!.appArg!
      if l.isConstOf ``Front.varying then mkApp (p ``Ask.varying) s
      else if l.isConstOf ``PTX.launched then mkApp (p ``Ask.launched) s
      else if l.isConstOf ``Front.runtime then mkApp (p ``Ask.runtime) s else none
    else if e.isAppOfArity ``bne 4 && e.appFn!.appArg!.isAppOf ``List.length && e.appFn!.appArg!.appArg!.isAppOf ``List.eraseDups then
      mkApp (p ``Ask.once) e.appArg!.appArg!
    else none

private abbrev M := StateRefT (Lean.NameMap Bool) MetaM  -- visited, and whether it asks

private partial def visit (pre : Lean.Name) (roots : List Lean.Name) (c : Lean.Name) : M Bool := do
  if let some b := (← get).find? c then return b
  modify (·.insert c false)
  if !roots.any (·.isPrefixOf (privateToUserName c)) || c == ``Front.litAt || c == ``parseIntLit? || c == ``Front.regOf || c == ``Front.freshReg || c == ``Front.disp || c == ``Front.varAt || c == ``lookupForm then return false
  let .defnInfo d ← getConstInfo c | return false
  let mut kids := #[]
  for u in d.value.getUsedConstants do if ← visit pre roots u then kids := kids.push u
  -- questions put by this definition itself
  let own := (d.value.find? fun e => (ask? (mkConst ``real) e).isSome).isSome
  if !own && kids.isEmpty then return false
  let us := d.levelParams.map mkLevelParam
  let name := pre ++ privateToUserName c
  let askTy := mkConst ``Ask
  let body ← withLocalDeclD `o askTy fun o => do
    let rec go (e : Expr) : Expr := e.replace fun e => match ask? o e with
      | some e' => some (match e' with | .app f a => if a == o then e' else .app f (go a) | e' => e')
      | none => match e with
        | .const n ls => if kids.contains n then some (mkApp (mkConst (pre ++ privateToUserName n) ls) o) else none
        | _ => none
    mkLambdaFVars #[o] (go d.value)
  addDecl (.defnDecl { d with name, value := body, type := .forallE `o askTy d.type .default, all := [name], safety := .safe })
  -- the copy at `real` is the original: its kids by their equations, the rest by definition
  let mut cur := d.value
  let mut proof ← mkEqRefl (mkConst c us)
  for k in kids do
    while true do
      let some src := cur.find? (·.isConstOf k) | break
      let tgt := mkApp (mkConst (pre ++ privateToUserName k) src.constLevels!) (mkConst ``real)
      let sub := fun (y : Expr) => cur.replace fun e => if e == src then some y else none
      let h ← withLocalDeclD `x (← inferType src) fun x => do
        mkCongrArg (← mkLambdaFVars #[x] (sub x)) (mkConst (pre ++ privateToUserName k ++ `eq) src.constLevels!)
      proof ← mkEqTrans proof h
      cur := sub tgt
  let ty := d.type
  let .sort u ← whnf (← inferType ty) | throwError "sort"
  addDecl (.thmDecl { name := name ++ `eq, levelParams := d.levelParams, value := proof, type := mkApp3 (mkConst ``Eq [u]) ty (mkConst c us) (mkApp (mkConst name us) (mkConst ``real)) })
  modify (·.insert c true)
  return true

set_option maxHeartbeats 2000000 in
run_meta do
  let mut s : Lean.NameMap Bool := {}
  for c in [``readStmt, ``table, ``frameVars] do
    let (b, s') ← (visit `Asked [`Lachesis.Front, `Lachesis.PTX] c).run s
    s := s'
    unless b do throwError "{c} asks nothing"
end Lachesis.Shape
