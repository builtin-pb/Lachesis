import Kernels.MegaMoeEightGpus.Walk

/-! # Saying what a bank holds

`edge_eq% p q` and `bank_eq% p r` write out, as an equation the kernel checks, what the block numbers of head `q` become on the way from line `p`, and what register `r` is at line `p`. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Lean Meta Elab Term

def showO : Option Flow.Term → String
  | none => "none"
  | some t => s!"(some ({showT t}))"
def showE (l : List (Nat × Option Flow.Term)) : String := "[" ++ ", ".intercalate (l.map fun (v, t) => s!"({v}, {showO t})") ++ "]"

/-- The equation of a closed expression with its value, checked by the kernel. -/
unsafe def sayEq (α : Type) (sh : α → String) (e : Expr) : TermElabM Expr := do
  let ty ← inferType e
  let v ← evalExpr α ty e
  match Parser.runParserCategory (← getEnv) `term (sh v) with
  | .error m => throwError m
  | .ok s =>
    let w ← elabTermEnsuringType s ty
    synthesizeSyntheticMVarsNoPostponing
    let w ← instantiateMVars w
    let name ← mkAuxDeclName `said
    addDecl (.thmDecl { name, levelParams := [], type := ← mkEq e w, value := ← mkEqRefl w })
    return mkConst name

syntax (name := edgeStx) "edge_eq% " num num : term
syntax (name := bankStx) "bank_eq% " num num : term
syntax (name := predsStx) "preds_eq% " num : term
syntax (name := headStx) "head_eq% " num : term
@[term_elab edgeStx] unsafe def elabEdge : TermElab := fun s _ => do
  sayEq _ showE (← mkAppM ``edge #[mkNatLit s[1].toNat, mkNatLit s[2].toNat])
@[term_elab bankStx] unsafe def elabBank : TermElab := fun s _ => do
  sayEq _ showO (← mkAppM ``look #[← mkAppM ``bankAt #[mkNatLit s[1].toNat], mkNatLit s[2].toNat])
@[term_elab predsStx] unsafe def elabPreds : TermElab := fun s _ => do sayEq (List Nat) toString (← mkAppM ``predT #[mkNatLit s[1].toNat])
@[term_elab headStx] unsafe def elabHead : TermElab := fun s _ => do sayEq Nat toString (← mkAppM ``headOf #[mkNatLit s[1].toNat])

end Lachesis.MegaMoeEightGpus
