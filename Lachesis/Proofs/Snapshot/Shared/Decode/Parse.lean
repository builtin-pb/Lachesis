import Proofs.Snapshot.Shared.Decode.Tokens
import Proofs.Snapshot.Shared.Decode.Evaluate

/-!
# The reader's parser boundary

Extract the continuation at the parser call and prove a reduction to
it. Only the default entry point is needed. Both the header and the
parser results are explicit equations about the front end.
-/

namespace Lachesis.TextProof
open Lean Meta Front

deriving instance ToExpr for PTX.Ty
deriving instance ToExpr for Item
deriving instance ToExpr for Decl
deriving instance ToExpr for Opd
deriving instance ToExpr for Stmt
deriving instance ToExpr for BItem
deriving instance ToExpr for Func
deriving instance ToExpr for Front.Top

def parsed (str : String) : Elab.Term.TermElabM Expr := do
  let some ts := lex str | throwError "cannot tokenize text"
  let .ok raw := targetsOf (ts.drop 3) | throwError "invalid header"
  let .ok items := topsOf raw | throwError "cannot parse module"
  return toExpr items

/-- Select a continuation in the original value of the definition.
The equation in `decoded` checks the selection. -/
private def stage : Elab.Term.TermElabM Expr := do
  let .defnInfo d ← getConstInfo ``decodeKernelText | throwError "expected decoder"
  let body := d.value.beta #[toExpr "",toExpr (none : Option String),toExpr false]
  let some bind := body.find? fun e => e.isAppOfArity ``Bind.bind 6 &&
      e.appFn!.appArg!.isAppOf ``topsOf | throwError "no parser continuation"
  let cont := bind.appArg!
  if cont.hasLooseBVars then throwError "open parser continuation"
  return cont

noncomputable def read : List Top → Except String KDecoded := by_elab stage

theorem decoded {text version : String} {ts raw : List Tok} {items : List Top}
    (tokens : lex text = some (.word ".version" :: .word version :: .word ".target" :: ts))
    (header : targetsOf ts = .ok raw)
    (parsed : topsOf raw = .ok items) :
    decodeKernelText text = read items := by
  unfold decodeKernelText
  rw [tokens]
  change (do let ys ← targetsOf ts; let is ← topsOf ys; read is) = _
  rw [header]
  change (do let is ← topsOf raw; read is) = _
  rw [parsed]
  rfl

/-- Close a concrete equation by kernel reduction, bypassing unification
of large constructor terms in the elaborator. -/
elab "by_reduction" : tactic => do
  let g ← Elab.Tactic.getMainGoal
  let some (_,_,value) := (← g.getType).eq? | throwError "expected equation"
  g.assign (← mkEqRefl value)
  Elab.Tactic.replaceMainGoal []

end Lachesis.TextProof
