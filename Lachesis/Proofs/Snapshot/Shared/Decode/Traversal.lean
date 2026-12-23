import Proofs.Snapshot.Shared.Decode.Body

/-!
# Checking body reading in pieces

Specialize the outer frame to a single entry with no callees.
The definitional equality at the end verifies the extracted transition and
the continuation against the original recursive function at fuel zero.
-/

namespace Lachesis.TextProof.Reader

open Lean Meta Front

abbrev Cursor := List Frame × List Nat × Nat × Nat × Array Nat ×
  Array (Stm × Option (List Nat)) × List (String × Nat × Nat) ×
  List (String × List Nat × List String) × List (String × Nat) × List (String × List String)

private def extract (which : Bool) : Elab.Term.TermElabM Expr := do
  let .defnInfo fn ← getConstInfo ``readBody._f | throwError "missing body recursion"
  lambdaTelescope fn.value fun xs b => do
    let b ← zetaReduce b
    let some call := b.find? fun e => e.isAppOfArity ``Bind.bind 6 &&
        e.appFn!.appArg!.isAppOf ``ForIn.forIn | throwError "missing body traversal"
    let chosen := if which then call.appFn!.appArg!.appArg! else call.appArg!
    let chosen := chosen.replaceFVars #[xs[2]!,xs[3]!,xs[9]!]
      #[toExpr 0,mkConst ``PUnit.unit [Level.one],toExpr 0]
    mkLambdaFVars #[xs[0]!,xs[1]!,xs[8]!] chosen

def step : Names → Vars → Callees → BItem → Cursor → DM (ForInStep Cursor) := by_elab
  extract true

def finish : Names → Vars → Callees → Cursor → DM State := by_elab
  extract false

def start (frames : List Frame) (n : Nat) : Cursor :=
  (frames,[0],1,n,#[],#[],[],[],[],[])

theorem zero (env : Names) (v : Vars) (frames : List Frame) (n : Nat)
    (body : List BItem) (c : Callees) :
    readBody env v frames n body 1 c 0 0 =
    (do let t ← forIn body (start frames n) (step env v c); finish env v c t) := by
  unfold readBody
  rfl

end Lachesis.TextProof.Reader
