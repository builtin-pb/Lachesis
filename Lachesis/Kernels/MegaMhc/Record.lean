import Kernels.MegaMhc.Paths
import Tools.Decode.Quote

/-! # A path written down

`record name := f`, for `f code : Option Log` a walk of the lines `code`, runs `f` outside the kernel, writes down the log that comes out as `name`, and has the kernel check `name.is : f lines = some name`. -/

namespace Lachesis.MegaMhc
open Lean Meta Front Flow

deriving instance ToExpr for Flow.Term
deriving instance ToExpr for Bank
deriving instance ToExpr for Item
deriving instance ToExpr for Owe
deriving instance ToExpr for Log

def pathType : MetaM Expr := do mkArrow (← mkArrow (mkConst ``Nat) (mkConst ``Line)) (mkApp (mkConst ``Option [0]) (mkConst ``Log))

unsafe def evalPath (e : Expr) : MetaM ((Nat → Line) → Option Log) := do evalExpr ((Nat → Line) → Option Log) (← pathType) e

elab "record " n:ident " := " f:term : command => Elab.Command.liftTermElabM <| withOptions (fun o => maxRecDepth.set o 1000000) do
  let e ← instantiateMVars (← Elab.Term.elabTermEnsuringType f (← pathType))
  Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let .ok d := decodeKernelText text (dependent := true) | throwError "the text"
  let code := d.body.toArray
  let some l := (← unsafe evalPath e) fun i => if i = 4186 then (none, .asyncWait .start) else if i = 4187 then (none, .bra 0) else code.getD i (none, .exit) | throwError "the path stops"
  let name := (← getCurrNamespace) ++ n.getId
  addDecl (.defnDecl { name, levelParams := [], type := mkConst ``Log, value := toExpr l, hints := .abbrev, safety := .safe })
  let log := mkConst ``Log
  let lhs := (mkApp e (mkConst ``lines)).headBeta
  let thm := mkApp3 (mkConst ``Eq [1]) (mkApp (mkConst ``Option [0]) log) lhs (mkApp2 (mkConst ``Option.some [0]) log (mkConst name))
  withOptions (fun o => Elab.async.set o false) <| addDecl (.thmDecl { name := name ++ `is, levelParams := [], type := thm, value := mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) log) (mkApp2 (mkConst ``Option.some [0]) log (mkConst name)) })

end Lachesis.MegaMhc
