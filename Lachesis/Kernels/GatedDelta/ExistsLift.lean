import Lean
import Proofs.Exist.Theorem

/-! # Reusing the serial proof under a change of record invariant

The serial construction in `Proofs.Exist` packages assumptions on maps
in its prefix and its cut. A local proof can replace these structures and
the lemmas which use those assumptions. The intervening declarations use
only the unchanged fields. Substitute the new names in their terms and let
Lean check each declaration again. There is no second transcription of the
scheduling, failure or hang proofs.

The command takes declarations in `Lachesis.Exist`, resolving dependencies
by their original names unless a definition has been given in the target
namespace or some dependency changed. Only definitions, inductive types
and proofs are produced. -/

namespace Lachesis.GatedDelta
open Lean Meta

namespace Transport

private def src := `Lachesis.Exist
private def dst := `Lachesis.GatedDelta.Serial

private def target (n : Lean.Name) := (privateToUserName n).replacePrefix src dst

private partial def substNames (names : NameMap Lean.Name) (e : Expr) : Expr :=
  e.replace fun
    -- Projection from a conjunction can carry the old, unfolded type
    -- of the other field. Let the kernel infer it from the new object.
    | .app (.app (.app (.const ``And.left _) _) _) h => some (.proj ``And 0 (substNames names h))
    | .const n ls => (names.find? n).map (.const · ls)
    | .proj n i x => (names.find? n).map fun m => .proj m i (substNames names x)
    | _ => none

private abbrev MoveM := StateRefT (NameMap Lean.Name × NameSet) MetaM

private def renamed (n m : Lean.Name) : MoveM Unit :=
  modify fun (r,s) => (r.insert n m,s)

private partial def visit (n : Lean.Name) : MoveM Unit := do
  if !src.isPrefixOf (privateToUserName n) || (← get).2.contains n then return
  modify fun (r,s) => (r,s.insert n)
  let m := target n
  if (← getEnv).contains m then
    renamed n m
    return
  let decl ← getConstInfo n
  match decl with
  | .ctorInfo c => visit c.induct
  | .recInfo r => for i in r.all do visit i
  | .inductInfo i =>
    unless i.all == [n] do throwError "unexpected mutual inductive {n}"
    let cs ← i.ctors.mapM getConstInfoCtor
    let mut used := i.type.getUsedConstantsAsSet
    for c in cs do used := used ++ c.type.getUsedConstantsAsSet
    for u in used do visit u
    let table := (← get).1
    unless used.toList.any table.contains do return
    renamed n m
    renamed (n ++ `rec) (m ++ `rec)
    for c in cs do renamed c.name (target c.name)
    let change := substNames (← get).1
    let ctors := cs.map fun c => { name := target c.name, type := change c.type : Constructor }
    addDecl (.inductDecl i.levelParams i.numParams [{name := m, type := change i.type, ctors}] false)
  | _ =>
    let used := decl.getUsedConstantsAsSet
    for u in used do visit u
    let table := (← get).1
    unless used.toList.any table.contains do return
    let change := substNames table
    let ty := change decl.type
    match decl with
    | .thmInfo d =>
      addDecl (.thmDecl { d with name := m, type := ty, value := change d.value, all := [m] })
    | .defnInfo d =>
      addDecl (.defnDecl { d with name := m, type := ty, value := change d.value, all := [m], safety := .safe })
    | _ => throwError "unexpected declaration {n}"
    renamed n m

elab "reuse_serial " names:ident,+ : command => Elab.Command.liftTermElabM do
  let _ ← (names.getElems.forM fun n => visit (src ++ n.getId)).run ({},{})

end Transport
end Lachesis.GatedDelta
