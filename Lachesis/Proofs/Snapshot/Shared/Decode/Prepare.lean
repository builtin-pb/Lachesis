import Proofs.Snapshot.Shared.Decode.Parse
import Proofs.Snapshot.Shared.Decode.Names

/-!
# Isolating the reader of a body

The cut here is checked for each actual module. A free variable in
place of the body reader keeps checks of layout, names, directives,
special registers and grouping independent of the larger computation
inside that reader. Applying the equation to the original function
connects the two reductions.
-/

namespace Lachesis.TextProof

open Lean Meta Front

abbrev State := Body × List Nat × Nat × Nat × Frame

abbrev Reader := Names → Vars → List Frame → Nat → List BItem →
  Nat → Callees → Nat → Nat → DM State

noncomputable def prepare : Reader → List Front.Top → Except String KDecoded := by_elab
  let .defnInfo d ← getConstInfo ``TextProof.read | throwError "missing continuation"
  withLocalDeclD `reader (mkConst ``Reader) fun f => do
    let value := d.value.replace fun e => if e.isConstOf ``readBody then some f else none
    mkLambdaFVars #[f] value

def statements (items : List Front.Top) : List BItem :=
  items.flatMap fun | .entry _ _ _ body => body | _ => []

/-- A decode and the number of shared variables its body declares, which the layout lists before the module's. -/
structure Outline extends KDecoded where
  inner : Nat := 0

instance : Coe KDecoded Outline := ⟨fun d => ⟨d,0⟩⟩

namespace Outline

def shared (d : Outline) : List Var := d.V.vars.filter (·.space == .shared)

/-- The module's variables, in scope from the start. -/
def bindings (d : Outline) : Frame := (d.shared.drop d.inner).map fun v => (v.name,Front.Bind.var v)

/-- The names the body's declarations take, in order. -/
def locals (d : Outline) : List String := (d.shared.take d.inner).map (·.name)

end Outline

/-- Inputs for a single entry without functions.
This does not bypass the checks that its names have these bindings. -/
def bodyReader (r : Reader) (d : Outline) (body : List BItem) : Except String (State × DState) :=
  let used := d.sregs.map fun r => (((PTX.launched.find? (·.2 == r)).map (·.1)).getD "", r)
  let sreg := fun s => used.findIdx? (·.1 == s)
  let initial : DState := { regs := (List.range d.sregs.length).map some }
  let bindVar := fun v : Var => (v.name,Front.Bind.var v)
  let args := d.params.map bindVar
  let env : Names := { name := fun _ => none, sreg }
  (r env d.V [[],args,d.bindings] d.sregs.length body 1 { module := d.bindings } 0 0).run initial

def resume (d : KDecoded) (result : Except String (State × DState)) : Except String KDecoded := do
  let ((b,_,_,_,_),st) ← result
  let (body,_) ← codeOf [b]
  pure { d with body, warned := st.warned }

def Prepared (items : List Front.Top) (program : Outline) : Prop :=
  ∀ r, prepare r items = resume program.toKDecoded (bodyReader r program (statements items))

theorem Prepared.to_body {items} {program : Outline} (h : Prepared items program) :
    TextProof.read items = resume program.toKDecoded (bodyReader (@readBody) program (statements items)) :=
  h (@readBody)

set_option maxHeartbeats 2000000 in
run_meta specialize `InitRead [`Lachesis.TextProof,`Lachesis.Front,`Lachesis.PTX] ``prepare #[``parts_ok,``nat_ok,``required_ok,``uniqueNames_ok]

end Lachesis.TextProof
