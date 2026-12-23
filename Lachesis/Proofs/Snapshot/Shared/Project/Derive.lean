import Proofs.Snapshot.Shared.Project.Parameters
import Proofs.Snapshot.Shared.Decode.Parse

/-!
# Recover a local transfer function from its observable registers

Work backwards from the output tuple, and ask the sparse checker for a
formula. It verifies both data dependences and that no control alternative
can bypass a necessary definition. The choice of the slice and evaluation
of the proposal are outside the proof.
-/
namespace Lachesis.Project

open Flow

namespace Relay

structure Calculation where
  steps : List Nat
  result : Fields
  deriving Lean.ToExpr

/-- Live cut variables can be given in the order used in the invariant.
Reject an edge that would require extra inputs. -/
def synthesize (text : String) (a b : Nat) (inputs outputs : List Nat) :
    Lean.Elab.Term.TermElabM Calculation := do
  let .ok d := Front.decodeKernelText text | throwError "could not read kernel"
  let mut live := outputs
  let mut picks := []
  for ((g,i),p) in d.body.zipIdx.reverse do
    if a ≤ p ∧ p < b then
      if let (none,.alu _ dst args) := (g,i) then
        if live.contains dst then
          live := (live.filter (· != dst)) ++ args.filterMap Src.reg?
          picks := p :: picks
  let missing := live.filter (!inputs.contains ·)
  unless missing.isEmpty do throwError "missing input registers at {a}: {missing}"
  let some terms := check d.body b outputs picks a (parameters inputs)
    | throwError "could not isolate {picks} between {a} and {b}"
  return Calculation.mk picks terms

def derive (text : String) (a b : Nat) (inputs outputs : List Nat) :
    Lean.Elab.Term.TermElabM Lean.Expr := do
  return Lean.toExpr (← synthesize text a b inputs outputs)

/-- The program and both cuts are supplied by the statement, so that
they need not be unfolded by the checker for subsequent arguments. -/
def Calculation.valid (c : Calculation) (code : List Line) (a b : Nat) (ins out : List Nat) : Prop :=
  check code b out c.steps a (parameters ins) = some c.result

def Calculation.apply (c : Calculation) (input : Values) : Values :=
  values (valuation input) c.result

variable {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)}
  {a b i d n : Nat} {ins out : List Nat} {c : Calculation} {vs ws : Values} {inv : Nat → Values}

theorem Calculation.move (x : Trace e rs) (start : x.st 0 = e.start)
    (cert : c.valid e.code a b ins out)
    (entry : x.reach i a vs)
    (output : c.apply vs = ws)
    (input : values (valuation vs) (parameters ins) = vs := by exact inputs (by decide) rfl rfl) :
    ∃ j, x.Passage i j a b ∧ x.reach j b ws := by
  obtain ⟨j,p,after⟩ := run x start (ρ := valuation vs) cert (i := i) (fun le => by
    obtain ⟨pc,fields⟩ := entry le
    refine ⟨pc,?_⟩
    exact has_values.mp (by rwa [input]))
  refine ⟨j,p,fun hj => ⟨p.endAt hj,?_⟩⟩
  rw [← output]
  exact has_values.mpr (after hj)

theorem Calculation.loop (x : Trace e rs) (start : x.st 0 = e.start)
    (cert : c.valid e.code a b ins out)
    (jump : e.code[b]? = some (some (d,true),.bra a))
    (pos : 0 < n)
    (entry : x.reach i a (inv 0))
    (output : ∀ m < n, c.apply (inv m) = (d,some (if m+1 < n then 1 else 0))::inv (m+1))
    (input : ∀ m < n, values (valuation (inv m)) (parameters ins) = inv m := by
      exact fun _ _ => inputs (by decide) rfl rfl) :
    ∃ j p, x.Series i j a b n inv p :=
  x.iterate start pos jump entry fun m hm _ ent =>
    Calculation.move x start cert ent (output m hm) (input m hm)

namespace Formula
open Lean Meta

private def expression (v : Nat → Expr) : Flow.Term → MetaM Expr
  | .lit n => pure (mkNatLit n)
  | .var d => pure (v d)
  | .unary .mov y => expression v y
  | .unary op y => do
    let ys ← mkListLit (mkConst ``Nat) [← expression v y]
    return mkApp2 (mkConst ``AluOp.apply) (toExpr op) ys
  | .binary op y z => do
    let ys ← mkListLit (mkConst ``Nat) [← expression v y,← expression v z]
    return mkApp2 (mkConst ``AluOp.apply) (toExpr op) ys
  | .ternary op x y z => do
    let ys ← mkListLit (mkConst ``Nat) [← expression v x,← expression v y,← expression v z]
    return mkApp2 (mkConst ``AluOp.apply) (toExpr op) ys
  | x => throwError "not a pure ALU term {repr x}"

private def vector (v : Nat → Expr) (fields : Fields) : MetaM Expr := do
  let ty := toTypeExpr (Nat × Option Nat)
  let ys ← fields.mapM fun (d,t) => do
    let value ← match t with
      | none => pure (toExpr (none : Option Nat))
      | some t => mkAppM ``Option.some #[← expression v t]
    mkAppM ``Prod.mk #[mkNatLit d,value]
  mkListLit ty ys

/-- Expose a normal form on variables. Later reductions need never
evaluate the loop invariant or the word arithmetic in its arguments. -/
def statement (text : String) (a b : Nat) (inputs outputs : List Nat) :
    Elab.Term.TermElabM Expr := do
  let ans ← synthesize text a b inputs outputs
  let binders := inputs.toArray.map (fun d =>
    (Name.mkSimple s!"r{d}", fun (_ : Array Expr) => pure (mkConst ``Nat)))
  withLocalDeclD `c (mkConst ``Calculation) fun c => do
    withLocalDeclsD binders fun xs => do
      let v := fun d => xs[inputs.idxOf d]!
      let f := mkApp2 (mkConst ``Calculation.apply) c (← vector v (parameters inputs))
      let body ← mkForallFVars xs (← mkEq f (← vector v ans.result))
      mkLambdaFVars #[c] body

end Formula

/-- The declarations deliberately separate a reducible formula
from the possibly expensive proof that it is the right one. -/
macro "trace_registers " name:ident " from " text:term:max " in " code:term:max
    " at " a:term:max " => " b:term:max " with " ins:term:max " => " out:term:max : command =>
  do
    let f ← `(command| noncomputable def $name : Calculation := by_elab derive $text $a $b $ins $out)
    let ok := Lean.mkIdentFrom name (name.getId.appendAfter "_ok")
    let h ← `(command| theorem $ok : Calculation.valid $name $code $a $b $ins $out := by
      unfold Calculation.valid
      by_reduction)
    let spec := Lean.mkIdentFrom name (name.getId.appendAfter "_formula")
    let th ← `(command| theorem $spec :
        (show Calculation → Prop from by_elab Formula.statement $text $a $b $ins $out) $name := by
      repeat' intro
      by_reduction)
    return ⟨Lean.mkNullNode #[f.raw,h.raw,th.raw]⟩

end Relay
end Lachesis.Project
