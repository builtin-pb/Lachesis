import Tools.Decode.Whole
import Tools.Decode.Twin
/-! # Comparing long names by numbers -/
namespace Lachesis.Shape
open Front

/-- Equality of strings by their numbers. -/
def sameString (s t : String) : Decidable (s = t) :=
  match h : Nat.beq (bytesKey s) (bytesKey t) with
  | true => isTrue (bytesKey_inj (Nat.eq_of_beq_eq_true h))
  | false => isFalse (by rintro rfl; simp at h)

theorem sameString_ok : instDecidableEqString = sameString := by funext s t; exact Subsingleton.elim _ _

theorem sameString_beq : String.instLinearOrderPackage.toLinearPreorderPackage.toPreorderPackage.toBEq = ⟨fun s t => @decide (s = t) (sameString s t)⟩ := by
  show (⟨fun s t => @decide (s = t) (instDecidableEqString s t)⟩ : BEq String) = _
  rw [sameString_ok]

/-- The functions copied so, `Short.f` for `f`. -/
def shortened : List Lean.Name := [``Vars.of, ``varFrame, ``oneName, ``allNamed, ``namedIn, ``sharedOnce, ``checkVarDecls, ``onceEach]

run_meta for c in shortened do twin `Short [`Lachesis.Front, `Lachesis.Shape] c [``sameString_ok, ``sameString_beq]

open Lean Meta in
/-- `e` with the copies in it, and `e = ` that. -/
def shorten (e : Expr) : MetaM (Expr × Expr) := do
  let mut e := e
  let mut pf ← mkEqRefl e
  for c in shortened do
    let some src := e.find? (·.isConstOf c) | continue
    let sub := fun (y : Expr) => e.replace fun z => if z == src then some y else none
    let h ← withLocalDeclD `f (← inferType src) fun f => do mkCongrArg (← mkLambdaFVars #[f] (sub f)) (mkConst (`Short ++ c ++ `eq))
    pf ← mkEqTrans pf h
    e := sub (mkConst (`Short ++ c))
  return (e, pf)

end Lachesis.Shape
