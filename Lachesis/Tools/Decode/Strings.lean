import Front.Prog
import Mathlib.Logic.Function.Iterate

/-!
# Reducing the front end's string primitives

The kernel can evaluate folds over lists. For a well-founded search,
expose finitely many copies of its own equation. Running out of copies
leaves the original function, so the equality is unconditional.
-/

namespace Lachesis.Shape

open String

private abbrev Search := Pos.Raw → Pos.Raw → Pos.Raw → List String → List String

private def step (s d : String) (resume : Search) : Search := fun base cur j acc =>
  if cur.atEnd s then (base.extract s cur :: acc).reverse
  else if cur.get s == j.get d then
    let k := (j.next d)
    let p := (cur.next s)
    if k.atEnd d then resume p p 0 (base.extract s (p.unoffsetBy k) :: acc)
    else resume base p k acc
  else resume base ((cur.unoffsetBy j).next s) 0 acc

private theorem fixed (s d : String) : step s d (splitOnAux s d) = splitOnAux s d := by
  funext b i j r
  conv => rhs; rw [splitOnAux]
  rfl

def parts (s d : String) : List String :=
  if d == "" then [s] else
    ((step s d)^[2 * s.utf8ByteSize + 1] (splitOnAux s d)) 0 0 0 []

theorem parts_ok : @String.splitOn = parts := by
  funext s d
  rw [String.splitOn, parts, Function.iterate_fixed (fixed s d)]

/-- The list interpreter for the standard numeral validator. -/
private def digits (cs : List Char) : Bool := Id.run do
  let mut prev := false
  for c in cs do
    if c = '_' then
      if !prev then return false
      prev := false
    else if c.isDigit then prev := true
    else return false
  return prev

private def decimal (cs : List Char) : Nat :=
  cs.foldl (fun a c => if c = '_' then a else a * 10 + (c.toNat - '0'.toNat)) 0

def natOf (s : String) : Option Nat :=
  if digits s.toList then some (decimal s.toList) else none

theorem nat_ok : String.toNat? = natOf := by
  funext s
  simp only [String.toNat?, Slice.toNat?, Slice.isNat, Slice.forIn_eq_forIn_toList,
    Slice.foldl_eq_foldl_toList, String.copy_toSlice, natOf, decimal, digits]

end Lachesis.Shape
