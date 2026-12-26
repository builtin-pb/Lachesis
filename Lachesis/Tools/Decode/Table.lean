import Tools.Decode.Ask
import Tools.Decode.Names
/-! # The form of an opcode -/
namespace Lachesis.Shape
open Front Lean Meta

/-- The table's names, split at the dots, each with its words' numbers (`key`). -/
def tableKeys : List (List String × List Nat) := by_elab do
  return toExpr (table.map fun (n, _) => let ks := n.splitOn "."; (ks, ks.map key))

set_option maxRecDepth 100000 in
theorem tableKeys_ok : table.map (fun e => e.1.splitOn ".") = tableKeys.map (·.1) := by
  rw [parts_ok]; decide +kernel

theorem tableKeys_key : tableKeys.all (fun p => p.1.map key == p.2) = true := by decide +kernel

/-- Whether the numbers `ns` begin with `ks`. -/
def begins : List Nat → List Nat → Bool
  | [], _ => true
  | k :: ks, n :: ns => Nat.beq k n && begins ks ns
  | _ :: _, [] => false

private theorem begins_of_take {op ks : List String} (h : (op.take ks.length == ks) = true) : begins (ks.map key) (op.map key) = true := by
  replace h := eq_of_beq h
  induction ks generalizing op with
  | nil => simp [begins]
  | cons k ks ih => cases op with
    | nil => simp at h
    | cons a op =>
      simp only [List.length_cons, List.take_succ_cons, List.cons.injEq] at h
      simp [begins, h.1, ih h.2]

/-- `lookupForm` in the table, its names split and told apart by number first. -/
def formAt (forms : List Form) (op : List String) : Option (Form × List String) :=
  let ns := op.map key
  let hits := (tableKeys.zip forms).filterMap fun (p, f) =>
    if begins p.2 ns then (if op.take p.1.length == p.1 then some (p.1.length, f) else none) else none
  match hits.foldl (fun b h => if b.all (·.1 < h.1) then some h else b) none with
  | some (n, f) => some (f, op.drop n)
  | none => none

theorem formAt_ok (op : List String) : lookupForm table op = formAt (table.map (·.2)) op := by
  unfold lookupForm formAt
  have : (table.filterMap fun (k, f) => let ks := k.splitOn "."; if op.take ks.length == ks then some (ks.length, f) else none) =
      (tableKeys.zip (table.map (·.2))).filterMap fun (p, f) =>
        if begins p.2 (op.map key) then (if op.take p.1.length == p.1 then some (p.1.length, f) else none) else none := by
    have a := tableKeys_ok
    have b := List.all_eq_true.1 tableKeys_key
    generalize tableKeys = T at a b
    generalize table = t at a
    induction t generalizing T with
    | nil => cases T <;> simp_all
    | cons e t ih => cases T with
      | nil => simp at a
      | cons p T =>
        simp only [List.map_cons, List.cons.injEq] at a
        have k := eq_of_beq (b p (by simp))
        simp only [List.filterMap_cons, List.map_cons, List.zip_cons_cons, ← ih T (fun x hx => b x (by simp [hx])) a.2, a.1, ← k]
        by_cases h : (op.take p.1.length == p.1) = true
        · simp only [begins_of_take h, h, ite_true]
        · simp only [h, Bool.false_eq_true, ite_false, ite_self]
  simp only [this]
  rfl

end Lachesis.Shape
