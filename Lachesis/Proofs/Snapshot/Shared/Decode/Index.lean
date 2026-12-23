import Proofs.Snapshot.Shared.Decode.Body

/-!
# Random access in checked reductions

The body assembler calls a loop recognizer at each labelled
statement. In kernel reduction, array reads and label searches are
linear. Build two indexes, with proofs for arbitrary input and for
queries beyond the end of the array as well.
-/

namespace Lachesis.TextProof

open Std Front

namespace Index

/-- A lookup function for a full binary block of consecutive entries,
and the unconsumed suffix. The right block starts at the end of the
left block. A short input is treated as ending in missing entries. -/
private def block {α : Type} : Nat → List α → (Nat → Option α) × List α
  | 0, xs => (fun _ => xs.head?,xs.drop 1)
  | h+1, xs =>
    let a := block h xs
    let b := block h a.2
    let n := 2^h
    (fun i => if i < n then a.1 i else b.1 (i-n),b.2)

private theorem suffix {α : Type} (xs : List α) (h : Nat) :
    (block h xs).2 = xs.drop (2^h) := by
  induction h generalizing xs with
  | zero => rfl
  | succ h ih =>
    simp only [block,ih,List.drop_drop,Nat.pow_succ,Nat.mul_two]

private theorem get {α : Type} (xs : List α) (h i : Nat) (lt : i < 2^h) :
    (block h xs).1 i = xs[i]? := by
  induction h generalizing xs i with
  | zero =>
    rw [Nat.pow_zero] at lt
    obtain rfl : i = 0 := by omega
    cases xs <;> rfl
  | succ h ih =>
    simp only [block]
    rw [Nat.pow_succ,Nat.mul_two] at lt
    split
    · exact ih _ _ (by assumption)
    · rw [ih _ _ (by omega),suffix,List.getElem?_drop,Nat.add_sub_of_le (by omega)]

def read {α : Type} (a : Array α) (i : Nat) : Option α :=
  if i < a.size then (block (a.size.log2+1) a.toList).1 i else none

theorem read_ok {α : Type} (a : Array α) (i : Nat) : read a i = a[i]? := by
  unfold read
  split
  · rename_i bound
    rw [get _ _ _ (bound.trans Nat.lt_log2_self),Array.getElem?_toList]
  rename_i bound
  exact (getElem?_neg a i bound).symm

theorem entry_ok : @getElem? (Array Stm) Nat Stm (fun a i => i < a.size) _ = @read Stm := by
  funext a i
  exact (read_ok a i).symm

def position (a : Array Nat) (i d : Nat) : Nat := (read a i).getD d

theorem position_ok : @Array.getD Nat = position := by
  funext a i d
  simp only [position,read_ok,Array.getD_eq_getD_getElem?]

private def labels : List (String × Nat) → TreeMap Nat Unit
  | [] => ∅
  | x :: xs => (labels xs).insert x.2 ()

def labelled (names : List (String × Nat)) (i : Nat) := (labels names).contains i

theorem labelled_ok (names : List (String × Nat)) :
    (fun q => names.any (·.2 == q)) = labelled names := by
  funext i
  unfold labelled
  induction names with
  | nil => simp [labels]
  | cons x xs ih =>
    rw [labels,List.any_cons,ih,TreeMap.contains_insert]
    have same : (compare x.2 i == Ordering.eq) = (x.2 == i) := by
      apply Bool.eq_iff_iff.mpr
      simp
    rw [same]

end Index

end Lachesis.TextProof
