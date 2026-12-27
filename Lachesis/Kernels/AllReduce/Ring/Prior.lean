import Kernels.AllReduce.Spec

/-! # The workspace words at each call, from the specification of `Calls.after` -/

namespace Lachesis.AllReduce.Calls

/-- The host state at entry to call `j`, including exactly the preceding
calls when `j` is positive. For call zero use the initial words directly. -/
def prior (C : Calls) (j : Nat) : Calls :=
  if j = 0 then C else { C with rows := C.rows.take j }.after

variable (C : Calls) {j n : Nat}

@[simp] theorem prior_zero : C.prior 0 = C := by simp [prior]

theorem prior_end (hne : C.rows ≠ []) : C.prior C.rows.length = C.after := by
  simp [prior, hne]

@[simp] theorem prior_size (j : Nat) : (C.prior j).size = C.size := by
  cases j <;> simp [prior, after]

theorem prior_turn (ht : C.turn < 3) (hj : j ≤ C.rows.length) :
    (C.prior j).turn = (C.turn + j) % 3 := by
  cases j with
  | zero => simp [Nat.mod_eq_of_lt ht]
  | succ j => simp [prior, after, Nat.min_eq_left hj]

theorem prior_succ (row : C.rows[j]? = some n) :
    C.prior (j+1) =
      { C with rows := C.rows.take (j+1), turn := (C.turn + (j+1)) % 3, parts := 2, due := fun i => 2 * 7168 * if i = 0 then (n+7) / 8 * 8 else n } := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp row
  have last : (C.rows.take (j+1)).getLast? = some n := by
    rw [List.take_succ_eq_append_getElem lt, eq]
    simp
  simp [prior, after, last, Nat.min_eq_left lt]

theorem prior_parts (row : C.rows[j]? = some n) : (C.prior (j+1)).parts = 2 := by
  rw [C.prior_succ row]

theorem prior_due (row : C.rows[j]? = some n) (i : Nat) :
    (C.prior (j+1)).due i = 2 * 7168 * if i = 0 then (n+7) / 8 * 8 else n := by
  rw [C.prior_succ row]

theorem prior_words (row : C.rows[j]? = some n) :
    words (C.prior (j+1)) =
      [(C.turn + j + 1) % 3, (C.turn + j) % 3, C.size, 2,
        2 * 7168 * ((n+7) / 8 * 8), 2 * 7168 * n, 0, 0, 0] := by
  rw [C.prior_succ row, words]
  simp
  omega

end Lachesis.AllReduce.Calls
