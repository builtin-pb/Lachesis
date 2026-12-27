import Kernels.AllReduce.Ring.Prior

/-!
# The two layouts of an active buffer

The first half groups eight shards by source rank, in the memory of the
rank that sums the row. Rows of the second half are in tensor order in
every memory. In both halves a lane is a slot of eight bf16 numbers,
i.e. four words.
-/

namespace Lachesis.AllReduce
open Front

namespace Calls

/-- Number of the calls that can fill this byte, modulo three. -/
def phase (C : Calls) (b : Nat) : Nat := (b / C.size + 3 - C.turn) % 3

/-- Start of a slot. Here `row` is the row within the corresponding half. -/
def slot (C : Calls) (j part row lane : Nat) : Nat :=
  ((C.turn+j)%3*2 + part) * (C.size/2) + 14336*row + 16*lane

/-- Rank `rank` sends its part of tensor row `row` to memory `row % 8`. -/
def shardSlot (C : Calls) (j row rank lane : Nat) : Nat :=
  C.slot j 0 (row/8*8 + rank) lane

/-- Rank `row % 8` sends its sum to every memory. -/
def sumSlot (C : Calls) (j row lane : Nat) : Nat :=
  C.slot j 1 row lane

/-- The base in `Due`, including at entry where the old part count
may differ from the one in the active buffer. -/
def clearBase (C : Calls) (p : Nat) : Nat :=
  ((C.turn+2)%3 * C.parts + p) * (C.size/C.parts)

theorem low_mask (row : Nat) : row &&& 7 = row % 8 := Nat.and_two_pow_sub_one_eq_mod row 3

theorem high_mask {row : Nat} (bound : row < 2048) :
    row &&& 2147483640 = row / 8 * 8 := by
  apply Nat.ext_div_mod (n := 2 ^ 3)
  · rw [Nat.and_div_two_pow, show (2147483640 : Nat) / 2 ^ 3 = 2 ^ 28 - 1 from rfl,
      Nat.and_two_pow_sub_one_of_lt_two_pow (by omega)]
    omega
  · rw [Nat.and_mod_two_pow, show (2147483640 : Nat) % 2 ^ 3 = 0 from rfl, Nat.and_zero]
    omega

end Calls

namespace Contract
variable {C : Calls} {S : Launches} {ds : List KDecoded} (hc : Contract C S ds)
  {j n row q p lane w : Nat}
include hc

theorem prior_parts_le (j : Nat) : (C.prior j).parts ≤ 2 := by
  cases j with
  | zero => simpa using hc.turns.2.1
  | succ => simp [Calls.prior, Calls.after]

theorem prior_turn_lt (j : Nat) : (C.prior j).turn < 3 := by
  cases j with
  | zero => simpa using hc.turns.1
  | succ j =>
    simp only [Calls.prior, Nat.succ_ne_zero, ite_false, Calls.after]
    exact Nat.mod_lt _ (by decide)

/-- Only lengths of active parts need fit their interval. -/
theorem prior_due_le (hj : j ≤ C.rows.length) (hp : p < (C.prior j).parts) :
    16 ∣ (C.prior j).due p ∧ (C.prior j).due p ≤ C.size / (C.prior j).parts := by
  cases j with
  | zero =>
    rw [C.prior_zero] at hp ⊢
    exact hc.turns.2.2.1 p hp
  | succ j =>
    have row := List.getElem?_eq_getElem (show j < C.rows.length from hj)
    have := (hc.rows _ (List.getElem_mem (show j < C.rows.length from hj))).2
    have := hc.room.1
    rw [C.prior_due row, C.prior_parts row]
    split <;> omega

theorem shard_bounds (r : C.rows[j]? = some n) (hr : row < n) (hq : q < 8) :
    row/8*8 + q < (n+7)/8*8 ∧ (n+7)/8*8 ≤ 2048 := by
  have := (hc.rows n (List.mem_of_getElem? r)).2
  omega

theorem sample_row (r : C.rows[j]? = some n) (hq : q < 8) : q < n := by
  have := (hc.rows n (List.mem_of_getElem? r)).1
  omega

/-- A word in an active slot lies within its half. -/
theorem slot_fit (hr : row < 2048) (hl : lane < 896) :
    14336*row + 16*lane + 16 ≤ C.size/2 := by
  have := hc.room.1
  omega

theorem slot_in (hp : p < 2) (hr : row < 2048) (hl : lane < 896) :
    C.slot j p row lane + 16 ≤ 3*C.size ∧ 16 ∣ C.slot j p row lane := by
  have := hc.slot_fit hr hl
  have := hc.room.2.1
  have k : (C.turn+j)%3*2+p < 6 := by omega
  have le := Nat.mul_le_mul_right (C.size / 2) (show (C.turn+j)%3*2+p ≤ 5 by omega)
  unfold Calls.slot
  refine ⟨by omega, ?_⟩
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right (by omega) _) (dvd_mul_of_dvd_left (by decide) _))
    (dvd_mul_of_dvd_left (by decide) _)

end Contract

end Lachesis.AllReduce
