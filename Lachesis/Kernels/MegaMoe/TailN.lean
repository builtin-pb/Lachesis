import Kernels.MegaMoe.NumG

/-! # The numbers of the last lines: nought added, and two halves in a word -/

namespace Lachesis.MegaMoe
open Lachesis.Float

/-- A sum of floats is the same both ways. -/
theorem ex_add (m : Mode) : ∀ x y : Ex, x.add m y = y.add m x
  | .nan _, .nan _ | .nan _, .inf _ | .nan _, .num .. | .inf _, .nan _ | .num .., .nan _ | .inf _, .num .. | .num .., .inf _ => rfl
  | .inf s, .inf t => by cases s <;> cases t <;> rfl
  | .num s n d q, .num t n' d' q' => by
    simp only [Ex.add]
    rw [min_comm q' q, Int.add_comm (Ex.over t n' d _), Nat.mul_comm d' d]
    congr 1
    cases s <;> cases t <;> rfl

/-- **To add nought to `b` is to add `b` to nought.** -/
theorem plus_comm {a b c : ℕ} (h : Plus a b c) : Plus b a c := by
  have e : (AluOp.flt .add f32 1 .rn false false).lanes [a, b] = (AluOp.flt .add f32 1 .rn false false).lanes [b, a] := by
    rw [AluOp.lanes_flt_one, AluOp.lanes_flt_one]
    simp only [List.map_cons, List.map_nil, Arith.eval, ex_add .rn (f32.ex false a)]
  unfold Plus AluOp.gives AluOp.unspec AluOp.apply at h ⊢
  simpa only [e] using h

/-- **Nought stays nought when narrowed.** -/
theorem narrow_zero {w : ℕ} (h : Narrow 0 w) : w = 0 := by
  have h1 : (AluOp.fcvt (.flt Float.f32) Float.bf16 1 1 .rn false false false).unspec [0] = none := by decide +kernel
  have h2 : (AluOp.fcvt (.flt Float.f32) Float.bf16 1 1 .rn false false false).apply [0] = 0 := by decide +kernel
  unfold Narrow AluOp.gives at h
  rw [h1] at h
  simpa [h2] using h

/-- **A word stored holds two numbers narrowed**, the second source's below. -/
theorem narrow_two {x y w : ℕ} (h : (AluOp.fcvt (.flt Float.f32) Float.bf16 2 1 .rn false false false).gives [y, x] w) : Narrow x (bits w 0 16) ∧ Narrow y (bits w 16 16) :=
  Num.convert_two (by decide +kernel) rfl h

/-- Two bytes give a number of 16 bits. -/
theorem two_bytes {w u : ℕ} {a : ℕ} (ha : a < 2 ^ 16) (h : ∀ b < 2, bits w (8 * (2 * u + b)) 8 = bits a (8 * b) 8) : bits w (16 * u) 16 = a := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide)
  simp only [bits] at *
  have e1 : w / 2 ^ (8 * (2 * u + 1)) = w / 2 ^ (16 * u) / 256 := by rw [Nat.div_div_eq_div_mul, ← show 2 ^ 8 = 256 by rfl, ← pow_add]; congr 2; omega
  have e0 : 8 * (2 * u + 0) = 16 * u := by omega
  rw [e1] at h1; rw [e0] at h0
  norm_num at h0 h1 ha ⊢
  omega
theorem byte_of {w u b : ℕ} (hb : b < 2) : bits (bits w (16 * u) 16) (8 * b) 8 = bits w (8 * (2 * u + b)) 8 := by
  simp only [bits]
  have e1 : w / 2 ^ (8 * (2 * u + 1)) = w / 2 ^ (16 * u) / 256 := by rw [Nat.div_div_eq_div_mul, ← show 2 ^ 8 = 256 by rfl, ← pow_add]; congr 2; omega
  have e0 : 8 * (2 * u + 0) = 16 * u := by omega
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  · rw [e0]; norm_num
  · rw [e1]; norm_num; omega
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.plus_comm
#print axioms Lachesis.MegaMoe.narrow_two
