import Kernels.SparseAttention.Setup
import Proofs.Kit.Flow.Arith

/-! # The row length, wide indices and the three-stage clock -/

namespace Lachesis.SparseAttention
open Front Flow

theorem signed32 {x : Nat} (hx : x < 2^31) : toInt 32 x = (x : Int) := by
  unfold toInt
  rw [Nat.mod_eq_of_lt (by omega : x < 2^32),ite_eq_left hx]

theorem wide32 {x y : Nat} (hx : x < 2^31) (hy : y < 2^31) :
    AluOp.apply (.mulWide 32 true) [x,y] = x*y := by
  change ofInt 64 (toInt 32 x * toInt 32 y) = _
  rw [signed32 hx,signed32 hy,← Nat.cast_mul]
  exact ofInt_nat ((Nat.mul_lt_mul_of_lt_of_lt hx hy).trans (by decide))

variable {k : KLaunch} {d : KDecoded} {r i : Nat}
namespace Setup
variable (h : Setup k d)
include h

theorem len_offset (hr : r < rows k) : AluOp.apply (.mulWide 32 true) [r,4] = 4*r := by
  rw [wide32 (by have := h.rows_lt; omega) (by decide),Nat.mul_comm]

theorem ids_offset (hr : r < rows k) : AluOp.apply (.mulWide 32 true) [2048,r] = 2048*r :=
  wide32 (by decide) (by have := h.rows_lt; omega)

theorem add63 (hr : r < rows k) :
    AluOp.apply (.add 32) [count k r,63] = count k r+63 := by
  rw [a_add, Nat.mod_eq_of_lt (by have := h.host.bounded _ hr; omega)]

theorem len_sign (hr : r < rows k) :
    AluOp.apply (.shr 32 true) [count k r+63,31] = 0 := by
  have := h.host.bounded _ hr
  change ofInt 32 (toInt 32 (count k r + 63) / 2147483648) = 0
  rw [signed32 (by omega), show ((count k r + 63 : Nat) : Int) / 2147483648 = 0 by omega]
  rfl

theorem len_add (hr : r < rows k) :
    AluOp.apply (.add 32) [count k r+63,0] = count k r+63 := by
  rw [a_add,Nat.mod_eq_of_lt (by have := h.host.bounded _ hr; omega)]

theorem len_shr (hr : r < rows k) :
    AluOp.apply (.shr 32 true) [count k r+63,6] = (count k r+63)/64 := by
  have := h.host.bounded _ hr
  change ofInt 32 (toInt 32 (count k r + 63) / 64) = _
  rw [signed32 (by omega)]
  exact ofInt_nat (x := (count k r+63)/64) (by omega)

theorem len_max (hr : r < rows k) :
    AluOp.apply (.max 32 true) [(count k r+63)/64,2] = tiles k r := by
  have := h.host.bounded _ hr
  have lt : (count k r + 63)/64 < 2^31 := by omega
  simp only [AluOp.apply, Cmp.on, Cmp.test, signed32 lt, signed32 (x := 2) (by decide),
    ↓reduceIte,decide_eq_true_eq,tiles]
  split <;> omega

end Setup

/-- PCs 2927–2928 and the corresponding stages in the other roles. -/
theorem div3 (hi : i < 2^32) :
    AluOp.apply (.shr 32 false) [AluOp.apply (.mulHi 32 false) [i,2863311531],1] = i/3 := by
  rw [a_shr_div (P := 2) rfl]
  change ofInt 32 (((i%2^32 * 2863311531 : Nat) : Int)/4294967296) % 2^32 / 2 = _
  rw [Nat.mod_eq_of_lt hi]
  have h : i*2863311531/4294967296 < 2^32 := by omega
  change ofInt 32 ((i*2863311531/4294967296 : Nat) : Int) % 2^32 / 2 = _
  rw [ofInt_nat h,Nat.mod_eq_of_lt h]; omega

theorem mod3 (hi : i < 2^32) :
    AluOp.apply (.sub 32) [i,AluOp.apply (.mulLo 32) [i/3,3]] = i%3 := by
  rw [a_mul,Nat.mod_eq_of_lt (by omega),a_sub_nat (by omega) hi]; omega

theorem previous (_hi : i < 2^32) :
    AluOp.apply (.and 32) [AluOp.apply (.not 32) [i],1] = 1-i%2 := by
  rw [a_low (y := 1) (k := 1) rfl (by decide),a_not]
  omega

end Lachesis.SparseAttention
