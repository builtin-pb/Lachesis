import Proofs.Snapshot.Fp4Gemm.Ready.Boxes

/-! # Which byte of a tensor a box puts at a place

`number_at` and `factor_at`: which byte of the tensor a box puts at place `j` of the buffer, or none past the tensor's end. -/
namespace Lachesis.Fp4
open Front Static Project Project.Defined Warp Flow

variable {base rows K sh x y z : Nat}

/-- The byte of a matrix that a box from byte `x` of row `y` puts at place `j`: the swizzle moves each 16 bytes within a row. -/
def numberAt (base rows K x y j : Nat) : Option Nat :=
  if y + j / 128 < rows ∧ x + swizzled 8 j % 128 < K / 2 then some (base + K / 2 * (y + j / 128) + (x + swizzled 8 j % 128)) else none

/-- The byte of the factors that a box from chunk `y` of the `z`-th 128 rows puts at place `j`. -/
def factorAt (base rows K y z j : Nat) : Option Nat :=
  if y + j / 512 < tiles K 64 ∧ z < tiles rows 128 then some (base + 512 * (tiles K 64 * z + (y + j / 512)) + j % 512) else none

theorem number_at {j : Nat} (hj : j < 16384) : boxByte (numbers base rows K) 1 8 [((2 * x : Nat) : Int),(y : Int)] j = numberAt base rows K x y j := by
  have line := swizzled_line (w := 8) (x := j) (by decide) (by decide)
  have lt := swizzled_lt (w := 8) (total := 16384) (by decide) (by decide) (by decide) hj
  simp only [boxByte,numbers,taken,digits,List.modifyHead_cons,List.zip_cons_cons,List.zip_nil_right,List.map_cons,List.map_nil,List.all_cons,List.all_nil,
    List.sum_cons,List.sum_nil,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.reduceAdd,Nat.reduceSub,show ((2 * x : Nat) : Int) / ((2 : Nat) : Int) = x by omega]
  refine ite_map (by simp; omega) fun h => ?_
  rw [show ((x : Int) + ((swizzled 8 j % 128 : Nat) : Int)).toNat = x + swizzled 8 j % 128 by omega,
    show ((y : Int) + ((swizzled 8 j / 128 % 128 : Nat) : Int)).toNat = y + j / 128 by omega]
  ring

theorem factor_at {j : Nat} (hj : j < 2048) : boxByte (factors base rows K) 2 1 [0,(y : Int),(z : Int)] j = factorAt base rows K y z j := by
  have same : swizzled 1 j = j := by simp [swizzled,Nat.mod_one]
  simp only [boxByte,same,factors,taken,digits,List.modifyHead_cons,List.zip_cons_cons,List.zip_nil_right,List.map_cons,List.map_nil,List.all_cons,List.all_nil,
    List.sum_cons,List.sum_nil,Nat.div_one,Nat.mod_one,Nat.mul_one,Nat.reduceAdd,Nat.reduceSub,Nat.cast_one,Int.ediv_one]
  refine ite_map (by simp; omega) fun h => ?_
  rw [show ((0 : Int) + ((j / 2 % 256 : Nat) : Int)).toNat = j / 2 % 256 by omega,show ((y : Int) + ((j / 2 / 256 % 4 : Nat) : Int)).toNat = y + j / 512 by omega,
    show ((z : Int) + ((0 : Nat) : Int)).toNat = z by omega,Nat.mul_left_comm z 512,Nat.mul_comm z]
  omega

/-! ## The bytes inside the tensor, in order -/

theorem kept_at (ps : List (Option Nat × Nat)) (n : Nat) : (ps.filterMap (·.1))[n]? = ((ps.filter (·.1.isSome))[n]?).bind (·.1) := by
  induction ps generalizing n with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨_ | a,b⟩ := p
    · simpa using ih n
    · cases n with
      | zero => rfl
      | succ n => simpa using ih n

theorem kept_length (ps : List (Option Nat × Nat)) : (ps.filterMap (·.1)).length = (ps.filter (·.1.isSome)).length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => obtain ⟨_ | a,b⟩ := p <;> simpa using ih

end Lachesis.Fp4
