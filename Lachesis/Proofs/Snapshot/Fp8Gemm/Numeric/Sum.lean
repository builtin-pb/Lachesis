import Proofs.Snapshot.Fp8Gemm.Numeric.Scaled
import Proofs.Kit.Value.ChainError

/-! # The running sum's error

One element of a tile's product is a chain of dot products of 32 terms, each aligned to the largest exponent in it, cut
to 25 bits and rounded toward zero to single precision (D15). Its error is at most `36·2⁻²⁵` of the terms' total size
for each link. A subnormal operand counts as the smallest normal, since that is where the alignment places it. -/
namespace Lachesis.Gemm.Numeric
open Lachesis.Float Lachesis.Numerics
open Finset (range)

/-- An operand's size: its magnitude, or for a subnormal its format's smallest normal; nothing for a zero. -/
noncomputable def size (f : Fmt) (w : Nat) : ℝ := if val f w = 0 then 0 else Numerics.place f (val f w)

theorem size_nonneg (f : Fmt) (w : Nat) : 0 ≤ size f w := by
  unfold size Numerics.place; split
  · exact le_rfl
  · positivity

theorem abs_le_size (f : Fmt) (w : Nat) : |val f w| ≤ size f w := by
  unfold size Numerics.place; split
  next h => rw [h,abs_zero]
  next h => exact le_max_left ..

/-- The tensor cores' dot product of 32 one-byte elements, added to a single. -/
def link : (a b : {xs : List Nat // xs.length = 32}) → Nat → Option Nat :=
  dot ⟨.tc,e4m3,e4m3,f32,32,Env.b300,none,false⟩ blackwell [] []

/-- A finite E4M3 number is small. -/
theorem operand {w : Nat} (fin : (e4m3.ex false w).fin = true) : Operand e4m3 w := by
  obtain ⟨t,h⟩ := Fmt.decode_fin fin
  refine ⟨fin,?_⟩
  rw [(Fmt.abs_decode h).2]
  let v := e4m3.model w
  have hf : v.fracField < 2^3 := v.fracField_lt_pow2
  have he : v.expField < 2^4 := v.expField_lt_pow2
  rw [Fmt.decode] at h
  dsimp only at h
  split at h
  · contradiction
  obtain rfl := Option.some.inj h
  have sig : ((if v.signBit then -((if v.expField == 0 then 0 else 2^3) + (v.fracField : ℤ))
      else (if v.expField == 0 then 0 else 2^3) + (v.fracField : ℤ)).natAbs : ℝ) ≤ 2^4 := by
    norm_cast; split_ifs <;> omega
  refine (mul_le_mul sig (show (2 : ℝ) ^ ((max v.expField 1 : Nat) - (7 : ℤ) - 3) ≤
    2 ^ (5 : ℤ) from zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)).trans ?_
  norm_num

/-- **The chain's result is finite, no larger than its terms' size, and within the stated error of the exact sum.** Only
the links that hold terms count: one of zeros alone leaves the sum as it is. -/
theorem chained {A B : Nat → Nat} {K j q : Nat} (long : K ≤ 32*j) (few : j ≤ 2^85) (le : j ≤ q) (past : ∀ i, K ≤ i → A i = 0 ∧ B i = 0)
    (fa : ∀ i < K, (e4m3.ex false (A i)).fin = true) (fb : ∀ i < K, (e4m3.ex false (B i)).fin = true) :
    ∃ w, chain link A B 0 q = some w ∧ (f32.ex false w).fin = true ∧
      |val f32 w| ≤ ∑ k ∈ range K, size e4m3 (A k) * size e4m3 (B k) ∧
      |val f32 w - ∑ k ∈ range K, val e4m3 (A k) * val e4m3 (B k)| ≤
        36*j/2^25 * ∑ k ∈ range K, size e4m3 (A k) * size e4m3 (B k) := by
  have zero : (e4m3.ex false 0).fin = true ∧ val e4m3 0 = 0 := by
    unfold val
    rw [show e4m3.ex false 0 = .num false 0 1 (-9) from rfl]
    simp [Ex.fin,Ex.toRat]
  have none : size e4m3 0 = 0 := by simp [size,zero.2]
  have fin {C : Nat → Nat} (f : ∀ i < K, (e4m3.ex false (C i)).fin = true) (z : ∀ i, K ≤ i → C i = 0) (i : Nat) : Operand e4m3 (C i) := by
    rcases Nat.lt_or_ge i K with a|a
    · exact operand (f i a)
    rw [z i a]; exact operand zero.1
  have cut (g : Nat → ℝ) (z : ∀ i, K ≤ i → g i = 0) : ∑ i ∈ range (32*j), g i = ∑ i ∈ range K, g i :=
    (Finset.sum_subset (Finset.range_mono long) fun i _ no => z i (by simpa using no)).symm
  let S := ∑ k ∈ range K, size e4m3 (A k) * size e4m3 (B k)
  have whole : ∑ i ∈ range (32*j), size e4m3 (A i) * size e4m3 (B i) = S := cut _ fun i h => by rw [(past i h).1,none,zero_mul]
  have exact_ : ∑ i ∈ range (32*j), val e4m3 (A i) * val e4m3 (B i) = ∑ k ∈ range K, val e4m3 (A k) * val e4m3 (B k) :=
    cut _ fun i h => by rw [(past i h).1,zero.2,zero_mul]
  have total : |((f32.ex false 0).toRat : ℝ)| + ∑ i ∈ range (32*j), |val e4m3 (A i) * val e4m3 (B i)| ≤ S := by
    rw [dot_zero.2,abs_zero,zero_add,← whole]
    exact Finset.sum_le_sum fun i _ => by
      rw [abs_mul]; exact mul_le_mul (abs_le_size ..) (abs_le_size ..) (abs_nonneg _) (size_nonneg ..)
  obtain ⟨w,step,fin',top,big,err⟩ := chain_error (f := e4m3) (k := 32) (a := A) (b := B) (c := 0) (j := j) (S := S) (R := 0) (U := fun _ => 0)
    (by decide) (.inl (by decide)) (fun i _ => fin fa (fun i h => (past i h).1) i) (fun i _ => fin fb (fun i h => (past i h).2) i)
    ⟨dot_zero.1,by rw [dot_zero.2,abs_zero]; positivity⟩ few total le_rfl (fun _ _ => le_rfl) (fun i hi na nb => by
      have one := Finset.single_le_sum (f := fun i => size e4m3 (A i) * size e4m3 (B i))
        (fun i _ => mul_nonneg (size_nonneg ..) (size_nonneg ..)) (Finset.mem_range.mpr hi)
      rw [whole] at one
      simpa [size,val,na,nb] using one)
  have top : |val f32 w| ≤ 2^126 := top.trans (by
    have : (j:ℝ) ≤ 2^85 := by exact_mod_cast few
    push_cast; linarith)
  have here : |val f32 w - ∑ k ∈ range K, val e4m3 (A k) * val e4m3 (B k)| ≤ 36*j/2^25 * S := by
    rw [dot_zero.2,zero_add] at err
    change |val f32 w - ∑ i ∈ range (32*j), val e4m3 (A i) * val e4m3 (B i)| ≤ _ at err
    rw [exact_] at err
    refine err.trans_eq ?_
    simp only [Finset.sum_const_zero,mul_zero,add_zero]
    norm_num
  suffices ∃ w', chain link A B 0 q = some w' ∧ (f32.ex false w').fin = true ∧ val f32 w' = val f32 w by
    obtain ⟨w',step',fin',same⟩ := this
    exact ⟨w',step',fin',by rw [same]; exact big.trans total,by rw [same]; exact here⟩
  induction q,le using Nat.le_induction with
  | base => exact ⟨w,step,fin',rfl⟩
  | succ q hq ih =>
    obtain ⟨w',step',fin',same⟩ := ih
    have idle {C : Nat → Nat} (z : ∀ i, K ≤ i → C i = 0) : ∀ x ∈ (List.range 32).map (fun i => C (32*q+i)), x = 0 := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact z _ (by omega)
    have opd {C : Nat → Nat} (z : ∀ i, K ≤ i → C i = 0) : ∀ x ∈ (List.range 32).map (fun i => C (32*q+i)), Operand e4m3 x :=
      fun x hx => by rw [idle z x hx]; exact operand zero.1
    obtain ⟨d,go,fd,_,_,still,_⟩ := dot_error (f := e4m3) (k := 32) (c := w') (a := ⟨_,operand_length (elem := fun i => A (32*q+i))⟩)
      (b := ⟨_,operand_length (elem := fun i => B (32*q+i))⟩) (by decide) (opd fun i h => (past i h).1) (opd fun i h => (past i h).2)
      ⟨fin',by change |val f32 w'| ≤ _; rw [same]; exact top⟩
    refine ⟨d,by rw [chain,step',Option.bind_some]; exact go,fd,(still fun y hy => ?_).trans same⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    rw [idle (fun i h => (past i h).1) _ (List.of_mem_zip hp).1]
    exact mul_eq_zero_of_left zero.2 _

end Lachesis.Gemm.Numeric
