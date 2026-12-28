import Kernels.FA4Backward.Local
import Kernels.FA4Backward.Probability
import Kernels.FA4Backward.Dot

/-! # Error in the two dot products of a score cell -/

namespace Lachesis.Backward
open FA4Causal (value charge Eight)
open Lachesis.Float (bf16 f32)
open Finset (range)
open Partial (abs_charge charge_nonneg place_charge)

local notation "v[" x "]" => value f32 x
local notation "b[" x "]" => value bf16 x

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem eight_bound {x y : Nat → Nat} {w : Nat}
    (hm : Eight y x 0 w)
    (hx : ∀ i < 128, Numerics.Operand bf16 (x i)) (hy : ∀ i < 128, Numerics.Operand bf16 (y i)) :
    let X := fun i => b[x i]
    let Y := fun i => b[y i]
    (f32.ex false w).fin ∧ |v[w]| ≤ ∑ i ∈ range 128, |X i * Y i| ∧
      |v[w] - ∑ i ∈ range 128, X i * Y i| ≤ 80*u*size X Y := by
  intro X Y
  have low : (2:ℝ)^(-126:ℤ) ≤ size X Y := by
    exact le_max_of_le_left (by unfold f; norm_num)
  have z : v[0] = 0 := Float.f32_zero
  have scale : |v[0]| + ∑ i ∈ range 128, |b[y i] * b[x i]| ≤ size X Y := by
    rw [z,abs_zero,zero_add]
    apply le_max_of_le_right
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_comm,abs_mul]
    exact mul_le_mul (abs_charge _) (abs_charge _) (abs_nonneg _) (charge_nonneg _)
  have f0 : (f32.ex false 0).fin := by decide +kernel
  obtain ⟨hw,_,hm,he⟩ := FA4Causal.Near.eight_error (R := 0) hm low hy hx
    ⟨f0, by rw [z]; norm_num⟩ scale le_rfl (fun i hi h₁ h₂ => by
      rw [place_charge _ h₁, place_charge _ h₂, mul_comm, add_zero]
      exact le_max_of_le_right (Finset.single_le_sum
        (f := fun j => charge (X j) * charge (Y j))
        (fun j _ => mul_nonneg (charge_nonneg _) (charge_nonneg _)) (Finset.mem_range.mpr hi)))
  have rev (i) : b[y i] * b[x i] = X i * Y i := mul_comm ..
  simp only [z,abs_zero,zero_add,rev,mul_zero,add_zero] at hm he
  exact ⟨hw,hm,by rw [show 80*u = 80 / 2^24 by unfold u; ring]; exact he⟩

variable {c : Call} {a : Front.KLaunch} {T : Table} {b h i j : Nat}

/-- Score errors are paid for after multiplication by the base-two scale. -/
theorem score_bound {w : Nat}
    (hscore : Eight (input c a .k b (h/8) j) (input c a .q b h i) 0 w)
    (hq : Small c a .q b h i (2^16)) (hk : Small c a .k b (h/8) j (2^16)) :
    let Q := number c a .q b h i
    let K := number c a .k b (h/8) j
    let S := scale₂ * size Q K
    (f32.ex false w).fin ∧ |v[w] * scale₂| ≤ S ∧
      |v[w] * scale₂ - scale₂ * ∑ e ∈ range 128, Q e * K e| ≤ 80*u*S := by
  intro Q K S
  obtain ⟨hf,hb,he⟩ := eight_bound hscore (fun i hi => ⟨(hq i hi).1,(hq i hi).2⟩) (fun i hi => ⟨(hk i hi).1,(hk i hi).2⟩)
  have scale := Probability.scale_pos
  refine ⟨hf,?_,?_⟩
  · rw [abs_mul, abs_of_pos scale, mul_comm]
    apply mul_le_mul_of_nonneg_left _ scale.le
    apply hb.trans
    apply le_max_of_le_right
    exact Finset.sum_le_sum fun k _ => by
      rw [abs_mul]
      exact mul_le_mul (abs_charge _) (abs_charge _) (abs_nonneg _) (charge_nonneg _)
  · rw [mul_comm v[w], ← mul_sub,abs_mul,abs_of_pos scale]
    unfold S
    rw [mul_left_comm (80*u)]
    exact mul_le_mul_of_nonneg_left he scale.le

/-- The derivative includes the difference between the saved output and
the exact forward result. Do not assume the saved output is accurate. -/
theorem tangent_bound {w : Nat} (prep : Prepared c a T b h i)
    (hv : Eight (input c a .v b (h/8) j) (input c a .g b h i) 0 w)
    (g : Small c a .g b h i 8) (o : Small c a .o b h i 8)
    (v' : Small c a .v b (h/8) j 8) :
    let G := number c a .g b h i
    let O := number c a .o b h i
    let V := number c a .v b (h/8) j
    (f32.ex false w).fin ∧ |v[w]| ≤ 8192 ∧
    (f32.ex false (T.dot b h i)).fin ∧ |v[T.dot b h i]| ≤ 8193 ∧
    |v[w] - v[T.dot b h i] - tangent c a b h i j| ≤
      80*u*size G V + 13*u*size G O +
        (∑ e ∈ range 128, |G e| * |O e - output c a b h i e|) + f := by
  intro G O V
  obtain ⟨fd,bd,ed⟩ := prep.dot_error g o
  obtain ⟨fw,bw,ew⟩ := eight_bound hv
    (fun e he => ⟨(g e he).1,(g e he).2.trans (by norm_num)⟩)
    (fun e he => ⟨(v' e he).1,(v' e he).2.trans (by norm_num)⟩)
  refine ⟨fw,bw.trans ?_,fd,bd,?_⟩
  · calc
      _ ≤ ∑ _ ∈ range 128, (64:ℝ) := by
        apply Finset.sum_le_sum
        intro e he
        rw [abs_mul]
        have hi := Finset.mem_range.mp he
        exact (mul_le_mul (g e hi).2 (v' e hi).2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
      _ = _ := by norm_num
  let gv := ∑ e ∈ range 128, G e * V e
  let go := ∑ e ∈ range 128, G e * O e
  have dist : |gv - go - tangent c a b h i j| ≤
      ∑ e ∈ range 128, |G e| * |O e - output c a b h i e| := by
    unfold gv go tangent
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    change |G e*V e - G e*O e - G e*(V e - output c a b h i e)| ≤ _
    rw [show G e*V e - G e*O e - G e*(V e - output c a b h i e) =
      -(G e*(O e - output c a b h i e)) by ring,abs_neg,abs_mul]
  have first : |v[w] - v[T.dot b h i] - (gv-go)| ≤
      80*u*size G V + (13*u*size G O + 1/2^134) := by
    rw [sub_sub_sub_comm]
    exact (abs_sub ..).trans (add_le_add ew ed)
  apply (abs_sub_le _ (gv-go) _).trans
  unfold f
  linarith only [first, dist]

end Lachesis.Backward
