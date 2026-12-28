import Kernels.FA4SplitContext.PartialAccounting
import Kernels.FA4SplitContext.PartialSum
import Kernels.FA4SplitContext.PartialProbability
import Kernels.FA4SplitContext.Products

/-! # Cost of one update of the two accumulated words -/

namespace Lachesis.FA4SplitContext.Partial
set_option maxRecDepth 4096
open Finset
open FA4Causal (value SumEstimate)
open Lachesis.Float (bf16 f32)
local notation "v[" x "]" => value f32 x
local notation "b[" x "]" => value bf16 x
variable {B z κ M D A O R l n d a o P H N ρ α : ℝ} {s y C : Nat}
  {p h v : Nat → Nat} {w : Nat → ℝ}

structure Update (M l n P H N : ℝ) (s y : Nat) : Prop where
  sum : (f32.ex false s).fin
  out : (f32.ex false y).fin
  mass : |v[s]-(l+P)| ≤ 13/2^24*(l+P) + 1/2^80
  deviation : |v[y]-(n+N)| ≤ 42/2^24*(|n|+H) + 2.1/2^24*M

theorem update {init : Option Nat}
    (hm : 1/2^104 ≤ M) (hM : M ≤ 2^15)
    (prob : ∀ i < 64, Probability κ R (w i) (p i) (h i))
    (values : ∀ i < 64, (bf16.ex false (v i)).fin ∧ |b[v i]| ≤ M)
    (sum : Summed init p s)
    (old : (init = none → l = 0) ∧ ∀ a, init = some a → SumEstimate False 1 1 l a)
    (pv : Products 4 h v C y)
    (acc : (f32.ex false C).fin ∧ |v[C]| ≤ 2^125 ∧
      |v[C]-n| ≤ |n|/2^24 + 0.001/2^24*M) :
    Update M l n (∑ i ∈ range 64, v[p i]) (∑ i ∈ range 64, b[h i] * |b[v i]|)
      (∑ i ∈ range 64, b[h i] * b[v i]) s y := by
  obtain ⟨fs,mass⟩ := sum.error old (fun i hi =>
    ⟨(prob i hi).finite,(prob i hi).nonneg,(prob i hi).bounded.trans (by norm_num)⟩)
  obtain ⟨fy,_,err⟩ := pv.pv hm (fun i hi => (prob i hi).half.1)
    (fun i hi => ⟨(values i hi).1,(values i hi).2.trans (hM.trans (by norm_num))⟩)
    ⟨acc.1,acc.2.1⟩ (fun i hi => (prob i hi).half.2.1) (fun i hi _ => (values i hi).2)
  have pos : 0 ≤ ∑ i ∈ range 64, b[h i] * |b[v i]| :=
    sum_nonneg fun i hi => mul_nonneg (prob i (mem_range.mp hi)).half.2.1 (abs_nonneg _)
  refine ⟨fs,fy,mass,(abs_sub_le _ (v[C]+∑ i ∈ range 64, b[h i]*b[v i]) _).trans ?_⟩
  rw [add_sub_add_right_eq_sub]
  linarith only [err,acc.2.2,abs_sub_abs_le_abs_sub v[C] n,abs_nonneg n,pos,hm]

theorem Update.accumulate (sz : Size B κ M) (hz : 0 ≤ z) (hu : z+1 ≤ B)
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (prev : Acc z κ M D A O (ρ*α*l) (ρ*α*n))
    (cur : Block κ M d a o (ρ*P) (ρ*H) (ρ*N))
    (step : Update M (α*l) (α*n) P H N s y) :
    Acc (z+1) κ M (D+d) (A+a) (O+o) (ρ*v[s]) (ρ*v[y]) := by
  apply Acc.step sz hz hu prev cur
  · have est := mul_le_mul_of_nonneg_left step.mass (abs_nonneg ρ)
    rw [←abs_mul,abs_of_nonneg lo,mul_sub,mul_add] at est
    rw [mul_assoc ρ α l]
    linarith only [est,hi]
  have est := mul_le_mul_of_nonneg_left step.deviation (abs_nonneg ρ)
  rw [←abs_mul,abs_of_nonneg lo,mul_sub,mul_add] at est
  rw [mul_assoc ρ α n,abs_mul,abs_of_nonneg lo]
  linarith only [est,mul_le_mul_of_nonneg_right hi (show 0 ≤ M by linarith only [sz.floor])]

end Lachesis.FA4SplitContext.Partial
