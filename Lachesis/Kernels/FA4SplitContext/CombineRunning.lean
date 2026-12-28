import Kernels.FA4SplitContext.CombineProduct
import Kernels.FA4SplitContext.CombineScalar

/-! # A running absolute-error budget for the multiply/add loop -/

namespace Lachesis.FA4SplitContext.Combine
set_option maxRecDepth 4096
open Finset Flow
open FA4Causal (G value value_zero)
open Lachesis.Float (f32)
local notation "v[" x "]" => value f32 x
variable {x y w a b k j d u v e : Nat} {κ M q X A : ℝ} {L : Type} {B : Inputs L}

structure Estimate (κ M X A : ℝ) (k x : Nat) : Prop where
  finite : (f32.ex false x).fin
  signed : |X| ≤ A
  bound : A ≤ 2*k*M
  error : |v[x]-X| ≤ (6.6*κ+132+2*k)/2^24*A + k/2^39*M

theorem Estimate.magnitude (h : Estimate κ M X A k a) (hu : κ ≤ 1024) (hk : k ≤ 9)
    (hm : 1/2^104 ≤ M) : |v[a]| ≤ 1.001*A + 9/2^39*M := by
  have n : (k:ℝ) ≤ 9 := by exact_mod_cast hk
  have a0 := (abs_nonneg _).trans h.signed
  have m0 : 0 ≤ M := by linarith only [hm]
  linarith only [h.signed,h.error,a0,abs_sub_abs_le_abs_sub v[a] X,
    mul_le_mul_of_nonneg_right n m0,mul_le_mul_of_nonneg_right hu a0,
    mul_le_mul_of_nonneg_right n a0]

theorem Estimate.small (h : Estimate κ M X A k a) (hu : κ ≤ 1024) (hk : k ≤ 9)
    (hm : 1/2^104 ≤ M) (hM : M ≤ 2^15) : |v[a]| ≤ 2^40 := by
  have n : (k:ℝ) ≤ 9 := by exact_mod_cast hk
  have m0 : 0 ≤ M := by linarith only [hm]
  linarith only [h.magnitude hu hk hm,h.bound,mul_le_mul_of_nonneg_right n m0,hM]

set_option maxHeartbeats 500000 in
theorem Estimate.step (h : Estimate κ M X A k a) (hu : κ ≤ 1024) (hk : k ≤ 9)
    (hm : 1/2^104 ≤ M) (hM : M ≤ 2^15)
    (norm : Normal κ q w) (fx : (f32.ex false x).fin) (hx : |v[x]| ≤ 2*M)
    (inst : (∃ p, G .mul [w,x] p ∧ G .add [a,p] b) ∨ skipPair w ≠ 0 ∧ b = a) :
    Estimate κ M (X+q*v[x]) (A+q*|v[x]|) (k+1) b := by
  obtain ⟨fin,Y,prod,add⟩ := norm.update hu hm hM hx fx h.finite (h.small hu hk hm hM) inst
  have eq : |q*v[x]| = q*|v[x]| := by rw [abs_mul,abs_of_nonneg norm.range.1]
  have a0 := (abs_nonneg _).trans h.signed
  have d0 := mul_nonneg norm.range.1 (abs_nonneg v[x])
  refine ⟨fin,(abs_add_le _ _).trans (add_le_add h.signed eq.le),?_,?_⟩
  · push_cast
    linarith only [h.bound,mul_le_mul_of_nonneg_right norm.range.2 (abs_nonneg v[x]),hx]
  have part : |Y| ≤ 1.001*(q*|v[x]|) + M/2^43 := by
    linarith only [prod,abs_sub_abs_le_abs_sub Y (q*v[x]),eq,mul_le_mul_of_nonneg_right hu d0,d0]
  have rnd : |v[b]-(v[a]+Y)| ≤ 2/2^24*(A+q*|v[x]|) + M/2^43 := by
    refine add.trans (max_le ?_ ?_)
    · linarith only [abs_add_le v[a] Y,h.magnitude hu hk hm,part,a0,d0,hm]
    linarith only [a0,d0,hm]
  refine (abs_sub_le _ (v[a]+Y) _).trans ?_
  rw [add_sub_add_comm]
  push_cast
  have non := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) d0
  linarith only [rnd,abs_add_le (v[a]-X) (Y-q*v[x]),h.error,prod,hm,non]

theorem accumulation {Q : Nat → ℝ}
    (hu : κ ≤ 1024) (hd : d ≤ 9) (hm : 1/2^104 ≤ M) (hM : M ≤ 2^15)
    (each : ∀ i < d, B.weight i < 2^32 ∧ Normal κ (Q i) (B.weight i) ∧
      (f32.ex false (channel (B.lo i) (B.hi i) e)).fin ∧
      |v[channel (B.lo i) (B.hi i) e]| ≤ 2*M)
    (p : Accum B k u v) (hk : k ≤ d) :
    Estimate κ M (∑ i ∈ range k, Q i * v[channel (B.lo i) (B.hi i) e])
      (∑ i ∈ range k, Q i * |v[channel (B.lo i) (B.hi i) e]|) k (channel u v e) := by
  induction k generalizing u v with
  | zero =>
    obtain ⟨rfl,rfl⟩ := p
    have eq : channel 0 0 e = 0 := by simp [channel,bits]
    rw [eq]
    exact ⟨rfl,by simp,by simp,by simp [value_zero]⟩
  | succ k ih =>
    obtain ⟨hw,norm,fx,hx⟩ := each k hk
    rw [sum_range_succ,sum_range_succ]
    by_cases go : skipPair (B.weight k) = 0
    · obtain ⟨l,r,t,prev,mul,add⟩ := p.step hw go e
      exact (ih prev (by omega)).step hu (by omega) hm hM norm fx hx (.inl ⟨t,mul,add⟩)
    rw [Accum,if_neg go] at p
    exact (ih p (by omega)).step hu (by omega) hm hM norm fx hx (.inr ⟨go,rfl⟩)

end Lachesis.FA4SplitContext.Combine
