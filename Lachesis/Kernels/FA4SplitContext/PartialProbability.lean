import Kernels.FA4SplitContext.PartialTransport
import Kernels.FA4Causal.CloseSum

/-! # From the scale, offset and masked score to a transported probability -/

namespace Lachesis.FA4SplitContext.Partial
set_option maxRecDepth 4096
open FA4Causal (G Half Weighs Score value value_zero Shifted negInf)
open FA4Causal.Near (Transport)
open Lachesis.Float (bf16 f32)
local notation "v[" x "]" => value f32 x
local notation "b[" x "]" => value bf16 x
variable {s c x p h r : Nat} {κ R t w u ρ : ℝ}

structure Probability (κ R w : ℝ) (p h : Nat) : Prop where
  finite : (f32.ex false p).fin
  nonneg : 0 ≤ v[p]
  bounded : v[p] ≤ 257
  rounded : Half p h
  transported : ∀ u ρ, |u| ≤ κ → Transport (u-R) ρ →
    let T := w/(2:ℝ)^u
    |ρ*v[p]-T| ≤ (8+93*κ)/2^24*T + 1/2^105

theorem Probability.half (q : Probability κ R w p h) :
    Numerics.Operand bf16 h ∧ 0 ≤ b[h] ∧ |b[h]-v[p]| ≤ max (|v[p]|/2^8) (1/2^134) := by
  obtain ⟨fin,err,pos,_⟩ := q.rounded.error q.finite
    (by rw [abs_of_nonneg q.nonneg]; exact q.bounded.trans (by norm_num))
  refine ⟨⟨fin,?_⟩,pos q.nonneg,err⟩
  have dev := err.trans (max_le_add_of_nonneg (by positivity) (by positivity))
  change |b[h]| ≤ 2^16
  linarith only [dev,abs_sub_abs_le_abs_sub b[h] v[p],q.bounded,abs_of_nonneg q.nonneg]

theorem Probability.converted (q : Probability κ R w p h)
    (hk : 0 ≤ κ) (hw : 0 ≤ w) (hu : |u| ≤ κ) (ht : Transport (u-R) ρ) :
    let T := w/(2:ℝ)^u
    |ρ*b[h]-T| ≤ (65536+10+94*κ)/2^24*T + 1/2^104 :=
  transported_half ht hk (by positivity) q.nonneg (q.transported _ _ hu ht) q.half.2.2

theorem masked (pos : (f32.ex false s).pos) (fc : (f32.ex false c).fin)
    (step : Weighs s c negInf p h) : Probability κ R 0 p h := by
  obtain rfl := step.hidden pos fc
  exact ⟨rfl,value_zero.ge,by rw [value_zero]; norm_num,step.choose_spec.2.2,
    by intro _ _ _ _; simp [value_zero]⟩

/-- Split the 120-unit QK error at the 80-unit mark. This reuses
Weighs.error including the non-overflow bound unchanged. -/
theorem probability (pos : (f32.ex false s).pos) (hk : 0 ≤ κ) (hu : κ ≤ 1024)
    (old : Score s κ r) (offset : Shifted s r c) (score : Score s κ x)
    (estimate : |v[s]*v[x]-t| ≤ 120/2^24*κ)
    (gap : v[s]*v[x]-v[s]*v[r] ≤ 8.0001)
    (step : Weighs s c x p h) : Probability κ (v[s]*v[r]) ((2:ℝ)^t) p h := by
  let a := (2*t+v[s]*v[x])/3
  have lim : κ ≤ 2^10 := hu.trans (by norm_num)
  have split : |v[s]*v[x]-a| ≤ 80/2^24*κ := by
    unfold a
    exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp estimate).1,(abs_le.mp estimate).2])
  obtain ⟨fin,non,bd,y,hy,err,approx⟩ := step.error pos hk lim old.scaled
    (offset.error pos old.fin old.scaled lim) score split gap
  refine ⟨fin,non,bd,step.choose_spec.2.2,?_⟩
  intro u ρ high ht
  have dist : u-v[s]*v[r] ≤ 2*κ := by linarith only [(abs_le.mp high).2,(abs_le.mp old.scaled).1]
  have localErr : |y-(t-v[s]*v[r])| ≤ (123*κ+1)/2^24 := by
    unfold a at err
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp err).1,(abs_le.mp err).2,
      (abs_le.mp estimate).1,(abs_le.mp estimate).2]
  have dev := transport ht hk hu dist hy localErr approx
  rw [show t-v[s]*v[r]-(u-v[s]*v[r]) = t-u by ring,Real.rpow_sub (by norm_num : (0:ℝ)<2)] at dev
  exact dev

end Lachesis.FA4SplitContext.Partial
