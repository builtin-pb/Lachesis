import Kernels.FA4SplitContext.Products
import Kernels.FA4SplitContext.Tile
import Kernels.FA4SplitContext.Spec
import Kernels.FA4Causal.Close

/-! # One 192-column query-key score, for a single moderate row -/

namespace Lachesis.FA4SplitContext
open Front
open FA4Causal (charge value Score abs_le_charge greatest_le value_zero)
open Lachesis.Float (bf16 f32)
open Finset (range)

variable {c : Call} {p f a : Launched} {b i h j w : Nat}

theorem Host.scale (H : Host c p f a) : f.ℓ.arg 12 = 0x3e47c895 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,s,_⟩ := H.forwardArgs
  exact s

theorem Host.scale_pos (H : Host c p f a) : (f32.ex false (f.ℓ.arg 12)).pos = true := by
  rw [H.scale]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem Host.score (H : Host c p f a) (hm : Moderate c f.ℓ b i h) (hj : j < c.nk b)
    (hw : Products 12 (input c f.ℓ .q (c.q b + i) h) (input c f.ℓ .k (c.k b + j) h) 0 w) :
    Score (f.ℓ.arg 12) (size c f.ℓ b i h) w ∧
    |value f32 (f.ℓ.arg 12) * value f32 w -
      value f32 (f.ℓ.arg 12) * ∑ d ∈ range 192,
        number c f.ℓ .q (c.q b+i) h d * number c f.ℓ .k (c.k b+j) h d| ≤
      120 / 2 ^ 24 * size c f.ℓ b i h := by
  let Q := number c f.ℓ .q (c.q b+i) h
  let K := number c f.ℓ .k (c.k b+j) h
  have oq (d) (hd : d < 192) : Numerics.Operand bf16 (input c f.ℓ .q (c.q b+i) h d) := by
    obtain ⟨h1,h2⟩ := hm .q (by simp) 0 (by simp) d hd
    exact ⟨h1,h2⟩
  have ok (d) (hd : d < 192) : Numerics.Operand bf16 (input c f.ℓ .k (c.k b+j) h d) := by
    obtain ⟨h1,h2⟩ := hm .k (by simp) j hj d hd
    exact ⟨h1,h2⟩
  have hκ : value f32 (f.ℓ.arg 12) * max (1 / 2^126)
      (∑ d ∈ range 192, charge (Q d) * charge (K d)) ≤ size c f.ℓ b i h := by
    unfold size
    refine le_trans ?_ (greatest_le hj)
    exact le_rfl
  have c0 (x : ℝ) : 0 ≤ charge x := (abs_nonneg _).trans (abs_le_charge x)
  have s3 : ∑ f ∈ range 192, |Q f * K f| ≤ ∑ f ∈ range 192, charge (Q f) * charge (K f) := Finset.sum_le_sum fun f _ => by
    rw [abs_mul]; exact mul_le_mul (abs_le_charge _) (abs_le_charge _) (abs_nonneg _) (c0 _)
  have s4 : ∑ f ∈ range 192, |Q f * K f| ≤ 2 ^ 60 := by
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ 32) fun f hf => ?_).trans (by rw [Finset.card_range, nsmul_eq_mul]; norm_num)
    rw [abs_mul]
    exact (mul_le_mul (oq f (Finset.mem_range.1 hf)).bound (ok f (Finset.mem_range.1 hf)).bound (abs_nonneg _) (by positivity)).trans (by norm_num)
  have z0 : |value f32 0| = 0 := by rw [value_zero, abs_zero]
  set S := max (1 / 2 ^ 126) (∑ f ∈ range 192, charge (Q f) * charge (K f)) with hS
  have hSl : ∑ f ∈ range 192, charge (Q f) * charge (K f) ≤ S := le_max_right ..
  obtain ⟨h1, h2, h3, h4⟩ := Products.error (S := S) (R := 0) hw (by decide) (by rw [show ((2 : ℝ) ^ (-126 : ℤ)) = 1 / 2 ^ 126 by norm_num]; exact le_max_left ..) oq ok ⟨rfl, by rw [z0]; positivity⟩
    (by rw [z0, zero_add]; exact s3.trans hSl) le_rfl fun f hf n1 n2 => by
      have := Finset.single_le_sum (f := fun f => charge (Q f) * charge (K f)) (fun _ _ => mul_nonneg (c0 _) (c0 _)) (Finset.mem_range.2 hf)
      have e : ∀ x : ℝ, x ≠ 0 → Numerics.place bf16 x = charge x := fun x hx => by
        unfold Numerics.place charge; rw [ite_eq_right hx, show (2 : ℝ) ^ (1 - (bf16.exponentBias : ℤ)) = 1 / 2 ^ 126 by change (2 : ℝ) ^ (-126 : ℤ) = _; norm_num]
      rw [e _ n1, e _ n2, add_zero]; exact this.trans hSl
  norm_num only [Nat.reduceMul, Nat.cast_ofNat] at h3 h4
  rw [z0, zero_add] at h3
  rw [value_zero, zero_add, add_zero] at h4
  have hs : 0 < value f32 (f.ℓ.arg 12) := (Float.f32_pos H.scale_pos).2
  refine ⟨⟨h2 (by decide), h1, h3.trans s4, ?_⟩, ?_⟩
  · rw [abs_mul, abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (h3.trans (s3.trans hSl)) hs.le).trans hκ
  · change |value f32 (f.ℓ.arg 12) * value f32 w - value f32 (f.ℓ.arg 12) * _| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos hs]
    refine (mul_le_mul_of_nonneg_left h4 hs.le).trans ?_
    rw [mul_left_comm]; linarith only [hκ]

end Lachesis.FA4SplitContext
#print axioms Lachesis.FA4SplitContext.Host.score
