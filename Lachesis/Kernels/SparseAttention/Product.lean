import Kernels.SparseAttention.ProductStep
import Kernels.SparseAttention.Online

/-! # From the moving centers to the final numerator

The warp owning the column rescales the accumulator when its vote asks
for a move. The two warps supply half the rounded weights each. -/

namespace Lachesis.SparseAttention
open Front
open Lachesis.Float (f32 bf16)
open Finset (range)
local notation "f[" x "]" => value f32 x
local notation "b[" x "]" => value bf16 x
set_option maxRecDepth 4096

private theorem running_step (z : Nat → Nat → ℝ) {s : Nat → ℝ} {t : Nat}
    (hs : 0 < s (t-1)) :
    running z (t+1)*s t = running z t*s (t-1)*(s t/s (t-1)) +
      ∑ j ∈ range 64, z t j*s t := by
  unfold running
  rw [Finset.sum_range_succ, add_mul, ← Finset.sum_mul]
  field_simp

private theorem weighted_step (z v : Nat → Nat → ℝ) {s : Nat → ℝ} {t : Nat}
    (hs : 0 < s (t-1)) :
    running (fun i j => z i j*v i j) (t+1)*s t =
      running (fun i j => z i j*v i j) t*s (t-1)*(s t/s (t-1)) +
      ∑ j ∈ range 64, z t j*s t*v t j := by
  rw [running_step _ hs]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The exact weights may be larger than any floating-point number. The
bound and all finite range arguments use them after translation. -/
theorem Online.numerator {w : Row} {k : KLaunch} {d : KDecoded} {r g h e : Nat} {T m : ℝ}
    {z : Nat → Nat → ℝ} {shift : Nat → ℝ} (a : Online w (SparseAttention.tiles k r) h T z shift)
    (run : Computes k d r g true w) (hh : h < 32) (he : e < 512) (hm : 1/2^100 ≤ m)
    (hv : ∀ t < SparseAttention.tiles k r, ∀ j < 64, let y := operand k d true r t j e
      finiteSmall y ∧ |b[y]| ≤ m) :
    let n := SparseAttention.tiles k r
    let v := fun t j => operand k d true r t j e
    let x := w.acc (n-1) h e
    let Q := running (fun t j => z t j * b[v t j]) n * shift (n-1)
    let U := running (fun t j => z t j * |b[v t j]|) n * shift (n-1)
    (f32.ex false x).fin = true ∧ |f[x]| ≤ 2^40 ∧
    |f[x]-Q| ≤ (0.0043 + T/39000)*U + m/2^12*(running z n * shift (n-1)) := by
  intro n v
  have hhalf (t) (ht : t < n) (j) (hj : j < 64) :
      Half ((w.lane t (j/32) h).power (j%32)) ((w.lane t (j/32) h).rounded (j%32)) := by
    have u := run.1 t ht (j/32) (by omega) h hh
    obtain ⟨_, -, hp⟩ := u.2.2.2.2.2.2.1
    obtain ⟨_, -, -, h'⟩ := hp (j%32) (by omega)
    exact h'
  let acc := fun t => if t = 0 then 0 else w.acc (t-1) h e
  have key : ∀ t ≤ n, Product.Bound (t:ℝ) T m
      (running (fun i j => z i j*b[v i j]) t * shift (t-1))
      (running (fun i j => z i j * |b[v i j]|) t * shift (t-1))
      (running z t * shift (t-1)) (acc t) := by
    intro t
    induction t with
    | zero =>
      intro _
      constructor
      · simpa only [acc, ↓reduceIte] using (show (f32.ex false 0).fin = true from rfl)
      all_goals simp [acc, running, show f[0] = 0 from Float.f32_zero]
    | succ t ih =>
      intro ht
      have htn : t < n := by omega
      have ht' : (t:ℝ) ≤ 32 := by exact_mod_cast htn.le.trans a.tiles.2
      have hs := a.positive (t-1) (by omega)
      have hR := div_pos (a.positive t htn) hs
      obtain ⟨fg, sg, og, eg⟩ := a.factor t htn (e/128%2) (by omega)
      have hR' : shift t / shift (t-1) ≤ 1 := by
        rw [div_le_iff₀ hs, one_mul]
        by_cases h₀ : t = 0
        · subst t; exact le_rfl
        exact (eg (by omega)).1
      have er : running z t * shift (t-1) ≠ 0 →
          |f[(w.lane t (e/128%2) h).factor] - shift t/shift (t-1)| ≤
            (0.0000001*T + 0.000001)*(shift t/shift (t-1)) + 1/2^145 := by
        intro hn
        have hne := left_ne_zero_of_mul hn
        have ht₀ : 0 < t := by
          by_contra! h₀
          simp [running, Nat.eq_zero_of_le_zero h₀] at hne
        exact (eg ht₀).2 hne
      obtain ⟨c, hc, prod⟩ := run.2.1 t htn h hh e he
      have step : G .mul [acc t,(w.lane t (e/128%2) h).factor] c ∨
          c = acc t ∧ (acc t = 0 ∨ (w.lane t (e/128%2) h).factor = one) := by
        unfold acc
        by_cases ht₀ : t = 0
        · rw [ite_eq_left ht₀] at hc ⊢
          exact .inr ⟨hc, .inl rfl⟩
        rw [ite_eq_right ht₀] at hc ⊢
        split at hc
        · exact .inl hc
        · next hn => exact .inr ⟨hc, .inr (og hn)⟩
      have hz (j) (hj : j < 64) : 0 ≤ z t j * shift t ∧ z t j * shift t ≤ 100 :=
        ⟨mul_nonneg (a.weight t htn j hj).1 (a.positive t htn).le, (a.weight t htn j hj).2⟩
      rw [Nat.cast_succ, Nat.succ_sub_one, weighted_step z (fun i j => b[v i j]) hs,
        weighted_step z (fun i j => |b[v i j]|) hs, running_step z hs]
      exact (ih htn.le).advance (Nat.cast_nonneg _) ht' a.size.1 a.size.2 hm
        hR.le hR' fg sg er step hz (a.power t htn) (hhalf t htn) (hv t htn) prod
  have hfin := key n le_rfl
  have hn : (n:ℝ) ≤ 32 := by exact_mod_cast a.tiles.2
  rw [show acc n = w.acc (n-1) h e by
    unfold acc; exact ite_eq_right (by have := a.tiles.1; omega)] at hfin
  have hu := (abs_nonneg _).trans hfin.range
  have hm' : 0 ≤ m := by linarith only [hm]
  have htu := mul_nonneg a.size.1 hu
  refine ⟨hfin.fin, by linarith only [hfin.raw, hn], ?_⟩
  linarith only [hfin.error, hu, hm', htu, mul_le_mul_of_nonneg_right hn hu,
    mul_le_mul_of_nonneg_right hn htu, mul_le_mul_of_nonneg_right hn hm',
    mul_le_mul_of_nonneg_right a.base hm']

end Lachesis.SparseAttention

#print axioms Lachesis.SparseAttention.Online.numerator
