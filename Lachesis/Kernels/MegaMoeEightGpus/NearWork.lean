import Kernels.MegaMoeEightGpus.NearProduct
import Kernels.MegaMoeEightGpus.NearScale

/-! # The bound: an expert's result -/

namespace Lachesis.MegaMoeEightGpus.Near
open Lachesis.Float
open Lachesis.MegaMoeEightGpus.Work (value size scale silu gate)
open Finset (range)

variable {W : Work}

/-! ## The first product, once it is bf16 -/

theorem w₁_le (h q : ℕ) : |W.w₁ h q * W.x q| ≤ W.w₁Size h q * W.xSize q := by
  unfold Work.w₁ Work.x Work.w₁Size Work.xSize
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (scale_pos _), abs_of_pos (scale_pos _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_size _ _) (scale_pos _).le) (mul_le_mul_of_nonneg_right (le_size _ _) (scale_pos _).le) (mul_nonneg (abs_nonneg _) (scale_pos _).le) (mul_nonneg (size_nonneg _ _) (scale_pos _).le)

theorem first_near (ht : Small W.type) (hc : W.Clear) {h : ℕ} (hh : h < 6144) :
    ∃ v, W.firstSum h = some v ∧ (f32.ex false v).fin = true ∧ |value f32 v| ≤ 2 ^ 100 ∧ ∀ γ : ℝ, |γ - value f32 v| ≤ |value f32 v| / 2 ^ 8 + 1 / 2 ^ 134 → |γ - W.sum₁ h| * (1 + 1 / 2 ^ 12) ≤ W.off₁ h := by
  have room := hc.room.1 h hh
  obtain ⟨v, h1, h2, h3, h4⟩ := product_near ht (K := 224) (w := W.first h) (wS := W.firstScale h) (x := W.row) (xS := W.rowScale) (B := ∑ q ∈ range 7168, W.w₁Size h q * W.xSize q) (fun q hq => hc.first h hh q hq) (fun q hq => hc.row q hq) le_rfl room
  refine ⟨v, h1, h2, h3.trans room, fun γ hγ => ?_⟩
  have h4 : |value f32 v - W.sum₁ h| ≤ 224 * (36 / 2 ^ 25 * ((∑ q ∈ range 7168, W.w₁Size h q * W.xSize q) + 1 / 2 ^ 126)) := by exact_mod_cast h4
  have h5 : |W.sum₁ h| ≤ ∑ q ∈ range 7168, W.w₁Size h q * W.xSize q := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => w₁_le h q)
  unfold Work.off₁
  have b0 := (abs_nonneg _).trans h5
  generalize ∑ q ∈ range 7168, W.w₁Size h q * W.xSize q = b at *
  have tri := abs_sub_le γ (value f32 v) (W.sum₁ h)
  have grow := abs_sub_abs_le_abs_sub (value f32 v) (W.sum₁ h)
  norm_num at *; linarith

/-! ## A number between the products -/

/-- What the errors of the two factors and the roundings make together. -/
theorem wide_near {w A B U U' s s' d O₁ O₂ : ℝ} (hB : |B - s'| ≤ (|s'| + 1) / 2 ^ 19) (hs : |s' - s| ≤ 9 / 8 * d) (h1 : d * (1 + 1 / 2 ^ 12) ≤ O₁) (hU : |U' - U| ≤ O₂) (hA : |A - w * (B * U')| ≤ |w| * (|B| * |U'|) / 2 ^ 22 + 1 / 2 ^ 129) :
    |A - w * s * U| ≤ |w| * ((|s| + (9 / 8 * O₁ + (|s| + 1) / 2 ^ 18)) * (|U| + O₂) - |s| * |U|) + 1 / 2 ^ 128 := by
  have s0 := abs_nonneg s
  have d0 : 0 ≤ d := by linarith [abs_nonneg (s' - s)]
  have hs' : |s'| ≤ |s| + 9 / 8 * d := by linarith [abs_sub_abs_le_abs_sub s' s]
  have e1 : |B - s| ≤ (|s| + 9 / 8 * d + 1) / 2 ^ 19 + 9 / 8 * d := by linarith [abs_sub_le B s' s]
  have e2 : |B| ≤ |s| + ((|s| + 9 / 8 * d + 1) / 2 ^ 19 + 9 / 8 * d) := by linarith [abs_sub_abs_le_abs_sub B s]
  have e3 : |U'| ≤ |U| + O₂ := by linarith [abs_sub_abs_le_abs_sub U' U]
  have y0 := (abs_nonneg _).trans e3
  have e4 : |B * U' - s * U| ≤ |B - s| * |U'| + |s| * |U' - U| := by
    rw [← abs_mul, ← abs_mul, show B * U' - s * U = (B - s) * U' + s * (U' - U) by ring]; exact abs_add_le _ _
  have e5 : |B - s| * |U'| ≤ ((|s| + 9 / 8 * d + 1) / 2 ^ 19 + 9 / 8 * d) * (|U| + O₂) := mul_le_mul e1 e3 (abs_nonneg _) (by positivity)
  have e6 : |s| * |U' - U| ≤ |s| * O₂ := mul_le_mul_of_nonneg_left hU s0
  have e7 : |B| * |U'| ≤ (|s| + ((|s| + 9 / 8 * d + 1) / 2 ^ 19 + 9 / 8 * d)) * (|U| + O₂) := mul_le_mul e2 e3 (abs_nonneg _) (by positivity)
  have e8 : ((|s| + 9 / 8 * d + 1) / 2 ^ 19 + 9 / 8 * d) + (|s| + ((|s| + 9 / 8 * d + 1) / 2 ^ 19 + 9 / 8 * d)) / 2 ^ 22 ≤ 9 / 8 * O₁ + (|s| + 1) / 2 ^ 18 := by norm_num at h1 ⊢; linarith
  have e9 := mul_le_mul_of_nonneg_right e8 y0
  have key : |B * U' - s * U| + |B| * |U'| / 2 ^ 22 ≤ (|s| + (9 / 8 * O₁ + (|s| + 1) / 2 ^ 18)) * (|U| + O₂) - |s| * |U| := by
    have : (|s| + (9 / 8 * O₁ + (|s| + 1) / 2 ^ 18)) * (|U| + O₂) - |s| * |U| = |s| * O₂ + (9 / 8 * O₁ + (|s| + 1) / 2 ^ 18) * (|U| + O₂) := by ring
    rw [this]
    have : ((|s| + 9 / 8 * d + 1) / 2 ^ 19 + 9 / 8 * d + (|s| + ((|s| + 9 / 8 * d + 1) / 2 ^ 19 + 9 / 8 * d)) / 2 ^ 22) * (|U| + O₂) = ((|s| + 9 / 8 * d + 1) / 2 ^ 19 + 9 / 8 * d) * (|U| + O₂) + (|s| + ((|s| + 9 / 8 * d + 1) / 2 ^ 19 + 9 / 8 * d)) * (|U| + O₂) / 2 ^ 22 := by ring
    linarith
  have e10 := mul_le_mul_of_nonneg_left key (abs_nonneg w)
  have e11 : |A - w * s * U| ≤ |A - w * (B * U')| + |w| * |B * U' - s * U| := by
    rw [← abs_mul, show A - w * s * U = (A - w * (B * U')) + w * (B * U' - s * U) by ring]; exact abs_add_le _ _
  rw [mul_add] at e10
  have : (1 : ℝ) / 2 ^ 129 ≤ 1 / 2 ^ 128 := by norm_num
  have : |w| * (|B| * |U'|) / 2 ^ 22 = |w| * (|B| * |U'| / 2 ^ 22) := by ring
  linarith

theorem off₁_nonneg (h : ℕ) : 0 ≤ W.off₁ h := by
  unfold Work.off₁
  have : 0 ≤ ∑ q ∈ range 7168, W.w₁Size h q * W.xSize q := Finset.sum_nonneg fun q _ => (abs_nonneg _).trans (w₁_le h q)
  positivity
theorem offWide_nonneg (q : ℕ) : 0 ≤ W.offWide q := by
  unfold Work.offWide
  have h1 := off₁_nonneg (W := W) (gate q)
  have h2 := off₁_nonneg (W := W) (gate q + 8)
  refine mul_nonneg (abs_nonneg _) (sub_nonneg.2 (mul_le_mul (le_add_of_nonneg_right ?_) (le_add_of_nonneg_right h2) (abs_nonneg _) ?_)) <;> unfold Work.offSilu <;> positivity

/-- **One of the numbers between the products**, before it is FP8. -/
theorem mid_near (ht : Small W.type) (hc : W.Clear) {q G V a : ℕ} (hq : q < 3072) (hG : W.firstSum (gate q) = some G) (hV : W.firstSum (gate q + 8) = some V) (h : Activated G V W.weight a) :
    (∃ s c, Word f32 a s c) ∧ |value f32 a| ≤ 2 ^ 28 ∧ |value f32 a - W.mid q| ≤ W.offWide q + 1 / 2 ^ 128 := by
  have g1 : gate q < 6144 ∧ gate q + 8 < 6144 := by unfold gate; omega
  obtain ⟨G', e1, f1, b1, n1⟩ := first_near ht hc g1.1
  obtain ⟨V', e2, f2, b2, n2⟩ := first_near ht hc g1.2
  obtain rfl : G' = G := Option.some.inj (e1.symm.trans hG)
  obtain rfl : V' = V := Option.some.inj (e2.symm.trans hV)
  obtain ⟨γ, υ, B, hγ, hυ, hB, wa, ba, na⟩ := activated h f1 f2 (b1.trans (by norm_num)) (b2.trans (by norm_num)) hc.weight.1 hc.weight.2
  refine ⟨wa, ba, ?_⟩
  have m1 := n1 γ hγ
  have m2 := n2 υ hυ
  have m3 : |υ - W.sum₁ (gate q + 8)| ≤ W.off₁ (gate q + 8) := le_trans (le_mul_of_one_le_right (abs_nonneg _) (by norm_num)) m2
  have m4 : |min γ 10 - W.g q| ≤ |γ - W.sum₁ (gate q)| := by simpa [Work.g] using abs_min_sub_min_le_max γ 10 (W.sum₁ (gate q)) 10
  have m5 : |max (-10) (min υ 10) - W.u q| ≤ W.off₁ (gate q + 8) := by
    have h1 : |min υ 10 - min (W.sum₁ (gate q + 8)) 10| ≤ |υ - W.sum₁ (gate q + 8)| := by simpa using abs_min_sub_min_le_max υ 10 (W.sum₁ (gate q + 8)) 10
    have h2 : |max (-10) (min υ 10) - max (-10) (min (W.sum₁ (gate q + 8)) 10)| ≤ |min υ 10 - min (W.sum₁ (gate q + 8)) 10| := by simpa using abs_max_sub_max_le_max (-10) (min υ 10) (-10) (min (W.sum₁ (gate q + 8)) 10)
    exact (h2.trans h1).trans m3
  have := wide_near hB ((silu_near _ _).trans (mul_le_mul_of_nonneg_left m4 (by norm_num))) m1 m5 na
  have e1 : W.mid q = value f32 W.weight * silu (W.g q) * W.u q := rfl
  have e2 : W.offWide q = |value f32 W.weight| * ((|silu (W.g q)| + (9 / 8 * W.off₁ (gate q) + (|silu (W.g q)| + 1) / 2 ^ 18)) * (|W.u q| + W.off₁ (gate q + 8)) - |silu (W.g q)| * |W.u q|) := rfl
  rw [e1, e2]
  exact this

/-! ## The second product, and the expert's result -/

theorem most_eq {c i : ℕ} (hi : i < 32) : W.most (32 * c + i) = W.most (32 * c) := by
  unfold Work.most; rw [show (32 * c + i) / 32 = 32 * c / 32 by omega]
theorem le_most {c i : ℕ} (hi : i < 32) : |W.mid (32 * c + i)| + W.offWide (32 * c + i) ≤ W.most (32 * c) := by
  unfold Work.most
  rw [show 32 * c / 32 * 32 = 32 * c by omega]
  exact Finset.le_sup' (fun i => |W.mid (32 * c + i)| + W.offWide (32 * c + i)) (Finset.mem_range.2 hi)

/-- What an expert's number is for the sum of them: finite, not too large, and near once it is bf16. -/
def Fine (r e : ℝ) (v : ℕ) : Prop := (f32.ex false v).fin = true ∧ |value f32 v| ≤ 2 ^ 100 ∧ ∀ y, Narrow v y → ∃ s c, Word bf16 y s c ∧ |value bf16 y - r| ≤ e

theorem gives_near (ht : Small W.type) (hc : W.Clear) {out : ℕ → Option ℕ} (hg : W.Gives out) {h : ℕ} (hh : h < 7168) : ∃ v, out h = some v ∧ Fine (W.result h) (W.offResult h) v := by
  obtain ⟨mid, h1, h2⟩ := hg
  have F := fun h' (hh' : h' < 6144) => first_near ht hc hh'
  have all : ∀ h' < 6144, (W.firstSum h').isSome := fun h' hh' => by obtain ⟨v, e, -⟩ := F h' hh'; rw [e]; rfl
  have get : ∀ h' < 6144, W.firstSum h' = some ((W.firstSum h').getD 0) := fun h' hh' => by obtain ⟨v, e, -⟩ := F h' hh'; rw [e]; rfl
  -- the numbers between
  have inner : ∀ c < 96, (mid c).2 < 255 ∧ ∀ i < 32, (e4m3.ex false ((mid c).1.getD i 0)).fin = true ∧ |value e4m3 ((mid c).1.getD i 0) * scale (mid c).2 - W.mid (32 * c + i)| ≤ W.offMid (32 * c + i) ∧
      size e4m3 ((mid c).1.getD i 0) * scale (mid c).2 ≤ |W.mid (32 * c + i)| + W.offMid (32 * c + i) + W.most (32 * c + i) / 2 ^ 13 + 1 / 2 ^ 28 := fun c hc' => by
    have gt : ∀ i < 32, gate (32 * c + i) < 6144 ∧ gate (32 * c + i) + 8 < 6144 := fun i hi => by unfold gate; omega
    have m1 : (List.range 32).mapM (fun q => W.firstSum (gate (32 * c + q))) = some ((List.range 32).map fun q => (W.firstSum (gate (32 * c + q))).getD 0) := mapM_some' fun i hi => get _ (gt i (List.mem_range.1 hi)).1
    have m2 : (List.range 32).mapM (fun q => W.firstSum (gate (32 * c + q) + 8)) = some ((List.range 32).map fun q => (W.firstSum (gate (32 * c + q) + 8)).getD 0) := mapM_some' fun i hi => get _ (gt i (List.mem_range.1 hi)).2
    obtain ⟨s1, s2⟩ := inner_near (h1 c hc' _ _ m1 m2) (μ := fun i => W.mid (32 * c + i)) (o := fun i => W.offWide (32 * c + i)) (M := W.most (32 * c)) (fun i hi a ha => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some] at ha
      exact mid_near ht hc (by omega) (get _ (gt i hi).1) (get _ (gt i hi).2) ha) (fun i _ => offWide_nonneg _) fun i hi => le_most hi
    refine ⟨s1, fun i hi => ?_⟩
    obtain ⟨k1, k2, k3⟩ := s2 i hi
    unfold Work.offMid
    rw [most_eq hi]
    exact ⟨k1, k2, k3⟩
  have inner' : ∀ q < 3072, (mid (q / 32)).2 < 255 ∧ (e4m3.ex false ((mid (q / 32)).1.getD (q % 32) 0)).fin = true ∧ |value e4m3 ((mid (q / 32)).1.getD (q % 32) 0) * scale (mid (q / 32)).2 - W.mid q| ≤ W.offMid q ∧
      size e4m3 ((mid (q / 32)).1.getD (q % 32) 0) * scale (mid (q / 32)).2 ≤ |W.mid q| + W.offMid q + W.most q / 2 ^ 13 + 1 / 2 ^ 28 := fun q hq => by
    obtain ⟨k1, k2⟩ := inner (q / 32) (by omega)
    have := k2 (q % 32) (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod] at this
    exact ⟨k1, this⟩
  have hB : ∑ q ∈ range (32 * 96), (size W.type (W.second h q) * scale (W.secondScale h (q / 32))) * (size e4m3 ((mid (q / 32)).1.getD (q % 32) 0) * scale (mid (q / 32)).2) ≤ W.bulk₂ h :=
    Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (inner' q (Finset.mem_range.1 hq)).2.2.2 (mul_nonneg (size_nonneg _ _) (scale_pos _).le)
  have room := hc.room.2 h hh
  obtain ⟨v, g1, g2, g3, g4⟩ := product_near ht (K := 96) (w := W.second h) (wS := W.secondScale h) (x := fun q => (mid (q / 32)).1.getD (q % 32) 0) (xS := fun c => (mid c).2) (fun q hq => hc.second h hh q hq) (fun q hq => ⟨(inner' q hq).2.1, (inner' q hq).1⟩) hB room
  refine ⟨v, by rw [h2, ite_eq_left all]; exact g1, g2, g3.trans room, fun y hy => ?_⟩
  obtain ⟨s, c, wy, ey⟩ := narrow hy g2 ((g3.trans room).trans (by norm_num))
  refine ⟨s, c, wy, ?_⟩
  -- the exact sum of the numbers in FP8, and of the exact ones
  have e1 : |∑ q ∈ range (32 * 96), (value W.type (W.second h q) * scale (W.secondScale h (q / 32))) * (value e4m3 ((mid (q / 32)).1.getD (q % 32) 0) * scale (mid (q / 32)).2) - W.result h| ≤ ∑ q ∈ range 3072, |W.w₂ h q| * W.offMid q := by
    unfold Work.result
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    rw [show value W.type (W.second h q) * scale (W.secondScale h (q / 32)) = W.w₂ h q from rfl, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (inner' q (Finset.mem_range.1 hq)).2.2.1 (abs_nonneg _)
  have b0 := (abs_nonneg _).trans g3
  unfold Work.offResult
  have g4 : |value f32 v - ∑ q ∈ range (32 * 96), (value W.type (W.second h q) * scale (W.secondScale h (q / 32))) * (value e4m3 ((mid (q / 32)).1.getD (q % 32) 0) * scale (mid (q / 32)).2)| ≤ 96 * (36 / 2 ^ 25 * (W.bulk₂ h + 1 / 2 ^ 126)) := by exact_mod_cast g4
  generalize ∑ q ∈ range (32 * 96), (value W.type (W.second h q) * scale (W.secondScale h (q / 32))) * (value e4m3 ((mid (q / 32)).1.getD (q % 32) 0) * scale (mid (q / 32)).2) = T at *
  generalize ∑ q ∈ range 3072, |W.w₂ h q| * W.offMid q = O at *
  have t1 := abs_sub_le (value bf16 y) (value f32 v) (W.result h)
  have t2 := abs_sub_le (value f32 v) T (W.result h)
  have t3 := abs_sub_abs_le_abs_sub (value f32 v) (W.result h)
  clear inner inner' hB h1 h2 all get F g1 hy
  generalize W.bulk₂ h = b at *
  generalize |value f32 v - W.result h| = x at *
  generalize |W.result h| = r at *
  norm_num at *; linarith
end Lachesis.MegaMoeEightGpus.Near
