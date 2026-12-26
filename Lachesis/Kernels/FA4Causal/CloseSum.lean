import Kernels.FA4Causal.CloseWords

/-! # The weights of a block, their sum in the text's order, and their halves -/

namespace Lachesis.FA4Causal
open Near
open Lachesis.Float (bf16 f32)
open Finset (range)
set_option maxRecDepth 4096

local notation "v[" x "]" => value f32 x

/-! ## The sum -/

/-- `w` is the sum of `n` numbers, `x` exactly, by a way of `d` roundings. Where `Z` holds no number is negative; else one may be, by as little as the floor `n / 2 ^ 90` allows. -/
structure SumEstimate (Z : Prop) (d n : Nat) (x : ℝ) (w : Nat) : Prop where
  positive : 0 ≤ x
  bound : x ≤ n * 2 ^ 64
  finite : (f32.ex false w).fin = true
  good : Z → 0 ≤ v[w] ∧ (x = 0 → v[w] = 0)
  error : |v[w] - x| ≤ (1.01 * d / 2 ^ 24) * x + n / 2 ^ 90

namespace SumEstimate
variable {Z : Prop} {a b c d n m : Nat} {x y : ℝ}

theorem input (hf : (f32.ex false a).fin = true) (hl : 0 ≤ v[a]) (hu : v[a] ≤ 2 ^ 64) (hn : 1 ≤ n) : SumEstimate Z d n v[a] a := by
  refine ⟨hl, hu.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn)), hf, fun _ => ⟨hl, id⟩, ?_⟩
  rw [sub_self, abs_zero]; positivity

private theorem magnitude (h : SumEstimate Z d n x a) (hd : d ≤ 2 ^ 16) : |v[a]| ≤ 1.005 * x + n / 2 ^ 90 := by
  have hd' : (d : ℝ) ≤ 2 ^ 16 := by exact_mod_cast hd
  linarith only [h.error, h.positive, mul_le_mul_of_nonneg_right hd' h.positive, abs_sub_abs_le_abs_sub v[a] x, abs_of_nonneg h.positive]

theorem add (ha : SumEstimate Z d n x a) (hb : SumEstimate Z d m y b) (hg : G .add [a, b] c) (hd : d ≤ 2 ^ 16) (hn : n + m ≤ 2 ^ 16) : SumEstimate Z (d + 1) (n + m + 1) (x + y) c := by
  have h₁ := ha.magnitude hd
  have h₂ := hb.magnitude hd
  have hn' : (n : ℝ) + m ≤ 2 ^ 16 := by exact_mod_cast hn
  have hs := abs_add_le v[a] v[b]
  obtain ⟨hf, he, hp⟩ := Float.f32_add hg ha.finite hb.finite (show |v[a] + v[b]| ≤ 2 ^ 120 by linarith only [h₁, h₂, hs, ha.bound, hb.bound, hn'])
  have he' : |v[c] - (v[a] + v[b])| ≤ |v[a] + v[b]| / 2 ^ 24 + 1 / 2 ^ 150 := he.trans (max_le_add_of_nonneg (by positivity) (by positivity))
  refine ⟨add_nonneg ha.positive hb.positive, ?_, hf, fun z => ⟨hp (add_nonneg (ha.good z).1 (hb.good z).1), fun hz => Float.f32_nearest_zero hf he ?_⟩, ?_⟩
  · push_cast; linarith only [ha.bound, hb.bound]
  · change v[a] + v[b] = 0
    rw [(ha.good z).2 (by linarith [hb.positive, ha.positive]), (hb.good z).2 (by linarith [hb.positive, ha.positive]), zero_add]
  · have h₃ := abs_le.1 ha.error
    have h₄ := abs_le.1 hb.error
    rw [abs_le] at he'
    push_cast
    rw [abs_le]
    constructor <;> linarith only [h₁, h₂, h₃.1, h₃.2, h₄.1, h₄.2, hn', he'.1, he'.2, hs, ha.positive, hb.positive]
end SumEstimate

theorem Adds.estimate {Z : Prop} {d n a w : Nat} {x : ℝ} {ps : List Nat} (h : Adds a ps w) (ha : SumEstimate Z d n x a) (hp : ∀ p ∈ ps, (f32.ex false p).fin = true ∧ 0 ≤ v[p] ∧ v[p] ≤ 2 ^ 64)
    (hd : d + ps.length ≤ 2 ^ 16) (hn : n + 2 * ps.length ≤ 2 ^ 16) : SumEstimate Z (d + ps.length) (n + 2 * ps.length) (x + (ps.map (value f32)).sum) w := by
  induction h generalizing d n x with
  | nil => simpa using ha
  | @cons a p b c ps hg _ ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons] at hd hn ⊢
    obtain ⟨h1, h2, h3⟩ := hp _ (List.mem_cons_self ..)
    have := ih (ha.add (.input h1 h2 h3 le_rfl) hg (by omega) (by omega)) (fun p hp' => hp p (List.mem_cons_of_mem _ hp')) (by omega) (by omega)
    rw [show d + (ps.length + 1) = d + 1 + ps.length by omega, show n + 2 * (ps.length + 1) = n + 1 + 1 + 2 * ps.length by omega, ← add_assoc x]
    exact this

private theorem strands (x : Nat → ℝ) (j : Nat) :
    ((∑ k ∈ range j, x (8 * k)) + ∑ k ∈ range j, x (8 * k + 2)) + ((∑ k ∈ range j, x (8 * k + 4)) + ∑ k ∈ range j, x (8 * k + 6)) +
      (((∑ k ∈ range j, x (8 * k + 1)) + ∑ k ∈ range j, x (8 * k + 3)) + ((∑ k ∈ range j, x (8 * k + 5)) + ∑ k ∈ range j, x (8 * k + 7))) = ∑ k ∈ range (8 * j), x k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, Finset.sum_range_add x (8 * j) 8, ← ih]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring_nf

/-- **The sum of a block's weights** on top of `x`, none where `z` is none: 20 roundings on the longest way. -/
theorem Summed.error {Z : Prop} {z : Option Nat} {p : Nat → Nat} {w : Nat} {x : ℝ} (h : Summed z p w) (hz : (z = none → x = 0) ∧ ∀ a, z = some a → SumEstimate Z 1 1 x a)
    (hp : ∀ m < 128, (f32.ex false (p m)).fin = true ∧ 0 ≤ v[p m] ∧ v[p m] ≤ 2 ^ 64) :
    let W := x + ∑ m ∈ range 128, v[p m]
    (f32.ex false w).fin = true ∧ (Z → 0 ≤ v[w] ∧ (W = 0 → v[w] = 0)) ∧ |v[w] - W| ≤ 21 / 2 ^ 24 * W + 1 / 2 ^ 80 := by
  obtain ⟨L, u02, u46, u13, u57, v0, v1, hL, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have sums (n : Nat) (f : Nat → Nat) : (((List.range n).map f).map (value f32)).sum = ∑ k ∈ range n, v[f k] := by
    rw [List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]; rfl
  have z0 : SumEstimate Z 1 1 0 0 := by
    have := SumEstimate.input (Z := Z) (a := 0) (d := 1) rfl value_zero.ge (value_zero.le.trans (by norm_num)) (le_refl 1)
    rwa [value_zero] at this
  -- a strand
  have strand (i : Nat) (hi : i < 8) : SumEstimate Z 17 33 ((if i = 0 then x else 0) + ∑ k ∈ range 16, v[p (8 * k + i)]) (L i) := by
    have whole {a : Nat} {y : ℝ} (ha : SumEstimate Z 1 1 y a) (h : Adds a ((List.range 16).map fun k => p (8 * k + i)) (L i)) : SumEstimate Z 17 33 (y + ∑ k ∈ range 16, v[p (8 * k + i)]) (L i) := by
      have := h.estimate ha (by simp only [List.mem_map, List.mem_range]; rintro _ ⟨k, hk, rfl⟩; exact hp _ (by omega)) (by simp) (by simp)
      rw [sums] at this; simpa using this
    have rest (h : Adds (p i) ((List.range 15).map fun k => p (8 * (k + 1) + i)) (L i)) : SumEstimate Z 17 33 (0 + ∑ k ∈ range 16, v[p (8 * k + i)]) (L i) := by
      obtain ⟨e1, e2, e3⟩ := hp i (by omega)
      have := h.estimate (Z := Z) (d := 2) (n := 3) (.input e1 e2 e3 (by decide)) (by simp only [List.mem_map, List.mem_range]; rintro _ ⟨k, hk, rfl⟩; exact hp _ (by omega)) (by simp) (by simp)
      rw [sums] at this
      rw [Finset.sum_range_succ', zero_add, add_comm]; simp only [List.length_map, List.length_range, Nat.mul_zero, zero_add] at this ⊢; exact this
    have hi' := hL i hi
    cases z with
    | none => rw [show (if i = 0 then x else 0) = 0 by split <;> first | exact hz.1 rfl | rfl]; exact rest hi'
    | some a =>
      rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | h
      · exact whole (hz.2 _ rfl) hi'
      · exact whole z0 hi'
      · rw [ite_eq_right (by omega)]
        obtain ⟨i, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
        exact rest hi'
  have e := (((strand 0 (by decide)).add (strand 2 (by decide)) h1 (by decide) (by decide)).add ((strand 4 (by decide)).add (strand 6 (by decide)) h2 (by decide) (by decide)) h5 (by decide) (by decide)).add
    (((strand 1 (by decide)).add (strand 3 (by decide)) h3 (by decide) (by decide)).add ((strand 5 (by decide)).add (strand 7 (by decide)) h4 (by decide) (by decide)) h6 (by decide) (by decide)) h7 (by decide) (by decide)
  have hW := strands (fun m => v[p m]) 16
  simp only [OfNat.ofNat_ne_zero, one_ne_zero, ↓reduceIte, zero_add] at e
  rw [show 8 * 16 = 128 from rfl] at hW
  intro W
  have e' : SumEstimate Z 20 271 W w := by
    convert e using 1
    unfold W; rw [← hW]; simp only [add_zero]; ring
  refine ⟨e'.finite, e'.good, e'.error.trans ?_⟩
  push_cast
  linarith only [e'.positive]

/-! ## The weights -/

variable {s x c p h : Nat} {κ t r : ℝ}

/-- A number rounded to bf16. -/
theorem Half.error (h' : Half x h) (hf : (f32.ex false x).fin = true) (hb : |v[x]| ≤ 2 ^ 127) :
    (bf16.ex false h).fin = true ∧ |value bf16 h - v[x]| ≤ max (|v[x]| / 2 ^ 8) (1 / 2 ^ 134) ∧ (0 ≤ v[x] → 0 ≤ value bf16 h) ∧ (v[x] = 0 → value bf16 h = 0) := by
  obtain ⟨u, hu⟩ := Float.Fmt.decode_fin hf
  have he : f32.ex false x = .num (f32.model x).signBit u.sig.natAbs 1 (u.exp - u.frac) := by rw [Float.Fmt.ex, hu]; rfl
  unfold value at hb
  rw [he] at hb
  obtain ⟨w, hr, hfin, herr, hn⟩ := Float.bf16_nearest _ (by decide : 0 < 1) hb
  rw [← he] at hr herr hn
  have := V.half_iff.1 h'
  unfold V.IsHalf at this; rw [hr] at this; subst this
  refine ⟨hfin, herr, hn, fun hz => ?_⟩
  rcases Float.Fmt.gap hfin with g | g
  · exact g
  · change |value bf16 h - v[x]| ≤ max (|v[x]| / 2 ^ 8) (1 / 2 ^ 134) at herr
    change (2 : ℝ) ^ (1 - (127 : ℤ) - (7 : ℤ)) ≤ |value bf16 h| at g
    rw [hz, sub_zero, abs_zero] at herr
    norm_num at herr g; linarith

private theorem centered_error {a b y : ℝ} (hk : 0 ≤ κ) (hu : κ ≤ 2 ^ 10) (ha : |a| ≤ κ) (hr : |r| ≤ κ) (hs : |a - t| ≤ 80 / 2 ^ 24 * κ)
    (hg : a - r ≤ 8.0001) (hb : |b + r| ≤ κ / 2 ^ 24 + 1 / 2 ^ 150) (hy : |y - (a + b)| ≤ max (|a + b| / 2 ^ 24) (1 / 2 ^ 150)) :
    y ≤ 8.001 ∧ |y - (t - r)| ≤ (83 * κ + 1) / 2 ^ 24 := by
  have hv : |a + b| ≤ 2 * κ + κ / 2 ^ 24 + 1 / 2 ^ 150 := by
    rw [abs_le] at ha hb hr ⊢; constructor <;> linarith
  have he : |y - (a + b)| ≤ (2 * κ + 0.001) / 2 ^ 24 := hy.trans (max_le (by linarith) (by linarith))
  rw [abs_le] at he hb hs
  rw [abs_le]
  exact ⟨by linarith, by constructor <;> linarith⟩

/-- **A key's weight**: `t` is its exact exponent, `r` the kept maximum's. -/
theorem Weighs.error (h' : Weighs s c x p h) (pos : (f32.ex false s).pos = true) (hk : 0 ≤ κ) (hu : κ ≤ 2 ^ 10) (hr : |r| ≤ κ)
    (hc : (f32.ex false c).fin = true ∧ |v[c] + r| ≤ κ / 2 ^ 24 + 1 / 2 ^ 150) (hx : Score s κ x) (ht : |v[s] * v[x] - t| ≤ 80 / 2 ^ 24 * κ) (hg : v[s] * v[x] - r ≤ 8.0001) :
    (f32.ex false p).fin = true ∧ 0 ≤ v[p] ∧ v[p] ≤ 257 ∧ ∃ y : ℝ, y ≤ 8.001 ∧ |y - (t - r)| ≤ (83 * κ + 1) / 2 ^ 24 ∧ |v[p] - (2 : ℝ) ^ y| ≤ 6 / 2 ^ 24 * (2 : ℝ) ^ y + 1 / 2 ^ 125 := by
  obtain ⟨e, h1, h2, -⟩ := h'
  have hx' := hx.scaled
  obtain ⟨hf, he⟩ := Float.f32_fma h1 hx.fin (Float.f32_pos pos).1 hc.1 (by
    change |v[x] * v[s] + v[c]| ≤ _
    have hc' := hc.2
    rw [mul_comm]; rw [abs_le] at hx' hc' hr ⊢; constructor <;> linarith)
  change |v[e] - (v[x] * v[s] + v[c])| ≤ max (|v[x] * v[s] + v[c]| / 2 ^ 24) (1 / 2 ^ 150) at he
  rw [mul_comm] at he
  obtain ⟨g1, g2⟩ := centered_error hk hu hx' hr ht hg hc.2 he
  obtain ⟨g3, g4, g5⟩ := h2.ex2_error hf (show v[e] ≤ 9 by linarith)
  exact ⟨g3, g4, p_le g1 g5, _, g1, g2, g5⟩

/-- A hidden key's weight is zero. -/
theorem Weighs.hidden (h' : Weighs s c negInf p h) (pos : (f32.ex false s).pos = true) (hc : (f32.ex false c).fin = true) : p = 0 := by
  obtain ⟨e, h1, h2, -⟩ := h'
  obtain rfl := Float.f32_fma_masked h1 pos hc
  exact h2.ex2_masked rfl
end Lachesis.FA4Causal
