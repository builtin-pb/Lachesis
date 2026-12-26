import Kernels.FA4Causal.CloseChain
import Kernels.FA4Causal.Lanes
import Kernels.FA4Causal.CloseEnd

/-! # A row's words, step by step, against the real numbers

From what `Reckon` says of the words to `Steps`: the maximum and its move, the weights, their sum, and the products.
-/

namespace Lachesis.FA4Causal
open Near
open Lachesis.Float (bf16 f32)
open Finset (range)
set_option maxRecDepth 4096

variable {s n w : Nat} {κ : ℝ}

local notation "v[" x "]" => value f32 x

theorem value_zero : v[0] = 0 := Float.f32_zero
theorem value_one : v[oneW] = 1 := Float.f32_one
theorem ex_negInf : f32.ex false negInf = .inf true := rfl

/-! ## Comparisons -/

theorem near_iff {z : Nat} (h : (f32.ex false z).fin = true) : near z = true ↔ -8 ≤ v[z] := by
  have h₀ : v[0xc1000000] = -8 := by norm_num [value, Float.Ex.toRat, show f32.ex false 0xc1000000 = .num true (2 ^ 23) 1 (-20) from rfl]
  have h₁ := Float.f32_cmp h (y := 0xc1000000) rfl
  change _ = some (compare v[z] v[0xc1000000]) at h₁
  rw [h₀] at h₁
  unfold near; rw [h₁, ← not_lt, ← compare_lt_iff_lt]
  cases compare v[z] (-8) <;> decide
theorem below1_iff {x : Nat} (h : (f32.ex false x).fin = true) : below1 x = true ↔ v[x] < 1 := by
  have h₁ := Float.f32_cmp h (y := oneW) rfl
  change _ = some (compare v[x] v[oneW]) at h₁
  rw [value_one] at h₁
  unfold below1; rw [h₁, ← compare_lt_iff_lt]
  cases compare v[x] 1 <;> decide
theorem nonzero_iff {x : Nat} (h : (f32.ex false x).fin = true) : nonzero x = true ↔ v[x] ≠ 0 := by
  have h₁ := Float.f32_cmp h (y := 0) rfl
  change _ = some (compare v[x] v[0]) at h₁
  rw [value_zero] at h₁
  unfold nonzero; rw [h₁, ← (compare_eq_iff_eq (a := v[x])).ne]
  cases compare v[x] 0 <;> decide

/-! ## The maximum -/

/-- What the rest needs of a score: no bound here is close. -/
structure Score (s : Nat) (κ : ℝ) (x : Nat) : Prop where
  width : x < 2 ^ 32
  fin : (f32.ex false x).fin = true
  size : |v[x]| ≤ 2 ^ 60
  scaled : |v[s] * v[x]| ≤ κ

/-- The difference of two maxima, scaled: its two roundings. -/
private theorem difference {old new d z : Nat} (pos : (f32.ex false s).pos = true) (hu : κ ≤ 2 ^ 10) (ho : Score s κ old) (hp : Score s κ new)
    (hlt : v[old] ≤ v[new]) (hd : G .sub [old, new] d) (hm : G .mul [s, d] z) :
    let D := v[s] * v[new] - v[s] * v[old]
    (f32.ex false z).fin = true ∧ 0 ≤ D ∧ |v[z] + D| ≤ (2.01 * D + 4.01) / 2 ^ 24 := by
  intro D
  obtain ⟨hf, hx'⟩ := Float.f32_pos pos
  change 0 < v[s] at hx'
  have hx'' : v[s] ≤ 2 ^ 128 := (le_abs_self _).trans (Float.f32_bound hf)
  have h₀ : 0 ≤ D := sub_nonneg.mpr (mul_le_mul_of_nonneg_left hlt hx'.le)
  have h₁ : D ≤ 2 ^ 11 := by dsimp [D]; linarith [(abs_le.mp ho.scaled).1, (abs_le.mp hp.scaled).2]
  obtain ⟨hf', hd'⟩ := Float.f32_sub hd ho.fin hp.fin ((abs_sub _ _).trans ((add_le_add ho.size hp.size).trans (by norm_num)))
  change |v[d] - (v[old] - v[new])| ≤ max (|v[old] - v[new]| / 2 ^ 24) (1 / 2 ^ 150) at hd'
  have he : |v[s] * v[d] + D| ≤ (D + 4) / 2 ^ 24 := by
    have h : v[s] * |v[old] - v[new]| = D := by rw [abs_of_nonpos (sub_nonpos.mpr hlt)]; ring
    rw [show v[s] * v[d] + D = v[s] * (v[d] - (v[old] - v[new])) by ring, abs_mul, abs_of_pos hx']
    refine (mul_le_mul_of_nonneg_left hd' hx'.le).trans ?_
    rw [mul_max_of_nonneg _ _ hx'.le, mul_div_assoc', h]
    exact max_le (by linarith) (by linarith)
  have hb : |v[s] * v[d]| ≤ D + (D + 4) / 2 ^ 24 := by
    rw [abs_le] at he ⊢; constructor <;> linarith
  obtain ⟨hf'', he', -⟩ := Float.f32_mul hm hf hf' (hb.trans (by linarith))
  change |v[z] - v[s] * v[d]| ≤ max (|v[s] * v[d]| / 2 ^ 24) (1 / 2 ^ 150) at he'
  have he'' : |v[z] - v[s] * v[d]| ≤ (D + (D + 4) / 2 ^ 24) / 2 ^ 24 + 1 / 2 ^ 150 := he'.trans (max_le (by linarith) (by linarith))
  refine ⟨hf'', h₀, ?_⟩
  rw [abs_le] at he he'' ⊢
  constructor <;> linarith

theorem Centre.eq {m b : Nat} (h : Centre m b) (hm : Float.MaxInput m) (hf : (f32.ex false m).fin = true) : b = m := by
  rw [h hm]; split
  · rename_i e; subst e; cases hf
  · rfl

/-- The shift by a maximum: one rounding. -/
theorem Shifted.error {m c : Nat} (h : Shifted s m c) (pos : (f32.ex false s).pos = true) (hm : (f32.ex false m).fin = true) (hk : |v[s] * v[m]| ≤ κ) (hu : κ ≤ 2 ^ 10) :
    (f32.ex false c).fin = true ∧ |v[c] + v[s] * v[m]| ≤ κ / 2 ^ 24 + 1 / 2 ^ 150 := by
  obtain ⟨u, hx, hy⟩ := h
  obtain ⟨hf, he, -⟩ := Float.f32_mul hx (Float.f32_pos pos).1 hm (hk.trans (by linarith))
  change |v[u] - v[s] * v[m]| ≤ max (|v[s] * v[m]| / 2 ^ 24) (1 / 2 ^ 150) at he
  have herr : |v[u] - v[s] * v[m]| ≤ κ / 2 ^ 24 + 1 / 2 ^ 150 := he.trans (max_le (by linarith) (by linarith [(abs_nonneg _).trans hk]))
  obtain ⟨hf', he'⟩ := Float.f32_sub_zero_left hy (AluOp.gives_f32_lt hx) hf (by
    change |v[u]| ≤ 2 ^ 127; linarith [abs_sub_abs_le_abs_sub v[u] (v[s] * v[m])])
  refine ⟨hf', ?_⟩
  change v[c] = -v[u] at he'
  rw [he', neg_add_eq_sub, abs_sub_comm]; exact herr

/-- What a block's words are, as the mask leaves them. -/
def Scores (s : Nat) (κ : ℝ) (x : Nat → Nat) (on : Nat → Prop) : Prop := ∀ m < 128, (on m → Score s κ (x m)) ∧ (¬on m → x m = negInf)

variable {x : Nat → Nat} {on : Nat → Prop} {t top a c : Nat}

theorem Scores.max (h : Scores s κ x on) {m : Nat} (hm : m < 128) : Float.MaxInput (x m) := by
  by_cases e : on m
  · exact ⟨((h m hm).1 e).width, .inl ((h m hm).1 e).fin⟩
  · rw [(h m hm).2 e]; exact ⟨by decide, .inr rfl⟩

/-- **After a first maximum**: it moves by nothing, or by 7.9 at least. -/
theorem Moves.next (h : Moves s x t top a c) (pos : (f32.ex false s).pos = true) (hu : κ ≤ 2 ^ 10) (hx : Scores s κ x on) (ht : Score s κ t) :
    Score s κ top ∧ (top = t ∨ ∃ m < 128, on m ∧ top = x m) ∧ (f32.ex false a).fin = true ∧ Move (v[s] * v[top] - v[s] * v[t]) (max v[a] 0) ∧ (0 ≤ v[a] ∨ -(1 / 2 ^ 125) ≤ v[a] ∧ ∃ m < 128, on m ∧ top = x m) ∧
      (∀ m < 128, on m → v[s] * v[x m] - v[s] * v[top] ≤ 8.0001) ∧ Shifted s top c := by
  obtain ⟨n, b, y, z, p, ftz, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hin : ∀ w ∈ insert t (words x), Float.MaxInput w := by
    rintro w (rfl | ⟨m, hm, rfl⟩)
    · exact ⟨ht.width, .inl ht.fin⟩
    · exact hx.max hm
  obtain ⟨hn, hg⟩ := h1 hin
  obtain ⟨hnf, htn⟩ := hg t (.inl rfl) ht.fin
  have hfn : Score s κ n ∧ (n = t ∨ ∃ m < 128, on m ∧ n = x m) := by
    rcases hn with rfl | ⟨m, hm, rfl⟩
    · exact ⟨ht, .inl rfl⟩
    · by_cases e : on m
      · exact ⟨(hx m hm).1 e, .inr ⟨m, hm, e, rfl⟩⟩
      · rw [(hx m hm).2 e] at hnf; cases hnf
  obtain rfl := h2.eq (hin _ hn) hnf
  obtain ⟨hz, h₀, he⟩ := difference pos hu ht hfn.1 htn h3 h4
  have hs := (Float.f32_pos pos).2
  change 0 < v[s] at hs
  have hle : ∀ m < 128, on m → v[s] * v[x m] ≤ v[s] * v[b] := fun m hm e => mul_le_mul_of_nonneg_left (hg _ (.inr ⟨m, hm, rfl⟩) ((hx m hm).1 e).fin).2 hs.le
  rw [abs_le] at he
  by_cases hq : near z = true
  · rw [ite_eq_left hq] at h6 h7; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h6
    have := (near_iff hz).1 hq
    exact ⟨ht, .inl rfl, rfl, .inl ⟨sub_self _, by rw [value_one]; exact max_eq_left zero_le_one⟩, .inl (value_one.symm ▸ zero_le_one), fun m hm e => by linarith [hle m hm e], h7⟩
  · rw [ite_eq_right hq] at h6 h7; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h6
    have := not_le.1 (mt (near_iff hz).2 hq)
    obtain ⟨hfa, he'⟩ : (f32.ex false a).fin = true ∧ |v[a] - (2 : ℝ) ^ v[z]| ≤ 6 / 2 ^ 24 * (2 : ℝ) ^ v[z] + 1 / 2 ^ 125 := by
      cases ftz
      · exact h5.ex2_plain hz (show v[z] ≤ 9 by linarith)
      · obtain ⟨g1, -, g2⟩ := h5.ex2_error hz (show v[z] ≤ 9 by linarith); exact ⟨g1, g2⟩
    have hp : (0 : ℝ) < 2 ^ v[z] := by positivity
    have hmax : |max v[a] 0 - (2 : ℝ) ^ v[z]| ≤ 6 / 2 ^ 24 * (2 : ℝ) ^ v[z] + 1 / 2 ^ 125 := by
      rcases max_cases v[a] 0 with ⟨e, -⟩ | ⟨e, g⟩ <;> rw [e]
      · exact he'
      · rw [abs_le] at he' ⊢; constructor <;> linarith
    have hne : top ≠ t := by rintro e; rw [e, sub_self] at he; linarith
    refine ⟨hfn.1, hfn.2, hfa, .inr ⟨by linarith, v[z], ?_, le_max_right .., hmax⟩, .inr ⟨by linarith [(abs_le.1 he').1], hfn.2.resolve_left hne⟩, fun m hm e => by linarith [hle m hm e], h7⟩
    rw [abs_le]; constructor <;> linarith

/-- The maximum of a block with nothing before it. -/
theorem Greatest.first {S : Set Nat} (h : Greatest S n) (hS : ∀ w ∈ S, w = negInf ∨ ∃ m < 128, w = x m) (hw : ∀ m < 128, x m ∈ S) (pos : (f32.ex false s).pos = true) (hx : Scores s κ x on) :
    Float.MaxInput n ∧ ((∃ m < 128, on m) → Score s κ n ∧ (∃ m < 128, on m ∧ n = x m) ∧ ∀ m < 128, on m → v[s] * v[x m] - v[s] * v[n] ≤ 8.0001) ∧ ((∀ m < 128, ¬on m) → n = negInf) := by
  have hin : ∀ w ∈ S, Float.MaxInput w := fun w h => by
    rcases hS w h with rfl | ⟨m, hm, rfl⟩
    · exact ⟨by decide, .inr rfl⟩
    · exact hx.max hm
  obtain ⟨hn, hg⟩ := h hin
  refine ⟨hin _ hn, fun ⟨i, hi, hoi⟩ => ?_, fun hno => ?_⟩
  · have hnf := (hg _ (hw i hi) ((hx i hi).1 hoi).fin).1
    have hne : n ≠ negInf := by rintro rfl; cases hnf
    obtain ⟨m, hm, rfl⟩ := (hS n hn).resolve_left hne
    have hom : on m := by by_contra e; exact hne ((hx m hm).2 e)
    refine ⟨(hx m hm).1 hom, ⟨m, hm, hom, rfl⟩, fun j hj e => ?_⟩
    have := mul_le_mul_of_nonneg_left (hg _ (hw j hj) ((hx j hj).1 e).fin).2 (Float.f32_pos pos).2.le
    change v[s] * v[x j] ≤ v[s] * v[x m] at this
    linarith
  · rcases hS n hn with e | ⟨m, hm, rfl⟩
    · exact e
    · exact (hx m hm).2 (hno m hm)

theorem Opens.first (h : Opens s x top c) (pos : (f32.ex false s).pos = true) (hx : Scores s κ x on) :
    ((∃ m < 128, on m) → Score s κ top ∧ (∃ m < 128, on m ∧ top = x m) ∧ (∀ m < 128, on m → v[s] * v[x m] - v[s] * v[top] ≤ 8.0001) ∧ Shifted s top c) ∧
      ((∀ m < 128, ¬on m) → top = negInf ∧ Shifted s 0 c) := by
  obtain ⟨h1, b, h2, h3⟩ := h
  obtain ⟨g1, g2, g3⟩ := h1.first (fun w h => .inr h) (fun m hm => ⟨m, hm, rfl⟩) pos hx
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := g2 h
    obtain rfl := h2.eq g1 e1.fin
    exact ⟨e1, e2, e3, h3⟩
  · obtain rfl := g3 h
    rw [h2 g1, ite_eq_left rfl] at h3
    exact ⟨rfl, h3⟩

/-- Minus infinity less a number, scaled. -/
private theorem negInf_delta {m d z : Nat} (pos : (f32.ex false s).pos = true) (hf : (f32.ex false m).fin = true) (hd : G .sub [negInf, m] d) (hz : G .mul [s, d] z) : z = negInf := by
  have h : d = negInf := by
    apply Float.f32_scalar hd
    simp only [List.map_cons, List.map_nil, ex_negInf]
    cases he : f32.ex false m <;> rw [he] at hf <;> first | contradiction | rfl
  subst d
  apply Float.f32_scalar hz
  simp only [List.map_cons, List.map_nil, ex_negInf]
  cases he : f32.ex false s with
  | num sign n den q =>
    rw [he] at pos
    cases sign <;> cases n <;> first | contradiction | rfl
  | _ => rw [he] at pos; contradiction

/-- **Where no key was kept before**, a block is as the first one, and the sums, which are zero, are scaled by zero. -/
theorem Moves.first (h : Moves s x negInf top a c) (pos : (f32.ex false s).pos = true) (hx : Scores s κ x on) :
    a = 0 ∧ ((∃ m < 128, on m) → Score s κ top ∧ (∃ m < 128, on m ∧ top = x m) ∧ (∀ m < 128, on m → v[s] * v[x m] - v[s] * v[top] ≤ 8.0001) ∧ Shifted s top c) ∧
      ((∀ m < 128, ¬on m) → top = negInf ∧ Shifted s 0 c) := by
  obtain ⟨n, b, y, z, p, ftz, h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨g1, g2, g3⟩ := h1.first (fun w h => h) (fun m hm => .inr ⟨m, hm, rfl⟩) pos hx
  have hb : (f32.ex false b).fin = true ∧ ((f32.ex false n).fin = true → b = n) := by
    refine ⟨?_, h2.eq g1⟩
    rcases g1.2 with e | e
    · rw [h2.eq g1 e]; exact e
    · rw [h2 g1, ite_eq_left (show n = negInf from e)]; rfl
  obtain rfl := negInf_delta pos hb.1 h3 h4
  rw [ite_eq_right (by decide : ¬near negInf = true)] at h6 h7
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h6
  refine ⟨h5.ex2_masked', fun h => ?_, fun h => ?_⟩
  · obtain ⟨e1, e2, e3⟩ := g2 h
    rw [hb.2 e1.fin] at h7
    exact ⟨e1, e2, e3, h7⟩
  · obtain rfl := g3 h
    rw [h2 g1, ite_eq_left rfl] at h7
    exact ⟨rfl, h7⟩
end Lachesis.FA4Causal
