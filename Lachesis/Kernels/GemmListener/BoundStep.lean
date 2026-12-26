import Kernels.GemmListener.Computes
import Proofs.Kit.Value.Round.Grid
import Proofs.Kit.Value.Dot

/-! # One step of the tensor cores: 32 products added to the running sum

A step whose products are all zero must cost nothing: a sum may take up to three steps past its last number, and `allowed` does not count them.
-/

namespace Lachesis.GemmListener
open Front Numerics
open Lachesis.Float (e4m3 f32 bf16 Term Fmt)
open FloatLib.Floats.Formats.BinaryInterchange (Model)
open Finset (range)

-- Large powers are not to be multiplied out.
attribute [local irreducible] npowRec

/-! ## The numbers of a format -/

theorem decode_lt {f : Fmt} {w : Nat} {t : Term} (he : 0 < f.expWidth) (h : f.decode w = some t) : t.sig.natAbs < 2 ^ (f.fracWidth + 1) ∧ t.exp < 2 ^ f.expWidth - f.exponentBias := by
  have h1 := (f.model w).fracField_lt_pow2
  have h2 := (f.model w).expField_lt_pow2
  have h4 : 1 < 2 ^ f.expWidth := Nat.one_lt_two_pow he.ne'
  rw [Fmt.decode] at h
  dsimp only at h
  split at h
  · contradiction
  obtain rfl := Option.some.inj h
  dsimp only
  have h5 : ((2 ^ f.fracWidth : Nat) : ℤ) = 2 ^ f.fracWidth := by push_cast; rfl
  have h6 : ((2 ^ f.expWidth : Nat) : ℤ) = 2 ^ f.expWidth := by push_cast; rfl
  rw [← h5, ← h6, pow_succ]
  constructor
  · split_ifs <;> omega
  · omega

/-- No number of a format is larger than its widths allow. -/
theorem val_lt {f : Fmt} {w : Nat} (he : 0 < f.expWidth) (h : (f.ex false w).fin = true) : |val f w| < 2 ^ (f.fracWidth + 1) * 2 ^ ((2 : ℤ) ^ f.expWidth - 1 - f.exponentBias - f.fracWidth) := by
  obtain ⟨t, ht⟩ := Fmt.decode_fin h
  obtain ⟨h1, h2⟩ := decode_lt he ht
  have h3 := (Fmt.decode_place ht).1
  unfold val
  rw [(Fmt.abs_decode ht).2]
  exact mul_lt_mul (by exact_mod_cast h1) (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)

/-- An FP8 number as a term, and the real number of a term. -/
def item (w : Nat) : Term := (e4m3.decode w).getD ⟨0, 0, 0⟩
noncomputable def amount (t : Term) : ℝ := (t.sig : ℝ) * 2 ^ (t.exp - t.frac : ℤ)

theorem amount_mul (s t : Term) : amount (s.mul t) = amount s * amount t := by
  unfold amount Term.mul
  rw [Int.cast_mul, Nat.cast_add, show s.exp + t.exp - ((s.frac : ℤ) + t.frac) = (s.exp - s.frac) + (t.exp - t.frac) by omega, zpow_add₀ two_ne_zero]
  ring

theorem item_facts {w : Nat} (h : (e4m3.ex false w).fin = true) : e4m3.decode w = some (item w) ∧ (item w).frac = 3 ∧ amount (item w) = val e4m3 w ∧ ((item w).sig ≠ 0 → (2 : ℝ) ^ (item w).exp ≤ size w) := by
  obtain ⟨t, ht⟩ := Fmt.decode_fin h
  have e : item w = t := by unfold item; rw [ht]; rfl
  rw [e]
  have hv := Fmt.signed_decode ht
  obtain ⟨h1, -, h2⟩ := Fmt.decode_place ht
  refine ⟨ht, h1, hv.symm, fun hs => ?_⟩
  have hne : val e4m3 w ≠ 0 := by unfold val; rw [hv]; exact mul_ne_zero (by exact_mod_cast hs) (by positivity)
  unfold size; rw [ite_eq_right hne]
  exact h2

theorem size_nonneg (w : Nat) : 0 ≤ size w := by unfold size; split <;> positivity
theorem le_size (w : Nat) : |val e4m3 w| ≤ size w := by
  unfold size; split
  · rename_i h; rw [h, abs_zero]
  · exact le_max_left ..
theorem size_le {w : Nat} (h : (e4m3.ex false w).fin = true) : size w ≤ 2 ^ 9 := by
  have h1 := val_lt (by decide) h
  rw [show (e4m3.fracWidth) = 3 from rfl, show e4m3.expWidth = 4 from rfl, show e4m3.exponentBias = 7 from rfl] at h1
  norm_num at h1
  unfold size; split
  · positivity
  · exact max_le (by linarith) (by norm_num)
/-- What is not zero is at least `2 ^ -6` in size. -/
theorem size_ge {w : Nat} (h : size w ≠ 0) : (2 : ℝ) ^ (-6 : ℤ) ≤ size w := by
  unfold size at *; split at h
  · exact absurd rfl h
  · rename_i h1; rw [ite_eq_right h1]; exact le_max_right ..

/-! ## Rounding toward zero loses nothing of a number of the format -/

theorem roundD_exact {s q : ℤ} {c : Nat} (fc : (f32.ex false c).fin = true) (small : |val f32 c| < 2 ^ 127) (h : (s : ℝ) * 2 ^ q = val f32 c) :
    ∃ w, roundD false f32 s q = some w ∧ (f32.ex false w).fin = true ∧ val f32 w = val f32 c := by
  by_cases hs : s = 0
  · subst s
    refine ⟨0, rfl, rfl, ?_⟩
    rw [← h]; unfold val; rw [show f32.ex false 0 = Float.Ex.num false 0 1 (-149) from rfl]; simp [Float.Ex.toRat]
  obtain ⟨t, ht⟩ := Fmt.decode_fin fc
  obtain ⟨m24, -⟩ := decode_lt (by decide) ht
  obtain ⟨hf, he, -⟩ := Fmt.decode_place ht
  change t.frac = 23 at hf
  change -126 ≤ t.exp at he
  change _ < 2 ^ 24 at m24
  obtain ⟨L, hl, hi, lo, -, -, -, hm⟩ := f32.grid false (Int.natAbs_pos.2 hs) one_pos q
  simp only [show f32.exponentBias = 127 from rfl, show f32.fracWidth = 23 from rfl, Nat.cast_one, div_one] at hl hi lo hm
  have hx : (s.natAbs : ℝ) * 2 ^ q = t.sig.natAbs * 2 ^ (t.exp - 23) := by
    have := congrArg abs h
    unfold val at this
    rw [(Fmt.abs_decode ht).2, hf, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ q)] at this
    simpa using this
  have hx' : (s.natAbs : ℝ) * 2 ^ q < 2 ^ 127 := by
    rw [hx]; unfold val at small; rwa [(Fmt.abs_decode ht).2, hf] at small
  have hlt : (s.natAbs : ℝ) * 2 ^ q < 2 ^ (t.exp + 1) := by
    rw [hx, show t.exp + 1 = 24 + (t.exp - 23) by ring, zpow_add₀ two_ne_zero]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast m24) (by positivity)
  have hLe : L ≤ t.exp := by
    by_contra! hc
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 ((lo (by omega)).trans_lt hlt)
    omega
  have hLu : L ≤ 127 := by
    by_contra! hc
    have h1 := (lo (by omega)).trans_lt hx'
    rw [← zpow_natCast] at h1
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
    omega
  obtain ⟨r, hr⟩ : ∃ r : Nat, (s.natAbs : ℝ) * 2 ^ q * 2 ^ ((23 : ℤ) - L) = r := by
    refine ⟨t.sig.natAbs * 2 ^ (t.exp - L).toNat, ?_⟩
    rw [hx, mul_assoc, ← zpow_add₀ two_ne_zero, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    congr 2; ring
  have hback : (r : ℝ) * 2 ^ (L - 23) = (s.natAbs : ℝ) * 2 ^ q := by
    rw [← hr, mul_assoc, ← zpow_add₀ two_ne_zero, show (23 : ℤ) - L + (L - 23) = 0 by ring, zpow_zero, mul_one]
  have r24 : r < 2 ^ 24 := by
    have := mul_lt_mul_of_pos_right hi (by positivity : (0 : ℝ) < 2 ^ ((23 : ℤ) - L))
    rw [hr, ← zpow_add₀ two_ne_zero, show L + 1 + (23 - L) = ((24 : Nat) : ℤ) by push_cast; ring, zpow_natCast] at this
    exact_mod_cast this
  have r23 (h1 : -126 < L) : 2 ^ 23 ≤ r := by
    have := mul_le_mul_of_nonneg_right (lo (by omega)) (by positivity : (0 : ℝ) ≤ 2 ^ ((23 : ℤ) - L))
    rw [hr, ← zpow_add₀ two_ne_zero, show L + (23 - L) = ((23 : Nat) : ℤ) by push_cast; ring, zpow_natCast] at this
    exact_mod_cast this
  have r0 : 0 < r := by
    have : (0 : ℝ) < r := by rw [← hr]; have : (0 : ℝ) < s.natAbs := by exact_mod_cast Int.natAbs_pos.2 hs
                             positivity
    exact_mod_cast this
  simp only [Nat.cast_ofNat, hr, Nat.floor_natCast] at hm
  have hm : f32.mag .rz (decide (s < 0)) false s.natAbs 1 q = ((L + 126) * 2 ^ 23 + r).toNat := by
    rw [show L + 126 = L + 127 - 1 by ring]; exact hm
  obtain ⟨g1, g2⟩ := Float.f32_signed_place (decide (s < 0)) (by omega) hLu r24 r23
  refine ⟨_, ?_, g1, ?_⟩
  · have hb : ((L + 126) * 2 ^ 23 + (r : ℤ)).toNat ≤ f32.maxFin := by change _ ≤ 2139095039; omega
    have hz : ((L + 126) * 2 ^ 23 + (r : ℤ)).toNat ≠ 0 := by omega
    simp only [roundD, ite_eq_right hs, show mode f32 = .rz from rfl, hm, ite_eq_left hb, ite_eq_right hz]
  · unfold val at h ⊢
    rw [g2, mul_assoc, hback, ← h, ← mul_assoc]
    congr 1
    have hs' : s = (if s < 0 then (-1 : ℤ) else 1) * s.natAbs := by split <;> omega
    simpa using (congrArg (fun n : ℤ => (n : ℝ)) hs').symm

/-! ## The step -/

open private List.toChunks.go from Batteries.Data.List.Basic in
/-- A full chunk is not cut. -/
theorem one_chunk {α : Type} {n : Nat} {xs : List α} (hlen : xs.length = n) (hn : 0 < n) : xs.toChunks n = [xs] := by
  obtain _ | n := n
  · omega
  obtain _ | ⟨x, xs⟩ := xs
  · simp at hlen
  have go : ∀ (ys : List α) (acc : Array α) (out : Array (List α)), acc.size + ys.length = n + 1 → 0 < acc.size → List.toChunks.go (n + 1) ys acc out = (out.push (acc.toList ++ ys)).toList := by
    intro ys
    induction ys with
    | nil => intro acc out _ _; unfold List.toChunks.go; simp
    | cons y ys ih =>
      intro acc out len pos
      unfold List.toChunks.go
      simp only [List.length_cons] at len
      rw [ite_eq_right (by simp; omega), ih _ _ (by simp; omega) (by simp)]
      simp
  change List.toChunks.go (n + 1) xs #[x] #[] = _
  rw [go xs #[x] #[] (by simp at hlen ⊢; omega) (by simp)]
  simp

variable {a b : Nat → Nat} {c : Nat}

/-- One step, with its terms. -/
theorem unfolded (ha : ∀ i < 32, (e4m3.ex false (a i)).fin = true) (hb : ∀ i < 32, (e4m3.ex false (b i)).fin = true) :
    dot core blackwell [] [] ⟨(List.range 32).map a, operand_length⟩ ⟨(List.range 32).map b, operand_length⟩ c =
      addChunk f32 false 25 (-133) c ((List.range 32).map fun i => (item (a i)).mul (item (b i))) := by
  have products : (((List.range 32).map a).zip ((List.range 32).map b)).mapM (fun x => (e4m3.decode x.1).bind fun y => (e4m3.decode x.2).bind fun z => some (y.mul z)) = some ((List.range 32).map fun i => (item (a i)).mul (item (b i))) := by
    rw [List.zip_map', List.mapM_map]
    refine Front.mapM_some fun i hi => ?_
    have hi := List.mem_range.1 hi
    simp [(item_facts (ha i hi)).1, (item_facts (hb i hi)).1]
  have ka : core.a.decode = e4m3.decode := rfl
  have kb : core.b.decode = e4m3.decode := rfl
  unfold dot
  simp only [ka, kb, Option.bind_eq_bind, Option.pure_def, products, Option.bind_some, Key.terms, show core.scale = none from rfl, show blackwell.group = none from rfl, show 8 * blackwell.chunk / core.a.bits / (none : Option Nat).getD 1 = 32 from rfl,
    one_chunk (show (((List.range 32).map fun i => (item (a i)).mul (item (b i))).map (·, false)).length = 32 by simp) (by decide), List.foldlM_cons, List.foldlM_nil, plain_anchors, List.map_nil, List.foldl_nil]
  simp only [List.map_map, Function.comp_def]
  exact bind_pure (m := Option) _

/-- The size of a step's products. -/
noncomputable def weigh (a b : Nat → Nat) : ℝ := ∑ i ∈ range 32, size (a i) * size (b i)

/-- **One step**, from a finite running sum `c`: finite, no larger than its terms' sizes, and near the exact sum; exact where the products have no size. -/
theorem step_error (ha : ∀ i < 32, (e4m3.ex false (a i)).fin = true) (hb : ∀ i < 32, (e4m3.ex false (b i)).fin = true) (fc : (f32.ex false c).fin = true) {S : ℝ} (small : S < 2 ^ 127) (hS : |val f32 c| + weigh a b ≤ S) :
    ∃ d, dot core blackwell [] [] ⟨(List.range 32).map a, operand_length⟩ ⟨(List.range 32).map b, operand_length⟩ c = some d ∧ (f32.ex false d).fin = true ∧
      |val f32 d| ≤ |val f32 c| + weigh a b ∧
      |val f32 d - (val f32 c + ∑ i ∈ range 32, val e4m3 (a i) * val e4m3 (b i))| ≤ if weigh a b = 0 then 0 else 36 / 2 ^ 25 * S := by
  rw [unfolded ha hb]
  set τ := fun i => (item (a i)).mul (item (b i)) with hτ
  obtain ⟨t, ht⟩ := Fmt.decode_fin fc
  have wn (i : Nat) : 0 ≤ size (a i) * size (b i) := mul_nonneg (size_nonneg _) (size_nonneg _)
  have w0 : 0 ≤ weigh a b := Finset.sum_nonneg fun i _ => wn i
  have hreal {i : Nat} (hi : i < 32) : amount (τ i) = val e4m3 (a i) * val e4m3 (b i) := by
    simp only [hτ, amount_mul, (item_facts (ha i hi)).2.2.1, (item_facts (hb i hi)).2.2.1]
  have hle {i : Nat} (hi : i < 32) : |amount (τ i)| ≤ size (a i) * size (b i) := by
    rw [hreal hi, abs_mul]; exact mul_le_mul (le_size _) (le_size _) (abs_nonneg _) (size_nonneg _)
  have cs : |val f32 c| ≤ S := (le_add_of_nonneg_right w0).trans hS
  have hsig {i : Nat} (hi : i < 32) (hs : (τ i).sig ≠ 0) : (2 : ℝ) ^ (τ i).exp ≤ size (a i) * size (b i) := by
    have h1 : (item (a i)).sig ≠ 0 := by rintro h; simp [hτ, Term.mul, h] at hs
    have h2 : (item (b i)).sig ≠ 0 := by rintro h; simp [hτ, Term.mul, h] at hs
    simp only [hτ, Term.mul]; rw [zpow_add₀ two_ne_zero]
    exact mul_le_mul ((item_facts (ha i hi)).2.2.2 h1) ((item_facts (hb i hi)).2.2.2 h2) (by positivity) (size_nonneg _)
  have one {i : Nat} (hi : i < 32) : size (a i) * size (b i) ≤ weigh a b := Finset.single_le_sum (f := fun i => size (a i) * size (b i)) (fun i _ => wn i) (Finset.mem_range.2 hi)
  have frac {i : Nat} (hi : i < 32) : (τ i).frac ≤ 25 := by
    change (item (a i)).frac + (item (b i)).frac ≤ 25; rw [(item_facts (ha i hi)).2.1, (item_facts (hb i hi)).2.1]; decide
  have toSum (f : Nat → ℝ) : ((List.range 32).map f).sum = ∑ i ∈ range 32, f i := by rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  have run {z : ℤ × ℤ} (hz : fused 25 (-133) (t :: (List.range 32).map τ) = z) : addChunk f32 false 25 (-133) c ((List.range 32).map τ) = roundD false f32 z.1 z.2 := by
    simp only [addChunk, show (Elt.fl f32).decode c = some t from ht, Option.bind_eq_bind, Option.bind_some, hz]
  obtain ⟨-, exp0, -⟩ := Fmt.decode_place ht
  have frac0 := (Fmt.decode_place ht).1
  change t.frac = 23 at frac0
  change -126 ≤ t.exp at exp0
  by_cases h0 : weigh a b = 0
  · -- nothing is added
    have hz : ∀ i < 32, size (a i) * size (b i) = 0 := fun i hi => le_antisymm ((one hi).trans h0.le) (wn i)
    have hA := fused_zero (F := 25) (lo := -133) (t := t) (ps := (List.range 32).map τ) (by omega) (by omega) fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      by_contra hs
      have := hsig (List.mem_range.1 hi) hs
      rw [hz i (List.mem_range.1 hi)] at this
      exact absurd this (not_le.2 (by positivity))
    generalize hf : fused 25 (-133) (t :: (List.range 32).map τ) = z at hA
    obtain ⟨d, h1, h2, h3⟩ := roundD_exact (s := z.1) (q := z.2) fc (cs.trans_lt small) (hA.trans (Fmt.signed_decode ht).symm)
    refine ⟨d, (run hf).trans h1, h2, by rw [h3, h0, add_zero], ?_⟩
    rw [ite_eq_left h0, h3, Finset.sum_eq_zero fun i hi => ?_, add_zero, sub_self, abs_zero]
    have hi := Finset.mem_range.1 hi
    exact abs_eq_zero.1 (le_antisymm (by rw [← hreal hi]; exact (hle hi).trans (hz i hi).le) (abs_nonneg _))
  have low : (2 : ℝ) ^ (-126 : ℤ) ≤ S := by
    obtain ⟨i, h32, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    have := mul_le_mul (size_ge (left_ne_zero_of_mul hi)) (size_ge (right_ne_zero_of_mul hi)) (by positivity) (size_nonneg _)
    refine le_trans ?_ (this.trans ((one (Finset.mem_range.1 h32)).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans hS)))
    rw [← zpow_add₀ two_ne_zero]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hp : ∀ x ∈ (List.range 32).map τ, x.frac ≤ 25 ∧ (x.sig ≠ 0 → (2 : ℝ) ^ (-126 : ℤ) ≤ S ∧ (2 : ℝ) ^ x.exp ≤ S) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have hi := List.mem_range.1 hi
    exact ⟨frac hi, fun hs => ⟨low, (hsig hi hs).trans ((one hi).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans hS))⟩⟩
  have hA := product_align (ps := (List.range 32).map τ) (S := S) (B := S) ht cs le_rfl hp
  have hB := fused_abs 25 (-133) (t :: (List.range 32).map τ)
  generalize hz : fused 25 (-133) (t :: (List.range 32).map τ) = z at hA hB
  have run := run hz
  obtain ⟨s, q⟩ := z
  simp only at hA hB run
  obtain ⟨hgrid, herr⟩ := hA
  have hsum : ((List.range 32).map τ).map (fun x => (x.sig : ℝ) * 2 ^ (x.exp - x.frac : ℤ)) = (List.range 32).map fun i => amount (τ i) := by rw [List.map_map]; rfl
  have habs : ((List.range 32).map τ).map (fun x => (x.sig.natAbs : ℝ) * 2 ^ (x.exp - x.frac : ℤ)) = (List.range 32).map fun i => |amount (τ i)| := by
    rw [List.map_map]; refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, amount, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ ((τ i).exp - (τ i).frac : ℤ))]; simp
  have hmag : (s.natAbs : ℝ) * 2 ^ q ≤ |val f32 c| + weigh a b := by
    refine hB.trans ?_
    rw [List.map_cons, List.sum_cons, habs, toSum, ← (Fmt.abs_decode ht).2]
    exact add_le_add_right (Finset.sum_le_sum fun i hi => hle (Finset.mem_range.1 hi)) _
  have hex : ((List.range 32).map fun i => amount (τ i)).sum = ∑ i ∈ range 32, val e4m3 (a i) * val e4m3 (b i) := by
    rw [toSum]; exact Finset.sum_congr rfl fun i hi => hreal (Finset.mem_range.1 hi)
  rw [hsum, hex, List.length_map, List.length_range] at herr
  obtain ⟨d, hd, fd, top, hround⟩ := roundD_error (s := s) (q := q) ((hmag.trans hS).trans_lt small)
  refine ⟨d, run.trans hd, fd, top.trans hmag, ?_⟩
  rw [ite_eq_right h0]
  refine (abs_sub_le _ ((s : ℝ) * 2 ^ q) _).trans ((add_le_add (hround S (hmag.trans hS) hgrid) herr).trans (le_of_eq ?_))
  push_cast; ring

end Lachesis.GemmListener
