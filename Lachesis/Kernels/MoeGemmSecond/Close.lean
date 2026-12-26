import Kernels.MoeGemmSecond.Bound
import Proofs.Kit.Value.Round.Nearest
import Proofs.Kit.Value.Dot

/-! # The bound: one product, the running sum, the rounding -/

namespace Lachesis.MoeGemmSecond
open Front Numerics
open Lachesis.Float (e4m3 f32 bf16 Term Fmt Scale)
open Finset (range)

-- `2 ^ 126` is not to be multiplied out.
attribute [local irreducible] npowRec

/-! ## One step of 32 products -/

/-- The term of an FP8 number, and of a scale's byte. -/
def item (w : Nat) : Term := (e4m3.decode w).getD ⟨0, 0, 0⟩
def gain (x : Nat) : Term := ⟨1, (x : ℤ) - 127, 0⟩
noncomputable def real (t : Term) : ℝ := (t.sig : ℝ) * 2 ^ (t.exp - t.frac : ℤ)

theorem real_mul (s t : Term) : real (s.mul t) = real s * real t := by
  unfold real Term.mul
  rw [Int.cast_mul, Nat.cast_add, show s.exp + t.exp - ((s.frac : ℤ) + t.frac) = (s.exp - s.frac) + (t.exp - t.frac) by omega, zpow_add₀ two_ne_zero]
  ring

theorem real_gain (x : Nat) : real (gain x) = factor x := by unfold real gain factor; simp

theorem item_facts {w : Nat} (h : (e4m3.ex false w).fin = true) : e4m3.decode w = some (item w) ∧ (item w).frac = 3 ∧ real (item w) = val e4m3 w ∧ ((item w).sig ≠ 0 → (2 : ℝ) ^ (item w).exp ≤ size w) := by
  obtain ⟨t, ht⟩ := Fmt.decode_fin h
  have e : item w = t := by unfold item; rw [ht]; rfl
  rw [e]
  have hv := Fmt.signed_decode ht
  obtain ⟨h1, -, h2⟩ := Fmt.decode_place ht
  refine ⟨ht, h1, hv.symm, fun hs => ?_⟩
  have hne : val e4m3 w ≠ 0 := by unfold val; rw [hv]; exact mul_ne_zero (by exact_mod_cast hs) (by positivity)
  unfold size; rw [ite_eq_right hne]
  refine h2.trans (max_le_max le_rfl (le_of_eq ?_))
  rw [show (e4m3.exponentBias : ℤ) = 7 from rfl]; norm_num

theorem size_nonneg (w : Nat) : 0 ≤ size w := by unfold size; split <;> positivity
theorem le_size (w : Nat) : |val e4m3 w| ≤ size w := by
  unfold size; split
  · rename_i h; rw [h, abs_zero]
  · exact le_max_left ..
theorem factor_pos (x : Nat) : 0 < factor x := by unfold factor; positivity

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

theorem plain_filter (ps : Nat → Term) : ((List.range 32).map fun i => (ps i, false)).filter (·.2) = [] := by
  refine List.filter_eq_nil_iff.2 fun x hx => ?_
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; simp

variable {a b : Nat → Nat} {u v c : Nat}

/-- One step, with its terms. -/
theorem unfolded (ha : ∀ i < 32, (e4m3.ex false (a i)).fin = true) (hb : ∀ i < 32, (e4m3.ex false (b i)).fin = true) (hu : u ≠ 255) (hv : v ≠ 255) :
    dot path blackwell [u] [v] ⟨(List.range 32).map a, operand_length⟩ ⟨(List.range 32).map b, operand_length⟩ c =
      addChunk f32 false 25 (-133) c ((List.range 32).map fun i => ((item (a i)).mul (item (b i))).mul ((gain u).mul (gain v))) := by
  have products : (((List.range 32).map a).zip ((List.range 32).map b)).mapM (fun x => (e4m3.decode x.1).bind fun y => (e4m3.decode x.2).bind fun z => some (y.mul z)) = some ((List.range 32).map fun i => (item (a i)).mul (item (b i))) := by
    rw [List.zip_map', List.mapM_map]
    refine Front.mapM_some fun i hi => ?_
    have hi := List.mem_range.1 hi
    simp [(item_facts (ha i hi)).1, (item_facts (hb i hi)).1]
  have scales : ([u].zip [v]).mapM (fun x => (Scale.ue8m0.decode x.1).bind fun y => (Scale.ue8m0.decode x.2).bind fun z => some (y.mul z)) = some [(gain u).mul (gain v)] := by
    simp [Scale.decode, hu, hv, gain]
  have ka : path.a.decode = e4m3.decode := rfl
  have kb : path.b.decode = e4m3.decode := rfl
  unfold dot
  simp only [ka, kb, Option.bind_eq_bind, Option.pure_def, products, Option.bind_some, Key.terms, show path.scale = some (.ue8m0, 32) from rfl, show blackwell.group = none from rfl, scales]
  have terms : (((List.range 32).map fun i => (item (a i)).mul (item (b i))).zipIdx).mapM (fun x => ([(gain u).mul (gain v)][x.2 / 32]?).bind fun s => some (x.1.mul s, false)) = some ((List.range 32).map fun i => (((item (a i)).mul (item (b i))).mul ((gain u).mul (gain v)), false)) := by
    have e : ((List.range 32).map fun i => (item (a i)).mul (item (b i))).zipIdx = (List.range 32).map fun i => ((item (a i)).mul (item (b i)), i) := by
      apply List.ext_getElem?
      intro i
      simp only [List.getElem?_zipIdx, List.getElem?_map]
      by_cases hi : i < 32
      · simp [List.getElem?_range hi]
      · simp [List.getElem?_eq_none, hi]
    rw [e, List.mapM_map]
    refine Front.mapM_some fun i hi => ?_
    have hi := List.mem_range.1 hi
    simp only [Function.comp_def, show i / 32 = 0 by omega, List.getElem?_cons_zero, Option.bind_some]
  rw [terms]
  simp only [Option.bind_some, show 8 * blackwell.chunk / path.a.bits / (none : Option Nat).getD 1 = 32 from rfl, one_chunk (show ((List.range 32).map fun i => (((item (a i)).mul (item (b i))).mul ((gain u).mul (gain v)), false)).length = 32 by simp) (by decide), List.foldlM_cons, List.foldlM_nil, plain_filter, List.map_nil, List.foldl_nil, List.map_map, Function.comp_def]
  exact bind_pure _

/-- **One step of 32 scaled products**, from a finite running sum `c`: finite, no larger than its terms' sizes, and near the exact sum. -/
theorem step_error (ha : ∀ i < 32, (e4m3.ex false (a i)).fin = true) (hb : ∀ i < 32, (e4m3.ex false (b i)).fin = true) (hu : u ≠ 255) (hv : v ≠ 255) (fc : (f32.ex false c).fin = true) {S : ℝ} (small : S < 2 ^ 127) (low : (2 : ℝ) ^ (-126 : ℤ) ≤ S)
    (hS : |val f32 c| + ∑ i ∈ range 32, (size (a i) * factor u) * (size (b i) * factor v) ≤ S) :
    ∃ d, dot path blackwell [u] [v] ⟨(List.range 32).map a, operand_length⟩ ⟨(List.range 32).map b, operand_length⟩ c = some d ∧ (f32.ex false d).fin = true ∧
      |val f32 d| ≤ |val f32 c| + ∑ i ∈ range 32, (size (a i) * factor u) * (size (b i) * factor v) ∧
      |val f32 d - (val f32 c + ∑ i ∈ range 32, (val e4m3 (a i) * factor u) * (val e4m3 (b i) * factor v))| ≤ 36 / 2 ^ 25 * S := by
  rw [unfolded ha hb hu hv]
  set τ := fun i => ((item (a i)).mul (item (b i))).mul ((gain u).mul (gain v)) with hτ
  obtain ⟨t, ht⟩ := Fmt.decode_fin fc
  have wn (i : Nat) : 0 ≤ (size (a i) * factor u) * (size (b i) * factor v) := mul_nonneg (mul_nonneg (size_nonneg _) (factor_pos _).le) (mul_nonneg (size_nonneg _) (factor_pos _).le)
  have hreal {i : Nat} (hi : i < 32) : real (τ i) = (val e4m3 (a i) * factor u) * (val e4m3 (b i) * factor v) := by
    simp only [hτ, real_mul, real_gain, (item_facts (ha i hi)).2.2.1, (item_facts (hb i hi)).2.2.1]; ring
  have hle {i : Nat} (hi : i < 32) : |real (τ i)| ≤ (size (a i) * factor u) * (size (b i) * factor v) := by
    rw [hreal hi, abs_mul, abs_mul, abs_mul, abs_of_pos (factor_pos u), abs_of_pos (factor_pos v)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_size _) (factor_pos _).le) (mul_le_mul_of_nonneg_right (le_size _) (factor_pos _).le) (mul_nonneg (abs_nonneg _) (factor_pos _).le) (mul_nonneg (size_nonneg _) (factor_pos _).le)
  have cs : |val f32 c| ≤ S := le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => wn i)) hS
  -- the window
  have hp : ∀ x ∈ (List.range 32).map τ, x.frac ≤ 25 ∧ (x.sig ≠ 0 → (2 : ℝ) ^ (-126 : ℤ) ≤ S ∧ (2 : ℝ) ^ x.exp ≤ S) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have hi := List.mem_range.1 hi
    obtain ⟨-, f1, -, p1⟩ := item_facts (ha i hi)
    obtain ⟨-, f2, -, p2⟩ := item_facts (hb i hi)
    refine ⟨by change (item (a i)).frac + (item (b i)).frac + (0 + 0) ≤ 25; rw [f1, f2]; decide, fun hs => ⟨low, ?_⟩⟩
    simp only [hτ, Term.mul, gain] at hs ⊢
    have h1 : (item (a i)).sig ≠ 0 := by rintro h; simp [h] at hs
    have h2 : (item (b i)).sig ≠ 0 := by rintro h; simp [h] at hs
    have one := Finset.single_le_sum (f := fun i => (size (a i) * factor u) * (size (b i) * factor v)) (fun i _ => wn i) (Finset.mem_range.2 hi)
    refine le_trans (le_of_eq_of_le ?_ (mul_le_mul (mul_le_mul_of_nonneg_right (p1 h1) (factor_pos u).le) (mul_le_mul_of_nonneg_right (p2 h2) (factor_pos v).le) (by have := factor_pos v; positivity) (mul_nonneg (size_nonneg _) (factor_pos _).le))) (one.trans (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hS))
    unfold factor
    rw [← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]; congr 1; ring
  have hA := product_align (ps := (List.range 32).map τ) (S := S) (B := S) ht cs le_rfl hp
  have hB := fused_abs 25 (-133) (t :: (List.range 32).map τ)
  generalize hz : fused 25 (-133) (t :: (List.range 32).map τ) = z at hA hB
  obtain ⟨s, q⟩ := z
  simp only at hA hB
  obtain ⟨hgrid, herr⟩ := hA
  have hsum : ((List.range 32).map τ).map (fun x => (x.sig : ℝ) * 2 ^ (x.exp - x.frac : ℤ)) = (List.range 32).map fun i => real (τ i) := by rw [List.map_map]; rfl
  have habs : ((List.range 32).map τ).map (fun x => (x.sig.natAbs : ℝ) * 2 ^ (x.exp - x.frac : ℤ)) = (List.range 32).map fun i => |real (τ i)| := by
    rw [List.map_map]; refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, real, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ ((τ i).exp - (τ i).frac : ℤ))]; simp
  have toSum (f : Nat → ℝ) : ((List.range 32).map f).sum = ∑ i ∈ range 32, f i := by rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  have hmag : (s.natAbs : ℝ) * 2 ^ q ≤ |val f32 c| + ∑ i ∈ range 32, (size (a i) * factor u) * (size (b i) * factor v) := by
    refine hB.trans ?_
    rw [List.map_cons, List.sum_cons, habs, toSum, ← (Fmt.abs_decode ht).2]
    exact add_le_add_right (Finset.sum_le_sum fun i hi => hle (Finset.mem_range.1 hi)) _
  have hex : ((List.range 32).map fun i => real (τ i)).sum = ∑ i ∈ range 32, (val e4m3 (a i) * factor u) * (val e4m3 (b i) * factor v) := by
    rw [toSum]; exact Finset.sum_congr rfl fun i hi => hreal (Finset.mem_range.1 hi)
  rw [hsum, hex, List.length_map, List.length_range] at herr
  obtain ⟨d, hd, fd, top, hround⟩ := roundD_error (s := s) (q := q) ((hmag.trans hS).trans_lt small)
  refine ⟨d, ?_, fd, top.trans hmag, ?_⟩
  · simp only [addChunk, show (Elt.fl f32).decode c = some t from ht, Option.bind_eq_bind, Option.bind_some, hz]
    exact hd
  · have h1 := hround S (hmag.trans hS) hgrid
    refine (abs_sub_le _ ((s : ℝ) * 2 ^ q) _).trans ((add_le_add h1 herr).trans (le_of_eq ?_))
    push_cast; ring

/-! ## The running sum -/

/-- The least normal number of single precision. -/
noncomputable def tiny : ℝ := 2 ^ (-126 : ℤ)
theorem tiny_eq : tiny = 1 / 2 ^ 126 := by unfold tiny; rw [zpow_neg, one_div]; rfl
theorem tiny_nonneg : 0 ≤ tiny := by unfold tiny; positivity
theorem room_lt {B : ℝ} (h : B ≤ 2 ^ 126) : B + tiny < 2 ^ 127 := by
  have h1 : tiny < 1 := by rw [tiny_eq]; norm_num
  have h3 : (2 : ℝ) ^ 126 + 1 < 2 ^ 127 := by norm_num
  generalize (2 : ℝ) ^ 126 = C at *
  generalize (2 : ℝ) ^ 127 = D at *
  linarith

section
variable {k : KLaunch} {g m n : Nat}

/-- A product of the exact sum, and its size. -/
noncomputable def termAt (k : KLaunch) (g m n i : Nat) : ℝ := (val e4m3 (weightAt k g n i) * factor (weightScale k g n (i / 128))) * (val e4m3 (tokenAt k g m i) * factor (tokenScale k g m (i / 128)))
noncomputable def sizeAt (k : KLaunch) (g m n i : Nat) : ℝ := (size (weightAt k g n i) * factor (weightScale k g n (i / 128))) * (size (tokenAt k g m i) * factor (tokenScale k g m (i / 128)))

theorem bulk_eq : bulk k g m n = ∑ i ∈ range (32 * 64), sizeAt k g m n i := rfl
theorem exact_eq : exact k g m n = ∑ i ∈ range (32 * 64), termAt k g m n i := rfl
attribute [local irreducible] bulk exact

theorem sizeAt_nonneg (i : Nat) : 0 ≤ sizeAt k g m n i := mul_nonneg (mul_nonneg (size_nonneg _) (factor_pos _).le) (mul_nonneg (size_nonneg _) (factor_pos _).le)
theorem bulk_nonneg : 0 ≤ bulk k g m n := bulk_eq (k := k) ▸ Finset.sum_nonneg fun i _ => sizeAt_nonneg i

/-- **The sum after `q` steps** is finite, no larger than its products' sizes, and off by at most `36 / 2²⁵` of all sizes, and a little for underflow, a step. -/
theorem sum_close (h : Clear k g m n) : ∀ q ≤ 64, ∃ s, sum k g m n q = some s ∧ (f32.ex false s).fin = true ∧ |val f32 s| ≤ ∑ i ∈ range (32 * q), sizeAt k g m n i ∧
    |val f32 s - ∑ i ∈ range (32 * q), termAt k g m n i| ≤ q * (36 / 2 ^ 25 * (bulk k g m n + tiny)) := by
  intro q
  induction q with
  | zero =>
    intro _
    have z : val f32 0 = 0 := by unfold val; simpa using dot_zero.2
    exact ⟨0, rfl, dot_zero.1, by simp [z], by simp [z]⟩
  | succ q ih =>
    intro hq
    obtain ⟨s, h1, h2, h3, h4⟩ := ih (by omega)
    have split (f : Nat → ℝ) : ∑ i ∈ range (32 * (q + 1)), f i = ∑ i ∈ range (32 * q), f i + ∑ i ∈ range 32, f (32 * q + i) := by rw [Nat.mul_succ, Finset.sum_range_add]
    have hj {i : Nat} (hi : i < 32) : (32 * q + i) / 128 = q / 4 := by omega
    have e1 : ∑ i ∈ range 32, sizeAt k g m n (32 * q + i) = ∑ i ∈ range 32, (size (weightAt k g n (32 * q + i)) * factor (weightScale k g n (q / 4))) * (size (tokenAt k g m (32 * q + i)) * factor (tokenScale k g m (q / 4))) :=
      Finset.sum_congr rfl fun i hi => by unfold sizeAt; rw [hj (Finset.mem_range.1 hi)]
    have e2 : ∑ i ∈ range 32, termAt k g m n (32 * q + i) = ∑ i ∈ range 32, (val e4m3 (weightAt k g n (32 * q + i)) * factor (weightScale k g n (q / 4))) * (val e4m3 (tokenAt k g m (32 * q + i)) * factor (tokenScale k g m (q / 4))) :=
      Finset.sum_congr rfl fun i hi => by unfold termAt; rw [hj (Finset.mem_range.1 hi)]
    have all : ∑ i ∈ range (32 * (q + 1)), sizeAt k g m n i ≤ bulk k g m n := by
      rw [bulk_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i _ _ => sizeAt_nonneg i
    have hroom := h.room
    rw [split, e1] at all
    have hsm := room_lt hroom
    obtain ⟨d, g1, g2, g3, g4⟩ := step_error (a := fun i => weightAt k g n (32 * q + i)) (b := fun i => tokenAt k g m (32 * q + i)) (S := bulk k g m n + tiny)
      (fun i hi => h.weight _ (by omega)) (fun i hi => h.token _ (by omega)) (h.weightScale (q / 4) (by omega)) (h.tokenScale (q / 4) (by omega)) h2 hsm
      (le_add_of_nonneg_left bulk_nonneg) ((add_le_add_left h3 _).trans (all.trans (le_add_of_nonneg_right tiny_nonneg)))
    refine ⟨d, ?_, g2, ?_, ?_⟩
    · rw [sum, h1, Option.bind_some]; exact g1
    · rw [split, e1]; exact g3.trans (add_le_add_left h3 _)
    · rw [split, e2]
      calc _ ≤ _ := abs_sub_le _ (val f32 s + ∑ i ∈ range 32, (val e4m3 (weightAt k g n (32 * q + i)) * factor (weightScale k g n (q / 4))) * (val e4m3 (tokenAt k g m (32 * q + i)) * factor (tokenScale k g m (q / 4)))) _
        _ ≤ 36 / 2 ^ 25 * (bulk k g m n + tiny) + q * (36 / 2 ^ 25 * (bulk k g m n + tiny)) := add_le_add g4 (by rw [add_sub_add_right_eq_sub]; exact h4)
        _ = _ := by push_cast; ring

/-- **The product is within the allowed error of the exact element**, where nothing is a NaN and the sizes have room. -/
theorem product_close (h : Clear k g m n) : ∃ v, product k g m n = some v ∧ (bf16.ex false v).fin = true ∧ |val bf16 v - exact k g m n| ≤ allowed k g m n := by
  obtain ⟨s, h1, h2, h3, h4⟩ := sum_close h 64 le_rfl
  rw [← bulk_eq] at h3; rw [← exact_eq] at h4
  have hroom := h.room
  obtain ⟨t, ht⟩ := Fmt.decode_fin h2
  have form : f32.ex false s = .num (f32.model s).signBit t.sig.natAbs 1 (t.exp - t.frac) := by
    change f32.decode s = _ at ht
    rw [Fmt.ex, ht]; rfl
  have hs : |((Float.Ex.num (f32.model s).signBit t.sig.natAbs 1 (t.exp - t.frac)).toRat : ℝ)| ≤ 2 ^ 127 := by
    rw [← form]; exact h3.trans (hroom.trans (by norm_num))
  obtain ⟨v, round, fin, ev, -⟩ := Float.bf16_nearest _ (by decide : 0 < 1) hs
  rw [← form] at round ev
  refine ⟨v, by unfold product; rw [h1, Option.bind_some]; exact round, fin, ?_⟩
  have ev : |val bf16 v - val f32 s| ≤ |val f32 s| / 2 ^ 8 + 1 / 2 ^ 134 := ev.trans (max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity)))
  have grow : |val f32 s| ≤ |exact k g m n| + |val f32 s - exact k g m n| := by simpa using abs_add_le (exact k g m n) (val f32 s - exact k g m n)
  have tri := abs_sub_le (val bf16 v) (val f32 s) (exact k g m n)
  rw [tiny_eq] at h4
  unfold allowed
  push_cast at h4
  have h5 : (64 : ℝ) * (36 / 2 ^ 25 * (bulk k g m n + 1 / 2 ^ 126)) = 2304 / 2 ^ 25 * bulk k g m n + 2304 / 2 ^ 151 := by ring
  rw [h5] at h4
  have h6 : (2304 : ℝ) / 2 ^ 151 * (1 + 1 / 2 ^ 8) + 1 / 2 ^ 134 ≤ 1 / 2 ^ 133 := by norm_num
  have h7 : (2304 : ℝ) / 2 ^ 25 * (1 + 1 / 2 ^ 8) ≤ 73 / 2 ^ 20 := by norm_num
  have h8 := mul_le_mul_of_nonneg_right h7 (bulk_nonneg (k := k) (g := g) (m := m) (n := n))
  linarith
end
end Lachesis.MoeGemmSecond
