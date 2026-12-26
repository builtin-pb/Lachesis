import Kernels.MegaMoeEightGpus.NearDot

/-! # The bound: one number of a matrix product

A step adds 32 scaled products to the running sum: each is cut at 25 bits below the largest place, 32 cuts at most, and the sum to the 24 bits of f32, so a step loses at most `36 / 2 ^ 25` of the terms' total size. -/

namespace Lachesis.MegaMoeEightGpus.Near
open Front Numerics
open Lachesis.Float (e4m3 e2m1 f32 bf16 Term Fmt Scale)
open Lachesis.MegaMoeEightGpus.Work (value size scale)
open Finset (range)

-- `2 ^ 126` is not to be multiplied out.
attribute [local irreducible] npowRec

/-! ## One step of 32 products -/

/-- The two types of weights, and the row's. -/
def Small (a : Fmt) : Prop := a = e4m3 ∨ a = e2m1

/-- The term of a number, and of a scale's byte. -/
def item (a : Fmt) (w : ℕ) : Term := (a.decode w).getD ⟨0, 0, 0⟩
def gain (x : ℕ) : Term := ⟨1, (x : ℤ) - 127, 0⟩
noncomputable def real (t : Term) : ℝ := (t.sig : ℝ) * 2 ^ (t.exp - t.frac : ℤ)

theorem real_mul (s t : Term) : real (s.mul t) = real s * real t := by
  unfold real Term.mul
  rw [Int.cast_mul, Nat.cast_add, show s.exp + t.exp - ((s.frac : ℤ) + t.frac) = (s.exp - s.frac) + (t.exp - t.frac) by omega, zpow_add₀ two_ne_zero]
  ring

theorem real_gain (x : ℕ) : real (gain x) = scale x := by unfold real gain scale; simp

theorem item_facts {a : Fmt} (ha : Small a) {w : ℕ} (h : (a.ex false w).fin = true) : a.decode w = some (item a w) ∧ (item a w).frac ≤ 3 ∧ real (item a w) = value a w ∧ ((item a w).sig ≠ 0 → (2 : ℝ) ^ (item a w).exp ≤ size a w) := by
  obtain ⟨t, ht⟩ := Fmt.decode_fin h
  have e : item a w = t := by unfold item; rw [ht]; rfl
  rw [e]
  have hv := Fmt.signed_decode ht
  obtain ⟨h1, -, h2⟩ := Fmt.decode_place ht
  refine ⟨ht, by rw [h1]; rcases ha with rfl | rfl <;> decide, hv.symm, fun hs => ?_⟩
  have hne : value a w ≠ 0 := by unfold value; rw [hv]; exact mul_ne_zero (by exact_mod_cast hs) (by positivity)
  unfold size; rw [ite_eq_right hne]
  refine h2.trans (max_le_max le_rfl (le_of_eq ?_))
  rcases ha with rfl | rfl
  · rw [show (e4m3.exponentBias : ℤ) = 7 from rfl, ite_eq_left rfl]; norm_num
  · rw [show (e2m1.exponentBias : ℤ) = 1 from rfl, ite_eq_right (by decide)]; norm_num

theorem size_nonneg (a : Fmt) (w : ℕ) : 0 ≤ size a w := by unfold size; split <;> positivity
theorem le_size (a : Fmt) (w : ℕ) : |value a w| ≤ size a w := by
  unfold size; split
  · rename_i h; rw [h, abs_zero]
  · exact le_max_left ..
theorem scale_pos (x : ℕ) : 0 < scale x := by unfold scale; positivity

open private List.toChunks.go from Batteries.Data.List.Basic in
/-- A chunk that has room is not cut. -/
theorem uncut {α : Type} {n : ℕ} {xs : List α} (hlen : xs.length ≤ n) (hn : 0 < xs.length) : xs.toChunks n = [xs] := by
  obtain _ | n := n
  · omega
  obtain _ | ⟨x, xs⟩ := xs
  · simp at hn
  have go : ∀ (ys : List α) (acc : Array α) (out : Array (List α)), acc.size + ys.length ≤ n + 1 → 0 < acc.size → List.toChunks.go (n + 1) ys acc out = (out.push (acc.toList ++ ys)).toList := by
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

theorem plain_filter (ps : ℕ → Term) : ((List.range 32).map fun i => (ps i, false)).filter (·.2) = [] := by
  refine List.filter_eq_nil_iff.2 fun x hx => ?_
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; simp

theorem mapM_some' {α β : Type} {f : α → Option β} {g : α → β} : ∀ {l : List α}, (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | x :: l, h => by rw [List.mapM_cons, h x (.head _), mapM_some' fun y hy => h y (.tail _ hy)]; rfl

variable {t : Fmt} {a b : ℕ → ℕ} {u v c : ℕ}

/-- One step, with its terms. -/
theorem unfolded (h : Small t) (ha : ∀ i < 32, (t.ex false (a i)).fin = true) (hb : ∀ i < 32, (e4m3.ex false (b i)).fin = true) (hu : u ≠ 255) (hv : v ≠ 255) :
    dot (core t) blackwell [u] [v] ⟨(List.range 32).map a, operand_length⟩ ⟨(List.range 32).map b, operand_length⟩ c =
      addChunk f32 false 25 (-133) c ((List.range 32).map fun i => ((item t (a i)).mul (item e4m3 (b i))).mul ((gain u).mul (gain v))) := by
  have products : (((List.range 32).map a).zip ((List.range 32).map b)).mapM (fun x => (t.decode x.1).bind fun y => (e4m3.decode x.2).bind fun z => some (y.mul z)) = some ((List.range 32).map fun i => (item t (a i)).mul (item e4m3 (b i))) := by
    rw [List.zip_map', List.mapM_map]
    refine mapM_some' fun i hi => ?_
    have hi := List.mem_range.1 hi
    simp [(item_facts h (ha i hi)).1, (item_facts (.inl rfl) (hb i hi)).1]
  have scales : ([u].zip [v]).mapM (fun x => (Scale.ue8m0.decode x.1).bind fun y => (Scale.ue8m0.decode x.2).bind fun z => some (y.mul z)) = some [(gain u).mul (gain v)] := by
    simp [Scale.decode, hu, hv, gain]
  have ka : (core t).a.decode = t.decode := rfl
  have kb : (core t).b.decode = e4m3.decode := rfl
  unfold dot
  simp only [ka, kb, Option.bind_eq_bind, Option.pure_def, products, Option.bind_some, Key.terms, show (core t).scale = some (.ue8m0, 32) from rfl, show blackwell.group = none from rfl, scales]
  have terms : (((List.range 32).map fun i => (item t (a i)).mul (item e4m3 (b i))).zipIdx).mapM (fun x => ([(gain u).mul (gain v)][x.2 / 32]?).bind fun s => some (x.1.mul s, false)) = some ((List.range 32).map fun i => (((item t (a i)).mul (item e4m3 (b i))).mul ((gain u).mul (gain v)), false)) := by
    have e : ((List.range 32).map fun i => (item t (a i)).mul (item e4m3 (b i))).zipIdx = (List.range 32).map fun i => ((item t (a i)).mul (item e4m3 (b i)), i) := by
      apply List.ext_getElem?
      intro i
      simp only [List.getElem?_zipIdx, List.getElem?_map]
      by_cases hi : i < 32
      · simp [List.getElem?_range hi]
      · simp [List.getElem?_eq_none, hi]
    rw [e, List.mapM_map]
    refine mapM_some' fun i hi => ?_
    have hi := List.mem_range.1 hi
    simp only [Function.comp_def, show i / 32 = 0 by omega, List.getElem?_cons_zero, Option.bind_some]
  rw [terms]
  have room : 32 ≤ 8 * blackwell.chunk / (core t).a.bits / (none : Option ℕ).getD 1 := by rcases h with rfl | rfl <;> decide
  have cut := uncut (n := 8 * blackwell.chunk / (core t).a.bits / (none : Option ℕ).getD 1) (xs := (List.range 32).map fun i => (((item t (a i)).mul (item e4m3 (b i))).mul ((gain u).mul (gain v)), false)) (by simpa using room) (by simp)
  simp only [Option.bind_some]
  rw [cut]
  simp only [List.foldlM_cons, List.foldlM_nil, plain_filter, List.map_nil, List.foldl_nil, List.map_map, Function.comp_def]
  exact bind_pure (m := Option) _

/-- **One step of 32 scaled products**, from a finite running sum `c`: finite, no larger than its terms' sizes, and near the exact sum. -/
theorem step_error (h : Small t) (ha : ∀ i < 32, (t.ex false (a i)).fin = true) (hb : ∀ i < 32, (e4m3.ex false (b i)).fin = true) (hu : u ≠ 255) (hv : v ≠ 255) (fc : (f32.ex false c).fin = true) {S : ℝ} (small : S < 2 ^ 127) (low : (2 : ℝ) ^ (-126 : ℤ) ≤ S)
    (hS : |value f32 c| + ∑ i ∈ range 32, (size t (a i) * scale u) * (size e4m3 (b i) * scale v) ≤ S) :
    ∃ d, dot (core t) blackwell [u] [v] ⟨(List.range 32).map a, operand_length⟩ ⟨(List.range 32).map b, operand_length⟩ c = some d ∧ (f32.ex false d).fin = true ∧
      |value f32 d| ≤ |value f32 c| + ∑ i ∈ range 32, (size t (a i) * scale u) * (size e4m3 (b i) * scale v) ∧
      |value f32 d - (value f32 c + ∑ i ∈ range 32, (value t (a i) * scale u) * (value e4m3 (b i) * scale v))| ≤ 36 / 2 ^ 25 * S := by
  rw [unfolded h ha hb hu hv]
  set τ := fun i => ((item t (a i)).mul (item e4m3 (b i))).mul ((gain u).mul (gain v)) with hτ
  obtain ⟨o, ho⟩ := Fmt.decode_fin fc
  have wn (i : ℕ) : 0 ≤ (size t (a i) * scale u) * (size e4m3 (b i) * scale v) := mul_nonneg (mul_nonneg (size_nonneg _ _) (scale_pos _).le) (mul_nonneg (size_nonneg _ _) (scale_pos _).le)
  have hreal {i : ℕ} (hi : i < 32) : real (τ i) = (value t (a i) * scale u) * (value e4m3 (b i) * scale v) := by
    simp only [hτ, real_mul, real_gain, (item_facts h (ha i hi)).2.2.1, (item_facts (.inl rfl) (hb i hi)).2.2.1]; ring
  have hle {i : ℕ} (hi : i < 32) : |real (τ i)| ≤ (size t (a i) * scale u) * (size e4m3 (b i) * scale v) := by
    rw [hreal hi, abs_mul, abs_mul, abs_mul, abs_of_pos (scale_pos u), abs_of_pos (scale_pos v)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_size _ _) (scale_pos _).le) (mul_le_mul_of_nonneg_right (le_size _ _) (scale_pos _).le) (mul_nonneg (abs_nonneg _) (scale_pos _).le) (mul_nonneg (size_nonneg _ _) (scale_pos _).le)
  have cs : |value f32 c| ≤ S := le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => wn i)) hS
  -- the window
  have hp : ∀ x ∈ (List.range 32).map τ, x.frac ≤ 25 ∧ (x.sig ≠ 0 → (2 : ℝ) ^ (-126 : ℤ) ≤ S ∧ (2 : ℝ) ^ x.exp ≤ S) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have hi := List.mem_range.1 hi
    obtain ⟨-, f1, -, p1⟩ := item_facts h (ha i hi)
    obtain ⟨-, f2, -, p2⟩ := item_facts (.inl rfl) (hb i hi)
    refine ⟨by change (item t (a i)).frac + (item e4m3 (b i)).frac + (0 + 0) ≤ 25; omega, fun hs => ⟨low, ?_⟩⟩
    simp only [hτ, Term.mul, gain] at hs ⊢
    have h1 : (item t (a i)).sig ≠ 0 := by rintro h; simp [h] at hs
    have h2 : (item e4m3 (b i)).sig ≠ 0 := by rintro h; simp [h] at hs
    have one := Finset.single_le_sum (f := fun i => (size t (a i) * scale u) * (size e4m3 (b i) * scale v)) (fun i _ => wn i) (Finset.mem_range.2 hi)
    refine le_trans (le_of_eq_of_le ?_ (mul_le_mul (mul_le_mul_of_nonneg_right (p1 h1) (scale_pos u).le) (mul_le_mul_of_nonneg_right (p2 h2) (scale_pos v).le) (by have := scale_pos v; positivity) (mul_nonneg (size_nonneg _ _) (scale_pos _).le))) (one.trans (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hS))
    unfold scale
    rw [← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero]; congr 1; ring
  have hA := product_align (ps := (List.range 32).map τ) (S := S) (B := S) ho cs le_rfl hp
  have hB := fused_abs 25 (-133) (o :: (List.range 32).map τ)
  generalize hz : fused 25 (-133) (o :: (List.range 32).map τ) = z at hA hB
  obtain ⟨s, q⟩ := z
  simp only at hA hB
  obtain ⟨hgrid, herr⟩ := hA
  have hsum : ((List.range 32).map τ).map (fun x => (x.sig : ℝ) * 2 ^ (x.exp - x.frac : ℤ)) = (List.range 32).map fun i => real (τ i) := by rw [List.map_map]; rfl
  have habs : ((List.range 32).map τ).map (fun x => (x.sig.natAbs : ℝ) * 2 ^ (x.exp - x.frac : ℤ)) = (List.range 32).map fun i => |real (τ i)| := by
    rw [List.map_map]; refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, real, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ ((τ i).exp - (τ i).frac : ℤ))]; simp
  have toSum (f : ℕ → ℝ) : ((List.range 32).map f).sum = ∑ i ∈ range 32, f i := by rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  have hmag : (s.natAbs : ℝ) * 2 ^ q ≤ |value f32 c| + ∑ i ∈ range 32, (size t (a i) * scale u) * (size e4m3 (b i) * scale v) := by
    refine hB.trans ?_
    rw [List.map_cons, List.sum_cons, habs, toSum, ← (Fmt.abs_decode ho).2]
    exact add_le_add_right (Finset.sum_le_sum fun i hi => hle (Finset.mem_range.1 hi)) _
  have hex : ((List.range 32).map fun i => real (τ i)).sum = ∑ i ∈ range 32, (value t (a i) * scale u) * (value e4m3 (b i) * scale v) := by
    rw [toSum]; exact Finset.sum_congr rfl fun i hi => hreal (Finset.mem_range.1 hi)
  rw [hsum, hex, List.length_map, List.length_range] at herr
  obtain ⟨d, hd, fd, top, hround⟩ := roundD_error (s := s) (q := q) ((hmag.trans hS).trans_lt small)
  refine ⟨d, ?_, fd, top.trans hmag, ?_⟩
  · simp only [addChunk, show (Elt.fl f32).decode c = some o from ho, Option.bind_eq_bind, Option.bind_some, hz]
    exact hd
  · have h1 := hround S (hmag.trans hS) hgrid
    refine (abs_sub_le _ ((s : ℝ) * 2 ^ q) _).trans ((add_le_add h1 herr).trans (le_of_eq ?_))
    push_cast; ring

/-! ## The running sum -/

theorem zero_word : (f32.ex false 0).fin = true ∧ value f32 0 = 0 := by
  refine ⟨rfl, ?_⟩
  unfold value; rw [show f32.ex false 0 = Float.Ex.num false 0 1 (-149) from rfl]; simp [Float.Ex.toRat]

/-- **A number of a product after `k` steps** is finite, no larger than its terms' sizes, and off by at most `36 / 2 ^ 25` of all the sizes a step, and a little for underflow. -/
theorem product_near (h : Small t) {w wS x xS : ℕ → ℕ} {K : ℕ} (hw : ∀ q < 32 * K, (t.ex false (w q)).fin = true ∧ wS (q / 32) < 255) (hx : ∀ q < 32 * K, (e4m3.ex false (x q)).fin = true ∧ xS (q / 32) < 255)
    {B : ℝ} (hB : ∑ q ∈ range (32 * K), (size t (w q) * scale (wS (q / 32))) * (size e4m3 (x q) * scale (xS (q / 32))) ≤ B) (room : B ≤ 2 ^ 100) :
    ∃ s, product t (32 * K) w wS x xS = some s ∧ (f32.ex false s).fin = true ∧ |value f32 s| ≤ B ∧
      |value f32 s - ∑ q ∈ range (32 * K), (value t (w q) * scale (wS (q / 32))) * (value e4m3 (x q) * scale (xS (q / 32)))| ≤ K * (36 / 2 ^ 25 * (B + 1 / 2 ^ 126)) := by
  set τ := fun q => (value t (w q) * scale (wS (q / 32))) * (value e4m3 (x q) * scale (xS (q / 32))) with hτ
  set σ := fun q => (size t (w q) * scale (wS (q / 32))) * (size e4m3 (x q) * scale (xS (q / 32))) with hσ
  have σ0 : ∀ q, 0 ≤ σ q := fun q => mul_nonneg (mul_nonneg (size_nonneg _ _) (scale_pos _).le) (mul_nonneg (size_nonneg _ _) (scale_pos _).le)
  have B0 : 0 ≤ B := (Finset.sum_nonneg fun i _ => σ0 i).trans hB
  have hsm : B + 1 / 2 ^ 126 < 2 ^ 127 := by
    have h1 : (1 : ℝ) / 2 ^ 126 < 1 := by norm_num
    have h3 : (2 : ℝ) ^ 100 + 1 < 2 ^ 127 := by norm_num
    linarith
  have low : (2 : ℝ) ^ (-126 : ℤ) ≤ B + 1 / 2 ^ 126 := by
    rw [show (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 126 by rw [zpow_neg, one_div]; rfl]; linarith
  let F := fun (c q : ℕ) => dot (core t) blackwell [wS q] [xS q] ⟨(List.range 32).map fun j => w (32 * q + j), operand_length⟩ ⟨(List.range 32).map fun j => x (32 * q + j), operand_length⟩ c
  have run : ∀ q ≤ K, ∃ s, (List.range q).foldlM F 0 = some s ∧ (f32.ex false s).fin = true ∧ |value f32 s| ≤ ∑ i ∈ range (32 * q), σ i ∧ |value f32 s - ∑ i ∈ range (32 * q), τ i| ≤ q * (36 / 2 ^ 25 * (B + 1 / 2 ^ 126)) := by
    intro q
    induction q with
    | zero => intro _; exact ⟨0, rfl, zero_word.1, by simp [zero_word.2], by simp [zero_word.2]⟩
    | succ q ih =>
      intro hq
      obtain ⟨s, h1, h2, h3, h4⟩ := ih (by omega)
      have split (f : ℕ → ℝ) : ∑ i ∈ range (32 * (q + 1)), f i = ∑ i ∈ range (32 * q), f i + ∑ i ∈ range 32, f (32 * q + i) := by rw [Nat.mul_succ, Finset.sum_range_add]
      have hj {i : ℕ} (hi : i < 32) : (32 * q + i) / 32 = q := by omega
      have e1 : ∑ i ∈ range 32, σ (32 * q + i) = ∑ i ∈ range 32, (size t (w (32 * q + i)) * scale (wS q)) * (size e4m3 (x (32 * q + i)) * scale (xS q)) :=
        Finset.sum_congr rfl fun i hi => by simp only [hσ]; rw [hj (Finset.mem_range.1 hi)]
      have e2 : ∑ i ∈ range 32, τ (32 * q + i) = ∑ i ∈ range 32, (value t (w (32 * q + i)) * scale (wS q)) * (value e4m3 (x (32 * q + i)) * scale (xS q)) :=
        Finset.sum_congr rfl fun i hi => by simp only [hτ]; rw [hj (Finset.mem_range.1 hi)]
      have all : ∑ i ∈ range (32 * (q + 1)), σ i ≤ B := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i _ _ => σ0 i).trans hB
      rw [split, e1] at all
      obtain ⟨d, g1, g2, g3, g4⟩ := step_error h (a := fun i => w (32 * q + i)) (b := fun i => x (32 * q + i)) (u := wS q) (v := xS q) (S := B + 1 / 2 ^ 126)
        (fun i hi => (hw _ (by omega)).1) (fun i hi => (hx _ (by omega)).1) (by have := (hw (32 * q) (by omega)).2; rw [Nat.mul_div_cancel_left _ (by decide)] at this; omega) (by have := (hx (32 * q) (by omega)).2; rw [Nat.mul_div_cancel_left _ (by decide)] at this; omega) h2 hsm
        low ((add_le_add_left h3 _).trans (all.trans (le_add_of_nonneg_right (by positivity))))
      refine ⟨d, ?_, g2, ?_, ?_⟩
      · rw [List.range_succ, List.foldlM_append, h1]; exact (bind_pure (m := Option) _).trans g1
      · rw [split, e1]; exact g3.trans (add_le_add_left h3 _)
      · rw [split, e2]
        calc _ ≤ _ := abs_sub_le _ (value f32 s + ∑ i ∈ range 32, (value t (w (32 * q + i)) * scale (wS q)) * (value e4m3 (x (32 * q + i)) * scale (xS q))) _
          _ ≤ 36 / 2 ^ 25 * (B + 1 / 2 ^ 126) + q * (36 / 2 ^ 25 * (B + 1 / 2 ^ 126)) := add_le_add g4 (by rw [add_sub_add_right_eq_sub]; exact h4)
          _ = _ := by push_cast; ring
  obtain ⟨s, h1, h2, h3, h4⟩ := run K le_rfl
  exact ⟨s, by unfold product; rw [Nat.mul_div_cancel_left _ (by decide)]; exact h1, h2, h3.trans hB, h4⟩
end Lachesis.MegaMoeEightGpus.Near
