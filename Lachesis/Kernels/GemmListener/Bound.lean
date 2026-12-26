import Kernels.GemmListener.BoundStep
import Kernels.GemmListener.Acts
import Proofs.Kit.Value.Packed
import Proofs.Kit.Value.Round.Arithmetic

/-! # The error of a scaled sum, and two results in one word -/

namespace Lachesis.GemmListener
open Front Numerics
open Lachesis.Float (e4m3 f32 bf16 Fmt)
open Finset (range)

-- Large powers are not to be multiplied out.
attribute [local irreducible] npowRec

variable {k : KLaunch} {d : KDecoded}

/-! ## The running sum -/

theorem sum_list (f : Nat → ℝ) (n : Nat) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

theorem past {f : Nat → ℝ} {n m : Nat} (h : ∀ q, n ≤ q → f q = 0) (hm : n ≤ m) : ∑ q ∈ range m, f q = ∑ q ∈ range n, f q :=
  (Finset.sum_subset (Finset.range_mono hm) fun q _ hq => h q (by simpa using hq)).symm

section
variable {i j : Nat}

/-- A product of the exact sum, and its size: zero past the line's end. -/
noncomputable def termAt (k : KLaunch) (d : KDecoded) (i j q : Nat) : ℝ := val e4m3 (token k d i q) * val e4m3 (weight k d j q)
noncomputable def sizeAt (k : KLaunch) (d : KDecoded) (i j q : Nat) : ℝ := size (token k d i q) * size (weight k d j q)

theorem zero_num : (e4m3.ex false 0).fin = true ∧ val e4m3 0 = 0 ∧ size 0 = 0 := by
  have h : val e4m3 0 = 0 := by unfold val; rw [show e4m3.ex false 0 = .num false 0 1 (-9) from by decide]; simp [Float.Ex.toRat]
  exact ⟨by decide, h, by unfold size; rw [ite_eq_left h]⟩

theorem sizeAt_nonneg (q : Nat) : 0 ≤ sizeAt k d i j q := mul_nonneg (size_nonneg _) (size_nonneg _)
theorem sizeAt_past (q : Nat) (h : K k ≤ q) : sizeAt k d i j q = 0 := by unfold sizeAt token; rw [ite_eq_right (by omega), zero_num.2.2, zero_mul]
theorem termAt_past (q : Nat) (h : K k ≤ q) : termAt k d i j q = 0 := by unfold termAt token; rw [ite_eq_right (by omega), zero_num.2.1, zero_mul]
theorem bulk_eq : bulk k d i j = ∑ q ∈ range (K k), sizeAt k d i j q := sum_list _ _
theorem bulk_nonneg : 0 ≤ bulk k d i j := bulk_eq (k := k) ▸ Finset.sum_nonneg fun q _ => sizeAt_nonneg q

theorem sizes_le (m : Nat) : ∑ q ∈ range m, sizeAt k d i j q ≤ bulk k d i j := by
  rw [bulk_eq, ← past sizeAt_past (Nat.le_add_left (K k) m)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun q _ _ => sizeAt_nonneg q

theorem Clear.numbers (h : Clear k d i j) (q : Nat) : (e4m3.ex false (token k d i q)).fin = true ∧ (e4m3.ex false (weight k d j q)).fin = true := by
  by_cases hq : q < K k
  · exact ⟨h.row q hq, h.column q hq⟩
  · unfold token weight; rw [ite_eq_right hq, ite_eq_right hq]; exact ⟨zero_num.1, zero_num.1⟩

/-- The sizes leave room for f32, whatever the scales: there are fewer than `2 ^ 32` products, each at most `2 ^ 18`. -/
theorem Clear.bulk_lt (h : Clear k d i j) : bulk k d i j < 2 ^ 127 := by
  have h1 : bulk k d i j ≤ K k * 2 ^ 18 := by
    rw [bulk_eq]
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ 18 : ℝ) fun q _ => ?_).trans (by simp)
    exact (mul_le_mul (size_le (h.numbers q).1) (size_le (h.numbers q).2) (size_nonneg _) (by positivity)).trans (by norm_num)
  have h2 : (K k : ℝ) < 2 ^ 32 := by exact_mod_cast (Nat.mod_lt _ (by decide) : K k < 256 ^ 4)
  have h3 : (2 : ℝ) ^ 32 * 2 ^ 18 < 2 ^ 127 := by norm_num
  exact h1.trans_lt ((mul_lt_mul_of_pos_right h2 (by positivity)).trans h3)

/-- **The sum after `q` steps** is finite, no larger than its products' sizes, and off by at most `36 / 2 ^ 25` of all sizes for each step that adds something. -/
theorem sum_close (h : Clear k d i j) (q : Nat) : ∃ s,
    (List.range q).foldlM (fun c s => dot core blackwell [] [] ⟨(List.range 32).map fun q => token k d i (32 * s + q), operand_length⟩ ⟨(List.range 32).map fun q => weight k d j (32 * s + q), operand_length⟩ c) 0 = some s ∧
    (f32.ex false s).fin = true ∧ |val f32 s| ≤ ∑ q ∈ range (32 * q), sizeAt k d i j q ∧
    |val f32 s - ∑ q ∈ range (32 * q), termAt k d i j q| ≤ (min q ((K k + 31) / 32) : Nat) * (36 / 2 ^ 25 * bulk k d i j) := by
  induction q with
  | zero =>
    have z : val f32 0 = 0 := by unfold val; simpa using dot_zero.2
    exact ⟨0, rfl, dot_zero.1, by simp [z], by simp [z]⟩
  | succ q ih =>
    obtain ⟨s, h1, h2, h3, h4⟩ := ih
    have split (f : Nat → ℝ) : ∑ i ∈ range (32 * (q + 1)), f i = ∑ i ∈ range (32 * q), f i + ∑ i ∈ range 32, f (32 * q + i) := by rw [Nat.mul_succ, Finset.sum_range_add]
    have all := sizes_le (k := k) (d := d) (i := i) (j := j) (32 * (q + 1))
    rw [split] at all
    obtain ⟨v, g1, g2, g3, g4⟩ := step_error (a := fun x => token k d i (32 * q + x)) (b := fun x => weight k d j (32 * q + x)) (S := bulk k d i j)
      (fun x _ => (h.numbers _).1) (fun x _ => (h.numbers _).2) h2 h.bulk_lt ((add_le_add_left h3 _).trans all)
    refine ⟨v, ?_, g2, ?_, ?_⟩
    · rw [List.range_succ (n := q), List.foldlM_append, h1]; simpa using g1
    · rw [split]; exact g3.trans (add_le_add_left h3 _)
    · have more : (if weigh (fun x => token k d i (32 * q + x)) (fun x => weight k d j (32 * q + x)) = 0 then 0 else 36 / 2 ^ 25 * bulk k d i j) + (min q ((K k + 31) / 32) : Nat) * (36 / 2 ^ 25 * bulk k d i j) ≤ (min (q + 1) ((K k + 31) / 32) : Nat) * (36 / 2 ^ 25 * bulk k d i j) := by
        have b0 : 0 ≤ 36 / 2 ^ 25 * bulk k d i j := mul_nonneg (by positivity) bulk_nonneg
        split
        · rw [zero_add]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega)) b0
        · rename_i hw
          obtain ⟨x, hx, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
          have hx := Finset.mem_range.1 hx
          have : 32 * q + x < K k := by by_contra! hc; exact hz (sizeAt_past _ hc)
          rw [show min (q + 1) ((K k + 31) / 32) = min q ((K k + 31) / 32) + 1 by omega]
          push_cast; linarith
      rw [split]
      refine (abs_sub_le _ (val f32 s + ∑ x ∈ range 32, termAt k d i j (32 * q + x)) _).trans ((add_le_add g4 ?_).trans more)
      rw [add_sub_add_right_eq_sub]; exact h4
end

/-! ## The scaling and the last rounding -/

theorem to_bf {q v : Nat} (hg : (AluOp.fcvt (.flt f32) bf16 1 1 .rn false false false).gives [q] v) (fq : (f32.ex false q).fin = true) (hq : |val f32 q| ≤ 2 ^ 127) :
    (bf16.ex false v).fin = true ∧ |val bf16 v - val f32 q| ≤ |val f32 q| / 2 ^ 8 + 1 / 2 ^ 134 := by
  obtain ⟨t, ht⟩ := Fmt.decode_fin fq
  have form : f32.ex false q = .num (f32.model q).signBit t.sig.natAbs 1 (t.exp - t.frac) := by rw [Fmt.ex, ht]; rfl
  unfold val at hq
  rw [form] at hq
  obtain ⟨w, round, fin, ev, -⟩ := Float.bf16_nearest _ (by decide : 0 < 1) hq
  rw [← form] at round ev
  have : v = w := by
    simpa [AluOp.gives, AluOp.unspec, AluOp.apply, AluOp.lanes, CvtSrc.ex, CvtSrc.bits, cvtFtz, round] using hg
  subst this
  exact ⟨fin, ev.trans (max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity)))⟩

/-- The errors of the sum (`x` for `e`), of the two products and of the last rounding, together. -/
theorem errors {a b x e p q v n B : ℝ} (n0 : 0 ≤ n) (B0 : 0 ≤ B) (h1 : |x - e| ≤ n * (36 / 2 ^ 25 * B)) (h2 : |p - b * x| ≤ |b * x| / 2 ^ 24 + 1 / 2 ^ 150) (h3 : |q - a * p| ≤ |a * p| / 2 ^ 24 + 1 / 2 ^ 150) (h4 : |v - q| ≤ |q| / 2 ^ 8 + 1 / 2 ^ 134) :
    |v - a * (b * e)| ≤ (1 / 2 ^ 8 + 1 / 2 ^ 22) * |a * (b * e)| + 5 * n / 2 ^ 22 * (|a * b| * B) + |a| / 2 ^ 149 + 1 / 2 ^ 133 := by
  have a0 := abs_nonneg a
  have g1 : |a * (b * x) - a * (b * e)| ≤ 36 / 2 ^ 25 * (n * (|a * b| * B)) := by
    rw [← mul_sub, ← mul_sub, ← mul_assoc, abs_mul]
    exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (by ring)
  have g2 : |a * p - a * (b * x)| ≤ |a * (b * x)| / 2 ^ 24 + |a| / 2 ^ 150 := by
    rw [← mul_sub, abs_mul, abs_mul a (b * x)]
    exact (mul_le_mul_of_nonneg_left h2 a0).trans_eq (by ring)
  have w0 : 0 ≤ n * (|a * b| * B) := by positivity
  have e1 : 5 * n / 2 ^ 22 * (|a * b| * B) = 5 / 2 ^ 22 * (n * (|a * b| * B)) := by ring
  rw [e1]
  generalize n * (|a * b| * B) = W at *
  have s1 := abs_sub_abs_le_abs_sub (a * (b * x)) (a * (b * e))
  have s2 := abs_sub_abs_le_abs_sub (a * p) (a * (b * x))
  have s3 := abs_sub_abs_le_abs_sub q (a * p)
  have s4 := abs_sub_le v q (a * (b * e))
  have s5 := abs_sub_le q (a * p) (a * (b * e))
  have s6 := abs_sub_le (a * p) (a * (b * x)) (a * (b * e))
  have i0 := abs_nonneg (a * (b * e))
  norm_num at *
  have a0 := abs_nonneg a
  linarith

/-- **A clear element's sum is a number, and what the kernel makes of it is finite and within the error allowed.** -/
theorem close_sum (hK : 0 < K k ∧ 16 ∣ K k) {i j : Nat} (h : Clear k d i j) :
    ∃ x, sum k d i j = some x ∧ ∀ v, Scaled x (rowScale k d i) (columnScale k d j) v → (bf16.ex false v).fin = true ∧ |val bf16 v - ideal k d i j| ≤ allowed k d i j := by
  obtain ⟨x, h1, fx, h3, h4⟩ := sum_close h (4 * ((K k + 127) / 128))
  refine ⟨x, h1, fun v ⟨p, q, hp, hq, hv⟩ => ?_⟩
  have h3 := h3.trans (sizes_le _)
  rw [past termAt_past (by omega), show min (4 * ((K k + 127) / 128)) ((K k + 31) / 32) = (K k + 31) / 32 by omega] at h4
  have hroom := h.room
  obtain ⟨fa, fb⟩ := h.scales
  have B0 := bulk_nonneg (k := k) (d := d) (i := i) (j := j)
  have ha : |val f32 (rowScale k d i)| < 2 ^ 129 := (val_lt (by decide) fa).trans_eq (by
    rw [show f32.fracWidth = 23 from rfl, show f32.expWidth = 8 from rfl, show f32.exponentBias = 127 from rfl]; norm_num)
  unfold ideal allowed
  rw [sum_list]
  change _ ∧ |_ - _ * (_ * ∑ q ∈ range (K k), termAt k d i j q)| ≤ (_ + _) * |_ * (_ * ∑ q ∈ range (K k), termAt k d i j q)| + _ + _ + _
  generalize rowScale k d i = a at *
  generalize columnScale k d j = b at *
  -- both products have room
  have r1 : |val f32 b * val f32 x| ≤ 2 ^ 119 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)).trans (le_trans ?_ hroom)
    exact le_mul_of_one_le_left (by positivity) (le_max_left ..)
  have r2 : |val f32 a| * |val f32 b * val f32 x| ≤ 2 ^ 119 := by
    rw [abs_mul (val f32 b)]
    exact (mul_le_mul (le_max_right ..) (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)) (by positivity) (by positivity)).trans hroom
  obtain ⟨fp, ep, -⟩ := Float.f32_mul hp fb fx (r1.trans (by norm_num))
  have ep : |val f32 p - val f32 b * val f32 x| ≤ |val f32 b * val f32 x| / 2 ^ 24 + 1 / 2 ^ 150 := ep.trans (max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity)))
  have r3 : |val f32 a * val f32 p| ≤ 2 ^ 120 := by
    have t1 := abs_sub_abs_le_abs_sub (val f32 p) (val f32 b * val f32 x)
    have t2 := mul_le_mul_of_nonneg_left (show |val f32 p| ≤ (1 + 1 / 2 ^ 24) * |val f32 b * val f32 x| + 1 / 2 ^ 150 by linarith) (abs_nonneg (val f32 a))
    rw [abs_mul]
    norm_num at *
    linarith
  obtain ⟨fq, eq, -⟩ := Float.f32_mul hq fa fp r3
  have eq : |val f32 q - val f32 a * val f32 p| ≤ |val f32 a * val f32 p| / 2 ^ 24 + 1 / 2 ^ 150 := eq.trans (max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity)))
  obtain ⟨fv, ev⟩ := to_bf hv fq (by
    have t1 := abs_sub_abs_le_abs_sub (val f32 q) (val f32 a * val f32 p)
    norm_num at *
    linarith)
  exact ⟨fv, errors (by positivity) B0 h4 ep eq ev⟩

/-! ## Two results in one word -/

theorem bf_bits {e : Float.Ex} {w : Nat} (h : bf16.round .rn false false e = some w) : w < 2 ^ 16 := by
  have hi : ∀ s, bf16.inf s = some (bf16.sign s + 0x7f80) := by intro s; cases s <;> rfl
  have hs : ∀ s, bf16.sign s ≤ 2 ^ 15 := by intro s; cases s <;> decide
  have hl : bf16.low = 0 := rfl
  cases e with
  | nan c => cases c <;> simp [Fmt.round, hl] at h; rw [← h]; decide
  | inf s => simp [Fmt.round, hi, hl] at h; have := hs s; omega
  | num s n d q =>
    have := hs s
    simp only [Fmt.round, hi, show bf16.maxFin = 32639 from rfl, hl, pow_zero, mul_one, Option.map_id'] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> omega

/-- Each half of a converted pair is its own number converted, whatever the other is. -/
theorem half_gives {hi lo y i : Nat} (hg : (AluOp.fcvt (.flt f32) bf16 2 1 .rn false false false).gives [hi, lo] y) (h : i < 2) :
    (AluOp.fcvt (.flt f32) bf16 1 1 .rn false false false).gives [if i = 0 then lo else hi] (bits y (16 * i) 16) := by
  let out := fun x => bf16.round .rn false false (f32.ex false x)
  have two : (AluOp.fcvt (.flt f32) bf16 2 1 .rn false false false).lanes [hi, lo] = some (bf16, [out lo, out hi]) := by simp [AluOp.lanes, CvtSrc.bits, CvtSrc.ex, cvtFtz, out, -Nat.reducePow]
  have one (x : Nat) : (AluOp.fcvt (.flt f32) bf16 1 1 .rn false false false).lanes [x] = some (bf16, [out x]) := by simp [AluOp.lanes, CvtSrc.bits, CvtSrc.ex, cvtFtz, out, -Nat.reducePow]
  have small (n : Nat) : bits y n 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have cut (n : Nat) : bits (bits y n 16) 0 16 = bits y n 16 := by rw [bits, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (small n)]
  simp only [AluOp.gives, AluOp.unspec, AluOp.apply, two, one, show bf16.bits = 16 from rfl] at hg ⊢
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> cases hu : out lo <;> cases hv : out hi <;>
    simp [hu, hv, cut, small, -Nat.reducePow] at hg ⊢
  all_goals first | exact hg.2.2 | exact hg.2.1 | (have := bf_bits hu; have := bf_bits hv; unfold bits; omega)

/-- A word of a store buffer holds two results: the first column's in its lower half. -/
theorem two_scaled {x0 x1 a b0 b1 v : Nat} (h : Two x0 x1 a b0 b1 v) : Scaled x0 a b0 (v % 2 ^ 16) ∧ Scaled x1 a b1 (v / 2 ^ 16 % 2 ^ 16) := by
  obtain ⟨p0, q0, p1, q1, h1, h2, h3, h4, h5⟩ := h
  have l := half_gives h5 (i := 0) (by decide)
  have u := half_gives h5 (i := 1) (by decide)
  simp only [bits, Nat.mul_zero, pow_zero, Nat.div_one, Nat.mul_one, ite_true] at l u
  exact ⟨⟨p0, q0, h1, h2, l⟩, ⟨p1, q1, h3, h4, u⟩⟩

end Lachesis.GemmListener
