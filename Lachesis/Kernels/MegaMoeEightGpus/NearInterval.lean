import Kernels.MegaMoeEightGpus.NearProduct
import Kernels.MegaMoeEightGpus.NearStep

/-!
# An interval for an expert's result, with the signs kept

Before any output is seen, find the range of each group of 32 terms of the second product over all the local choices of
the approximate instructions; add those ranges in the tensor cores' order, and allow for alignment and rounding at each
step. A narrow interval can round to just one bf16 number.

The one-GPU layer and the eight-GPU one have different activations but the same arithmetic from their groups of FP8
numbers on, which is all that is here (`Kernels/MegaMoe/Accurate.lean`, `Kernels/MegaMoeEightGpus/Accurate.lean`).
-/

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace Lachesis.MoE
open Lachesis.Float (f32 bf16 e4m3)
open MegaMoeEightGpus.Work (value scale size)
open MegaMoeEightGpus.Near
open Finset (range)
noncomputable section

structure Interval where
  lo : ℝ
  hi : ℝ

namespace Interval

def zero : Interval := ⟨0, 0⟩
def Contains (I : Interval) (x : ℝ) : Prop := I.lo ≤ x ∧ x ≤ I.hi
def magnitude (I : Interval) : ℝ := max (-I.lo) I.hi
def error (I : Interval) (target : ℝ) : ℝ := max (target - I.lo) (I.hi - target)

theorem Contains.error_le {I : Interval} {x : ℝ} (h : I.Contains x) (target : ℝ) :
    |x - target| ≤ I.error target := by
  rw [_root_.abs_le]
  have l := le_max_left (target - I.lo) (I.hi - target)
  have u := le_max_right (target - I.lo) (I.hi - target)
  unfold error
  constructor <;> linarith [h.1, h.2]

theorem Contains.abs_le {I : Interval} {x : ℝ} (h : I.Contains x) : |x| ≤ I.magnitude := by
  rw [_root_.abs_le]
  have l := le_max_left (-I.lo) I.hi
  have u := le_max_right (-I.lo) I.hi
  unfold magnitude
  constructor <;> linarith [h.1, h.2]

/-- Where the interval is narrow beside the bound, the bound is at most twice the error of any run. The premise is a check
on one output: it needs the interval and the exact value, and it can fail, as where a number stands at a rounding's
threshold. -/
theorem Contains.factor_two {I : Interval} {x target : ℝ} (h : I.Contains x)
    (small : 2 * (I.hi - I.lo) ≤ I.error target) : I.error target ≤ 2 * |x - target| := by
  have gap : I.error target ≤ |x - target| + (I.hi - I.lo) := by
    apply max_le
    · linarith [neg_le_abs (x - target), h.2]
    · linarith [le_abs_self (x - target), h.1]
  linarith

def hull (xs : Set ℝ) : Interval := ⟨sInf xs, sSup xs⟩

theorem in_hull {xs : Set ℝ} {x b : ℝ} (hx : x ∈ xs) (hb : ∀ y ∈ xs, |y| ≤ b) :
    (hull xs).Contains x :=
  ⟨csInf_le ⟨-b, fun y hy => (abs_le.mp (hb y hy)).1⟩ hx,
   le_csSup ⟨b, fun y hy => (abs_le.mp (hb y hy)).2⟩ hx⟩

def add (I J : Interval) : Interval := ⟨I.lo + J.lo, I.hi + J.hi⟩
def widen (I : Interval) (e : ℝ) : Interval := ⟨I.lo - e, I.hi + e⟩

theorem Contains.add {I J : Interval} {x y : ℝ} (a : I.Contains x) (b : J.Contains y) :
    (I.add J).Contains (x + y) := ⟨add_le_add a.1 b.1, add_le_add a.2 b.2⟩

theorem Contains.widen {I : Interval} {x y e : ℝ} (a : I.Contains x) (b : |y - x| ≤ e) :
    (I.widen e).Contains y := by
  obtain ⟨l, u⟩ := _root_.abs_le.mp b
  exact ⟨by change I.lo - e ≤ y; linarith [a.1], by change y ≤ I.hi + e; linarith [a.2]⟩

/-- The bf16 range of the f32 numbers inside the interval. -/
def narrow (I : Interval) : Interval :=
  hull {y | ∃ x b, (f32.ex false x).fin = true ∧ |value f32 x| ≤ 2 ^ 127 ∧
    I.Contains (value f32 x) ∧ MegaMoeEightGpus.Narrow x b ∧ y = value bf16 b}

theorem Contains.narrow {I : Interval} {x b : ℕ} (a : I.Contains (value f32 x))
    (hx : (f32.ex false x).fin = true) (bx : |value f32 x| ≤ 2 ^ 127) (h : MegaMoeEightGpus.Narrow x b) :
    I.narrow.Contains (value bf16 b) := by
  refine in_hull (b := 2 ^ 128) ⟨x, b, hx, bx, a, h, rfl⟩ ?_
  rintro _ ⟨v, w, fv, bv, _, hv, rfl⟩
  obtain ⟨_, _, _, e⟩ := MegaMoeEightGpus.Near.narrow hv fv bv
  have := abs_sub_abs_le_abs_sub (value bf16 w) (value f32 v)
  norm_num at e bv ⊢
  linarith

/-- Addition of two intervals, rounded in single precision. -/
def plus (I J : Interval) : Interval :=
  (I.add J).widen ((I.add J).magnitude / 2 ^ 24 + 1 / 2 ^ 150)

theorem Contains.plus {I J : Interval} {x y z : ℕ} (a : I.Contains (value f32 x))
    (b : J.Contains (value f32 y)) (hx : (f32.ex false x).fin = true) (hy : (f32.ex false y).fin = true)
    (h : MegaMoeEightGpus.Plus x y z) (room : |value f32 x + value f32 y| ≤ 2 ^ 127) :
    (I.plus J).Contains (value f32 z) ∧ (f32.ex false z).fin = true ∧
    |value f32 z| ≤ |value f32 x + value f32 y| * 2 + 1 := by
  obtain ⟨_, _, w, e⟩ := MegaMoeEightGpus.Near.plus h hx hy room
  have s := a.add b
  refine ⟨s.widen (e.trans (add_le_add_left (div_le_div_of_nonneg_right s.abs_le (by positivity)) _)), w.fin o32, ?_⟩
  have := abs_sub_abs_le_abs_sub (value f32 z) (value f32 x + value f32 y)
  norm_num at e
  linarith [abs_nonneg (value f32 x + value f32 y)]

end Interval

/-! ## One expert, from its possible FP8 groups -/

open MegaMoeEightGpus (Work)
open Numerics (dot blackwell operand_length)
variable (W : Work) (h : ℕ) (R : ℕ → Set (List ℕ × ℕ))

/-- One group contributes this signed sum. Its size also accounts for
the exponents the tensor cores use for subnormals. -/
def contribution (c : ℕ) (z : List ℕ × ℕ) : ℝ :=
  ∑ i ∈ range 32, W.w₂ h (32 * c + i) * (value e4m3 (z.1.getD i 0) * scale z.2)
def mass (c : ℕ) (z : List ℕ × ℕ) : ℝ :=
  ∑ i ∈ range 32, W.w₂Size h (32 * c + i) * (size e4m3 (z.1.getD i 0) * scale z.2)

theorem contribution_le (c : ℕ) (z : List ℕ × ℕ) :
    |contribution W h c z| ≤ mass W h c z := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  unfold Work.w₂ Work.w₂Size
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (scale_pos _), abs_of_pos (scale_pos _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_size _ _) (scale_pos _).le)
    (mul_le_mul_of_nonneg_right (le_size _ _) (scale_pos _).le)
    (mul_nonneg (abs_nonneg _) (scale_pos _).le) (mul_nonneg (size_nonneg _ _) (scale_pos _).le)

/-- No nonfinite operand, and room even taking each group's largest mass. -/
def Room (K : ℕ) : Prop :=
  ∃ B : ℕ → ℝ, (∑ c ∈ range K, B c) ≤ 2 ^ 100 ∧
    ∀ c < K, ∀ z ∈ R c, mass W h c z ≤ B c ∧ z.2 < 255 ∧
      ∀ i < 32, (e4m3.ex false (z.1.getD i 0)).fin = true

/-- One 32-term step. Only the small alignment and rounding allowance
uses absolute sizes. -/
def step (I : Interval) (c : ℕ) : Interval :=
  (I.add (Interval.hull (contribution W h c '' R c))).widen
    (36 / 2 ^ 25 * (I.magnitude + sSup (mass W h c '' R c) + 1 / 2 ^ 126))

def expert (K : ℕ) : Interval :=
  ((List.range K).foldl (step W h R) Interval.zero).narrow

/-- The possible groups determine the interval, independently of the
groups chosen by any particular execution. -/
theorem expert_contains {K : ℕ} (ht : Small W.type)
    (hw : ∀ q < 32 * K, (W.type.ex false (W.second h q)).fin = true ∧ W.secondScale h (q / 32) < 255)
    (room : Room W h R K) {mid : ℕ → List ℕ × ℕ} (hm : ∀ c < K, mid c ∈ R c) :
    ∃ v, MegaMoeEightGpus.product W.type (32 * K) (W.second h) (W.secondScale h)
        (fun q => (mid (q / 32)).1.getD (q % 32) 0) (fun c => (mid c).2) = some v ∧
      (f32.ex false v).fin = true ∧ |value f32 v| ≤ 2 ^ 100 ∧
      ∀ b, MegaMoeEightGpus.Narrow v b → (expert W h R K).Contains (value bf16 b) := by
  obtain ⟨B, total, good⟩ := room
  have b0 (c) (hc : c < K) : 0 ≤ B c :=
    (abs_nonneg _).trans ((contribution_le W h c _).trans (good c hc _ (hm c hc)).1)
  let run := fun (v c : ℕ) => dot (MegaMoeEightGpus.core W.type) blackwell [W.secondScale h c] [(mid c).2]
    ⟨(List.range 32).map (fun i => W.second h (32 * c + i)), operand_length⟩
    ⟨(List.range 32).map (fun i => (mid ((32 * c + i) / 32)).1.getD ((32 * c + i) % 32) 0), operand_length⟩ v
  have partial_sum : ∀ n ≤ K, ∃ v, (List.range n).foldlM run 0 = some v ∧
      (f32.ex false v).fin = true ∧ |value f32 v| ≤ ∑ c ∈ range n, B c ∧
      ((List.range n).foldl (step W h R) Interval.zero).Contains (value f32 v) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨0, rfl, zero_word.1, by simp [zero_word.2], ?_⟩
      rw [zero_word.2]; exact ⟨le_rfl, le_rfl⟩
    | succ c ih =>
      intro hc
      obtain ⟨v, ev, fv, bv, iv⟩ := ih (by omega)
      have mem := hm c hc
      obtain ⟨bm, sc, fm⟩ := good c hc _ mem
      have term (i) (hi : i < 32) := hw (32 * c + i) (by omega)
      have idx (i) (hi : i < 32) : (32 * c + i) / 32 = c := by omega
      have sw := (term 0 (by decide)).2
      rw [idx 0 (by decide)] at sw
      have bound : (∑ j ∈ range (c+1), B j) ≤ 2 ^ 100 :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hc)
          (fun j hj _ => b0 j (Finset.mem_range.mp hj))).trans total
      rw [Finset.sum_range_succ] at bound
      have bs := (add_le_add bv bm).trans bound
      let S := |value f32 v| + mass W h c (mid c) + 1 / 2 ^ 126
      have bs' : S < 2 ^ 127 := by unfold S; linarith
      have low : (2 : ℝ) ^ (-126 : ℤ) ≤ S := by
        unfold S
        have := (abs_nonneg _).trans (contribution_le W h c (mid c))
        norm_num
        linarith [abs_nonneg (value f32 v)]
      have eq (f : Float.Fmt → ℕ → ℝ) :
          (∑ i ∈ range 32, (f W.type (W.second h (32 * c + i)) * scale (W.secondScale h c)) *
            (f e4m3 ((mid ((32 * c + i) / 32)).1.getD ((32 * c + i) % 32) 0) * scale (mid c).2)) =
          ∑ i ∈ range 32, (f W.type (W.second h (32 * c + i)) * scale (W.secondScale h ((32 * c + i) / 32))) *
            (f e4m3 ((mid c).1.getD i 0) * scale (mid c).2) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi := Finset.mem_range.mp hi
        rw [idx i hi, show (32 * c + i) % 32 = i by omega]
      obtain ⟨d, ed, fd, bd, err⟩ := step_error ht
        (a := fun i => W.second h (32 * c + i))
        (b := fun i => (mid ((32 * c + i) / 32)).1.getD ((32 * c + i) % 32) 0)
        (fun i hi => (term i hi).1) (fun i hi => by
          rw [idx i hi, show (32 * c + i) % 32 = i by omega]; exact fm i hi)
        sw.ne sc.ne fv bs' low (by rw [eq size]; exact le_add_of_nonneg_right (by positivity))
      rw [eq size] at bd
      rw [eq value] at err
      rw [List.range_succ, List.foldlM_append, ev, List.foldl_append, Finset.sum_range_succ]
      refine ⟨d, (bind_pure (m := Option) _).trans ed, fd, bd.trans (add_le_add bv bm), ?_⟩
      have inside : (Interval.hull (contribution W h c '' R c)).Contains (contribution W h c (mid c)) := by
        refine Interval.in_hull (b := B c) (Set.mem_image_of_mem _ mem) ?_
        rintro _ ⟨z, hz, rfl⟩
        exact (contribution_le W h c z).trans (good c hc _ hz).1
      have big : mass W h c (mid c) ≤ sSup (mass W h c '' R c) := by
        refine le_csSup ⟨B c, ?_⟩ (Set.mem_image_of_mem _ mem)
        rintro _ ⟨z, hz, rfl⟩
        exact (good c hc _ hz).1
      exact (iv.add inside).widen (err.trans (mul_le_mul_of_nonneg_left
        (add_le_add_left (add_le_add iv.abs_le big) _) (by positivity)))
  obtain ⟨v, ev, fv, bv, iv⟩ := partial_sum K le_rfl
  exact ⟨v, by unfold MegaMoeEightGpus.product; rw [Nat.mul_div_cancel_left _ (by decide)]; exact ev,
    fv, bv.trans total, fun _ hb => iv.narrow fv ((bv.trans total).trans (by norm_num)) hb⟩

/-- Compute the possible groups from the first matrix product and the
expert weight. The `Inner` relation supplied by each layer includes the
scale decision shared by all 32 entries. -/
def groups (inner : List ℕ → List ℕ → ℕ → List ℕ → ℕ → Prop)
    (first : ℕ → Option ℕ) (weight c : ℕ) : Set (List ℕ × ℕ) :=
  {z | inner ((List.range 32).map fun i => (first (Work.gate (32 * c + i))).getD 0)
    ((List.range 32).map fun i => (first (Work.gate (32 * c + i) + 8)).getD 0) weight z.1 z.2}

theorem in_groups {inner : List ℕ → List ℕ → ℕ → List ℕ → ℕ → Prop}
    {first : ℕ → Option ℕ} {weight c n : ℕ} {z : List ℕ × ℕ} (hc : 64 * (c + 1) ≤ n)
    (ok : ∀ j < n, (first j).isSome)
    (hz : ∀ g u, (List.range 32).mapM (fun i => first (Work.gate (32 * c + i))) = some g →
      (List.range 32).mapM (fun i => first (Work.gate (32 * c + i) + 8)) = some u →
      inner g u weight z.1 z.2) : z ∈ groups inner first weight c := by
  have get (j) (hj : j < n) : first j = some ((first j).getD 0) := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (ok j hj)
    rw [hv]; rfl
  exact hz _ _ (mapM_some' fun i hi => get _ (by have := List.mem_range.mp hi; unfold Work.gate; omega))
    (mapM_some' fun i hi => get _ (by have := List.mem_range.mp hi; unfold Work.gate; omega))

end
end Lachesis.MoE
