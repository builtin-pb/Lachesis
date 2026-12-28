import Kernels.FA4Backward.Accounting
import Kernels.FA4Causal.CloseChain

/-! # Error of one contribution before the global reduction

Every chain starts at zero. Each step is eight tensor-core instructions, in
the order fixed in `Partial`. Their truncations cannot increase the sum of
absolute products. Use that fact twice, with a coarse size bound to prove
finiteness and with the input-dependent magnitude to charge each step. -/

namespace Lachesis.Backward
open FA4Causal (Eight value charge)
open Lachesis.Float (bf16 f32)
open Numerics (Operand)
open Finset (range)

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {c : Call} {a : Front.KLaunch} {T : Table} {y : Cell} {p z : Nat}

/-- Even a partly padded pair of key tiles starts at a real key. -/
theorem key_start (hq : y.x = .q) (hp : p ∈ labels c y) :
    256*p < c.keys ∧ firstQuery c (256*p) ≤ y.i := by
  simp only [labels, List.mem_range, additions, ite_eq_left hq] at hp
  unfold firstQuery
  omega

private theorem kv_row (hy : y.Valid c) (hq : y.x ≠ .q) : y.i < c.keys := by
  have hi := hy.2.2.1
  cases h : y.x <;> simp [h, Call.rows] at hq hi <;> exact hi

/-- Each nonpadding term is one of the pairs tested by `Moderate`. -/
theorem term_relevant (hy : y.Valid c) (hp : p ∈ labels c y) (hz : z < count c y)
    (hj : (term c y p z).j < c.keys) : Relevant c y (term c y p z) := by
  by_cases hq : y.x = .q
  · have hi := hy.2.2.1
    rw [hq, Call.rows] at hi
    have hs := (key_start hq hp).2
    simp only [count, depth, ite_eq_left hq] at hz
    simp only [Relevant, term, ite_eq_left hq] at hj ⊢
    refine ⟨hi, hj, ?_, trivial, trivial⟩
    unfold firstQuery at hs ⊢
    omega
  · simp only [count, depth, ite_eq_right hq] at hz
    simp only [labels, List.mem_range, additions, ite_eq_right hq] at hp
    simp only [Relevant, term, ite_eq_right hq] at hj ⊢
    exact ⟨by omega, hj, by omega, by omega, trivial⟩

theorem term_operand (hy : y.Valid c) (hm : Moderate c a y)
    (hp : p ∈ labels c y) (hz : z < count c y) :
    Operand bf16 (operand c a y (term c y p z)) := by
  let t := term c y p z
  by_cases hj : t.j < c.keys
  · obtain ⟨hq,hk,hg,-⟩ := hm t (term_relevant hy hp hz hj)
    have he := hy.2.2.2
    change Operand bf16 (operand c a y t)
    cases h : y.x with
    | q =>
      rw [operand, h]
      exact ⟨(hk _ he).1, (hk _ he).2⟩
    | k =>
      rw [operand, h]
      exact ⟨(hq _ he).1, (hq _ he).2⟩
    | v =>
      rw [operand, h]
      rw [ite_eq_left h] at hg
      exact ⟨hg.1, hg.2.trans (by norm_num)⟩
  · have hq : y.x = .q := by
      by_contra h
      apply hj
      simp only [t, term, ite_eq_right h]
      exact kv_row hy h
    change Operand bf16 (operand c a y t)
    rw [operand, hq]
    have he : input c a .k y.b (t.h/8) t.j y.e = 0 :=
      ite_eq_left ⟨.inl rfl, le_of_not_gt hj⟩
    rw [he]
    change Operand bf16 0
    refine ⟨by decide +kernel, ?_⟩
    norm_num [show bf16.ex false 0 = .num false 0 1 (-133) from rfl, Float.Ex.toRat]

namespace Partial
local notation "v[" x "]" => value f32 x
local notation "b[" x "]" => value bf16 x

theorem abs_charge (x : ℝ) : |x| ≤ charge x := by
  unfold charge
  split
  · next h => simp [h]
  · exact le_max_left ..

theorem charge_nonneg (x : ℝ) : 0 ≤ charge x :=
  (abs_nonneg _).trans (abs_charge x)

theorem place_charge (x : ℝ) (hx : x ≠ 0) : Numerics.place bf16 x = charge x := by
  unfold Numerics.place charge
  rw [ite_eq_right hx, show (2 : ℝ) ^ (1 - (bf16.exponentBias : ℤ)) = 1 / 2 ^ 126 by
    change (2 : ℝ) ^ (-126 : ℤ) = _
    norm_num]

/-- For a nonzero operand, exponent selection can charge the smallest
normal value. An exactly zero masked term costs nothing. -/
private theorem charged {x : ℝ} {t : Term} (h : |x - factor c a y t| ≤ allowance c a y t) :
    charge x * charge b[operand c a y t] ≤ weightBound c a y t := by
  have ha := (abs_nonneg _).trans h
  have hf : 0 ≤ f := by unfold f; positivity
  unfold weightBound
  split
  · refine mul_le_mul_of_nonneg_right ?_ (charge_nonneg _)
    have hb := abs_nonneg (factor c a y t)
    unfold charge
    split
    · linarith only [ha,hb,hf]
    · exact max_le (by linarith only [h, hf, abs_sub_abs_le_abs_sub x (factor c a y t)])
        (le_add_of_nonneg_left (add_nonneg hb ha))
  · next hk =>
      have hx : x = 0 := by simpa [allowance, factor, probability, weight, hk] using h
      simp [hx, charge]

private theorem split_sum (k : Nat) (g : Nat → ℝ) :
    ∑ i ∈ range (128*(k+1)), g i =
      (∑ i ∈ range (128*k), g i) + ∑ i ∈ range 128, g (128*k+i) := by
  rw [Nat.mul_succ, Finset.sum_range_add]

/-- A coarse bound independent of the caller's allowance, even if that
allowance is huge. The host bounds the number of products by 2²⁴. -/
private theorem products {x b : Nat → Nat} {n : Nat} (hn : n ≤ 2^24)
    (hx : ∀ i < n, Operand bf16 (x i)) (hb : ∀ i < n, Operand bf16 (b i)) :
    ∑ i ∈ range n, |b[x i] * b[b i]| ≤ 2^56 := by
  refine (Finset.sum_le_card_nsmul _ _ (2^32) fun i hi => ?_).trans ?_
  · rw [abs_mul]
    exact (mul_le_mul (hx i (Finset.mem_range.mp hi)).bound (hb i (Finset.mem_range.mp hi)).bound
      (abs_nonneg _) (by positivity)).trans (by norm_num)
  · rw [Finset.card_range, nsmul_eq_mul]
    have h : (n : ℝ) ≤ 2^24 := by exact_mod_cast hn
    linarith only [h]

private theorem chain {x b r : Nat → Nat} {d : Nat} {S : ℝ} (hd : 128*d ≤ 2^24)
    (h₀ : r 0 = 0) (hstep : ∀ k < d,
      Eight (fun i => x (128*k+i)) (fun i => b (128*k+i)) (r k) (r (k+1)))
    (hx : ∀ i < 128*d, Operand bf16 (x i)) (hb : ∀ i < 128*d, Operand bf16 (b i))
    (hs : f + ∑ i ∈ range (128*d), charge b[x i] * charge b[b i] ≤ S) :
    (f32.ex false (r d)).fin ∧ |v[r d]| ≤ 2^56 ∧ |v[r d]| ≤ S ∧
      |v[r d] - ∑ i ∈ range (128*d), b[x i] * b[b i]| ≤ 80*u*d*S := by
  let P := fun i => b[x i] * b[b i]
  let W := fun i => charge b[x i] * charge b[b i]
  have hn (i) : 0 ≤ W i := mul_nonneg (charge_nonneg _) (charge_nonneg _)
  have hW : ∑ i ∈ range (128*d), W i ≤ S :=
    (le_add_of_nonneg_left (by unfold f; positivity : 0 ≤ f)).trans hs
  have hS : (2 : ℝ)^(-126 : ℤ) ≤ S := by
    rw [show (2 : ℝ)^(-126 : ℤ) = f by norm_num [f]]
    exact (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hn i)).trans hs
  have hP : ∑ i ∈ range (128*d), |P i| ≤ S := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans hW
    rw [show |P i| = |b[x i]| * |b[b i]| from abs_mul ..]
    exact mul_le_mul (abs_charge _) (abs_charge _) (abs_nonneg _) (charge_nonneg _)
  have hB : ∑ i ∈ range (128*d), |P i| ≤ 2^56 := products hd hx hb
  have pre (k : Nat) (hk : k ≤ d) : ∑ i ∈ range (128*k), |P i| ≤ ∑ i ∈ range (128*d), |P i| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => abs_nonneg _
  have aux (k : Nat) (hk : k ≤ d) :
      (f32.ex false (r k)).fin ∧ |v[r k]| ≤ ∑ i ∈ range (128*k), |P i| ∧
      |v[r k] - ∑ i ∈ range (128*k), P i| ≤ 80*u*k*S := by
    induction k with
    | zero =>
      rw [h₀]
      refine ⟨rfl, ?_⟩
      simp [show v[0] = 0 from Float.f32_zero]
    | succ k ih =>
      obtain ⟨hf, hm, he⟩ := ih (by omega)
      have hw : |v[r k]| + ∑ i ∈ range 128, |P (128*k+i)| ≤ S := by
        have h := (pre _ hk).trans hP
        rw [split_sum] at h
        exact (add_le_add hm le_rfl).trans h
      obtain ⟨hg, -, hg', hδ⟩ := FA4Causal.Near.eight_error (R := 0) (hstep k hk) hS
        (fun i hi => hx _ (by omega)) (fun i hi => hb _ (by omega))
        ⟨hf, (hm.trans ((pre k (by omega)).trans hB)).trans (by norm_num)⟩ hw le_rfl
        (fun i hi h₁ h₂ => by
          rw [place_charge _ h₁, place_charge _ h₂, add_zero]
          exact (Finset.single_le_sum (f := W) (fun j _ => hn j)
            (Finset.mem_range.mpr (show 128*k+i < 128*d by omega))).trans hW)
      rw [split_sum, split_sum]
      refine ⟨hg, hg'.trans (add_le_add hm le_rfl), ?_⟩
      have h := abs_sub_le v[r (k+1)] (v[r k] + ∑ i ∈ range 128, P (128*k+i))
        ((∑ i ∈ range (128*k), P i) + ∑ i ∈ range 128, P (128*k+i))
      rw [add_sub_add_right_eq_sub] at h
      change |v[r (k+1)] - (v[r k] + ∑ i ∈ range 128, P (128*k+i))| ≤ _ at hδ
      push_cast
      unfold u at he ⊢
      linarith only [h, he, hδ]
  obtain ⟨hf, hm, he⟩ := aux d le_rfl
  exact ⟨hf, hm.trans hB, hm.trans hP, he⟩

private theorem count_le (hc : c.Sizes) (y : Cell) : 128 * depth c y ≤ 2^24 := by
  have h := hc.words.1
  rw [Call.padded] at h
  unfold depth
  split <;> omega

/-- The exact products use real factors. Tensor cores multiply their
rounded counterparts. Pay once for each substitution and once per step
for the eight tensor-core roundings. -/
theorem one {w : Nat} (hc : c.Sizes) (hy : y.Valid c) (hm : Moderate c a y)
    (hp : p ∈ labels c y) (hw : Partial c a T y p w)
    (hx : ∀ z < count c y, let t := term c y p z
                           let x := (if y.x = .v then T.prob else T.ds) y.b t.h t.i t.j
                           Operand bf16 x ∧ |b[x] - factor c a y t| ≤ allowance c a y t) :
    (f32.ex false w).fin ∧ |v[w]| ≤ 2^56 ∧ |v[w]| ≤ magnitude c a y p ∧
    |v[w] - terms c y p (product c a y)| ≤ localError c a y p := by
  let t := term c y p
  let x := fun i => (if y.x = .v then T.prob else T.ds) y.b (t i).h (t i).i (t i).j
  let b := fun i => operand c a y (t i)
  have hX (i) (hi : i < 128 * depth c y) : Operand bf16 (x i) ∧
      |b[x i] - factor c a y (t i)| ≤ allowance c a y (t i) := hx i hi
  have hS : f + ∑ i ∈ range (128 * depth c y), charge b[x i] * charge b[b i] ≤
      magnitude c a y p := by
    unfold magnitude terms count
    exact add_le_add le_rfl (Finset.sum_le_sum fun i hi => charged (hX i (Finset.mem_range.mp hi)).2)
  obtain ⟨r, hr, he, hs⟩ := hw
  rw [show count c y / 128 = depth c y by unfold count; omega] at he hs
  obtain ⟨hf, hb, hA, hδ⟩ := chain (x := x) (b := b) (count_le hc y) hr hs
    (fun i hi => (hX i hi).1) (fun _ hi => term_operand hy hm hp hi) hS
  rw [he] at hf hb hA hδ
  have hE : |(∑ i ∈ range (128 * depth c y), b[x i] * b[b i]) -
      terms c y p (product c a y)| ≤ terms c y p (productError c a y) := by
    unfold terms count
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    change |b[x i] * b[b i] - factor c a y (t i) * b[b i]| ≤ allowance c a y (t i) * |b[b i]|
    rw [← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hX i (Finset.mem_range.mp hi)).2 (abs_nonneg _)
  refine ⟨hf, hb, hA, ?_⟩
  rw [localError, add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add hδ hE)

private theorem labels_le (hc : c.Sizes) (y : Cell) : (labels c y).length ≤ 2^16 := by
  have h := hc.words.2
  simp [Call.padded, Call.pairs] at h
  rw [labels, List.length_range, additions]
  split <;> omega

/-- Up to 65536 updates grow the magnitude bound by less than a factor two. -/
private theorem growth {n : Nat} (hn : n ≤ 2^16) : (1+u)^n ≤ 2 := by
  have aux (k : Nat) (hk : k ≤ n) : (1+u)^k ≤ 1 + (k : ℝ) * (2*u) ∧ (1+u)^k ≤ 2 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      obtain ⟨h₁,h₂⟩ := ih (by omega)
      have h₃ : (1+u)^(k+1) ≤ 1 + ((k+1 : Nat) : ℝ) * (2*u) := by
        rw [pow_succ]
        push_cast
        unfold u at h₁ h₂ ⊢
        linarith only [h₁,h₂]
      refine ⟨h₃, h₃.trans ?_⟩
      have h₄ : ((k+1 : Nat) : ℝ) ≤ 2^16 := by exact_mod_cast (hk.trans hn)
      unfold u
      linarith only [h₄]
  exact (aux n le_rfl).2

/-- The uniform range test and the two local bounds in `Accurate`.
The remaining numerical premise concerns one rounded P or H factor at a
time. It includes the masked positions actually multiplied by the text. -/
theorem accurate {w : Nat → Nat} (hc : c.Sizes) (hy : y.Valid c) (hm : Moderate c a y)
    (hw : ∀ p ∈ labels c y, Partial c a T y p (w p))
    (hx : ∀ p ∈ labels c y, ∀ z < count c y,
      let t := term c y p z
      let x := (if y.x = .v then T.prob else T.ds) y.b t.h t.i t.j
      Operand bf16 x ∧ |b[x] - factor c a y t| ≤ allowance c a y t) :
    InRange c y w ∧
    (∀ p ∈ labels c y, |v[w p]| ≤ magnitude c a y p ∧
      |v[w p] - terms c y p (product c a y)| ≤ localError c a y p) := by
  have h (p) (hp : p ∈ labels c y) := one hc hy hm hp (hw p hp) (hx p hp)
  refine ⟨⟨fun p hp => (h p hp).1, ?_⟩, fun p hp => (h p hp).2.2⟩
  have hl := labels_le hc y
  have hm₀ : 0 ≤ mass c y w := List.sum_nonneg fun t ht => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht
    exact abs_nonneg _
  have hm₁ : mass c y w ≤ 2^72 := by
    unfold mass total
    refine (List.sum_le_length_nsmul _ (2^56) (fun t ht => ?_)).trans ?_
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      exact (h p hp).2.1
    · rw [nsmul_eq_mul, List.length_map]
      have hl' : ((labels c y).length : ℝ) ≤ 2^16 := by exact_mod_cast hl
      linarith only [hl']
  exact (mul_le_mul (growth hl) hm₁ hm₀ (by norm_num)).trans (by norm_num)

end Partial
end Lachesis.Backward

#print axioms Lachesis.Backward.Partial.accurate
