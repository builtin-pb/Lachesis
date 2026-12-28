import Kernels.FA4Backward.Accounting
import Proofs.Kit.Value.Round.Compare

/-! # The error of one global reduction, in every order

An addition by the copy engine preserves subnormals. Its relative error bound
therefore needs no absolute term, even for a very small sum. The final scale
and conversion each introduce an absolute term. -/

namespace Lachesis.Backward
open FA4Causal (value G Half)
open Lachesis.Float (f32 bf16 Fmt Ex Arith)

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

local notation "v[" x "]" => value f32 x

namespace Stable

private theorem parts {x : Nat} (hx : (f32.ex false x).fin) :
    ∃ s n q, f32.ex false x = .num s n 1 q := by
  obtain ⟨t, ht⟩ := Fmt.decode_fin hx
  exact ⟨_, _, _, by rw [Fmt.ex, ht]⟩

/-- The least place in a float32 word is 2⁻¹⁴⁹. -/
private theorem grid {x : Nat} (hx : (f32.ex false x).fin) :
    ∃ z : ℤ, v[x] = (z : ℝ) * 2 ^ (-149 : ℤ) := by
  obtain ⟨t, ht⟩ := Fmt.decode_fin hx
  obtain ⟨h₁, h₂, _⟩ := Fmt.decode_place ht
  change t.frac = 23 at h₁
  change (1 : ℤ) - 127 ≤ t.exp at h₂
  refine ⟨t.sig * 2 ^ (t.exp + 126).toNat, ?_⟩
  rw [value, Fmt.signed_decode ht, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ two_ne_zero,
    show t.exp + 126 + -149 = t.exp - t.frac by omega]

private theorem exact_small {x y z : Nat}
    (hx : (f32.ex false x).fin) (hy : (f32.ex false y).fin) (hz : (f32.ex false z).fin)
    (h : |v[z] - (v[x] + v[y])| ≤ 1 / 2 ^ 150) : v[z] - (v[x] + v[y]) = 0 := by
  obtain ⟨i, hi⟩ := grid hx
  obtain ⟨j, hj⟩ := grid hy
  obtain ⟨k, hk⟩ := grid hz
  have he : v[z] - (v[x] + v[y]) = ((k - (i + j) : ℤ) : ℝ) * 2 ^ (-149 : ℤ) := by
    rw [hi, hj, hk, Int.cast_sub, Int.cast_add, sub_mul, add_mul]
  rw [he, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-149 : ℤ)),
    show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num] at h
  have hs : |k - (i + j)| < 1 := by
    rw [← Int.cast_lt (R := ℝ)]
    push_cast
    push_cast at h
    linarith only [h]
  rw [he, Int.abs_lt_one_iff.mp hs, Int.cast_zero, zero_mul]

-- The dyadic sum in the model, as in AllReduce/BoundRound. We need the
-- range of f32_nearest itself here, including sums above 2^120.
private theorem add_num (s t : Bool) (n r : Nat) (q p : ℤ) :
    ∃ a m k, (Ex.num s n 1 q).add .rn (.num t r 1 p) = .num a m 1 k ∧
      ((Ex.num a m 1 k).toRat : ℝ) =
        ((Ex.num s n 1 q).toRat : ℝ) + ((Ex.num t r 1 p).toRat : ℝ) := by
  refine ⟨_, _, _, rfl, ?_⟩
  rw [Float.over_rat s n (min_le_left q p), Float.over_rat t r (min_le_right q p),
    ← add_mul, ← Int.cast_add]
  simp only [Float.num_value, Nat.cast_one, div_one]
  generalize Ex.over s n 1 (q - min q p) + Ex.over t r 1 (p - min q p) = z
  rw [← mul_assoc]
  congr 1
  by_cases hz : z = 0
  · simp [hz]
  simp only [hz, ↓reduceIte, decide_eq_true_eq]
  split
  · rw [neg_one_mul, ← Int.cast_natCast, ← Int.cast_neg]; congr 1; omega
  · rw [one_mul, ← Int.cast_natCast]; congr 1; omega

/-- One copy-engine addition. The absolute half-step alternative in
`f32_nearest` forces equality by the grid argument. -/
theorem add_error {x y : Nat} (hx : (f32.ex false x).fin) (hy : (f32.ex false y).fin)
    (hb : |v[x] + v[y]| ≤ 2 ^ 127) :
    (f32.ex false (add.apply x [y])).fin ∧
    |v[add.apply x [y]] - (v[x] + v[y])| ≤ u * |v[x] + v[y]| := by
  obtain ⟨s, n, q, ex⟩ := parts hx
  obtain ⟨t, r, p, ey⟩ := parts hy
  obtain ⟨a, m, k, e₁, e₂⟩ := add_num s t n r q p
  have he : ((Ex.num a m 1 k).toRat : ℝ) = v[x] + v[y] := by
    rw [value, value, ex, ey]; exact e₂
  obtain ⟨b, hr, hf, herr, _⟩ := Float.f32_nearest a (by decide : 0 < 1)
    ((congrArg abs he).le.trans hb)
  have hg : G .add [x, y] (add.apply x [y]) := AluOp.gives_f32_apply .add .rn false false [x, y]
  have h : add.apply x [y] = b := Float.f32_scalar hg (by
    simp only [List.map_cons, List.map_nil, Arith.eval, ex, ey]; rw [e₁]; exact hr)
  rw [h]
  refine ⟨hf, ?_⟩
  rw [he] at herr
  rcases le_max_iff.mp herr with h₁ | h₁
  · unfold u
    rw [one_div, inv_mul_eq_div]
    exact h₁
  · rw [exact_small hx hy hf h₁, abs_zero]
    unfold u; positivity

/-- Full-range multiplication for the LSE conversion and the final scale. -/
theorem mul_error {x y z : Nat} (h : G .mul [x,y] z)
    (hx : (f32.ex false x).fin) (hy : (f32.ex false y).fin)
    (hb : |v[x] * v[y]| ≤ 2 ^ 127) :
    (f32.ex false z).fin ∧ |v[z] - v[x] * v[y]| ≤ |v[x] * v[y]| / 2^24 + 1 / 2^150 := by
  obtain ⟨s, n, q, ex⟩ := parts hx
  obtain ⟨t, r, p, ey⟩ := parts hy
  have he : ((Ex.num (s != t) (n*r) 1 (q+p)).toRat : ℝ) = v[x] * v[y] := by
    rw [value, value, ex, ey]
    cases s <;> cases t <;> simp [Float.num_value, zpow_add₀ (two_ne_zero : (2:ℝ) ≠ 0)] <;> ring
  obtain ⟨b, hr, hf, herr, _⟩ := Float.f32_nearest _ (by decide : 0 < 1)
    ((congrArg abs he).le.trans hb)
  have h' : z = b := Float.f32_scalar h (by
    simp only [List.map_cons, List.map_nil, Arith.eval, ex, ey]; exact hr)
  rw [h']
  rw [he] at herr
  exact ⟨hf, herr.trans (max_le_add_of_nonneg (by positivity) (by positivity))⟩

theorem half_error {x y : Nat} (h : Half x y) (hx : (f32.ex false x).fin)
    (hb : |v[x]| ≤ 2 ^ 127) :
    (bf16.ex false y).fin ∧ |value bf16 y - v[x]| ≤ |v[x]| / 2^8 + 1 / 2^134 := by
  obtain ⟨s, n, q, ex⟩ := parts hx
  unfold value at hb ⊢
  rw [ex] at hb ⊢
  obtain ⟨b, hr, hf, herr, _⟩ := Float.bf16_nearest s (by decide : 0 < 1) hb
  rw [← ex] at hr
  have h' : y = b := by
    simpa [Half, AluOp.gives, AluOp.apply, AluOp.unspec, AluOp.lanes, CvtSrc.ex, cvtFtz, hr] using h
  rw [h']
  exact ⟨hf, herr.trans (max_le_add_of_nonneg (by positivity) (by positivity))⟩

/-- Extend the estimates for one prefix by a new addend. -/
private theorem extend {x y z s A R : ℝ} (hR : 1 ≤ R)
    (hx : |x + y| ≤ R * (A + |y|)) (he : |x - s| ≤ A * (R - 1))
    (hz : |z - (x + y)| ≤ u * |x + y|) :
    |z| ≤ R * (1 + u) * (A + |y|) ∧
    |z - (s + y)| ≤ (A + |y|) * (R * (1 + u) - 1) := by
  have e := hz.trans (mul_le_mul_of_nonneg_left hx (by norm_num [u]))
  have h := abs_sub_le z (x + y) (s + y)
  rw [add_sub_add_right_eq_sub] at h
  constructor
  · linarith only [abs_sub_abs_le_abs_sub z (x + y), e, hx]
  · linarith only [h, e, he, le_mul_of_one_le_left (abs_nonneg y) hR]

/-- The uniform range test implies the corresponding test at each prefix. -/
private theorem fold (w : Nat → Nat) (π : List Nat)
    (hw : ∀ p ∈ π, (f32.ex false (w p)).fin)
    (hb : (1 + u)^π.length * (π.map fun p => |v[w p]|).sum ≤ 2^126) :
    (f32.ex false (reduce w π)).fin ∧
    |v[reduce w π]| ≤ (1 + u)^π.length * (π.map fun p => |v[w p]|).sum ∧
    |v[reduce w π] - (π.map fun p => v[w p]).sum| ≤
      (π.map fun p => |v[w p]|).sum * ((1 + u)^π.length - 1) := by
  induction π using List.reverseRecOn with
  | nil =>
    have hz : v[0] = 0 := Float.f32_zero
    refine ⟨by change (f32.ex false 0).fin = true; decide +kernel, ?_⟩
    simp [reduce, hz]
  | append_singleton π j ih =>
    have hstep : reduce w (π ++ [j]) = add.apply (reduce w π) [w j] := by
      unfold reduce
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      List.length_append, List.length_singleton, pow_succ, hstep] at hb ⊢
    let A := (π.map fun p => |v[w p]|).sum
    let R := (1 + u)^π.length
    have hA : 0 ≤ A := List.sum_nonneg fun t ht => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht
      exact abs_nonneg _
    have hu : 1 ≤ 1 + u := by norm_num [u]
    have hR : 1 ≤ R := one_le_pow₀ hu
    have hR₀ : 0 ≤ R := zero_le_one.trans hR
    have h₁ : R * (A + |v[w j]|) ≤ 2^126 :=
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hR₀ hu)
        (add_nonneg hA (abs_nonneg _))).trans hb
    have h₂ : R * A ≤ 2^126 :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hR₀).trans h₁
    obtain ⟨hf, hx, he⟩ := ih (fun p hp => hw p (List.mem_append_left _ hp)) h₂
    have hs : |v[reduce w π] + v[w j]| ≤ R * (A + |v[w j]|) := by
      rw [mul_add]
      exact (abs_add_le _ _).trans (add_le_add hx (le_mul_of_one_le_left (abs_nonneg _) hR))
    obtain ⟨hz, herr⟩ := add_error hf (hw j (List.mem_append_right _ (List.mem_singleton_self _)))
      ((hs.trans h₁).trans (by norm_num))
    exact ⟨hz, extend hR hs he herr⟩

theorem post_range (x : Grad) : (f32.ex false (Call.postScale x)).fin ∧ |post x| ≤ 1 := by
  have h : |v[0x3db504f3]| ≤ 1 := by
    rw [value, show f32.ex false 0x3db504f3 = .num false 11863283 1 (-27) from rfl,
      Float.num_value]
    norm_num
  cases x with
  | q | k => exact ⟨rfl, h⟩
  | v =>
    refine ⟨rfl, ?_⟩
    change |v[0x3f800000]| ≤ 1
    simp [show v[0x3f800000] = 1 from Float.f32_one]

private theorem finish_bound {r s A R t m z g : ℝ}
    (hr : |r| ≤ R * A) (he : |r - s| ≤ A * (R - 1))
    (hm : |m - t*r| ≤ |t*r| / 2^24 + 1 / 2^150)
    (hz : |z - m| ≤ |m| / 2^8 + 1 / 2^134) :
    |z - g| ≤ |t*s - g| + |t| * (R * (1+u) * (1+v) - 1) * A + f := by
  have hx : |t*r| ≤ |t| * (R * A) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hr (abs_nonneg _)
  have hy : |t*r - t*s| ≤ |t| * (A * (R - 1)) := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left he (abs_nonneg _)
  unfold u v f
  linarith only [hx, hy, hm, hz, abs_sub_abs_le_abs_sub m (t*r),
    abs_sub_le z m g, abs_sub_le m (t*r) g, abs_sub_le (t*r) (t*s) g]

private theorem finish {x : Grad} {r z : Nat} {s A R : ℝ} (g : ℝ) (hc : Converts x r z)
    (hf : (f32.ex false r).fin) (hb : R * A ≤ 2^126)
    (hr : |v[r]| ≤ R * A) (he : |v[r] - s| ≤ A * (R - 1)) :
    (bf16.ex false z).fin ∧
      |value bf16 z - g| ≤ |post x*s - g| + |post x| * (R * (1+u) * (1+v) - 1) * A + f := by
  obtain ⟨m, hm, hz⟩ := hc
  obtain ⟨ht, ht'⟩ := post_range x
  have h₁ : |post x * v[r]| ≤ 2^126 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans (hr.trans hb)
  obtain ⟨fm, em⟩ := mul_error hm ht hf (h₁.trans (by norm_num))
  have h₂ : |v[m]| ≤ 2^127 := by
    change |v[m] - post x * v[r]| ≤ |post x * v[r]| / 2^24 + 1 / 2^150 at em
    linarith only [em, h₁, abs_sub_abs_le_abs_sub v[m] (post x * v[r])]
  obtain ⟨fz, ez⟩ := half_error hz fm h₂
  exact ⟨fz, finish_bound hr he em ez⟩

end Stable

/-- At any gradient word, all permutations obey the same bound. The only
input to this estimate is the multiset of partials. -/
theorem stable (c : Call) (a : Front.KLaunch) (y : Cell) (w : Nat → Nat) : Stable c a y w := by
  intro h π hp
  have hm : (π.map fun p => |v[w p]|).sum = mass c y w := (hp.map _).sum_eq
  have hs : (π.map fun p => v[w p]).sum = total c y (fun p => v[w p]) := (hp.map _).sum_eq
  have hb : (1 + u)^π.length * mass c y w ≤ 2^126 := by rw [hp.length_eq]; exact h.2
  obtain ⟨hf, hr, he⟩ := Stable.fold w π (fun p h' => h.1 p (hp.mem_iff.mp h'))
    (by rw [hm]; exact hb)
  rw [hm] at hr
  rw [hm, hs] at he
  refine ⟨hf, he, ?_⟩
  intro z hz
  have hl : π.length = additions c y := by rw [hp.length_eq, labels, List.length_range]
  have h' := Stable.finish (gradient c a y) hz hf hb hr he
  rw [hl, ← pow_succ] at h'
  exact h'

end Lachesis.Backward

#print axioms Lachesis.Backward.stable
