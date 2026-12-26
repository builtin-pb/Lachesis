import Kernels.FA4Causal.CloseSteps

/-! # The two words of a row are close to the exact numbers -/

namespace Lachesis.FA4Causal
open Front Near
open Lachesis.Float (bf16 f32)
open Finset (range)
set_option maxRecDepth 4096

variable {k : KLaunch} {d : KDecoded} {c : Call} {i e h b o l : Nat} {κ : ℝ}

local notation "v[" x "]" => value f32 x

/-! ## The inputs -/

theorem greatest_le {n : Nat} {f : Nat → ℝ} {j : Nat} (hj : j < n) : f j ≤ greatest n f := by
  have h : (range n).Nonempty := ⟨j, Finset.mem_range.2 hj⟩
  unfold greatest; rw [dite_eq_left h]; exact Finset.le_sup' f (Finset.mem_range.2 hj)
theorem le_greatest {n : Nat} {f : Nat → ℝ} {a : ℝ} (h0 : 0 ≤ a) (h : ∀ j < n, f j ≤ a) : greatest n f ≤ a := by
  unfold greatest; split
  · exact Finset.sup'_le _ _ fun j hj => h j (Finset.mem_range.1 hj)
  · exact h0

theorem value_bf : value bf16 0 = 0 := by norm_num [value, Float.Ex.toRat, show bf16.ex false 0 = .num false 0 1 (-133) from rfl]

/-- A cell of an input that is there. -/
theorem cell_at {x : Input} {r f : Nat} (hr : r < c.rows x) (hf : f < c.cols x) : cell k d c x r f h b = bitsAt k d c x r f h b := by
  unfold cell; rw [ite_eq_left ⟨by omega, by omega, hf⟩, Int.toNat_natCast]
theorem cell_operand (hm : Moderate k d c) (hh : h < c.heads) (hb : b < c.batches) (x : Input) (r : Int) (f : Nat) : Numerics.Operand bf16 (cell k d c x r f h b) := by
  unfold cell; split
  · rename_i hr
    obtain ⟨h1, h2⟩ := hm.numbers x r.toNat (by omega) f hr.2.2 h hh b hb
    exact ⟨h1, h2.trans (by split <;> norm_num)⟩
  · exact ⟨rfl, by change |value bf16 0| ≤ _; rw [value_bf, abs_zero]; positivity⟩

/-- Sums over 128 columns stop at the last one that there is. -/
private theorem over_dim {D : Nat} (hD : D ≤ 128) {f : Nat → ℝ} (h0 : ∀ e, D ≤ e → f e = 0) : ∑ e ∈ range 128, f e = ∑ e ∈ range D, f e :=
  (Finset.sum_subset (Finset.range_mono hD) fun e _ he => h0 e (not_lt.1 (mt Finset.mem_range.2 he))).symm

theorem abs_le_charge (x : ℝ) : |x| ≤ charge x := by
  unfold charge; split
  · rename_i h; simp [h]
  · exact le_max_left ..

/-- **A score**, against the exact product of the row and the key. -/
theorem score_error (hD : c.dim ≤ 128) (hm : Moderate k d c) (hh : h < c.heads) (hb : b < c.batches) (hi : i < c.queries) {j w : Nat} (hj : j < c.keys)
    (hw : Eight (fun f => cell k d c .q i f h b) (fun f => cell k d c .k j f h b) 0 w) (hκ : scale k * max (1 / 2 ^ 126) (∑ e ∈ range c.dim, charge (number k d c .q i e h b) * charge (number k d c .k j e h b)) ≤ κ) :
    Score (k.arg 9) κ w ∧ |v[k.arg 9] * v[w] - scale k * ∑ e ∈ range c.dim, number k d c .q i e h b * number k d c .k j e h b| ≤ 80 / 2 ^ 24 * κ := by
  let Q := fun f => value bf16 (cell k d c .q i f h b)
  let K := fun f => value bf16 (cell k d c .k j f h b)
  have at_ (f : Nat) (hf : f < c.dim) : Q f = number k d c .q i f h b ∧ K f = number k d c .k j f h b := by
    unfold Q K number; rw [cell_at (x := .q) hi hf, cell_at (x := .k) hj hf]; exact ⟨rfl, rfl⟩
  have off (f : Nat) (hf : c.dim ≤ f) : Q f = 0 := by
    have : cell k d c .q i f h b = 0 := ite_eq_right fun h => by have : f < c.dim := h.2.2; omega
    unfold Q; rw [this]; exact value_bf
  have s1 : ∑ f ∈ range 128, charge (Q f) * charge (K f) = ∑ e ∈ range c.dim, charge (number k d c .q i e h b) * charge (number k d c .k j e h b) := by
    rw [over_dim hD fun f hf => by rw [off f hf, charge, ite_eq_left rfl, zero_mul]]
    exact Finset.sum_congr rfl fun f hf => by rw [(at_ f (Finset.mem_range.1 hf)).1, (at_ f (Finset.mem_range.1 hf)).2]
  have s2 : ∑ f ∈ range 128, Q f * K f = ∑ e ∈ range c.dim, number k d c .q i e h b * number k d c .k j e h b := by
    rw [over_dim hD fun f hf => by rw [off f hf, zero_mul]]
    exact Finset.sum_congr rfl fun f hf => by rw [(at_ f (Finset.mem_range.1 hf)).1, (at_ f (Finset.mem_range.1 hf)).2]
  have c0 (x : ℝ) : 0 ≤ charge x := (abs_nonneg _).trans (abs_le_charge x)
  have s3 : ∑ f ∈ range 128, |Q f * K f| ≤ ∑ f ∈ range 128, charge (Q f) * charge (K f) := Finset.sum_le_sum fun f _ => by
    rw [abs_mul]; exact mul_le_mul (abs_le_charge _) (abs_le_charge _) (abs_nonneg _) (c0 _)
  have oq := fun f (_ : f < 128) => cell_operand hm hh hb .q i f
  have ok := fun f (_ : f < 128) => cell_operand hm hh hb .k j f
  have s4 : ∑ f ∈ range 128, |Q f * K f| ≤ 2 ^ 60 := by
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ 32) fun f hf => ?_).trans (by rw [Finset.card_range, nsmul_eq_mul]; norm_num)
    rw [abs_mul]
    exact (mul_le_mul (oq f (Finset.mem_range.1 hf)).bound (ok f (Finset.mem_range.1 hf)).bound (abs_nonneg _) (by positivity)).trans (by norm_num)
  have z0 : |v[0]| = 0 := by rw [value_zero, abs_zero]
  rw [← s1] at hκ
  rw [← s2]
  set S := max (1 / 2 ^ 126) (∑ f ∈ range 128, charge (Q f) * charge (K f)) with hS
  have hSl : ∑ f ∈ range 128, charge (Q f) * charge (K f) ≤ S := le_max_right ..
  obtain ⟨h1, h2, h3, h4⟩ := eight_error (S := S) (R := 0) hw (by rw [show ((2 : ℝ) ^ (-126 : ℤ)) = 1 / 2 ^ 126 by norm_num]; exact le_max_left ..) oq ok ⟨rfl, by rw [z0]; positivity⟩
    (by rw [z0, zero_add]; exact s3.trans hSl) le_rfl fun f hf n1 n2 => by
      have := Finset.single_le_sum (f := fun f => charge (Q f) * charge (K f)) (fun _ _ => mul_nonneg (c0 _) (c0 _)) (Finset.mem_range.2 hf)
      have e : ∀ x : ℝ, x ≠ 0 → Numerics.place bf16 x = charge x := fun x hx => by
        unfold Numerics.place charge; rw [ite_eq_right hx, show (2 : ℝ) ^ (1 - (bf16.exponentBias : ℤ)) = 1 / 2 ^ 126 by change (2 : ℝ) ^ (-126 : ℤ) = _; norm_num]
      rw [e _ n1, e _ n2, add_zero]; exact this.trans hSl
  rw [z0, zero_add] at h3
  rw [value_zero, zero_add, mul_zero, add_zero] at h4
  have hs : 0 < v[k.arg 9] := (Float.f32_pos hm.scale).2
  refine ⟨⟨h2 (by decide), h1, h3.trans s4, ?_⟩, ?_⟩
  · rw [abs_mul, abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (h3.trans (s3.trans hSl)) hs.le).trans hκ
  · change |v[k.arg 9] * v[w] - v[k.arg 9] * _| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos hs]
    refine (mul_le_mul_of_nonneg_left h4 hs.le).trans ?_
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hκ (by norm_num)

/-! ## The end of a row -/

theorem log_constant : |v[0x3f317218]| ≤ 1 ∧ |v[0x3f317218] - Real.log 2| ≤ 0.05 / 2 ^ 24 * Real.log 2 := by
  have he : v[0x3f317218] = 11629080 / 2 ^ 24 := by norm_num [value, Float.Ex.toRat, show f32.ex false 0x3f317218 = .num false 11629080 1 (-24) from rfl]
  have h := abs_le.mp Real.log_two_near_10
  rw [he]
  exact ⟨by norm_num, abs_le.mpr (by constructor <;> linarith only [h.1, h.2])⟩

private theorem zero_end {s top sum out : Nat} (hs : (f32.ex false sum).fin = true) (ho : (f32.ex false out).fin = true) (h1 : v[sum] = 0) (h2 : v[out] = 0) (h : Ends_ s top sum out o l) :
    (bf16.ex false o).fin = true ∧ value bf16 o = 0 ∧ l = negInf := by
  obtain ⟨⟨r, u, e1, e2, e3⟩, y, g, a, w, -, -, -, -, e4⟩ := h
  have hn : ¬nonzero sum = true := fun e => (nonzero_iff hs).1 e h1
  rw [ite_eq_right hn] at e1 e4
  obtain ⟨f1, -⟩ := e1.rcp_error rfl (by change (1 : ℝ) / 2 ≤ v[oneW]; rw [value_one]; norm_num) (by change v[oneW] ≤ (2 : ℝ) ^ 29; rw [value_one]; norm_num)
  have hz : v[out] * v[r] = 0 := by rw [h2, zero_mul]
  obtain ⟨g1, g2, -⟩ := Float.f32_mul e2 ho f1 (by change |v[out] * v[r]| ≤ _; rw [hz, abs_zero]; positivity)
  have g3 : v[u] = 0 := Float.f32_nearest_zero g1 g2 hz
  obtain ⟨k1, -, -, k2⟩ := e3.error g1 (by rw [g3, abs_zero]; positivity)
  exact ⟨k1, k2 g3, e4⟩

private theorem end_error {n B s top sum out : Nat} {t : Nat → ℝ} {Y : Nat → Nat} {M : ℝ} (S : Setting s n B t Y κ M) (hn : 0 < n) (A : After s n t Y κ M B 0 top sum out) (h : Ends_ s top sum out o l) :
    let Z := ∑ j ∈ range n, (2 : ℝ) ^ t j
    let L := Real.log Z
    (bf16.ex false o).fin = true ∧ (f32.ex false l).fin = true ∧
      |value bf16 o - (∑ j ∈ range n, (2 : ℝ) ^ t j * value bf16 (Y j)) / Z| ≤ (9 / 2 ^ 10 + (B + κ) / 2 ^ 17) * ((∑ j ∈ range n, (2 : ℝ) ^ t j * |value bf16 (Y j)|) / Z) + 5 * B / 2 ^ 23 * M + 1 / 2 ^ 134 ∧
      |v[l] - L| ≤ 1 / 2 ^ 13 + B / 2 ^ 19 + κ / 2 ^ 18 + |L| / 2 ^ 22 := by
  intro Z L
  obtain ⟨p1, p2, p3⟩ := A.kept hn
  have hM : 0 ≤ M := le_trans (by positivity) S.column.1
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := row_bound p3 S.cover.1 S.cover.2 S.size.1 S.size.2 S.column.1 S.column.2 S.bound p1.scaled p2 rfl rfl rfl
  obtain ⟨-, -, b3⟩ := p3.bounds S.cover.2 S.size.1 S.size.2 hM S.column.2 S.bound
  obtain ⟨⟨r, u, e1, e2, e3⟩, y, g, a, w, e4, e5, e6, e7, e8⟩ := h
  have hz : nonzero sum = true := (nonzero_iff A.finSum).2 (by linarith)
  rw [ite_eq_left hz] at e1 e8
  subst e8
  -- the quotient
  obtain ⟨f1, f2, f3⟩ := e1.rcp_error A.finSum r1 r2
  change 0 < v[r] at f2
  change |v[r] - v[sum]⁻¹| ≤ 3.1 / 2 ^ 24 * v[sum]⁻¹ at f3
  have hr : |v[r]| ≤ 3 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) r1
    rw [one_div v[sum]] at h
    rw [abs_of_pos f2]; linarith only [h, (abs_le.mp f3).2]
  obtain ⟨g1, g2, -⟩ := Float.f32_mul e2 A.finOut f1 (by
    change |v[out] * v[r]| ≤ _; rw [abs_mul]; exact (mul_le_mul b3 hr (abs_nonneg _) (by positivity)).trans (by norm_num))
  obtain ⟨g3, g4⟩ := r4 f3 (g2.trans (max_le_add_of_nonneg (by positivity) (by positivity)))
  obtain ⟨k1, k2, -⟩ := e3.error g1 (show |v[u]| ≤ 2 ^ 127 from g3.trans (by norm_num))
  -- the logarithm
  obtain ⟨l1, l2⟩ := e5.lg2_error A.finSum r1 r2
  change |v[g] - Real.logb 2 v[sum]| ≤ _ at l2
  have l3 : |v[g]| ≤ 30 := by linarith only [l2, Float.logb_two_abs r1 r2, abs_sub_abs_le_abs_sub v[g] (Real.logb 2 v[sum])]
  have hs1 := p1.scaled.trans S.size.2
  obtain ⟨m1, m2, -⟩ := Float.f32_mul e4 (Float.f32_pos S.pos).1 p1.fin (show |v[s] * v[top]| ≤ 2 ^ 120 from hs1.trans (by norm_num))
  have m3 : |v[y] - v[s] * v[top]| ≤ |v[s] * v[top]| / 2 ^ 24 + 1 / 2 ^ 150 := m2.trans (max_le_add_of_nonneg (by positivity) (by positivity))
  have m4 : |v[y] + v[g]| ≤ 1056 := by linarith [abs_add_le v[y] v[g], abs_sub_abs_le_abs_sub v[y] (v[s] * v[top])]
  obtain ⟨n1, n2, -⟩ := Float.f32_add e6 m1 l1 (show |v[y] + v[g]| ≤ 2 ^ 120 from m4.trans (by norm_num))
  have n3 : |v[a] - (v[y] + v[g])| ≤ |v[y] + v[g]| / 2 ^ 24 + 1 / 2 ^ 150 := n2.trans (max_le_add_of_nonneg (by positivity) (by positivity))
  have n4 : |v[a]| ≤ 1057 := by linarith [abs_sub_abs_le_abs_sub v[a] (v[y] + v[g])]
  obtain ⟨q1, q2, -⟩ := Float.f32_mul e7 n1 rfl (show |v[a] * v[0x3f317218]| ≤ 2 ^ 120 by
    rw [abs_mul]; exact (mul_le_mul n4 log_constant.1 (abs_nonneg _) (by norm_num)).trans (by norm_num))
  exact ⟨k1, q1, g4 k2, r3 l2 m3 n3 log_constant.2 (q2.trans (max_le_add_of_nonneg (by positivity) (by positivity)))⟩

/-! ## The row -/

variable (k d c) in
/-- **The two words are close to the exact numbers.** -/
theorem close (hs : 0 < c.keys ∧ 0 < c.queries ∧ (c.dim = 120 ∨ c.dim = 128) ∧ (c.dimV = 120 ∨ c.dimV = 128)) (hm : Moderate k d c) (hi : i < c.queries) (he : e < c.dimV) (hh : h < c.heads) (hb : b < c.batches)
    (hr : Reckons k d c i e h b o l) : Close k d c i e h b o l := by
  obtain ⟨X, w, h1, h2, h3⟩ := hr
  obtain ⟨hB, hB', hn, hr1, hr2⟩ : 0 < visits c i ∧ visits c i ≤ 8192 ∧ kept c i ≤ 128 * visits c i ∧ (visits c i : Int) = max 1 (reachOf c i) ∧ (0 < kept c i → 0 < reachOf c i) := by
    have := hm.sizes
    unfold visits kept reachOf; omega
  have hkey : ∀ j < visits c i, ∀ m : Nat, keyOf c i j m = 128 * (reachOf c i - visits c i) + (128 * (visits c i - 1 - j) + m : Nat) := by
    intro j hj m; unfold keyOf; omega
  -- the words of the column, in the order of the keys
  let Y := fun j : Nat => cell k d c .v (128 * (reachOf c i - visits c i) + j) e h b
  have rows {t : Nat → ℝ} {κ M : ℝ} (S : Setting (k.arg 9) (kept c i) (visits c i) t Y κ M)
      (hx : ∀ j < visits c i, ∀ m < 128, 128 * (visits c i - 1 - j) + m < kept c i → Score (k.arg 9) κ (X j m) ∧ |v[k.arg 9] * v[X j m] - t (128 * (visits c i - 1 - j) + m)| ≤ 80 / 2 ^ 24 * κ) :
      After (k.arg 9) (kept c i) t Y κ M (visits c i) 0 (w.top (visits c i - 1)) (w.sum (visits c i - 1)) (w.out (visits c i - 1)) := by
    have mask : ∀ j < visits c i, ∀ m < 128, masked c i j m (X j m) = if 128 * (visits c i - 1 - j) + m < kept c i then X j m else negInf := by
      intro j hj m _
      unfold masked; rw [hkey j hj m]
      by_cases e : 128 * (visits c i - 1 - j) + m < kept c i
      · have := hr2 (by omega)
        rw [ite_eq_left e, ite_eq_left (by omega)]
      · rw [ite_eq_right e, ite_eq_right (by
          by_cases h0 : 0 < kept c i
          · have := hr2 h0; omega
          · omega)]
    have := h2.after S hB (fun j hj => ⟨fun m hm' => ⟨fun e => ?_, fun e => ?_⟩, fun m hm' e => ?_⟩) (fun j hj m _ => by rw [hkey j hj m]) (visits c i - 1) (by omega)
    · rwa [Nat.sub_add_cancel hB, Nat.sub_self, Nat.mul_zero] at this
    · dsimp only at e ⊢; rw [mask j hj m hm', ite_eq_left e]; exact (hx j hj m hm' e).1
    · dsimp only at e ⊢; rw [mask j hj m hm', ite_eq_right e]
    · dsimp only at e ⊢; rw [mask j hj m hm', ite_eq_left e]; exact (hx j hj m hm' e).2
  have oy : ∀ j < 128 * visits c i, Numerics.Operand bf16 (Y j) := fun j _ => cell_operand hm hh hb .v _ e
  unfold Close
  intro B
  split
  · rename_i h0
    have A := rows (t := fun _ => 0) (κ := 0) (M := 1 / 2 ^ 104) ⟨hm.scale, ⟨le_rfl, by positivity⟩, ⟨hn, hB'⟩, ⟨le_rfl, by norm_num⟩, oy, fun j hj => by omega⟩ (fun j _ m _ e => by omega)
    obtain ⟨-, a1, a2⟩ := A.bare h0.le
    exact zero_end A.finSum A.finOut a1 a2 h3
  · rename_i h0
    intro hsz
    have h0' : 0 < kept c i := Nat.pos_of_ne_zero h0
    have hreach := hr2 h0'
    have hkeep : kept c i ≤ c.keys := Nat.min_le_left ..
    have yv : ∀ j < kept c i, value bf16 (Y j) = number k d c .v j e h b := fun j hj => by
      unfold Y number
      rw [show 128 * (reachOf c i - visits c i) + (j : Int) = j by omega, cell_at (x := .v) (show j < c.keys by omega) he]
    have hS : 0 < scale k := (Float.f32_pos hm.scale).2
    have A := rows (t := fun j => scale k * ∑ e ∈ range c.dim, number k d c .q i e h b * number k d c .k j e h b) (κ := size k d c i h b) (M := column k d c i e h b)
    have S : Setting (k.arg 9) (kept c i) (visits c i) (fun j => scale k * ∑ e ∈ range c.dim, number k d c .q i e h b * number k d c .k j e h b) Y (size k d c i h b) (column k d c i e h b) := by
      refine ⟨hm.scale, ⟨?_, hsz⟩, ⟨hn, hB'⟩, ⟨le_max_left .., max_le (by norm_num) (le_greatest (by positivity) fun j hj => ?_)⟩, oy, fun j hj => ?_⟩
      · refine le_trans ?_ (greatest_le (f := fun j => scale k * max (1 / 2 ^ 126) (∑ e ∈ range c.dim, charge (number k d c .q i e h b) * charge (number k d c .k j e h b))) h0')
        exact mul_nonneg hS.le (le_trans (by positivity) (le_max_left ..))
      · exact (hm.numbers .v j (show j < c.keys by omega) e he h hh b hb).2
      · rw [yv j hj]; exact (greatest_le (f := fun j => |number k d c .v j e h b|) hj).trans (le_max_right ..)
    have A := A S fun j hj m hm' e' => score_error (by omega) hm hh hb hi (j := 128 * (visits c i - 1 - j) + m) (by omega)
      (by have := h1 j hj m hm'; rwa [hkey j hj m, show 128 * (reachOf c i - visits c i) + ((128 * (visits c i - 1 - j) + m : Nat) : Int) = ((128 * (visits c i - 1 - j) + m : Nat) : Int) by omega] at this)
      (greatest_le (f := fun j => scale k * max (1 / 2 ^ 126) (∑ e ∈ range c.dim, charge (number k d c .q i e h b) * charge (number k d c .k j e h b))) e')
    obtain ⟨g1, g2, g3, g4⟩ := end_error S h0' A h3
    have e1 (f : ℝ → ℝ) : ∑ j ∈ range (kept c i), (2 : ℝ) ^ (scale k * ∑ e ∈ range c.dim, number k d c .q i e h b * number k d c .k j e h b) * f (value bf16 (Y j)) =
        ∑ j ∈ range (kept c i), weight k d c i j h b * f (number k d c .v j e h b) := Finset.sum_congr rfl fun j hj => by rw [yv j (Finset.mem_range.1 hj)]; rfl
    have e0 := e1 id
    simp only [id] at e0
    rw [e0, e1 abs] at g3
    exact ⟨g1, g2, g3, g4⟩
#print axioms close
end Lachesis.FA4Causal
