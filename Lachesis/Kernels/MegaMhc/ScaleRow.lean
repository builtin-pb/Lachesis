import Kernels.MegaMhc.ScaleLine

/-! # The first row scaling

From any four words, `FirstRow` either gives four NaNs, some logit not finite, or the row has a finite largest logit `P` and none is a NaN or `+∞` (`first_row`). Then the entry of a largest logit has exponential exactly one, every exponential is finite and at least two least subnormals below zero, and each lane's reciprocal is that of the exact sum up to 5.2 half units. Where a logit is within 100 of `P`, its exponential is that of a real close to the difference. -/

namespace Lachesis.MegaMhc.Scaling
open Lachesis.Float Lachesis.MegaMoeEightGpus.Near

set_option maxRecDepth 4096
local notation "V" => mag f32

/-! ## Words of either sign -/

theorem fin_word {w : ℕ} (h : (f32.ex false w).fin = true) : ∃ s, ∃ c < top, f32.ex false w = coded f32 s c ∧ f32.ord w = if s then -(c:ℤ) else c := by
  obtain ⟨s, -, h2, h3⟩ := f32_raw rfl (f32_magnitude h)
  refine ⟨s, _, f32_magnitude h, ?_, h2⟩
  rw [h3]; unfold coded sig last
  rw [show f32.fracWidth = 23 from rfl, show f32.exponentBias = 127 from rfl]
  congr 1; push_cast; ring

theorem kind (w : ℕ) : IsNan w ∨ (∃ s, f32.ex false w = .inf s) ∨ (f32.ex false w).fin = true := by
  unfold IsNan Fmt.ex
  split
  · exact .inr (.inr rfl)
  · dsimp only; split
    · exact .inl rfl
    · exact .inr (.inl ⟨_, rfl⟩)

/-- An exact value's place in the order, the infinities beyond every finite one. -/
noncomputable def place (e : Ex) : ℝ := match e with
  | .inf s => if s then -2^129 else 2^129
  | e => (e.toRat : ℝ)

theorem place_cases {w : ℕ} (h : ¬IsNan w) :
    (f32.ex false w = .inf false ∧ place (f32.ex false w) = 2^129) ∨ (f32.ex false w = .inf true ∧ place (f32.ex false w) = -2^129) ∨
      ((f32.ex false w).fin = true ∧ place (f32.ex false w) = value w ∧ |value w| ≤ 2^128) := by
  rcases kind w with h1 | ⟨s, h1⟩ | h1
  · exact absurd h1 h
  · cases s
    · exact .inl ⟨h1, by rw [h1]; rfl⟩
    · exact .inr (.inl ⟨h1, by rw [h1]; rfl⟩)
  · refine .inr (.inr ⟨h1, ?_, f32_bound h1⟩)
    unfold value
    cases he : f32.ex false w <;> first | rfl | (rw [he] at h1; cases h1)

theorem pick_word {x y w : ℕ} (g : FP (.pick true false 2) [x,y] w) (hx : ¬IsNan x) (hy : ¬IsNan y) :
    (f32.ex false w = f32.ex false x ∨ f32.ex false w = f32.ex false y) ∧
      place (f32.ex false x) ≤ place (f32.ex false w) ∧ place (f32.ex false y) ≤ place (f32.ex false w) := by
  have back : ∀ u, ¬IsNan u → ∃ u', f32.round .rn false false (f32.ex false u) = some u' ∧ f32.ex false u' = f32.ex false u := fun u hu => by
    rcases kind u with h | ⟨s, h⟩ | h
    · exact absurd h hu
    · rw [h]; cases s
      · exact ⟨0x7f800000, by decide +kernel, by decide +kernel⟩
      · exact ⟨0xff800000, by decide +kernel, by decide +kernel⟩
    · obtain ⟨s, c, hc, h, -⟩ := fin_word h
      have hc' : c ≤ f32.maxFin := by rw [top_eq] at hc; omega
      rw [h]; exact ⟨_, round_code o32 s hc', ex_code o32 s hc'⟩
  have main : (Ex.pick true false (f32.ex false x) (f32.ex false y) = f32.ex false x ∧ place (f32.ex false y) ≤ place (f32.ex false x)) ∨
      (Ex.pick true false (f32.ex false x) (f32.ex false y) = f32.ex false y ∧ place (f32.ex false x) ≤ place (f32.ex false y)) := by
    rcases place_cases hx with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c⟩ <;> rcases place_cases hy with ⟨a', b'⟩ | ⟨a', b'⟩ | ⟨a', b', c'⟩
    case inr.inr.inr.inr =>
      obtain ⟨s, n, q, ex⟩ := numbered a
      obtain ⟨t, m, p, ey⟩ := numbered a'
      have := picked true s t n m q p
      rw [ex, ey]
      exact this
    all_goals
      rw [b, b']
      first | rw [a, a'] | (obtain ⟨s, n, q, ex⟩ := numbered a'; rw [a, ex]) | (obtain ⟨s, n, q, ex⟩ := numbered a; rw [a', ex])
      first
        | exact .inl ⟨rfl, by first | (norm_num; done) | (have := abs_le.1 c; norm_num at this ⊢; linarith) | (have := abs_le.1 c'; norm_num at this ⊢; linarith)⟩
        | exact .inr ⟨rfl, by first | (norm_num; done) | (have := abs_le.1 c; norm_num at this ⊢; linarith) | (have := abs_le.1 c'; norm_num at this ⊢; linarith)⟩
  rcases main with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨u, h3, h4⟩ := back x hx
    have : w = u := flt_word (by simp only [List.map_cons, List.map_nil, Arith.eval, List.foldl]; rw [h1]; exact h3) g
    rw [this, h4]; exact ⟨.inl rfl, le_rfl, h2⟩
  · obtain ⟨u, h3, h4⟩ := back y hy
    have : w = u := flt_word (by simp only [List.map_cons, List.map_nil, Arith.eval, List.foldl]; rw [h1]; exact h3) g
    rw [this, h4]; exact ⟨.inr rfl, h2, le_rfl⟩

/-- A lane's peak is one of the four, and none lies above it. -/
theorem peak_lane {a b : ℕ} (hm : Masks a b) {x p : ℕ → ℕ} (h : Butterfly 4 [a,b] (.pick true false 2) x p) (hx : ∀ i < 4, ¬IsNan (x i)) {l : ℕ} (hl : l < 4) :
    (∃ m < 4, f32.ex false (p l) = f32.ex false (x m)) ∧ ∀ i < 4, place (f32.ex false (x i)) ≤ place (f32.ex false (p l)) := by
  obtain ⟨u, h1, h2⟩ := fly h
  have m1 := hm.lt hl
  have m2 := hm.lt m1.2
  obtain ⟨a1, a2, a3⟩ := pick_word (h1 l hl) (hx _ hl) (hx _ m1.1)
  obtain ⟨b1, b2, b3⟩ := pick_word (h1 _ m1.2) (hx _ m1.2) (hx _ m2.1)
  have n1 : ¬IsNan (u l) := by unfold IsNan; rcases a1 with e | e <;> rw [e] <;> [exact hx _ hl; exact hx _ m1.1]
  have n2 : ¬IsNan (u (l ^^^ b)) := by unfold IsNan; rcases b1 with e | e <;> rw [e] <;> [exact hx _ m1.2; exact hx _ m2.1]
  obtain ⟨c1, c2, c3⟩ := pick_word (h2 l hl) n1 n2
  refine ⟨?_, fun i hi => ?_⟩
  · rcases c1 with e | e <;> rw [e]
    · rcases a1 with e | e <;> rw [e] <;> [exact ⟨_, hl, rfl⟩; exact ⟨_, m1.1, rfl⟩]
    · rcases b1 with e | e <;> rw [e] <;> [exact ⟨_, m1.2, rfl⟩; exact ⟨_, m2.1, rfl⟩]
  · rcases hm.meets hl hi with rfl | rfl | rfl | rfl
    exacts [a2.trans c2, a3.trans c2, b2.trans c3, b3.trans c3]

/-! ## The exponent -/

/-- A finite number that is not positive, or `-∞`. -/
def Low (w : ℕ) (P : ℝ) : Prop := ((f32.ex false w).fin = true ∧ value w ≤ P) ∨ f32.ex false w = .inf true

theorem low_rnd {o : Arith} {xs : List ℕ} {w : ℕ} {s : Bool} {n : ℕ} {q : ℤ} (g : FP o xs w)
    (ev : o.eval .rn (xs.map (f32.ex false)) = .num s n 1 q) (hX : ((Ex.num s n 1 q).toRat : ℝ) ≤ 0) :
    Low w 0 ∧ (((Ex.num s n 1 q).toRat : ℝ) = 0 → (f32.ex false w).fin = true ∧ value w = 0) := by
  obtain ⟨c, h1, rfl, h3, -, -⟩ := rnd g ev
  rw [num_value, Nat.cast_one, div_one] at hX ⊢
  have p : (0:ℝ) < 2^q := by positivity
  have n0 : n = 0 ∨ s = true := by
    by_contra! h
    have : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h.1
    rw [Bool.eq_false_iff.2 h.2] at hX
    simp only [Bool.false_eq_true, ite_false, one_mul] at hX
    linarith [mul_pos this p]
  have zero : n = 0 → (f32.ex false (f32.sign s + c)).fin = true ∧ value (f32.sign s + c) = 0 := fun h => by
    rw [h3 h]; unfold value; rw [ex_code o32 s (Nat.zero_le _)]
    exact ⟨rfl, by rw [coded_value, V_zero, mul_zero]⟩
  refine ⟨?_, fun h => zero ?_⟩
  · rcases n0 with h | rfl
    · exact .inl ⟨(zero h).1, (zero h).2.le⟩
    · rcases Nat.lt_or_eq_of_le h1 with h | rfl
      · refine .inl ?_
        unfold value; rw [ex_code o32 true (by rw [top_eq] at h; omega)]
        exact ⟨rfl, by rw [coded_value]; simp [V_nonneg]⟩
      · exact .inr (by decide +kernel)
  · by_contra hn
    have : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have := mul_pos this p
    cases s <;> simp at h <;> [skip; skip] <;> (rcases h with h | h <;> [exact hn h; exact absurd h p.ne'])

/-- The logit less the peak. -/
theorem low_sub {x p d : ℕ} (g : FP .sub [x,p] d) (hp : (f32.ex false p).fin = true) (hx : Low x (value p)) :
    Low d 0 ∧ ((f32.ex false x).fin = true → value x = value p → (f32.ex false d).fin = true ∧ value d = 0) := by
  obtain ⟨t, m, k, ey⟩ := numbered hp
  rcases hx with ⟨h1, h2⟩ | h
  · obtain ⟨s, n, q, ex⟩ := numbered h1
    obtain ⟨u, r, j, e1, e2⟩ := add_num s (!t) n m q k
    have hv : ((Ex.num u r 1 j).toRat : ℝ) = value x - value p := by
      unfold value; rw [e2, ex, ey, num_value, num_value, num_value]; cases t <;> simp <;> ring
    obtain ⟨h3, h4⟩ := low_rnd g (by simp only [List.map_cons, List.map_nil, Arith.eval, ex, ey]; exact e1) (by rw [hv]; linarith)
    exact ⟨h3, fun _ h => h4 (by rw [hv, h, sub_self])⟩
  · refine ⟨.inr ?_, fun h1 => by rw [h] at h1; cases h1⟩
    have : d = 0xff800000 := flt_word (by simp only [List.map_cons, List.map_nil, Arith.eval, h, ey]; exact show f32.round .rn false false (.inf true) = _ by decide +kernel) g
    rw [this]; decide +kernel

theorem scale_ex : f32.ex false 0x3fb8aa3b = .num false 12102203 1 (-23) := by decide +kernel
theorem scale_value : value 0x3fb8aa3b = 12102203 / 2^23 := by unfold value; rw [scale_ex, num_value]; norm_num

/-- Times `log₂ e`. -/
theorem low_mul {d z : ℕ} (g : FP .mul [d, 0x3fb8aa3b] z) (hd : Low d 0) :
    Low z 0 ∧ ((f32.ex false d).fin = true → value d = 0 → (f32.ex false z).fin = true ∧ value z = 0) := by
  rcases hd with ⟨h1, h2⟩ | h
  · obtain ⟨s, n, q, ex⟩ := numbered h1
    have hv := mul_num s false n 12102203 q (-23)
    rw [← ex, ← scale_ex] at hv
    change _ = value d * value 0x3fb8aa3b at hv
    rw [scale_value] at hv
    obtain ⟨h3, h4⟩ := low_rnd g (by simp only [List.map_cons, List.map_nil, Arith.eval, ex, scale_ex]; rfl) (by rw [hv]; exact mul_nonpos_of_nonpos_of_nonneg h2 (by norm_num))
    exact ⟨h3, fun _ h => h4 (by rw [hv, h, zero_mul])⟩
  · refine ⟨.inr ?_, fun h1 => by rw [h] at h1; cases h1⟩
    have : z = 0xff800000 := flt_word (by simp only [List.map_cons, List.map_nil, Arith.eval, h, scale_ex]; exact show f32.round .rn false false (.inf true) = _ by decide +kernel) g
    rw [this]; decide +kernel

/-- **The exponential** of a number that is not positive: at most two steps below zero and little above one; exactly one of zero. -/
theorem low_ex2 {z e : ℕ} (h : Float.Holds .ex2 false [z] e) (hz : Low z 0) :
    (f32.ex false e).fin = true ∧ -(2 / 2^149) ≤ value e ∧ value e ≤ 1 + 7 / 2^24 ∧
      ((f32.ex false z).fin = true → value z = 0 → value e = 1) := by
  rcases hz with ⟨h1, h2⟩ | h1
  · obtain ⟨f, g⟩ := h.ex2_plain h1 (h2.trans (by norm_num))
    change |value e - (2:ℝ)^value z| ≤ 6/2^24 * (2:ℝ)^value z + 1/2^125 at g
    have y1 : (2:ℝ)^value z ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) h2
    have y0 : (0:ℝ) < (2:ℝ)^value z := by positivity
    have g1 := abs_le.1 g
    obtain ⟨-, h⟩ := h
    simp only [List.map_cons, List.map_nil] at h
    cases hs : Fn.special .ex2 [f32.ex false z] with
    | some v =>
      have : e = 0x3f800000 := by
        obtain ⟨s, n, q, ex⟩ := numbered h1
        cases n with
        | zero => rw [ex] at h; exact h
        | succ n => rw [ex] at hs; cases hs
      have v1 : value e = 1 := by rw [this]; exact f32_one
      exact ⟨f, by rw [v1]; norm_num, by rw [v1]; norm_num, fun _ _ => v1⟩
    | none =>
      rw [hs] at h
      obtain ⟨r, rfl, h⟩ := h
      obtain ⟨-, y, c, hy, hc, hd⟩ := h ⟨2,0,0⟩ rfl
      obtain rfl : y = (2:ℝ)^value z := sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa [Fn.real, value] using hy))
      obtain ⟨k1, -⟩ := rounds_half hc y0.le (y1.trans (by norm_num))
      change |f32.ord r - f32.ord c| ≤ 2 at hd
      rw [ord_code k1.le] at hd
      change (f32.ex false r).fin = true at f
      refine ⟨f, ?_, ?_, fun _ h0 => ?_⟩
      · obtain ⟨s, b, hb, e1, e2⟩ := fin_word f
        have hv : value r = (if s then -1 else 1) * V b := by unfold value; rw [e1, coded_value]
        change -(2/2^149) ≤ value r
        rw [hv]
        cases s
        · simp only [Bool.false_eq_true, ite_false, one_mul]; exact le_trans (by norm_num) (V_nonneg b)
        · simp only [ite_true] at e2 ⊢
          have b2 : b ≤ 2 := by have := (abs_le.1 hd).1; omega
          have := V_mono b2
          rw [show V 2 = (2:ℕ) * 2^(-149:ℤ) from rfl] at this
          norm_num at *; linarith
      · change value r ≤ _; change _ ≤ value r - _ ∧ value r - _ ≤ _ at g1; linarith
      · obtain ⟨s, n, q, ex⟩ := numbered h1
        cases n with
        | zero => rw [ex] at hs; cases hs
        | succ n =>
          unfold value at h0; rw [ex, num_value] at h0
          have : (0:ℝ) < ((n+1 : ℕ):ℝ) / (1:ℕ) * 2^q := by positivity
          cases s <;> simp at h0 <;> [skip; skip] <;> (rcases h0 with h0 | h0 <;> [(exact absurd h0 (by positivity)); exact absurd h0 (by positivity)])
  · have : e = 0 := by
      have h := h.2
      simp only [List.map_cons, List.map_nil, h1] at h
      exact h
    have v0 : value e = 0 := by rw [this]; exact f32_zero
    exact ⟨by rw [this]; decide +kernel, by rw [v0]; norm_num, by rw [v0]; norm_num, fun h => by rw [h1] at h; cases h⟩

/-- The exponential of an ordinary difference, as that of a real close to it. -/
theorem near_ex2 {x p d z e : ℕ} (g : FP .sub [x,p] d) (g' : FP .mul [d, 0x3fb8aa3b] z) (h : Float.Holds .ex2 false [z] e)
    (hx : (f32.ex false x).fin = true) (hp : (f32.ex false p).fin = true) (h0 : value x ≤ value p) (h1 : value p - value x ≤ 100) :
    ∃ W : ℝ, |W - (value x - value p)| ≤ 0.1335 / 10^6 * (value p - value x) + 1 / 2^140 ∧
      |value e - Real.exp W| ≤ 6 / 2^24 * Real.exp W + 1 / 2^125 := by
  obtain ⟨f1, e1⟩ := f32_sub g hx hp (abs_le.2 ⟨by change _ ≤ value x - value p; norm_num at *; linarith, by change value x - value p ≤ _; norm_num at *; linarith⟩)
  change |value d - (value x - value p)| ≤ max (|value x - value p| / 2^24) _ at e1
  rw [abs_of_nonpos (by linarith : value x - value p ≤ 0)] at e1
  have m1 : max (-(value x - value p) / 2^24) (1/2^150) ≤ -(value x - value p) / 2^24 + 1/2^150 := max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by linarith))
  have e1 := abs_le.1 (e1.trans m1)
  have hX : -100 ≤ value x - value p := by linarith
  have hX0 : value x - value p ≤ 0 := by linarith
  rw [show value p - value x = -(value x - value p) by ring]
  generalize value x - value p = X at *
  have k : value d * value 0x3fb8aa3b = value d * (12102203 / 2^23) := by rw [scale_value]
  have db : |value d * (12102203 / 2^23)| ≤ -X * 1.4427 + 1/2^149 := abs_le.2 ⟨by norm_num at *; linarith, by norm_num at *; linarith⟩
  obtain ⟨f2, e2, -⟩ := f32_mul g' f1 (by decide +kernel) (by change |value d * value 0x3fb8aa3b| ≤ _; rw [k]; norm_num at *; linarith)
  change |value z - value d * value 0x3fb8aa3b| ≤ max (|value d * value 0x3fb8aa3b| / 2^24) _ at e2
  rw [k] at e2
  have m2 : max (|value d * (12102203 / 2^23)| / 2^24) (1/2^150) ≤ (-X * 1.4427 + 1/2^149) / 2^24 + 1/2^150 :=
    max_le (le_add_of_le_of_nonneg (by gcongr) (by positivity)) (le_add_of_nonneg_left (div_nonneg (by have : (0:ℝ) < 1/2^149 := by positivity
                                                                                                       linarith) (by positivity)))
  have e2 := abs_le.1 (e2.trans m2)
  obtain ⟨-, e3⟩ := h.ex2_plain f2 (by change value z ≤ 9; norm_num at *; linarith)
  change |value e - (2:ℝ)^value z| ≤ 6/2^24 * (2:ℝ)^value z + 1/2^125 at e3
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)] at e3
  refine ⟨Real.log 2 * value z, ?_, e3⟩
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  -- the error of the product with the logarithm, a linear matter once the logarithm multiplies a number of known sign
  have k1 : |Real.log 2 * (value z - value d * (12102203 / 2^23))| ≤ 0.6932 * ((-X * 1.4427 + 1/2^149) / 2^24 + 1/2^150) := by
    rw [abs_mul, abs_of_pos (by linarith)]
    exact mul_le_mul (by linarith) (abs_le.2 e2) (abs_nonneg _) (by norm_num)
  have k2 : |Real.log 2 * (12102203 / 2^23) * (value d - X)| ≤ 1.0001 * (-X / 2^24 + 1/2^150) := by
    rw [abs_mul, abs_of_pos (by linarith)]
    exact mul_le_mul (by norm_num at *; linarith) (abs_le.2 e1) (abs_nonneg _) (by norm_num)
  have k3 : |(Real.log 2 * (12102203 / 2^23) - 1) * X| ≤ 1.42 / 10^8 * -X := by
    rw [abs_mul, abs_of_nonpos hX0]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by norm_num at *; linarith, by norm_num at *; linarith⟩) (by linarith)
  have k1 := abs_le.1 k1; have k2 := abs_le.1 k2; have k3 := abs_le.1 k3
  clear e3 m2 e2 db k e1 m1
  exact abs_le.2 ⟨by norm_num at *; linarith, by norm_num at *; linarith⟩

/-! ## The row -/

/-- A row's total, where the exponentials add up to at least about one. -/
theorem row_total {a b : ℕ} (hm : Masks a b) {e t : ℕ → ℕ} (h : Butterfly 4 [a,b] .add e t)
    (he : ∀ i < 4, (f32.ex false (e i)).fin = true ∧ -(2 / 2^149) ≤ value (e i) ∧ value (e i) ≤ 1 + 7 / 2^24) {l : ℕ} (hl : l < 4) {S : ℝ}
    (hS : ∑ i ∈ Finset.range 4, value (e i) = S) (hs : 0.9999 ≤ S) :
    (f32.ex false (t l)).fin = true ∧ |value (t l) - S| ≤ 2.0001 / 2^24 * S := by
  obtain ⟨u, h1, h2⟩ := fly h
  have m1 := hm.lt hl
  have m2 := hm.lt m1.2
  rw [← hm.cover hl fun i => value (e i)] at hS
  have a1 := he _ hl; have a2 := he _ m1.1; have a3 := he _ m1.2; have a4 := he _ m2.1
  have add : ∀ {x y w : ℕ} {B : ℝ}, FP .add [x,y] w → (f32.ex false x).fin = true → (f32.ex false y).fin = true → |value x + value y| ≤ B → 1/2^126 ≤ B → B ≤ 100 →
      (f32.ex false w).fin = true ∧ |value w - (value x + value y)| ≤ B / 2^24 := fun g hx hy hb h0 h1 => by
    obtain ⟨f, e, -⟩ := f32_add g hx hy (hb.trans (h1.trans (by norm_num)))
    exact ⟨f, e.trans (half_le hb h0)⟩
  obtain ⟨f1, e1⟩ := add (B := value (e l) + value (e (l ^^^ a)) + 1/2^125) (h1 l hl) a1.1 a2.1 (abs_le.2 ⟨by norm_num at *; linarith, by norm_num at *⟩) (by norm_num at *; linarith) (by norm_num at *; linarith)
  obtain ⟨f2, e2⟩ := add (B := value (e (l ^^^ b)) + value (e ((l ^^^ b) ^^^ a)) + 1/2^125) (h1 _ m1.2) a3.1 a4.1 (abs_le.2 ⟨by norm_num at *; linarith, by norm_num at *⟩) (by norm_num at *; linarith) (by norm_num at *; linarith)
  have e1 := abs_le.1 e1; have e2 := abs_le.1 e2
  obtain ⟨f3, e3⟩ := add (B := 1.00001 * S) (h2 l hl) f1 f2 (abs_le.2 ⟨by norm_num at *; linarith, by norm_num at *; linarith⟩) (by norm_num at *; linarith) (by norm_num at *; linarith)
  have e3 := abs_le.1 e3
  exact ⟨f3, abs_le.2 ⟨by norm_num at *; linarith, by norm_num at *; linarith⟩⟩

theorem nan_fma {x y z w : ℕ} (g : FP .fma [x,y,z] w) (h : IsNan y) : IsNan w := nan_of g (by
  simp only [List.map_cons, List.map_nil, Arith.eval]
  rw [show f32.ex false y = _ from h]
  cases f32.ex false x <;> rfl)

theorem nan_sub {x y w : ℕ} (g : FP .sub [x,y] w) (h : f32.ex false x = .nan false ∨ ∃ s, f32.ex false x = .inf s ∧ f32.ex false y = .inf s) : IsNan w := nan_of g (by
  simp only [List.map_cons, List.map_nil, Arith.eval]
  rcases h with h | ⟨s, h, h'⟩
  · rw [h]; rfl
  · rw [h, h']; cases s <;> rfl)

/-- **The first row scaling.** -/
theorem first_row {eps : ℕ} {x y : ℕ → ℕ} (h : FirstRow eps x y) :
    ((∀ l < 4, IsNan (y l)) ∧ ¬∀ i < 4, (f32.ex false (x i)).fin = true) ∨ ∃ P : ℝ, (∀ i < 4, Low (x i) P) ∧ (∃ m < 4, (f32.ex false (x m)).fin = true ∧ value (x m) = P) ∧
      ∃ e r : ℕ → ℕ, (∀ i < 4, (f32.ex false (e i)).fin = true ∧ -(2 / 2^149) ≤ value (e i) ∧ value (e i) ≤ 1 + 7 / 2^24 ∧
          ((f32.ex false (x i)).fin = true → value (x i) = P → value (e i) = 1) ∧
          ((f32.ex false (x i)).fin = true → P - value (x i) ≤ 100 → ∃ W : ℝ, |W - (value (x i) - P)| ≤ 0.1335 / 10^6 * (P - value (x i)) + 1 / 2^140 ∧
            |value (e i) - Real.exp W| ≤ 6 / 2^24 * Real.exp W + 1 / 2^125)) ∧
        ∀ i < 4, (f32.ex false (r i)).fin = true ∧ |value (r i) * (∑ i ∈ Finset.range 4, value (e i)) - 1| ≤ 5.2 / 2^24 ∧ FP .fma [e i, r i, eps] (y i) := by
  have hm : Masks 2 1 := .inr ⟨rfl, rfl⟩
  obtain ⟨p, e, t, hp, he, ht, hy⟩ := h
  -- one lane's NaN difference spreads to all four
  have spread : ∀ i < 4, (∀ d, FP .sub [x i, p i] d → IsNan d) → ∀ l < 4, IsNan (y l) := fun i hi hd l hl => by
    obtain ⟨d, z, h1, h2, h3⟩ := he i hi
    obtain ⟨r, h4, h5⟩ := hy l hl
    exact nan_fma h5 (nan_approx (.inl rfl) h4 (nan_fly hm ht hi (nan_approx (.inr rfl) h3 (nan_mul h2 (.inl (hd d h1)))) l hl))
  by_cases hn : ∃ i < 4, IsNan (x i)
  · obtain ⟨i, hi, hn⟩ := hn
    exact .inl ⟨spread i hi fun d g => nan_sub g (.inl hn), fun h => by have := h i hi; rw [hn] at this; cases this⟩
  push Not at hn
  have lanes := fun l (hl : l < 4) => peak_lane hm hp hn hl
  have same : ∀ l < 4, place (f32.ex false (p l)) = place (f32.ex false (p 0)) := fun l hl => by
    obtain ⟨⟨m, h1, h2⟩, h3⟩ := lanes l hl
    obtain ⟨⟨m', h1', h2'⟩, h3'⟩ := lanes 0 (by decide)
    exact le_antisymm (by rw [h2]; exact h3' m h1) (by rw [h2']; exact h3 m' h1')
  have pn : ∀ l < 4, ¬IsNan (p l) := fun l hl => by
    obtain ⟨⟨m, h1, h2⟩, -⟩ := lanes l hl
    unfold IsNan; rw [h2]; exact hn m h1
  have far : ∀ {v : ℝ}, |v| ≤ 2^128 → v < 2^129 ∧ -2^129 < v := fun h => by have := abs_le.1 h; norm_num at *; constructor <;> linarith
  rcases place_cases (pn 0 (by decide)) with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1, h2⟩
  · obtain ⟨⟨m, k1, k2⟩, -⟩ := lanes 0 (by decide)
    refine .inl ⟨spread m k1 fun d g => nan_sub g (.inr ⟨false, by rw [← k2, h0], ?_⟩), fun h => by have := h m k1; rw [← k2, h0] at this; cases this⟩
    rcases place_cases (pn m k1) with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h, h'⟩
    · exact h
    · have := same m k1; rw [h, h1] at this; norm_num at this
    · have := same m k1; rw [h, h1] at this; exact absurd this (far h').1.ne
  · suffices h : f32.ex false (x 0) = .inf true from
      .inl ⟨spread 0 (by decide) fun d g => nan_sub g (.inr ⟨true, h, h0⟩), fun h' => by have := h' 0 (by decide); rw [h] at this; cases this⟩
    have k := (lanes 0 (by decide)).2 0 (by decide)
    rw [h1] at k
    rcases place_cases (hn 0 (by decide)) with ⟨-, h⟩ | ⟨h, -⟩ | ⟨-, h, h'⟩
    · rw [h] at k; norm_num at k
    · exact h
    · rw [h] at k; exact absurd k (not_le.2 (far h').2)
  · right
    have pf : ∀ l < 4, (f32.ex false (p l)).fin = true ∧ value (p l) = value (p 0) := fun l hl => by
      have k := same l hl
      rw [h1] at k
      rcases place_cases (pn l hl) with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, h', -⟩
      · rw [h] at k; exact absurd k.symm (far h2).1.ne
      · rw [h] at k; exact absurd k (far h2).2.ne
      · exact ⟨h, by rw [← h', k]⟩
    have low : ∀ i < 4, Low (x i) (value (p 0)) := fun i hi => by
      have k := (lanes 0 (by decide)).2 i hi
      rw [h1] at k
      rcases place_cases (hn i hi) with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, h', -⟩
      · rw [h] at k; exact absurd k (not_le.2 (far h2).1)
      · exact .inr h
      · exact .inl ⟨h, by rw [← h']; exact k⟩
    have top1 : ∃ m < 4, (f32.ex false (x m)).fin = true ∧ value (x m) = value (p 0) := by
      obtain ⟨⟨m, k1, k2⟩, -⟩ := lanes 0 (by decide)
      exact ⟨m, k1, by rw [← k2]; exact h0, by unfold value; rw [k2]⟩
    have es : ∀ i < 4, (f32.ex false (e i)).fin = true ∧ -(2 / 2^149) ≤ value (e i) ∧ value (e i) ≤ 1 + 7 / 2^24 ∧
          ((f32.ex false (x i)).fin = true → value (x i) = value (p 0) → value (e i) = 1) ∧
          ((f32.ex false (x i)).fin = true → value (p 0) - value (x i) ≤ 100 → ∃ W : ℝ, |W - (value (x i) - value (p 0))| ≤ 0.1335 / 10^6 * (value (p 0) - value (x i)) + 1 / 2^140 ∧
            |value (e i) - Real.exp W| ≤ 6 / 2^24 * Real.exp W + 1 / 2^125) := fun i hi => by
      obtain ⟨d, z, g1, g2, g3⟩ := he i hi
      obtain ⟨a1, a2⟩ := low_sub g1 (pf i hi).1 (by rw [(pf i hi).2]; exact low i hi)
      obtain ⟨b1, b2⟩ := low_mul g2 a1
      obtain ⟨c1, c2, c3, c4⟩ := low_ex2 g3 b1
      refine ⟨c1, c2, c3, fun f v => ?_, fun f v => ?_⟩
      · have a := a2 f (by rw [v, (pf i hi).2])
        exact (fun b => c4 b.1 b.2) (b2 a.1 a.2)
      · have k : value (x i) ≤ value (p 0) := by
          rcases low i hi with h | h
          · exact h.2
          · rw [h] at f; cases f
        rw [← (pf i hi).2] at k v ⊢
        exact near_ex2 g1 g2 g3 f (pf i hi).1 k v
    obtain ⟨m, m1, m2, m3⟩ := top1
    have S1 : 0.9999 ≤ ∑ i ∈ Finset.range 4, value (e i) := by
      have h := (es m m1).2.2.2.1 m2 m3
      have a1 := (es 0 (by decide)).2.1; have a2 := (es 1 (by decide)).2.1; have a3 := (es 2 (by decide)).2.1; have a4 := (es 3 (by decide)).2.1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      interval_cases m <;> norm_num at * <;> linarith
    have S2 : ∑ i ∈ Finset.range 4, value (e i) ≤ 4.001 := by
      have a1 := (es 0 (by decide)).2.2.1; have a2 := (es 1 (by decide)).2.2.1; have a3 := (es 2 (by decide)).2.2.1; have a4 := (es 3 (by decide)).2.2.1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num at *; linarith
    choose! r hr using hy
    refine ⟨value (p 0), low, ⟨m, m1, m2, m3⟩, e, r, es, fun i hi => ?_⟩
    obtain ⟨g1, g2⟩ := hr i hi
    obtain ⟨t1, t2⟩ := row_total hm ht (fun i hi => ⟨(es i hi).1, (es i hi).2.1, (es i hi).2.2.1⟩) hi rfl S1
    have t2 := abs_le.1 t2
    generalize ∑ i ∈ Finset.range 4, value (e i) = S at *
    obtain ⟨r1, r2, r3⟩ := Float.Holds.rcp_error g1 t1 (by change _ ≤ value (t i); norm_num at *; linarith) (by change value (t i) ≤ _; norm_num at *; linarith)
    change 0 < value (r i) at r2
    change |value (r i) - (value (t i))⁻¹| ≤ 3.1 / 2^24 * (value (t i))⁻¹ at r3
    refine ⟨r1, ?_, g2⟩
    have T0 : 0 < value (t i) := by norm_num at *; linarith
    -- `r t` is within 3.1 of one and `S` within 2.0001 of `t`
    have k1 : |value (r i) * value (t i) - 1| ≤ 3.1 / 2^24 := by
      have := mul_le_mul_of_nonneg_right r3 T0.le
      rw [mul_assoc, inv_mul_cancel₀ T0.ne', mul_one, ← abs_of_pos T0, ← abs_mul, abs_of_pos T0, sub_mul, inv_mul_cancel₀ T0.ne'] at this
      exact this
    have k1 := abs_le.1 k1
    have k2 : value (r i) * (S - value (t i)) ≤ value (r i) * (2.0001 / 2^24 * S) := mul_le_mul_of_nonneg_left (by linarith) r2.le
    have k3 : value (r i) * (-(2.0001 / 2^24 * S)) ≤ value (r i) * (S - value (t i)) := mul_le_mul_of_nonneg_left (by linarith) r2.le
    exact abs_le.2 ⟨by norm_num at *; linarith, by norm_num at *; linarith⟩

end Lachesis.MegaMhc.Scaling
