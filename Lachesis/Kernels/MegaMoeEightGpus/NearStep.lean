import Kernels.MegaMoeEightGpus.NearRound

/-! # The bound: the instructions between the products, on finite numbers -/

namespace Lachesis.MegaMoeEightGpus.Near
open Lachesis.Float
open Lachesis.MegaMoeEightGpus.Work (value)

set_option maxRecDepth 4096

/-- Word `x` of `f` is a sign and a finite code. -/
def Word (f : Fmt) (x : ℕ) (s : Bool) (c : ℕ) : Prop := c ≤ f.maxFin ∧ x = f.sign s + c
theorem Word.ex {f : Fmt} (hf : Ours f) {x : ℕ} {s : Bool} {c : ℕ} (h : Word f x s c) : f.ex false x = coded f s c := by rw [h.2]; exact ex_code hf s h.1
theorem Word.fin {f : Fmt} (hf : Ours f) {x : ℕ} {s : Bool} {c : ℕ} (h : Word f x s c) : (f.ex false x).fin = true := by rw [h.ex hf]; rfl
theorem Word.value {f : Fmt} (hf : Ours f) {x : ℕ} {s : Bool} {c : ℕ} (h : Word f x s c) : value f x = (if s then -1 else 1) * mag f c := by rw [h.2]; exact (value_code hf s h.1).2
theorem Word.abs {f : Fmt} (hf : Ours f) {x : ℕ} {s : Bool} {c : ℕ} (h : Word f x s c) : |Work.value f x| = mag f c := by
  rw [h.value hf, abs_mul, abs_of_nonneg (mag_nonneg f c)]; cases s <;> simp
theorem o32 : Ours f32 := .inl rfl
theorem o16 : Ours bf16 := .inr (.inl rfl)

/-! ## The one result of an instruction -/

theorem low32 : (2 : ℝ) ^ (-127 - (f32.fracWidth : ℤ)) = 1 / 2 ^ 150 := by change (2 : ℝ) ^ (-150 : ℤ) = _; norm_num
theorem low16 : (2 : ℝ) ^ (-127 - (bf16.fracWidth : ℤ)) = 1 / 2 ^ 134 := by change (2 : ℝ) ^ (-134 : ℤ) = _; norm_num
theorem low8 : (2 : ℝ) ^ (-(e4m3.exponentBias : ℤ) - (e4m3.fracWidth : ℤ)) = 1 / 2 ^ 10 := by change (2 : ℝ) ^ (-10 : ℤ) = _; norm_num

theorem flt_word {o : Arith} {f : Fmt} {xs : List ℕ} {w y : ℕ} (hr : f.round .rn false false (o.eval .rn (xs.map (f.ex false))) = some y) (hg : (AluOp.flt o f 1 .rn false false).gives xs w) : w = y := by
  simpa [AluOp.gives, AluOp.apply, AluOp.unspec, hr] using hg
theorem cvt_word {f : Fmt} {sf : Bool} {x w y : ℕ} (hr : f.round .rn false sf (f32.ex false x) = some y) (hg : (AluOp.fcvt (.flt f32) f 1 1 .rn false false sf).gives [x] w) : w = y := by
  simpa [AluOp.gives, AluOp.apply, AluOp.unspec, AluOp.lanes, CvtSrc.ex, cvtFtz, hr] using hg

theorem over_real (s : Bool) (n : ℕ) {q e : ℤ} (h : e ≤ q) : ((Ex.num s n 1 q).toRat : ℝ) = (Ex.over s n 1 (q - e) : ℝ) * 2 ^ e := by
  have hp : (2 : ℝ) ^ (q - e).toNat * 2 ^ e = 2 ^ q := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ two_ne_zero, sub_add_cancel]
  cases s <;> simp [Ex.toRat, Ex.over, mul_assoc, hp]

theorem add_num (s t : Bool) (n r : ℕ) (q p : ℤ) : ∃ u m k, (Ex.num s n 1 q).add .rn (.num t r 1 p) = .num u m 1 k ∧ ((Ex.num u m 1 k).toRat : ℝ) = ((Ex.num s n 1 q).toRat : ℝ) + ((Ex.num t r 1 p).toRat : ℝ) := by
  refine ⟨_, _, _, rfl, ?_⟩
  rw [over_real s n (min_le_left q p), over_real t r (min_le_right q p), ← add_mul, ← Int.cast_add]
  simp only [one_mul, num_value, Nat.cast_one, div_one]
  generalize Ex.over s n 1 (q - min q p) + Ex.over t r 1 (p - min q p) = z
  rw [← mul_assoc]
  congr 1
  by_cases hz : z = 0
  · simp [hz]
  simp only [hz, ↓reduceIte, decide_eq_true_eq]
  split
  · rw [neg_one_mul, ← Int.cast_natCast, ← Int.cast_neg]; congr 1; omega
  · rw [one_mul, ← Int.cast_natCast]; congr 1; omega

theorem mul_num (s t : Bool) (n r : ℕ) (q p : ℤ) : ((Ex.num (s != t) (n * r) 1 (q + p)).toRat : ℝ) = ((Ex.num s n 1 q).toRat : ℝ) * ((Ex.num t r 1 p).toRat : ℝ) := by
  cases s <;> cases t <;> simp [num_value, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)] <;> ring

variable {x y z : ℕ}

theorem times (h : Times x y z) (hx : (f32.ex false x).fin = true) (hy : (f32.ex false y).fin = true) (hb : |value f32 x * value f32 y| ≤ 2 ^ 127) :
    ∃ s c, Word f32 z s c ∧ |value f32 z - value f32 x * value f32 y| ≤ |value f32 x * value f32 y| / 2 ^ 24 + 1 / 2 ^ 150 := by
  obtain ⟨s, n, q, ex⟩ := numbered hx
  obtain ⟨t, r, p, ey⟩ := numbered hy
  unfold value at hb ⊢
  rw [ex, ey, ← mul_num] at hb ⊢
  obtain ⟨c, h1, h2, h3⟩ := rounded (.inl rfl) _ (by decide) hb
  obtain rfl := flt_word (y := f32.sign (s != t) + c) (by simp only [List.map_cons, List.map_nil, Arith.eval, ex, ey]; exact h2) h
  rw [low32] at h3
  exact ⟨_, c, ⟨h1, rfl⟩, h3⟩

theorem plus (h : Plus x y z) (hx : (f32.ex false x).fin = true) (hy : (f32.ex false y).fin = true) (hb : |value f32 x + value f32 y| ≤ 2 ^ 127) :
    ∃ s c, Word f32 z s c ∧ |value f32 z - (value f32 x + value f32 y)| ≤ |value f32 x + value f32 y| / 2 ^ 24 + 1 / 2 ^ 150 := by
  obtain ⟨s, n, q, ex⟩ := numbered hx
  obtain ⟨t, r, p, ey⟩ := numbered hy
  obtain ⟨u, m, k, e1, e2⟩ := add_num s t n r q p
  unfold value at hb ⊢
  rw [ex, ey, ← e2] at hb ⊢
  obtain ⟨c, h1, h2, h3⟩ := rounded (.inl rfl) _ (by decide) hb
  obtain rfl := flt_word (y := f32.sign u + c) (by simp only [List.map_cons, List.map_nil, Arith.eval, ex, ey]; rw [e1]; exact h2) h
  rw [low32] at h3
  exact ⟨_, c, ⟨h1, rfl⟩, h3⟩

theorem narrow (h : Narrow x y) (hx : (f32.ex false x).fin = true) (hb : |value f32 x| ≤ 2 ^ 127) : ∃ s c, Word bf16 y s c ∧ |value bf16 y - value f32 x| ≤ |value f32 x| / 2 ^ 8 + 1 / 2 ^ 134 := by
  obtain ⟨s, n, q, ex⟩ := numbered hx
  unfold value at hb ⊢
  rw [ex] at hb ⊢
  obtain ⟨c, h1, h2, h3⟩ := rounded (.inr rfl) s (by decide) hb
  obtain rfl := cvt_word (by rw [ex]; exact h2) h
  rw [low16] at h3
  exact ⟨s, c, ⟨h1, rfl⟩, h3⟩

/-- To FP8: a sixteenth of the number, or half a step of the smallest ones. -/
theorem fp8 (h : ToFp8 x y) (hx : (f32.ex false x).fin = true) (hb : |value f32 x| < 464) : (e4m3.ex false y).fin = true ∧ |value e4m3 y - value f32 x| ≤ max (|value f32 x| / 16) (1 / 2 ^ 10) ∧ |value e4m3 y - value f32 x| ≤ |value f32 x| := by
  obtain ⟨s, n, q, ex⟩ := numbered hx
  have ho : Ours e4m3 := .inr (.inr rfl)
  unfold value at hb ⊢
  rw [ex, num_abs] at hb
  obtain ⟨c, h1, h2, h3, h4, -⟩ := nearest ho true s (n := n) (d := 1) (q := q) (by decide) (by rw [max8.2]; exact hb)
  obtain rfl := cvt_word (by rw [ex]; exact h2) h
  obtain ⟨f, v⟩ := value_code ho s h1
  unfold value at v
  rw [v, ex, num_value, ← mul_sub, abs_mul, abs_mul, show |if s then (-1 : ℝ) else 1| = 1 by cases s <;> simp, one_mul, one_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) / (1 : ℕ) * 2 ^ q)]
  rw [low8] at h3
  exact ⟨f, h3.trans (max_le_max (le_of_eq (by rw [show e4m3.fracWidth = 3 from rfl]; norm_num)) le_rfl), h4⟩

/-! ## The larger, the smaller, the magnitude -/

/-- Of two numbers `pick` gives the one that lies further its way. -/
theorem picked (hi s t : Bool) (n r : ℕ) (q p : ℤ) :
    (Ex.pick hi false (.num s n 1 q) (.num t r 1 p) = .num s n 1 q ∧ if hi then ((Ex.num t r 1 p).toRat : ℝ) ≤ (Ex.num s n 1 q).toRat else ((Ex.num s n 1 q).toRat : ℝ) ≤ (Ex.num t r 1 p).toRat) ∨
    (Ex.pick hi false (.num s n 1 q) (.num t r 1 p) = .num t r 1 p ∧ if hi then ((Ex.num s n 1 q).toRat : ℝ) ≤ (Ex.num t r 1 p).toRat else ((Ex.num t r 1 p).toRat : ℝ) ≤ (Ex.num s n 1 q).toRat) := by
  rw [over_real s n (min_le_left q p), over_real t r (min_le_right q p), mul_le_mul_iff_left₀ (by positivity), mul_le_mul_iff_left₀ (by positivity), Int.cast_le, Int.cast_le]
  simp only [Ex.pick, Ex.cmp]
  generalize Ex.over s n 1 (q - min q p) = a
  generalize Ex.over t r 1 (p - min q p) = b
  rcases lt_trichotomy a b with h | h | h
  · rw [compare_lt_iff_lt.2 h]; cases hi <;> simp [h.le]
  · rw [compare_eq_iff_eq.2 h]; subst h; by_cases e : hi = (Ex.num s n 1 q).isNeg <;> simp [e]
  · rw [compare_gt_iff_gt.2 h]; cases hi <;> simp [h.le]

theorem picks {f : Fmt} (hf : Ours f) {hi : Bool} (h : (AluOp.flt (.pick hi false 2) f 1 .rn false false).gives [x, y] z) {s t : Bool} {c d : ℕ} (hx : Word f x s c) (hy : Word f y t d) :
    (z = x ∧ if hi then value f y ≤ value f x else value f x ≤ value f y) ∨ (z = y ∧ if hi then value f x ≤ value f y else value f y ≤ value f x) := by
  have ev : ((Arith.pick hi false 2).eval .rn ([x, y].map (f.ex false))) = Ex.pick hi false (f.ex false x) (f.ex false y) := rfl
  unfold value
  have hp := picked hi s t (sig f.fracWidth c) (sig f.fracWidth d) (last f.exponentBias f.fracWidth c) (last f.exponentBias f.fracWidth d)
  change (Ex.pick hi false (coded f s c) (coded f t d) = coded f s c ∧ _) ∨ (_ = coded f t d ∧ _) at hp
  rw [hx.ex hf, hy.ex hf] at *
  rcases hp with ⟨e, le⟩ | ⟨e, le⟩
  · refine .inl ⟨?_, le⟩
    rw [hx.2]; exact flt_word (by rw [ev]; exact (congrArg _ e).trans (round_code hf s hx.1)) h
  · refine .inr ⟨?_, le⟩
    rw [hy.2]; exact flt_word (by rw [ev]; exact (congrArg _ e).trans (round_code hf t hy.1)) h

theorem magnitude {f : Fmt} (hf : Ours f) (h : Magnitude f x y) {s : Bool} {c : ℕ} (hx : Word f x s c) : y = c ∧ Word f y false c := by
  have e : y = f.sign false + c := flt_word (by simp only [List.map_cons, List.map_nil, Arith.eval, hx.ex hf]; exact round_code hf false hx.1) h
  exact ⟨by rw [e]; exact Nat.zero_add c, hx.1, e⟩

theorem ten_word : Word bf16 ten false 16672 ∧ value bf16 ten = 10 := by
  have w : Word bf16 ten false 16672 := ⟨by decide, rfl⟩
  refine ⟨w, ?_⟩
  rw [w.value o16, show mag bf16 16672 = (160 : ℕ) * 2 ^ (-4 : ℤ) from rfl]; norm_num

/-- The gate's: the smaller of it and ten. -/
theorem held (h : Smaller x ten z) {s : Bool} {c : ℕ} (hx : Word bf16 x s c) : ∃ t d, Word bf16 z t d ∧ value bf16 z = min (value bf16 x) 10 := by
  have := picks o16 h hx ten_word.1
  rw [ten_word.2] at this
  simp only [Bool.false_eq_true, ite_false] at this
  rcases this with ⟨rfl, le⟩ | ⟨rfl, le⟩
  · exact ⟨s, c, hx, (min_eq_left le).symm⟩
  · exact ⟨_, _, ten_word.1, by rw [ten_word.2, min_eq_right le]⟩

/-! ## Signs and halves -/

theorem xor_top {k c : ℕ} (hc : c < 2 ^ k) : c ^^^ 2 ^ k = 2 ^ k + c ∧ (2 ^ k + c) ^^^ 2 ^ k = c := by
  have pos := Nat.two_pow_pos k
  have both : ∀ a, (a ^^^ 2 ^ k) / 2 ^ k = a / 2 ^ k ^^^ 1 ∧ (a ^^^ 2 ^ k) % 2 ^ k = a % 2 ^ k := fun a =>
    ⟨by rw [Nat.xor_div_two_pow, Nat.div_self pos], by rw [Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]⟩
  constructor
  · obtain ⟨h1, h2⟩ := both c
    rw [Nat.div_eq_of_lt hc] at h1; rw [Nat.mod_eq_of_lt hc] at h2
    rw [← Nat.div_add_mod (c ^^^ 2 ^ k) (2 ^ k), h1, h2]; simp
  · obtain ⟨h1, h2⟩ := both (2 ^ k + c)
    rw [Nat.add_div_left _ pos, Nat.div_eq_of_lt hc] at h1; rw [Nat.add_mod_left, Nat.mod_eq_of_lt hc] at h2
    rw [← Nat.div_add_mod ((2 ^ k + c) ^^^ 2 ^ k) (2 ^ k), h1, h2]; simp

/-- A bf16 number's f32 is the same number, and with the top bit turned its negative. -/
theorem wide {s : Bool} {c : ℕ} (hx : Word bf16 x s c) : Word f32 (2 ^ 16 * x) s (2 ^ 16 * c) ∧ value f32 (2 ^ 16 * x) = value bf16 x ∧ Word f32 ((2 ^ 16 * x) ^^^ 2 ^ 31) (!s) (2 ^ 16 * c) ∧ value f32 ((2 ^ 16 * x) ^^^ 2 ^ 31) = -value bf16 x := by
  have hc : c ≤ 32639 := hx.1
  have le : 2 ^ 16 * c ≤ f32.maxFin := by change _ ≤ 2139095039; omega
  have e : mag f32 (2 ^ 16 * c) = mag bf16 c := by
    unfold mag sig last
    change ((((if 2 ^ 16 * c / 2 ^ 23 = 0 then 0 else 2 ^ 23) + 2 ^ 16 * c % 2 ^ 23 : ℕ) : ℝ) * 2 ^ (((max (2 ^ 16 * c / 2 ^ 23) 1 : ℕ) : ℤ) - (127 : ℕ) - (23 : ℕ))) = (((if c / 2 ^ 7 = 0 then 0 else 2 ^ 7) + c % 2 ^ 7 : ℕ) : ℝ) * 2 ^ (((max (c / 2 ^ 7) 1 : ℕ) : ℤ) - (127 : ℕ) - (7 : ℕ))
    rw [show 2 ^ 16 * c / 2 ^ 23 = c / 2 ^ 7 by omega, show ((if c / 2 ^ 7 = 0 then 0 else 2 ^ 23) + 2 ^ 16 * c % 2 ^ 23) = 2 ^ 16 * ((if c / 2 ^ 7 = 0 then 0 else 2 ^ 7) + c % 2 ^ 7) by split <;> omega,
      show ((max (c / 2 ^ 7) 1 : ℕ) : ℤ) - (127 : ℕ) - (7 : ℕ) = (((max (c / 2 ^ 7) 1 : ℕ) : ℤ) - (127 : ℕ) - (23 : ℕ)) + (16 : ℕ) by push_cast; ring, zpow_add₀ two_ne_zero, zpow_natCast]
    push_cast; ring
  have sg : ∀ s : Bool, f32.sign s = if s then 2 ^ 31 else 0 := fun _ => rfl
  have w1 : Word f32 (2 ^ 16 * x) s (2 ^ 16 * c) := ⟨le, by rw [hx.2, show bf16.sign s = if s then 2 ^ 15 else 0 from rfl, sg]; cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega⟩
  have lt : 2 ^ 16 * c < 2 ^ 31 := by omega
  have w2 : Word f32 ((2 ^ 16 * x) ^^^ 2 ^ 31) (!s) (2 ^ 16 * c) := by
    refine ⟨le, ?_⟩
    rw [w1.2, sg, sg]
    cases s
    · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true, Nat.zero_add]; exact (xor_top lt).1
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true, Nat.zero_add]; exact (xor_top lt).2
  refine ⟨w1, by rw [w1.value o32, hx.value o16, e], w2, ?_⟩
  rw [w2.value o32, hx.value o16, e]; cases s <;> simp

/-- The value's: its magnitude held at ten, with its sign again. -/
theorem clipped {u₂ u₃ : ℕ} (h1 : Magnitude bf16 x u₂) (h2 : Smaller u₂ ten u₃) {s : Bool} {c : ℕ} (hx : Word bf16 x s c) : ∃ d, Word bf16 (u₃ ^^^ (x &&& 2 ^ 15)) s d ∧ value bf16 (u₃ ^^^ (x &&& 2 ^ 15)) = max (-10) (min (value bf16 x) 10) := by
  obtain ⟨rfl, w2⟩ := magnitude o16 h1 hx
  have m0 := mag_nonneg bf16 u₂
  obtain ⟨d, w3, v3⟩ : ∃ d, Word bf16 u₃ false d ∧ mag bf16 d = min (mag bf16 u₂) 10 := by
    have hv := w2.value o16
    simp only [Bool.false_eq_true, ite_false, one_mul] at hv
    have ht := ten_word.1.value o16
    rw [ten_word.2] at ht
    simp only [Bool.false_eq_true, ite_false, one_mul] at ht
    have := picks o16 h2 w2 ten_word.1
    simp only [Bool.false_eq_true, ite_false, ten_word.2, hv] at this
    rcases this with ⟨rfl, le⟩ | ⟨rfl, le⟩
    · exact ⟨_, w2, (min_eq_left le).symm⟩
    · exact ⟨_, ten_word.1, by rw [← ht, min_eq_right le]⟩
  have hd : d ≤ 32639 := w3.1
  have hu : u₂ ≤ 32639 := hx.1
  have h3 : u₃ = d := by rw [w3.2]; exact Nat.zero_add d
  have hs : x &&& 2 ^ 15 = bf16.sign s := by
    rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq, hx.2, show bf16.sign s = if s then 2 ^ 15 else 0 from rfl]
    cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · rw [show (0 + u₂) / 2 ^ 15 % 2 = 0 by omega]; rfl
    · rw [show (2 ^ 15 + u₂) / 2 ^ 15 % 2 = 1 by omega]; rfl
  have w : Word bf16 (u₃ ^^^ (x &&& 2 ^ 15)) s d := by
    refine ⟨w3.1, ?_⟩
    rw [hs, h3, show bf16.sign s = if s then 2 ^ 15 else 0 from rfl]
    cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · rw [Nat.xor_zero, Nat.zero_add]
    · exact (xor_top (by omega)).1
  refine ⟨d, w, ?_⟩
  rw [w.value o16, hx.value o16, v3]
  cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true, one_mul, neg_one_mul]
  · rw [max_eq_right]; exact le_min (by linarith) (by norm_num)
  · rw [min_eq_left (show -mag bf16 u₂ ≤ 10 by linarith), max_comm, max_neg_neg]
end Lachesis.MegaMoeEightGpus.Near
