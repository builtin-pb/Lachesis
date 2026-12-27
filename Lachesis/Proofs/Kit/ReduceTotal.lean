import Proofs.Kit.Value.Round.Arithmetic

/-!
# A `multimem.ld_reduce` always has a permitted result

An integer reduction is its fold. A sum lies between two bounds (`Reduction.gives`), so it needs one number between a
bound rounded down throughout and one rounded up throughout. Adding both from the left, in the lists' order, keeps the
first at most the second while both are numbers (`Le`): rounding down never passes the exact sum above, rounding up
never below. The lower bound is then a permitted result if it is a number, else the upper one if it is, else 0.
-/

namespace Lachesis

namespace Float

open FloatLib.Floats.Formats.BinaryInterchange

/-- The formats a sum is made in. -/
private def Sums (f : Fmt) : Prop := (f = f16 ∨ f = bf16 ∨ f = f32) ∨ f = f64

variable {f : Fmt} {x y z w : Ex}

/-- A number over the denominator one, as decoding and adding give. -/
private def Dyadic (x : Ex) : Prop := ∃ s n q, x = .num s n 1 q

private theorem dyadic_ex (f : Fmt) (c : Nat) (h : (f.ex false c).fin = true) : Dyadic (f.ex false c) := by
  obtain ⟨t, ht⟩ := Fmt.decode_fin h
  rw [Fmt.ex, ht]
  exact ⟨_, _, _, rfl⟩

private theorem toRat_num (s : Bool) (n d : Nat) (q : ℤ) :
    (Ex.num s n d q).toRat = (if s then -1 else 1) * ((n : ℚ) / d * 2 ^ q) := by
  cases s <;> simp [Ex.toRat]

private theorem toRat_over (s : Bool) (n : Nat) {q e : ℤ} (h : e ≤ q) :
    (Ex.num s n 1 q).toRat = (Ex.over s n 1 (q - e) : ℚ) * 2 ^ e := by
  apply Rat.cast_injective (α := ℝ)
  push_cast
  exact over_rat s n h

/-! ## Decoding -/

/-- `Fmt.ex_fields` for `.f64`. -/
private theorem f64_fields {s : Bool} {b : Nat} (hb : b ≤ f64.maxFin) :
    f64.ex false (f64.sign s + b) = .num s ((if b / 2 ^ 52 = 0 then 0 else 2 ^ 52) + b % 2 ^ 52) 1
      ((max (b / 2 ^ 52) 1 : Nat) - (1023 : ℤ) - 52) := by
  change b ≤ 9218868437227405311 at hb
  generalize hx : f64.sign s + b = x
  change (if s then 2 ^ 63 else 0) + b = x at hx
  have hv : (f64.model x).toNatBits = x := by
    change x / 2 ^ 0 % 2 ^ 64 = x
    split at hx <;> omega
  have hs := Model.signBit_eq_true_iff_signMaskNat_le (f64.model x)
  have he := Model.expField_eq_internal_apply (f64.model x)
  have hr := Model.fracField_eq_internal_apply (f64.model x)
  rw [Model.Internal.expField, hv, Nat.shiftRight_eq_div_pow, show f64.expAllOnesNat = 2 ^ 11 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at he
  rw [Model.Internal.fracField, hv, show f64.fracMaskNat = 2 ^ 52 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at hr
  rw [hv] at hs
  change _ ↔ 2 ^ 63 ≤ x at hs
  change _ = x / 2 ^ 52 % 2 ^ 11 at he
  have hs' : (f64.model x).signBit = s := by
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx
    · exact Bool.eq_false_iff.mpr fun ht => by have := hs.mp ht; omega
    · exact hs.mpr (by omega)
  have he' : (f64.model x).expField = b / 2 ^ 52 := by rw [he]; split at hx <;> omega
  have hr' : (f64.model x).fracField = b % 2 ^ 52 := by rw [hr]; split at hx <;> omega
  have hfin : ((f64.model x).isNaN || (f64.model x).isInfinite) = false := by
    change (((f64.model x).expField == 2047 && (f64.model x).fracField != 0) ||
      ((f64.model x).expField == 2047 && (f64.model x).fracField == 0)) = false
    simp [show (f64.model x).expField ≠ 2047 by omega]
  simp only [Fmt.ex, Fmt.decode, hfin, Bool.false_eq_true, ↓reduceIte, hs', he', hr', Bool.false_and, beq_iff_eq,
    Ex.num.injEq, true_and, show f64.fracWidth = 52 from rfl, show f64.exponentBias = 1023 from rfl]
  split_ifs <;> norm_cast <;> omega

/-- `Fmt.ex_place` with `.f64`: the code at place `2^L` with significand `r` is the number `r · 2^(L - p)`. -/
private theorem ex_place (hf : Sums f) (s : Bool) {L : ℤ} {r : Nat} (hl : 1 - (f.exponentBias : ℤ) ≤ L)
    (hr : r ≤ 2 * 2 ^ f.fracWidth) (hn : 1 - (f.exponentBias : ℤ) < L → 2 ^ f.fracWidth ≤ r)
    (hb : ((L + f.exponentBias - 1) * 2 ^ f.fracWidth + r).toNat ≤ f.maxFin) :
    let w := f.sign s + ((L + f.exponentBias - 1) * 2 ^ f.fracWidth + r).toNat
    (f.ex false w).fin = true ∧
      (f.ex false w).toRat = (if s then -1 else 1) * ((r : ℚ) * 2 ^ (L - f.fracWidth)) := by
  rcases hf with hf | rfl
  · obtain ⟨h, hv⟩ := Fmt.ex_place hf s hl hr hn hb
    refine ⟨h, ?_⟩
    apply Rat.cast_injective (α := ℝ)
    rw [hv]
    cases s <;> push_cast <;> simp
  intro w
  simp only [w, f64_fields hb]
  refine ⟨rfl, ?_⟩
  simp only [show f64.fracWidth = 52 from rfl, show f64.exponentBias = 1023 from rfl] at *
  have hm : f64.maxFin = 9218868437227405311 := rfl
  rw [hm] at hb
  generalize hB : ((L + (1023 : Nat) - 1) * 2 ^ 52 + r).toNat = b at hb
  rw [toRat_num]
  congr 1
  -- a carry (`r = 2 · 2^p`) is the first code of the next place
  by_cases hc : r = 2 * 2 ^ 52
  · rw [show (max (b / 2 ^ 52) 1 : Nat) - (1023 : ℤ) - 52 = 1 + (L - 52) by omega, zpow_add₀ two_ne_zero,
      show (if b / 2 ^ 52 = 0 then 0 else 2 ^ 52) + b % 2 ^ 52 = 2 ^ 52 by split <;> omega, hc]
    push_cast; ring
  · rw [show (max (b / 2 ^ 52) 1 : Nat) - (1023 : ℤ) - 52 = L - 52 by omega,
      show (if b / 2 ^ 52 = 0 then 0 else 2 ^ 52) + b % 2 ^ 52 = r by split <;> omega]
    push_cast; ring

/-! ## Directed rounding -/

/-- The shape of the four formats that the rounding uses. -/
private theorem Sums.shape (hf : Sums f) : f.low = 0 ∧ 0 < f.exponentBias ∧
    f.maxFin + 1 = (2 * f.exponentBias - 1) * 2 ^ f.fracWidth + 2 * 2 ^ f.fracWidth ∧
    (f.ex false f.canon).fin = false ∧ ∀ s, ∃ i, f.inf s = some i ∧ f.ex false i = .inf s := by
  rcases hf with (rfl | rfl | rfl) | rfl <;>
    exact ⟨rfl, by decide, by decide, by decide, fun s => by cases s <;> exact ⟨_, rfl, by decide⟩⟩

/-- The leading place of `n / d · 2^q`. -/
private theorem lead {n d : Nat} (hn : 0 < n) (hd : 0 < d) (q : ℤ) :
    let e := (n.log2 : ℤ) - d.log2 - (if n * 2 ^ d.log2 < d * 2 ^ n.log2 then 1 else 0) + q
    (2 : ℚ) ^ e ≤ n / d * 2 ^ q ∧ (n : ℚ) / d * 2 ^ q < 2 ^ (e + 1) := by
  obtain ⟨h, h'⟩ := bracket n d _ _ _ rfl hd (Nat.log2_self_le hn.ne') Nat.lt_log2_self
    (Nat.log2_self_le hd.ne') Nat.lt_log2_self
  simp only [add_right_comm _ q 1, zpow_add₀ (two_ne_zero (α := ℚ)) _ q]
  exact ⟨mul_le_mul_of_nonneg_right h (by positivity), mul_lt_mul_of_pos_right h' (by positivity)⟩

/-- The significand rounded toward zero is the floor, and rounded away from it the ceiling. -/
private theorem rint_eq (s : Bool) (n : Nat) {d : Nat} (hd : 0 < d) (k : ℤ) :
    (if s then Mode.rp else .rm).rint s n d k = ⌊(n : ℚ) / d * 2 ^ k⌋₊ ∧
      (if s then Mode.rm else .rp).rint s n d k = ⌈(n : ℚ) / d * 2 ^ k⌉₊ := by
  have h : (n : ℚ) / d * 2 ^ k = (n * 2 ^ k.toNat : Nat) / (d * 2 ^ (-k).toNat : Nat) := by
    push_cast
    rw [mul_div_mul_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ two_ne_zero, Int.toNat_sub_toNat_neg]
  have hD : 0 < d * 2 ^ (-k).toNat := by positivity
  rw [h]
  unfold Mode.rint
  generalize n * 2 ^ k.toNat = N, d * 2 ^ (-k).toNat = D at hD
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  have hdm := Nat.div_add_mod N D
  have hlt := Nat.mod_lt N hD
  have up : ⌈(N : ℚ) / D⌉₊ = N / D + (N % D != 0).toNat := by
    by_cases h0 : N % D = 0
    · rw [show (N : ℚ) = D * (N / D : Nat) by exact_mod_cast (by simpa [h0] using hdm.symm : N = D * (N / D)), mul_div_cancel_left₀ _ hD'.ne',
        Nat.ceil_natCast]
      simp [h0]
    · rw [bne_iff_ne.mpr h0, Bool.toNat_true, Nat.ceil_eq_iff (Nat.succ_ne_zero _), lt_div_iff₀ hD', div_le_iff₀ hD']
      constructor
      · exact_mod_cast (by rw [Nat.add_sub_cancel, Nat.mul_comm]; omega : (N / D + 1 - 1) * D < N)
      · exact_mod_cast (by rw [Nat.add_mul, Nat.mul_comm]; omega : N ≤ (N / D + 1) * D)
  rw [up, Nat.floor_div_natCast, Nat.floor_natCast]
  cases s <;> simp

/-- Scaling a magnitude from place `2^L` to the significand's. -/
private theorem scale {a : ℚ} (p : Nat) (L : ℤ) :
    a = a * 2 ^ (p - L) * 2 ^ (L - p) ∧ (a < 2 ^ (L + 1) → a * 2 ^ (p - L) < (2 * 2 ^ p : Nat)) ∧
      (2 ^ L ≤ a → (2 ^ p : Nat) ≤ a * 2 ^ (p - L)) := by
  have h (i j : ℤ) : (2 : ℚ) ^ i * 2 ^ j = 2 ^ (i + j) := (zpow_add₀ two_ne_zero ..).symm
  refine ⟨by rw [mul_assoc, h]; simp, fun hh => ?_, fun hh => ?_⟩
  · refine (mul_lt_mul_of_pos_right hh (by positivity)).trans_eq ?_
    rw [h, show L + 1 + ((p : ℤ) - L) = 1 + p by ring, zpow_add₀ two_ne_zero]; norm_cast
  · refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right hh (by positivity))
    rw [h, add_sub_cancel]; norm_cast

/-- Rounding toward zero, a subnormal to zero, gives a number of no larger magnitude. -/
private theorem toward (hf : Sums f) (s : Bool) (n : Nat) {d : Nat} (hd : 0 < d) (q : ℤ) :
    ∃ c, f.round (if s then .rp else .rm) true false (.num s n d q) = some c ∧ (f.ex false c).fin = true ∧
      ∃ a ≤ (n : ℚ) / d * 2 ^ q, (f.ex false c).toRat = (if s then -1 else 1) * a := by
  obtain ⟨hlow, hbias, hmax, -, -⟩ := hf.shape
  have zero := ex_place hf s (L := 1 - f.exponentBias) (r := 0) le_rfl (by omega) (by omega) (by simp)
  simp only [sub_add_cancel, sub_self, zero_mul, Nat.cast_zero, add_zero, Int.toNat_zero] at zero
  have hz : (0 : ℚ) ≤ n / d * 2 ^ q := by positivity
  have hm : ((false || (if s then Mode.rp else .rm) == Mode.rz) ||
    (if s then Mode.rp else .rm) == (if s then Mode.rp else .rm)) = true := by cases s <;> rfl
  simp only [Fmt.round, hlow, hm, pow_zero, mul_one, Option.map_id']
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte, Nat.zero_le]
    exact ⟨_, rfl, zero.1, 0, by simp, zero.2⟩
  obtain ⟨lo, hi⟩ := lead (Nat.pos_of_ne_zero hn) hd q
  simp only [hn, ↓reduceIte, Fmt.mag, (rint_eq s n hd _).1, Bool.true_and, decide_eq_true_eq]
  generalize (n.log2 : ℤ) - d.log2 - (if n * 2 ^ d.log2 < d * 2 ^ n.log2 then 1 else 0) + q = e at lo hi ⊢
  obtain ⟨heq, hhi, hlo⟩ := scale (a := (n : ℚ) / d * 2 ^ q) f.fracWidth e
  rw [show q - e + f.fracWidth = q + (f.fracWidth - e) by ring, zpow_add₀ two_ne_zero, ← mul_assoc]
  have hr := Nat.floor_le (a := (n : ℚ) / d * 2 ^ q * 2 ^ (f.fracWidth - e)) (by positivity)
  have hr₁ := Nat.le_floor (hlo lo)
  have hr₂ := (Nat.floor_lt (by positivity)).mpr (hhi hi)
  generalize ⌊(n : ℚ) / d * 2 ^ q * 2 ^ (f.fracWidth - e)⌋₊ = r at hr hr₁ hr₂ ⊢
  by_cases hs : (e + f.exponentBias - 1) * 2 ^ f.fracWidth + (r : ℤ) < 2 ^ f.fracWidth
  · simp only [hs, ↓reduceIte, Nat.zero_le]
    exact ⟨_, rfl, zero.1, 0, hz, zero.2⟩
  have he : 1 - (f.exponentBias : ℤ) ≤ e := by
    by_contra! h
    have : (e + f.exponentBias - 1) * 2 ^ f.fracWidth ≤ (-1) * 2 ^ f.fracWidth :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    have : (r : ℤ) < 2 * 2 ^ f.fracWidth := by exact_mod_cast hr₂
    omega
  simp only [hs, ↓reduceIte]
  by_cases hb : ((e + f.exponentBias - 1) * 2 ^ f.fracWidth + (r : ℤ)).toNat ≤ f.maxFin
  · simp only [hb, ↓reduceIte]
    obtain ⟨h, hv⟩ := ex_place hf s he hr₂.le (fun _ => hr₁) hb
    exact ⟨_, rfl, h, _, (mul_le_mul_of_nonneg_right hr (by positivity)).trans_eq heq.symm, hv⟩
  simp only [hb, ↓reduceIte]
  -- the largest number, at the last place, below a magnitude past it
  have hM : (((f.exponentBias : ℤ) + f.exponentBias - 1) * 2 ^ f.fracWidth + (2 * 2 ^ f.fracWidth - 1 : Nat)).toNat = f.maxFin := by
    have : (((2 * f.exponentBias - 1) * 2 ^ f.fracWidth : Nat) : ℤ) =
      ((f.exponentBias : ℤ) + f.exponentBias - 1) * 2 ^ f.fracWidth := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
    omega
  obtain ⟨h, hv⟩ := ex_place hf s (L := f.exponentBias) (r := 2 * 2 ^ f.fracWidth - 1) (by omega) (by omega)
    (fun _ => by omega) hM.le
  rw [hM] at h hv
  refine ⟨_, rfl, h, _, ?_, hv⟩
  have hL : (f.exponentBias : ℤ) + 1 ≤ e := by
    by_contra! h
    have : (e + f.exponentBias - 1) * 2 ^ f.fracWidth ≤ ((f.exponentBias : ℤ) + f.exponentBias - 1) * 2 ^ f.fracWidth :=
      mul_le_mul_of_nonneg_right (by omega) (by positivity)
    omega
  refine le_trans ?_ ((zpow_le_zpow_right₀ (by norm_num) hL).trans lo)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) (by positivity)).trans_eq ?_
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, add_sub_cancel, zpow_add₀ two_ne_zero, zpow_one, mul_comm]

/-- Rounding away from zero gives the infinity or a number of no smaller magnitude. -/
private theorem away (hf : Sums f) (s : Bool) (n : Nat) {d : Nat} (hd : 0 < d) (q : ℤ) :
    ∃ c, f.round (if s then .rm else .rp) false false (.num s n d q) = some c ∧ ((f.ex false c).fin = true →
      ∃ a ≥ (n : ℚ) / d * 2 ^ q, (f.ex false c).toRat = (if s then -1 else 1) * a) := by
  obtain ⟨hlow, hbias, -, -, hinf⟩ := hf.shape
  have hm : ((false || (if s then Mode.rm else .rp) == Mode.rz) ||
    (if s then Mode.rm else .rp) == (if s then Mode.rp else .rm)) = false := by cases s <;> rfl
  simp only [Fmt.round, hlow, hm, pow_zero, mul_one, Option.map_id']
  by_cases hn : n = 0
  · have zero := ex_place hf s (L := 1 - f.exponentBias) (r := 0) le_rfl (by omega) (by omega) (by simp)
    simp only [sub_add_cancel, sub_self, zero_mul, Nat.cast_zero, add_zero, Int.toNat_zero] at zero
    simp only [hn, ↓reduceIte, Nat.zero_le]
    exact ⟨_, rfl, fun _ => ⟨0, by simp, zero.2⟩⟩
  obtain ⟨lo, hi⟩ := lead (Nat.pos_of_ne_zero hn) hd q
  simp only [hn, ↓reduceIte, Fmt.mag, (rint_eq s n hd _).2, Bool.false_and, Bool.false_eq_true]
  generalize (n.log2 : ℤ) - d.log2 - (if n * 2 ^ d.log2 < d * 2 ^ n.log2 then 1 else 0) + q = e at lo hi ⊢
  generalize hL : max e (1 - (f.exponentBias : ℤ)) = L
  obtain ⟨heq, hhi, hlo⟩ := scale (a := (n : ℚ) / d * 2 ^ q) f.fracWidth L
  rw [show q - L + f.fracWidth = q + (f.fracWidth - L) by ring, zpow_add₀ two_ne_zero, ← mul_assoc]
  have hr := Nat.le_ceil ((n : ℚ) / d * 2 ^ q * 2 ^ (f.fracWidth - L))
  by_cases hb : ((L + f.exponentBias - 1) * 2 ^ f.fracWidth + (⌈(n : ℚ) / d * 2 ^ q * 2 ^ (f.fracWidth - L)⌉₊ : ℤ)).toNat ≤ f.maxFin
  · simp only [hb, ↓reduceIte]
    refine ⟨_, rfl, fun _ => ⟨_, ?_, (ex_place hf s (by omega) ?_ (fun h => ?_) hb).2⟩⟩
    · exact heq.trans_le (mul_le_mul_of_nonneg_right hr (by positivity))
    · exact Nat.ceil_le.mpr (hhi (hi.trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega)))).le
    · exact_mod_cast (hlo (by rwa [show L = e by omega])).trans hr
  · simp only [hb, ↓reduceIte]
    obtain ⟨i, hi, he⟩ := hinf s
    exact ⟨i, hi, by simp [he, Ex.fin]⟩

/-- `Reduction.gives`'s rounding into `f`. -/
private def near (m : Mode) (f : Fmt) (x : Ex) : Ex :=
  ((f.round m (x.isNeg == (m == .rp)) false x).map (f.ex false)).getD (.nan false)

private theorem near_code {m : Mode} (h : (near m f x).fin = true) : ∃ c, near m f x = f.ex false c := by
  unfold near at h ⊢
  cases hr : f.round m (x.isNeg == (m == .rp)) false x with
  | none => simp [hr, Ex.fin] at h
  | some c => exact ⟨c, rfl⟩

private theorem near_fin (hf : Sums f) {m : Mode} (h : (near m f x).fin = true) : x.fin = true := by
  obtain ⟨hlow, -, -, hnan, hinf⟩ := hf.shape
  cases x with
  | num => rfl
  | inf s =>
    obtain ⟨i, hi, he⟩ := hinf s
    simp [near, Fmt.round, hi, hlow, he, Ex.fin] at h
  | nan c =>
    cases c
    · simp [near, Fmt.round, Ex.fin] at h
    · have h' : (f.ex false (f.canon * 2 ^ f.low)).fin = true := h
      simp [hlow, hnan] at h'

/-- Rounding down stays below, and rounding up above. -/
private theorem near_le (hf : Sums f) (h : Dyadic x) :
    ((near .rm f x).fin = true → (near .rm f x).toRat ≤ x.toRat) ∧
      ((near .rp f x).fin = true → x.toRat ≤ (near .rp f x).toRat) := by
  obtain ⟨s, n, q, rfl⟩ := h
  obtain ⟨c, hc, -, a, ha, hv⟩ := toward hf s n one_pos q
  obtain ⟨c', hc', hv'⟩ := away hf s n one_pos q
  rw [toRat_num]
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc hc' hv hv' ⊢ <;>
    simp only [near, Ex.isNeg, show (Mode.rm == Mode.rp) = false from rfl, beq_self_eq_true,
      show (false == true) = false from rfl, show (true == false) = false from rfl, hc, hc', Option.map_some, Option.getD_some] <;>
    refine ⟨fun h => ?_, fun h => ?_⟩
  · linarith
  · obtain ⟨b, hb, hv'⟩ := hv' h; linarith
  · obtain ⟨b, hb, hv'⟩ := hv' h; linarith
  · linarith

/-! ## Sums and comparisons -/

private theorem add_fin {m : Mode} (h : (x.add m y).fin = true) : x.fin = true ∧ y.fin = true := by
  cases x <;> cases y <;> simp only [Ex.add] at h <;> first | exact ⟨rfl, rfl⟩ | (split at h <;> cases h) | cases h

private theorem add_exact (m : Mode) (hx : Dyadic x) (hy : Dyadic y) :
    Dyadic (x.add m y) ∧ (x.add m y).toRat = x.toRat + y.toRat := by
  obtain ⟨s, n, q, rfl⟩ := hx
  obtain ⟨t, k, p, rfl⟩ := hy
  refine ⟨⟨_, _, _, rfl⟩, ?_⟩
  rw [toRat_over s n (min_le_left q p), toRat_over t k (min_le_right q p), ← add_mul, ← Int.cast_add]
  simp only [Ex.add, toRat_num, mul_one, Nat.cast_one, div_one]
  generalize Ex.over s n 1 (q - min q p) + Ex.over t k 1 (p - min q p) = v
  rw [← mul_assoc]
  congr 1
  rcases lt_trichotomy v 0 with h | rfl | h
  · simp [h.ne, h, Nat.cast_natAbs, abs_of_neg h]
  · simp
  · simp [h.ne', h.not_gt, Nat.cast_natAbs, abs_of_pos h]

private theorem cmp_le (hx : Dyadic x) (hy : Dyadic y) (h : x.toRat ≤ y.toRat) :
    (! [none, some .gt].contains (x.cmp y)) = true ∧ (! [none, some .lt].contains (y.cmp x)) = true := by
  obtain ⟨s, n, q, rfl⟩ := hx
  obtain ⟨t, k, p, rfl⟩ := hy
  rw [toRat_over s n (min_le_left q p), toRat_over t k (min_le_right q p), mul_le_mul_iff_left₀ (by positivity),
    Int.cast_le] at h
  simp only [Ex.cmp, min_comm p q]
  constructor
  · have := compare_le_iff_le.mpr h
    cases hc : compare (Ex.over s n 1 (q - min q p)) (Ex.over t k 1 (p - min q p)) <;> simp_all
  · have := compare_ge_iff_ge.mpr h
    cases hc : compare (Ex.over t k 1 (p - min q p)) (Ex.over s n 1 (q - min q p)) <;> simp_all

/-- `x`, of the sums rounded down, is at most `y`, of those rounded up, where both are numbers. -/
private def Le (x y : Ex) : Prop :=
  (x.fin = true → Dyadic x) ∧ (y.fin = true → Dyadic y) ∧ (x.fin = true → y.fin = true → x.toRat ≤ y.toRat)

private theorem Le.near (hf : Sums f) (h : Le x y) : Le (near .rm f x) (near .rp f y) := by
  have code {m x} (h : (Float.near m f x).fin = true) : Dyadic (Float.near m f x) := by
    obtain ⟨c, hc⟩ := near_code h
    rw [hc] at h ⊢
    exact dyadic_ex f c h
  refine ⟨code, code, fun hx hy => ?_⟩
  have hx' := near_fin hf hx
  have hy' := near_fin hf hy
  exact ((near_le hf (h.1 hx')).1 hx).trans ((h.2.2 hx' hy').trans ((near_le hf (h.2.1 hy')).2 hy))

private theorem Le.add (h : Le x y) (h' : Le z w) : Le (x.add .rm z) (y.add .rp w) := by
  refine ⟨fun hf => ?_, fun hf => ?_, fun hf hf' => ?_⟩
  · exact (add_exact _ (h.1 (add_fin hf).1) (h'.1 (add_fin hf).2)).1
  · exact (add_exact _ (h.2.1 (add_fin hf).1) (h'.2.1 (add_fin hf).2)).1
  · obtain ⟨a, b⟩ := add_fin hf
    obtain ⟨c, d⟩ := add_fin hf'
    rw [(add_exact _ (h.1 a) (h'.1 b)).2, (add_exact _ (h.2.1 c) (h'.2.1 d)).2]
    exact add_le_add (h.2.2 a c) (h'.2.2 b d)

/-- A value is a word's, of the format's bits. -/
private theorem ex_mod (hf : Sums f) (c : Nat) : f.ex false (c % 2 ^ f.bits) = f.ex false c := by
  have h : f.model (c % 2 ^ f.bits) = f.model c := by
    rcases hf with (rfl | rfl | rfl) | rfl <;>
      simp only [Fmt.model, Fmt.bits, show f16.low = 0 from rfl, show bf16.low = 0 from rfl, show f32.low = 0 from rfl,
        show f64.low = 0 from rfl, pow_zero, Nat.div_one] <;>
      exact congrArg Model.mk (BitVec.eq_of_toNat_eq (Nat.mod_mod _ _))
  simp only [Fmt.ex, Fmt.decode, h]

/-- One code within both bounds. -/
private theorem Le.code (hf : Sums f) (h : Le x y) : ∃ n < 2 ^ f.bits,
    (!(Float.near .rm f x matches .num ..) || ! [none, some .gt].contains ((Float.near .rm f x).cmp (f.ex false n))) = true ∧
    (!(Float.near .rp f y matches .num ..) || ! [none, some .lt].contains ((Float.near .rp f y).cmp (f.ex false n))) = true := by
  obtain ⟨hx, hy, hxy⟩ := h.near hf
  have pos : 0 < 2 ^ f.bits := by positivity
  have open_ {z : Ex} {b : Bool} (h : ¬ z.fin = true) : (!z.fin || b) = true := by simp [h]
  by_cases h₁ : (Float.near .rm f x).fin = true
  · obtain ⟨c, hc⟩ := near_code h₁
    refine ⟨c % 2 ^ f.bits, Nat.mod_lt _ pos, ?_⟩
    rw [ex_mod hf, ← hc, (cmp_le (hx h₁) (hx h₁) le_rfl).1, Bool.or_true]
    refine ⟨rfl, ?_⟩
    by_cases h₂ : (Float.near .rp f y).fin = true
    · rw [(cmp_le (hx h₁) (hy h₂) (hxy h₁ h₂)).2, Bool.or_true]
    · exact open_ h₂
  · by_cases h₂ : (Float.near .rp f y).fin = true
    · obtain ⟨c, hc⟩ := near_code h₂
      refine ⟨c % 2 ^ f.bits, Nat.mod_lt _ pos, open_ h₁, ?_⟩
      rw [ex_mod hf, ← hc, (cmp_le (hy h₂) (hy h₂) le_rfl).2, Bool.or_true]
    · exact ⟨0, pos, open_ h₁, open_ h₂⟩

/-- `Reduction.gives`'s additions of any two of the values. -/
private def adds (m : Mode) (acc : Fmt) (ys : List Ex) : List (List Ex) :=
  (ys.sublists.filter (·.length = 2)).map fun p => near m acc (p.foldl (·.add m ·) (.num false 0 1 0)) :: ys.diff p

/-- Adding always the first two keeps the bounds in order down to one value of each. -/
private theorem chain {acc : Fmt} (hf : Sums acc) : ∀ (k : Nat) (S T : List (List Ex)) (ys zs : List Ex),
    ys ∈ S → zs ∈ T → List.Forall₂ Le ys zs → ys.length = k + 1 →
    ∃ y ∈ ((·.flatMap (adds .rm acc))^[k] S).flatten, ∃ z ∈ ((·.flatMap (adds .rp acc))^[k] T).flatten, Le y z
  | 0, S, T, ys, zs, hy, hz, h, hl => by
    match h, hl with
    | .cons (a := a) (b := b) hab .nil, _ =>
      exact ⟨a, List.mem_flatten.mpr ⟨_, hy, by simp⟩, b, List.mem_flatten.mpr ⟨_, hz, by simp⟩, hab⟩
  | k + 1, S, T, ys, zs, hy, hz, h, hl => by
    match h, hl with
    | .cons (a := a) (b := b) (l₁ := a' :: l) (l₂ := b' :: l') hab (.cons hab' hl'), hl =>
      have first (m : Mode) (a a' : Ex) (l : List Ex) :
          near m acc (((Ex.num false 0 1 0).add m a).add m a') :: l ∈ adds m acc (a :: a' :: l) :=
        List.mem_map.mpr ⟨[a, a'], by simp, by simp⟩
      have zero : Le (.num false 0 1 0) (.num false 0 1 0) :=
        ⟨fun _ => ⟨_, _, _, rfl⟩, fun _ => ⟨_, _, _, rfl⟩, fun _ _ => le_rfl⟩
      simp only [Function.iterate_succ_apply]
      exact chain hf k _ _ _ _ (List.mem_flatMap.mpr ⟨_, hy, first ..⟩) (List.mem_flatMap.mpr ⟨_, hz, first ..⟩)
        (.cons (((zero.add hab).add hab').near hf) hl') (by simpa using hl)

end Float

open Lachesis.Float (f16 bf16 f32 f64)

/-- The reductions the front end makes on elements of `k` bytes (`Front.ldReduce`). -/
def Reduction.fits (k : Nat) : Reduction → Bool
  | .int (.add w) | .int (.min w _) | .int (.max w _) | .int (.and w) | .int (.or w) | .int (.xor w) => w == 8 * k
  | .int _ => false
  | .sum f acc => [f16, bf16, f32, f64].contains f && (acc == f || acc == f32) && f.bits == 8 * k

/-- **A `multimem.ld_reduce` always has a permitted result**, of its elements' width. -/
theorem Reduction.exists_gives {o : Reduction} {k : Nat} (h : o.fits k = true) {xs : List Nat} (ne : xs ≠ [])
    (small : ∀ x ∈ xs, x < 2 ^ (8 * k)) : ∃ n < 2 ^ (8 * k), o.gives xs n = true := by
  cases o with
  | int o =>
    refine ⟨_, ?_, beq_self_eq_true _⟩
    have step (a b : Nat) : o.apply [a, b] < 2 ^ (8 * k) := by
      have mod (x : Nat) : x % 2 ^ (8 * k) < 2 ^ (8 * k) := Nat.mod_lt _ (by positivity)
      cases o <;> simp only [fits, beq_iff_eq, Bool.false_eq_true] at h <;> subst h <;> simp only [AluOp.apply] <;>
        first | exact mod _ | (split <;> exact mod _)
    obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil ne
    exact List.foldlRecOn (motive := (· < 2 ^ (8 * k))) l _ (small x (by simp)) fun a _ b _ => step a b
  | sum f acc =>
    simp only [fits, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem, List.mem_cons,
      List.not_mem_nil, or_false] at h
    obtain ⟨⟨hf, ha⟩, hk⟩ := h
    have hf : Float.Sums f := by unfold Float.Sums; tauto
    have ha : Float.Sums acc := by rcases ha with rfl | rfl; exacts [hf, .inl (.inr (.inr rfl))]
    have start : List.Forall₂ Float.Le (xs.map fun x => Float.near .rm f (f.ex false x))
        (xs.map fun x => Float.near .rp f (f.ex false x)) := by
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun x _ => Float.Le.near hf ⟨Float.dyadic_ex f x, Float.dyadic_ex f x, fun _ _ => le_rfl⟩
    obtain ⟨y, hy, z, hz, hyz⟩ := Float.chain ha (xs.length - 1) [_] [_] _ _ List.mem_cons_self List.mem_cons_self start
      (by have := List.length_pos_iff.mpr ne; simp; omega)
    obtain ⟨n, hn, h₁, h₂⟩ := hyz.code hf
    refine ⟨n, hk ▸ hn, ?_⟩
    simp only [gives, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, List.any_eq_true]
    exact ⟨⟨y, hy, h₁⟩, ⟨z, hz, h₂⟩⟩

end Lachesis

#print axioms Lachesis.Reduction.exists_gives
