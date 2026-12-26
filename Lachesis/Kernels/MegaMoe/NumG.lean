import Kernels.MegaMoe.NumF

/-! # The epilogue's arithmetic: two numbers in one register, and a number between the products -/

namespace Lachesis.MegaMoe.Num
open Lachesis.Float FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 100000

/-! ## Two numbers in one register -/

theorem fits {f : Fmt} (hf : AluOp.bounded f = true) {m : Mode} {ftz sf : Bool} {x : Ex} {r : ℕ} (h : f.round m ftz sf x = some r) : r < 2 ^ f.bits := by
  unfold AluOp.bounded at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true] at hf
  obtain ⟨⟨h1, -⟩, ⟨h2, h3⟩, h4, h5⟩ := hf
  have sg : ∀ neg, (f.sign neg + f.maxFin) * 2 ^ f.low < 2 ^ f.bits := by rintro (_ | _) <;> assumption
  have hi : ∀ neg n, f.inf neg = some n → n * 2 ^ f.low < 2 ^ f.bits := by
    rintro (_ | _) n hn
    · simpa [hn] using h3
    · simpa [hn] using h5
  unfold Fmt.round at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨a, h, rfl⟩ := h
  cases x with
  | nan c =>
    cases c
    · simp only [Bool.false_eq_true, ite_false] at h
      split at h
      · cases h; have := sg false; simpa [Fmt.sign] using this
      · cases h
    · simp only [ite_true] at h; cases h; exact h1
  | inf neg =>
    simp only at h
    split at h
    · cases h; exact sg neg
    · exact hi neg _ h
  | num neg n d q =>
    simp only at h
    split_ifs at h
    all_goals first | exact hi neg _ h | (cases h; exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) (sg neg))

theorem bits_two {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) : bits (a + 2 ^ w * (b + 2 ^ w * 0)) 0 w = a ∧ bits (a + 2 ^ w * (b + 2 ^ w * 0)) w w = b := by
  unfold bits
  rw [Nat.mul_zero, Nat.add_zero, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt ha, Nat.zero_add, Nat.mod_eq_of_lt hb]
  exact ⟨rfl, rfl⟩

/-- **A conversion of two numbers is one of each**, the last source below. -/
theorem convert_two {f : Fmt} (hf : AluOp.bounded f = true) (hl : f.low = 0) {s : CvtSrc} {sf : Bool} {x y w : ℕ} (h : (AluOp.fcvt s f 2 1 .rn false false sf).gives [y, x] w) :
    (AluOp.fcvt s f 1 1 .rn false false sf).gives [x] (bits w 0 f.bits) ∧ (AluOp.fcvt s f 1 1 .rn false false sf).gives [y] (bits w f.bits f.bits) := by
  let r := fun x => f.round .rn (cvtFtz false f) sf (s.ex false x)
  have l1 : ∀ n x, (AluOp.fcvt s f n 1 .rn false false sf).lanes [x] = some (f, [r x]) := fun n x => by simp [AluOp.lanes, r]
  have l2 : (AluOp.fcvt s f 2 1 .rn false false sf).lanes [y, x] = some (f, [r x, r y]) := by simp [AluOp.lanes, r]
  have bd : ∀ x v, r x = some v → v < 2 ^ f.bits := fun x v h => fits hf h
  have cn : f.canon * 2 ^ f.low < 2 ^ f.bits := by unfold AluOp.bounded at hf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hf; exact hf.1.1
  have one : ∀ x z, z < 2 ^ f.bits → (match r x with | some v => z = v | none => (f.model z).isNaN = true) → (AluOp.fcvt s f 1 1 .rn false false sf).gives [x] z = true := fun x z hz h => by
    unfold AluOp.gives AluOp.unspec AluOp.apply
    simp only [l1]
    cases hr : r x with
    | some v => rw [hr] at h; simpa using h
    | none =>
      rw [hr] at h
      simp only [List.all_cons, List.all_nil, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ite_false, List.length_singleton, Nat.mul_one, List.zipIdx_cons, List.zipIdx_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, Nat.zero_mul]
      refine ⟨hz, ?_⟩
      rw [show bits z 0 f.bits = z by simp [bits, Nat.mod_eq_of_lt hz]]; exact h
  have lt : ∀ o, bits w o f.bits < 2 ^ f.bits := fun o => Nat.mod_lt _ (Nat.two_pow_pos _)
  unfold AluOp.gives AluOp.unspec AluOp.apply at h
  simp only [l2] at h
  by_cases ha : ([r x, r y].all (·.isSome)) = true
  · rw [ite_eq_left ha] at h
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at ha
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 ha.1
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ha.2
    rw [hu, hv] at h
    simp only [List.foldr_cons, List.foldr_nil, Option.getD_some, beq_iff_eq] at h
    obtain ⟨e1, e2⟩ := bits_two (bd _ _ hu) (bd _ _ hv)
    exact ⟨one _ _ (lt _) (by rw [hu, h]; exact e1), one _ _ (lt _) (by rw [hv, h]; exact e2)⟩
  · rw [ite_eq_right ha] at h
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Nat.zero_mul, Nat.zero_add, Nat.one_mul] at h
    refine ⟨one _ _ (lt _) ?_, one _ _ (lt _) ?_⟩
    · have := h.2.1; cases hr : r x <;> rw [hr] at this <;> simpa using this
    · have := h.2.2; cases hr : r y <;> rw [hr] at this <;> simpa using this

/-! ## bf16 in an f32 register -/

private theorem bf_fields {x : ℕ} {s : Bool} {e r : ℕ} (he : e < 256) (hr : r < 128) (hx : x = (if s then 2 ^ 15 else 0) + (e * 2 ^ 7 + r)) :
    (bf16.model x).signBit = s ∧ (bf16.model x).expField = e ∧ (bf16.model x).fracField = r := by
  have hv : (bf16.model x).toNatBits = x := by
    change x / 2 ^ 0 % 2 ^ 16 = _; rw [pow_zero, Nat.div_one, Nat.mod_eq_of_lt]; subst hx; split <;> omega
  rw [Model.expField_eq_internal_apply, Model.fracField_eq_internal_apply, Model.Internal.expField, Model.Internal.fracField, hv, Nat.shiftRight_eq_div_pow, show bf16.expAllOnesNat = 2 ^ 8 - 1 from rfl, show bf16.fracMaskNat = 2 ^ 7 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  have hs := Model.signBit_eq_true_iff_signMaskNat_le (bf16.model x)
  rw [hv] at hs
  change _ ↔ 2 ^ 15 ≤ x at hs
  change _ ∧ x / 2 ^ 7 % 2 ^ 8 = e ∧ x % 2 ^ 7 = r
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx <;> constructor
  · exact Bool.eq_false_iff.mpr (fun ht => by have := hs.mp ht; omega)
  · omega
  · exact hs.mpr (by omega)
  · omega

private theorem wide_mag (s : Bool) {e r : ℕ} (hr : r < 128) :
    let n := (if e = 0 then 0 else 2 ^ 7) + r
    let q : ℤ := (max e 1 : ℕ) - (127 : ℤ) - 7
    (if n = 0 then 0 else f32.mag .rn s false n 1 q) = (e * 2 ^ 7 + r) * 2 ^ 16 := by
  intro n q
  by_cases hn : n = 0
  · rw [ite_eq_left hn]
    unfold n at hn
    split at hn <;> omega
  have hl := Nat.log2_self_le hn
  have hu : n.log2 < 8 := by
    by_contra! h
    have ht := (Nat.le_log2 hn).mp h
    unfold n at ht
    split at ht <;> omega
  have hlead : max ((n.log2 : ℤ) + q) (-126) = q + 7 := by
    by_cases he : e = 0
    · unfold q; omega
    have : 7 ≤ n.log2 := (Nat.le_log2 hn).mpr (by unfold n; rw [ite_eq_right he]; omega)
    unfold q; omega
  have hk : q - (q + 7) + 23 = 16 := by omega
  simp only [hn, ↓reduceIte, Fmt.mag, Mode.rint, show f32.fracWidth = 23 from rfl, show f32.exponentBias = 127 from rfl, show (1 : ℕ).log2 = 0 from rfl,
    Nat.cast_ofNat, Nat.cast_zero, pow_zero, mul_one, one_mul, hl.not_gt, sub_zero, Bool.false_eq_true, Bool.false_and, show (1 : ℤ) - 127 = -126 from rfl, hlead, hk,
    show (-16 : ℤ).toNat = 0 from rfl, show (16 : ℤ).toNat = 16 from rfl, Nat.div_one, Nat.mod_one, bne_self_eq_false, Bool.toNat_false, add_zero]
  unfold q n
  split <;> omega

private theorem nan_code {r : ℕ} (hr : r < 128) (h0 : r ≠ 0) : (255 * 2 ^ 7 + r) * 2 ^ 16 < 2 ^ 31 ∧ ¬(255 * 2 ^ 7 + r) * 2 ^ 16 < top ∧ (255 * 2 ^ 7 + r) * 2 ^ 16 ≠ top := by unfold top; omega

/-- **Shifted up, a bf16 code is an f32 of the same number.** -/
theorem widen_shift {x : ℕ} (hx : x < 2 ^ 16) : Widen x (x * 2 ^ 16) := by
  obtain ⟨s, e, r, he, hr, h⟩ : ∃ (s : Bool) (e r : ℕ), e < 256 ∧ r < 128 ∧ x = (if s then 2 ^ 15 else 0) + (e * 2 ^ 7 + r) := by
    by_cases h : x < 2 ^ 15
    · exact ⟨false, x / 2 ^ 7, x % 2 ^ 7, by omega, by omega, by simp only [Bool.false_eq_true, ite_false]; omega⟩
    · exact ⟨true, (x - 2 ^ 15) / 2 ^ 7, x % 2 ^ 7, by omega, by omega, by simp only [ite_true]; omega⟩
  obtain ⟨h1, h2, h3⟩ := bf_fields he hr h
  have nan : (bf16.model x).isNaN = ((bf16.model x).expField == 255 && (bf16.model x).fracField != 0) := rfl
  have inf : (bf16.model x).isInfinite = ((bf16.model x).expField == 255 && (bf16.model x).fracField == 0) := rfl
  rw [h2, h3] at nan inf
  have lanes : (AluOp.fcvt (.flt bf16) f32 1 1 .rn false false false).lanes [x] = some (f32, [f32.round .rn false false (bf16.ex false x)]) := by simp [AluOp.lanes, CvtSrc.ex, cvtFtz]
  have small : x * 2 ^ 16 < 2 ^ 32 := by omega
  have code' : x * 2 ^ 16 = (if s then 2 ^ 31 else 0) + (e * 2 ^ 7 + r) * 2 ^ 16 := by rw [h]; split <;> omega
  have code : x * 2 ^ 16 = f32.sign s + (e * 2 ^ 7 + r) * 2 ^ 16 := code'
  have some_ : ∀ w, f32.round .rn false false (bf16.ex false x) = some w → x * 2 ^ 16 = w → Widen x (x * 2 ^ 16) := fun w h4 h5 => by
    unfold Widen AluOp.gives AluOp.unspec AluOp.apply
    simp only [lanes, h4]; simpa using h5
  by_cases h255 : e = 255
  · subst h255
    by_cases h0 : r = 0
    · subst h0
      refine some_ (f32.sign s + 2139095040) ?_ (code.trans (congrArg (f32.sign s + ·) (by norm_num)))
      have : bf16.ex false x = .inf s := by unfold Fmt.ex Fmt.decode; simp [nan, inf, h1]
      rw [this]; cases s <;> decide +kernel
    · have : bf16.ex false x = .nan false := by unfold Fmt.ex Fmt.decode; simp [nan, h0]
      unfold Widen AluOp.gives AluOp.unspec
      simp only [lanes, this]
      have hn : (f32.model (x * 2 ^ 16)).isNaN = true := by
        have h6 : f32.ex false (x * 2 ^ 16) = .nan false := by
          rw [ex_coded (s := s) (c := (255 * 2 ^ 7 + r) * 2 ^ 16) (nan_code hr h0).1 ((Nat.mod_eq_of_lt small).trans code')]
          unfold coded; rw [ite_eq_right (nan_code hr h0).2.1, ite_eq_right (nan_code hr h0).2.2]
        unfold Fmt.ex at h6
        split at h6
        · cases h6
        · dsimp only at h6; split at h6 <;> [assumption; cases h6]
      have e0 : f32.round .rn false false (.nan false) = none := by simp [Fmt.round]
      rw [e0]
      simp only [List.all_cons, List.all_nil, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ite_false, List.length_singleton, Nat.mul_one, List.zipIdx_cons, List.zipIdx_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, Nat.zero_mul]
      refine ⟨small, ?_⟩
      rw [show bits (x * 2 ^ 16) 0 f32.bits = x * 2 ^ 16 by simp only [bits, show f32.bits = 32 from rfl, pow_zero, Nat.div_one]; exact Nat.mod_eq_of_lt small]; exact hn
  · refine some_ (f32.sign s + (e * 2 ^ 7 + r) * 2 ^ 16) ?_ code
    have hexp : bf16.ex false x = .num s ((if e = 0 then 0 else 2 ^ 7) + r) 1 ((max e 1 : ℕ) - (127 : ℤ) - 7) := by
      have hfin : ((bf16.model x).isNaN || (bf16.model x).isInfinite) = false := by rw [nan, inf]; simp [h255]
      simp only [Fmt.ex, Fmt.decode, hfin, Bool.false_eq_true, ↓reduceIte, h1, h2, h3, Bool.false_and, beq_iff_eq, Ex.num.injEq, true_and, show bf16.fracWidth = 7 from rfl, show bf16.exponentBias = 127 from rfl]
      refine ⟨?_, rfl⟩
      split_ifs <;> norm_cast <;> omega
    rw [hexp, Fmt.round]
    simp only [wide_mag s hr, show f32.low = 0 from rfl, pow_zero, Nat.mul_one, Option.map_id']
    rw [ite_eq_left (show (e * 2 ^ 7 + r) * 2 ^ 16 ≤ f32.maxFin by show _ ≤ 2139095039; omega)]

/-! ## A number between the products -/

theorem flt_ex {o : Arith} {xs ys : List ℕ} {v : ℕ} (h : xs.map (f32.ex false) = ys.map (f32.ex false)) (g : (AluOp.flt o f32 1 .rn false false).gives xs v) : (AluOp.flt o f32 1 .rn false false).gives ys v := by
  have : (AluOp.flt o f32 1 .rn false false).lanes xs = (AluOp.flt o f32 1 .rn false false).lanes ys := by
    have e1 := AluOp.lanes_flt_one o f32 .rn false false xs
    have e2 := AluOp.lanes_flt_one o f32 .rn false false ys
    rw [e1, e2, h]
  unfold AluOp.gives AluOp.unspec AluOp.apply at g ⊢
  simpa only [this] using g

/-- What the kernel's sign change makes of a number has the value of the number with its sign turned. -/
theorem neg_ex {x y : ℕ} (hx : x < 2 ^ 32) (h : (AluOp.flt .neg f32 1 .rn false false).gives [x] y) : f32.ex false y = f32.ex false (x ^^^ 2 ^ 31) := by
  have c2 : x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by decide)
  have low : (x ^^^ 2 ^ 31) % 2 ^ 31 = x % 2 ^ 31 := by rw [Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
  have high : (x ^^^ 2 ^ 31) / 2 ^ 31 = x / 2 ^ 31 ^^^ 1 := by rw [Nat.xor_div_two_pow, Nat.div_self (by decide)]
  have lt : x ^^^ 2 ^ 31 < 2 ^ 32 := Nat.xor_lt_two_pow hx (by decide)
  obtain ⟨s, e1, e2, e3⟩ : ∃ s : Bool, f32.ex false x = coded s (x % 2 ^ 31) ∧ f32.ex false (x ^^^ 2 ^ 31) = coded (!s) (x % 2 ^ 31) ∧ x ^^^ 2 ^ 31 = f32.sign (!s) + x % 2 ^ 31 := by
    rcases (by omega : x / 2 ^ 31 = 0 ∨ x / 2 ^ 31 = 1) with h | h <;> rw [h] at high
    · have h3 : x ^^^ 2 ^ 31 = 2 ^ 31 + x % 2 ^ 31 := by rw [show 0 ^^^ 1 = 1 by decide] at high; omega
      exact ⟨false, ex_coded c2 (by simp only [Bool.false_eq_true, ite_false]; omega), ex_coded c2 (by simp only [Bool.not_false, ite_true]; omega), h3⟩
    · have h3 : x ^^^ 2 ^ 31 = 0 + x % 2 ^ 31 := by rw [show 1 ^^^ 1 = 0 by decide] at high; omega
      exact ⟨true, ex_coded c2 (by simp only [ite_true]; omega), ex_coded c2 (by simp only [Bool.not_true, Bool.false_eq_true, ite_false]; omega), h3⟩
  have ev : (Arith.neg).eval .rn ([x].map (f32.ex false)) = coded (!s) (x % 2 ^ 31) := by
    simp only [List.map_cons, List.map_nil, Arith.eval, e1]
    unfold coded; split_ifs <;> rfl
  by_cases ht : x % 2 ^ 31 ≤ top
  · have rd : f32.round .rn false false (coded (!s) (x % 2 ^ 31)) = some (x ^^^ 2 ^ 31) := by
      rcases Nat.lt_or_eq_of_le ht with h1 | h1
      · rw [← e2]; exact f32_round_ex _ lt (by rw [e2, coded, ite_eq_left h1]; rfl)
      · rw [e3, h1]; cases s <;> decide +kernel
    rw [(AluOp.gives_flt_some (by rw [ite_eq_right (by simp), ev]; exact rd)).1 h]
  · have h2 := (AluOp.gives_flt_none (by rw [ite_eq_right (by simp), ev, coded, ite_eq_right (by omega), ite_eq_right (by omega)]; rfl)).1 h
    have h2 : y < 2 ^ 32 ∧ (f32.model y).isNaN = true := h2
    rw [e2, coded, ite_eq_right (by omega), ite_eq_right (by omega)]
    unfold Fmt.ex Fmt.decode; simp [h2.2]
end Lachesis.MegaMoe.Num
#print axioms Lachesis.MegaMoe.Num.neg_ex
#print axioms Lachesis.MegaMoe.Num.widen_shift
#print axioms Lachesis.MegaMoe.Num.convert_two
