import Kernels.MegaMoeEightGpus.NumI

/-! # The second product rounded, and the results of a row's experts added

A row's copies are added in the order of `works`: the shared expert's first, then the others' by their places. The text finds them in a mask: bit 6 for the shared one, bit `p` for the expert at place `p` (5846), and takes bit 6 while it is there, else the lowest (5863 to 5866, 6020 to 6023). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Lachesis.MegaMoeEightGpus.Num
open Lachesis.Float FloatLib.Floats.Formats.BinaryInterchange

/-- **Two numbers of the second product, rounded** (5281), as the last sums are too (6370). -/
theorem narrow_two {x y w : ℕ} (h : toBf.gives [y, x] w) {i : ℕ} (hi : i < 2) : Narrow (sel i x y) (bits w (16 * i) 16) := convert_two (by decide) h hi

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
theorem widen_shift {x : ℕ} (hx : x < 2 ^ 16) : ofBf.gives [x] (x * 2 ^ 16) := by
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
  have some_ : ∀ w, f32.round .rn false false (bf16.ex false x) = some w → x * 2 ^ 16 = w → ofBf.gives [x] (x * 2 ^ 16) := fun w h4 h5 => by
    unfold ofBf AluOp.gives AluOp.unspec AluOp.apply
    simp only [lanes, h4]; simpa using h5
  by_cases h255 : e = 255
  · subst h255
    by_cases h0 : r = 0
    · subst h0
      refine some_ (f32.sign s + 2139095040) ?_ (code.trans (congrArg (f32.sign s + ·) (by norm_num)))
      have : bf16.ex false x = .inf s := by unfold Fmt.ex Fmt.decode; simp [nan, inf, h1]
      rw [this]; cases s <;> decide +kernel
    · have : bf16.ex false x = .nan false := by unfold Fmt.ex Fmt.decode; simp [nan, h0]
      unfold ofBf AluOp.gives AluOp.unspec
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

/-- What the kernel's conversion makes of a bf16 number has the value of the shifted code. -/
theorem widen_ex {a b : ℕ} (ha : a < 2 ^ 16) (h : ofBf.gives [a] b) : f32.ex false b = f32.ex false (a * 2 ^ 16) := by
  have h' := widen_shift ha
  have l : ofBf.lanes [a] = some (f32, [f32.round .rn false false (bf16.ex false a)]) := by simp [ofBf, AluOp.lanes, CvtSrc.ex, cvtFtz]
  have key : ∀ {z}, ofBf.gives [a] z → match f32.round .rn false false (bf16.ex false a), z with | some v, z => z = v | none, z => f32.ex false z = .nan false := fun {z} g => by
    unfold ofBf at l g
    unfold AluOp.gives AluOp.unspec AluOp.apply at g
    simp only [l] at g
    cases hr : f32.round .rn false false (bf16.ex false a) with
    | some v => rw [hr] at g; simpa using g
    | none =>
      rw [hr] at g
      simp only [List.all_cons, List.all_nil, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ite_false, List.length_singleton, Nat.mul_one, List.zipIdx_cons, List.zipIdx_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, Nat.zero_mul] at g
      have g2 := g.2
      rw [show bits z 0 f32.bits = z by simp only [bits, pow_zero, Nat.div_one]; exact Nat.mod_eq_of_lt g.1] at g2
      dsimp only
      unfold Fmt.ex Fmt.decode; simp [g2]
  have k := key h
  have k' := key h'
  cases hr : f32.round .rn false false (bf16.ex false a) with
  | some v => rw [hr] at k k'; dsimp only at k k'; rw [k, k']
  | none => rw [hr] at k k'; dsimp only at k k'; rw [k, k']

/-! ## One addition -/

theorem add_comm_ex (x y : Ex) : x.add .rn y = y.add .rn x := by
  cases x with
  | nan => cases y <;> rfl
  | inf s => cases y with
    | nan => rfl
    | inf t => cases s <;> cases t <;> rfl
    | num => rfl
  | num s n d q => cases y with
    | nan => rfl
    | inf t => rfl
    | num t n' d' q' =>
      simp only [Ex.add, min_comm q q', Nat.mul_comm d d', Int.add_comm (Ex.over s n d' _)]
      have : (if (s == t) = true then s else Mode.rn == Mode.rm) = if (t == s) = true then t else Mode.rn == Mode.rm := by cases s <;> cases t <;> rfl
      rw [this]

/-- **One number added** (6067 to 6069): made an f32 and added to the sum so far. -/
theorem plus_is {a b s t : ℕ} (ha : a < 2 ^ 16) (h1 : ofBf.gives [a] b) (h2 : (fl .add 1).gives [b, s] t) : Plus s (2 ^ 16 * a) t := by
  have e : f32.ex false b = f32.ex false (2 ^ 16 * a) := by rw [Nat.mul_comm]; exact widen_ex ha h1
  unfold Plus
  have ev : Arith.add.eval .rn ([s, 2 ^ 16 * a].map (f32.ex false)) = Arith.add.eval .rn ([b, s].map (f32.ex false)) := by
    simp only [List.map_cons, List.map_nil, e]; exact add_comm_ex _ _
  have l1 := AluOp.lanes_flt_one .add f32 .rn false false [s, 2 ^ 16 * a]
  have l2 := AluOp.lanes_flt_one .add f32 .rn false false [b, s]
  unfold fl at h2
  unfold AluOp.gives AluOp.unspec AluOp.apply at h2 ⊢
  rw [l2] at h2
  rw [l1, ev]
  exact h2

/-- **The next copy**: from mask `b` its number `c`, and the mask without it (6020 to 6023, 6050 to 6052). -/
inductive Next (b c b' : ℕ) : Prop
  | mk {p r k d : ℕ} (all : (AluOp.setp .lt 32 false).gives [b, 64] p) (turned : (AluOp.brev 32).gives [b] r) (found : (AluOp.bfind 32 false true).gives [r] k) (pick : AluOp.selp.gives [k, 6, p] c)
    (bit : (AluOp.shl 32).gives [1, c] d) (without : (AluOp.xor 32).gives [d, b] b') : Next b c b'

/-- The copy that is taken, and what is left. -/
def pick (b : ℕ) : ℕ := if b < 64 then (AluOp.bfind 32 false true).apply [(AluOp.brev 32).apply [b]] else 6
def left (b : ℕ) : ℕ := (AluOp.xor 32).apply [(AluOp.shl 32).apply [1, pick b], b]
theorem Next.is {b c b' : ℕ} (hb : b < 2 ^ 32) (h : Next b c b') : c = pick b ∧ b' = left b := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have e1 := lt_is h1 hb (by decide)
  have e2 := beq_iff_eq.1 h2
  have e3 := beq_iff_eq.1 h3
  have e4 := selp_is h4
  have e5 := beq_iff_eq.1 h5
  have e6 := beq_iff_eq.1 h6
  have : c = pick b := by
    rw [e4, e1, e3, e2]; unfold pick
    by_cases h : b < 64
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_right one_ne_zero]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_left rfl]
  subst this
  exact ⟨rfl, by rw [e6, e5]; rfl⟩

/-- The copies of a mask in the order in which they are taken, at most `n`. -/
def taken : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, b => if b = 0 then [] else pick b :: taken n (left b)
/-- The row's copies: the shared expert's, and those of the places in the mask. -/
def copies (P : ℕ → Prop) [DecidablePred P] : List ℕ := 6 :: (List.range 6).filter P

open Front in
/-- Number `h` of each copy's result, where all are finite. -/
theorem numbers_of {O : ℕ → ℕ → Option ℕ} {h : ℕ} : ∀ {L vs : List ℕ}, (L.map O).mapM (· h) = some vs → vs = L.map (fun c => (O c h).getD 0) ∧ ∀ c ∈ L, O c h = some ((O c h).getD 0)
  | [], vs, e => by simp at e; subst e; simp
  | c :: L, vs, e => by
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨v, h1, vs', h2, rfl⟩ := e
    obtain ⟨rfl, h4⟩ := numbers_of h2
    refine ⟨by rw [List.map_cons, h1]; rfl, fun c' hc => ?_⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · rw [h1]; rfl
    · exact h4 _ hc
end Lachesis.MegaMoeEightGpus.Num
