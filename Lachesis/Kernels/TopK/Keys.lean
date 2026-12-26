import Kernels.TopK.M1
import Proofs.Kit.AluTotal

/-! # Keys: a score's bits, rounded and turned into an order -/

namespace Lachesis.TopK
open Front Lachesis.Float FloatLib.Floats.Formats.BinaryInterchange

theorem not_nan {n : Nat} (hn : n < 2 ^ 32) (h : n % 2 ^ 31 ≤ 255 * 2 ^ 23) : (f32.model n).isNaN = false := by
  have h0 : f32.model n = Model.ofNatBits n := by unfold Fmt.model f32; simp
  rw [h0]
  have e1 : Model.expField (Model.ofNatBits (fmt := f32.toFloatFormat) n) = n / 2 ^ 23 % 2 ^ 8 := by
    change ((BitVec.ofNat 32 n >>> 23) &&& BitVec.ofNat 32 255).toNat = _
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod _ 8
  have e2 : Model.fracField (Model.ofNatBits (fmt := f32.toFloatFormat) n) = n % 2 ^ 23 := by
    change (BitVec.ofNat 32 n &&& BitVec.ofNat 32 8388607).toNat = _
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    exact Nat.and_two_pow_sub_one_eq_mod _ 23
  change (Model.expField _ == 255 && Model.fracField _ != 0) = false
  rw [e1, e2]
  simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
  omega

/-- The conversion of two scores, held in one word, to halves. -/
abbrev cvF : AluOp := .fcvt (.flt Float.f32) Float.f16 2 1 .rn false false false
def cvI (r : Nat) : List Nat := [AluOp.apply (.and 32) [r, 4294901760], AluOp.apply (.shl 32) [r, 16]]

/-- What the two halves that a pair of scores rounds to are turned into: larger for larger scores, and all ones for a NaN. -/
def ky (x : Nat) : Nat := (AluOp.xor 32).apply [(AluOp.or 32).apply [(AluOp.sub 32).apply [(AluOp.and 32).apply [nan2 x, 2147516416], (AluOp.shr 32 false).apply [(AluOp.and 32).apply [nan2 x, 2147516416], 15]], 2147516416], nan2 x]

def sgn (x : Nat) : Nat := (if x.testBit 15 then 32768 else 0) + if x.testBit 31 then 2147483648 else 0
theorem and_sgn (x : Nat) : AluOp.apply (.and 32) [x, 2147516416] = sgn x := by
  rw [a_and]
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_and]
  unfold sgn
  by_cases hi : i < 32
  · have hc : ∀ i < 32, Nat.testBit 2147516416 i = (i == 15 || i == 31) := by decide +kernel
    have hs : ∀ i < 32, ∀ a b : Bool, Nat.testBit ((if a = true then 32768 else 0) + if b = true then 2147483648 else 0) i = (i == 15 && a || i == 31 && b) := by decide +kernel
    rw [hc i hi, hs i hi]
    by_cases h1 : i = 15
    · subst h1; cases x.testBit 15 <;> cases x.testBit 31 <;> rfl
    · by_cases h2 : i = 31
      · subst h2; cases x.testBit 15 <;> cases x.testBit 31 <;> rfl
      · rw [beq_eq_false_iff_ne.2 h1, beq_eq_false_iff_ne.2 h2]; cases x.testBit i <;> simp
  · have : (sgn x) < 2 ^ i := lt_of_lt_of_le (by unfold sgn; split <;> split <;> omega) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi))
    unfold sgn at this
    rw [Nat.testBit_lt_two_pow this]; simp [hi]

/-- The mask that turns the halves about: all but the sign for a negative one, its sign for any. -/
def turn (x : Nat) : Nat := (if x.testBit 15 then 65535 else 32768) + if x.testBit 31 then 4294901760 else 2147483648
theorem turn_eq (x : Nat) : AluOp.apply (.or 32) [AluOp.apply (.sub 32) [AluOp.apply (.and 32) [x, 2147516416], AluOp.apply (.shr 32 false) [AluOp.apply (.and 32) [x, 2147516416], 15]], 2147516416] = turn x := by
  rw [and_sgn]; unfold sgn turn
  cases x.testBit 15 <;> cases x.testBit 31 <;> decide +kernel
theorem turn_bit {x i : Nat} (hi : i < 32) : (turn x).testBit i = if i < 16 then i == 15 || x.testBit 15 else i == 31 || x.testBit 31 := by
  have hs : ∀ i < 32, ∀ a b : Bool, Nat.testBit ((if a = true then 65535 else 32768) + if b = true then 4294901760 else 2147483648) i = if i < 16 then i == 15 || a else i == 31 || b := by decide +kernel
  exact hs i hi _ _

theorem ky_eq (x : Nat) : ky x = (turn (nan2 x) ^^^ nan2 x) % 2 ^ 32 := by unfold ky; rw [turn_eq]; simp [AluOp.apply]
theorem ky_lt (x : Nat) : ky x < 2 ^ 32 := by rw [ky_eq]; exact Nat.mod_lt _ (by decide)
theorem ky_bit {x i : Nat} (hi : i < 32) : (ky x).testBit i = if i < 16 then (i == 15 || (nan2 x).testBit 15) ^^ (nan2 x).testBit i else (i == 31 || (nan2 x).testBit 31) ^^ (nan2 x).testBit i := by
  rw [ky_eq, Nat.testBit_mod_two_pow, Nat.testBit_xor, turn_bit hi, decide_eq_true hi, Bool.true_and]
  split <;> rfl

def half (n : Nat) : Option Nat := f16.round .rn false false (f32.ex false n)
theorem cv_lanes (r : Nat) : cvF.lanes (cvI r) = some (f16, [half (AluOp.apply (.shl 32) [r, 16]), half (AluOp.apply (.and 32) [r, 4294901760])]) := by
  simp only [cvI, AluOp.lanes, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, show List.range 1 = [0] from rfl, List.map_cons, List.map_nil, Nat.zero_mul, Nat.pow_zero, Nat.div_one]
  rfl

theorem and_high (r m : Nat) : r &&& (2 ^ m - 1) * 2 ^ 16 = r % 2 ^ (16 + m) / 2 ^ 16 * 2 ^ 16 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  by_cases h : 16 ≤ i
  · rw [show i - 16 + 16 = i by omega]
    by_cases h2 : i < 16 + m
    · simp [h, h2, show i - 16 < m by omega]
    · simp [h, h2, show ¬i - 16 < m by omega]
  · simp [h]

/-- Bits of a half that are a NaN's. -/
theorem nan_half {b : Nat} (hb : b < 65536) (h : (f16.model b).isNaN = true) : nan1 b = 32767 := by
  unfold nan1
  refine ite_eq_left ?_
  by_contra hn
  have h0 : f16.model b = Model.ofNatBits b := by unfold Fmt.model f16; simp
  have e1 : Model.expField (Model.ofNatBits (fmt := f16.toFloatFormat) b) = b / 2 ^ 10 % 2 ^ 5 := by
    change ((BitVec.ofNat 16 b >>> 10) &&& BitVec.ofNat 16 31).toNat = _
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show b < 2 ^ 16 by omega), Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod _ 5
  have e2 : Model.fracField (Model.ofNatBits (fmt := f16.toFloatFormat) b) = b % 2 ^ 10 := by
    change (BitVec.ofNat 16 b &&& BitVec.ofNat 16 1023).toNat = _
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show b < 2 ^ 16 by omega)]
    exact Nat.and_two_pow_sub_one_eq_mod _ 10
  rw [h0] at h
  replace h : (Model.expField (Model.ofNatBits (fmt := f16.toFloatFormat) b) == 31 && Model.fracField (Model.ofNatBits (fmt := f16.toFloatFormat) b) != 0) = true := h
  rw [e1, e2] at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  omega
theorem nan1_mod (x : Nat) : nan1 (x % 65536) = nan1 x := by unfold nan1; rw [show x % 65536 % 32768 = x % 32768 by omega, Nat.mod_mod]

/-- What `min.NaN` makes of the half that a number rounds to, `none` for a NaN. -/
def fixed (e : Option Nat) : Nat := match e with | some v => nan1 v | none => 32767
/-- What the conversion of two scores gives: both halves, or, where one is a NaN, what `min.NaN` makes of each. -/
theorem cv_form {r x : Nat} {e0 e1 : Option Nat} (hx : cvF.gives (cvI r) x = true) (h0 : half (AluOp.apply (.shl 32) [r, 16]) = e0) (h1 : half (AluOp.apply (.and 32) [r, 4294901760]) = e1) :
    (∃ v w, e0 = some v ∧ e1 = some w ∧ x = v + 65536 * w) ∨ (e0 = none ∨ e1 = none) ∧ nan1 x = fixed e0 ∧ nan1 (x / 65536) = fixed e1 := by
  have hap : cvF.apply (cvI r) = match cvF.lanes (cvI r) with | some (f, es) => es.foldr (fun e acc => e.getD (f.canon * 2 ^ f.low) + 2 ^ f.bits * acc) 0 | none => 0 := rfl
  have hu : cvF.unspec (cvI r) = match cvF.lanes (cvI r) with
    | some (f, es) => if es.all (·.isSome) then none else some fun n =>
      decide (n < 2 ^ (f.bits * es.length)) && es.zipIdx.all fun (e, i) =>
        let b := bits n (i * f.bits) f.bits
        match e with
        | some v => b == v
        | none => (f.model b).isNaN
    | none => none := rfl
  unfold AluOp.gives at hx
  rw [hu, hap, cv_lanes, h0, h1] at hx
  have b0 : nan1 (bits x 0 16) = nan1 x := by rw [← nan1_mod x]; simp [bits]
  have b1 : nan1 (bits x 16 16) = nan1 (x / 65536) := by rw [← nan1_mod (x / 65536)]; simp [bits]
  have l0 : bits x 0 16 < 65536 := Nat.mod_lt _ (by decide)
  have l1 : bits x 16 16 < 65536 := Nat.mod_lt _ (by decide)
  rw [← b0, ← b1]
  cases e0 <;> cases e1 <;> simp [show f16.bits = 16 from rfl] at hx ⊢
  · exact ⟨nan_half l0 hx.2.1, nan_half l1 hx.2.2⟩
  · exact ⟨nan_half l0 hx.2.1, by rw [hx.2.2]; rfl⟩
  · exact ⟨by rw [hx.2.1]; rfl, nan_half l1 hx.2.2⟩
  · exact hx

/-- **The key is the score's own**, though a NaN may be turned into any NaN. -/
theorem ky_det {r x x' : Nat} (hx : cvF.gives (cvI r) x = true) (hx' : cvF.gives (cvI r) x' = true) : ky x = ky x' := by
  have : nan2 x = nan2 x' := by
    rcases cv_form hx rfl rfl with ⟨v, w, h0, h1, rfl⟩ | ⟨hn, h0, h1⟩ <;> rcases cv_form hx' rfl rfl with ⟨v', w', h0', h1', rfl⟩ | ⟨hn', h0', h1'⟩
    · rw [h0] at h0'; rw [h1] at h1'; cases h0'; cases h1'; rfl
    · rw [h0, h1] at hn'; simp at hn'
    · rw [h0', h1'] at hn; simp at hn
    · unfold nan2; rw [h0, h1, h0', h1']
  unfold ky; rw [this]

/-- Some value is given. -/
theorem cv_some (r : Nat) : ∃ x, cvF.gives (cvI r) x = true := AluOp.gives_total _ (by decide) _
/-- A score pair's keys. -/
noncomputable def key (r : Nat) : Nat := ky (cv_some r).choose
theorem key_eq {r x : Nat} (hx : cvF.gives (cvI r) x = true) : ky x = key r := ky_det hx (cv_some r).choose_spec
theorem key_lt (r : Nat) : key r < 2 ^ 32 := ky_lt _

/-- The fine bins of a pair: of the lower score, of the higher. -/
def lo (K : Nat) : Nat := K / 16 % 4096
def hi (K : Nat) : Nat := K / 2 ^ 20
end Lachesis.TopK
