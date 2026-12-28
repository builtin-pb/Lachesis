import Front.Prog
import Mathlib.Tactic.IntervalCases

/-! # One NaN for all

PTX leaves a converted NaN's bits open, so two passes over a row could take a NaN for two numbers. The kernel puts the converted half through `min.NaN` with +∞, which gives a NaN the canonical bits (S:14207–14208) and leaves the rest: `min1_eq`, and for two halves in one word `min2_eq`. Or it converts with `.relu`, which the model reads as `max.NaN` with +0 (`Front/Compute.lean`): a NaN is canonical too, and what is not positive is +0: `max1_eq`, `max2_eq`.
-/

namespace Lachesis.TopK
open Front Lachesis.Float

/-- A check of every number below `n`, by halves. -/
def allB (p : Nat → Bool) : Nat → Nat → Bool
  | 0, a => p a
  | m + 1, a => allB p m a && allB p m (a + 2 ^ m)
theorem allB_all {p : Nat → Bool} : ∀ {m a : Nat}, allB p m a = true → ∀ x, a ≤ x → x < a + 2 ^ m → p x = true
  | 0, a, h, x, h1, h2 => by obtain rfl : x = a := by simp at h2; omega
                             exact h
  | m + 1, a, h, x, h1, h2 => by
    simp only [allB, Bool.and_eq_true] at h
    rw [Nat.pow_succ] at h2
    rcases Nat.lt_or_ge x (a + 2 ^ m) with h3 | h3
    · exact allB_all h.1 x h1 h3
    · exact allB_all h.2 x h3 (by omega)

/-- The half in `x`'s low bits, `0x7fff` for any NaN; and both halves of a word. -/
def nan1 (x : Nat) : Nat := if 31744 < x % 32768 then 32767 else x % 65536
def nan2 (x : Nat) : Nat := nan1 x + 65536 * nan1 (x / 65536)
/-- The half's positive part, `0x7fff` for any NaN; and those of both halves of a word. -/
def pos1 (x : Nat) : Nat := if 31744 < x % 32768 then 32767 else if x % 65536 < 32768 then x % 65536 else 0
def pos2 (x : Nat) : Nat := pos1 x + 65536 * pos1 (x / 65536)

/-- The instructions. -/
abbrev min1 : AluOp := .flt (.pick false true 2) f16 1 .rn false false
abbrev min2 : AluOp := .flt (.pick false true 2) f16 2 .rn false false
abbrev max1 : AluOp := .flt (.pick true true 2) f16 1 .rn false false
abbrev max2 : AluOp := .flt (.pick true true 2) f16 2 .rn false false

/-- What the model gives for one half: checked by running it on all 65,536. -/
def low (mx : Bool) (a b : Nat) : Option Nat := f16.round .rn false false ((Arith.pick mx true 2).eval .rn [f16.ex false a, f16.ex false b])
def lowOk (x : Nat) : Bool := match low false x 31744, low true x 0 with | some a, some b => a == nan1 x && b == pos1 x | _, _ => false
set_option maxRecDepth 100000 in
theorem low0 : allB lowOk 12 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem low1 : allB lowOk 12 4096 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem low2 : allB lowOk 12 8192 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem low3 : allB lowOk 12 12288 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem low4 : allB lowOk 12 16384 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem low5 : allB lowOk 12 20480 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem low6 : allB lowOk 12 24576 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem low7 : allB lowOk 12 28672 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem low8 : allB lowOk 12 32768 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem low9 : allB lowOk 12 36864 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem low10 : allB lowOk 12 40960 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem low11 : allB lowOk 12 45056 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem low12 : allB lowOk 12 49152 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem low13 : allB lowOk 12 53248 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem low14 : allB lowOk 12 57344 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem low15 : allB lowOk 12 61440 = true := by decide +kernel
theorem low_eq {x : Nat} (hx : x < 65536) : low false x 31744 = some (nan1 x) ∧ low true x 0 = some (pos1 x) := by
  have : lowOk x = true := by
    have : x / 4096 < 16 := by omega
    have h1 : x / 4096 * 4096 ≤ x ∧ x < x / 4096 * 4096 + 2 ^ 12 := by omega
    generalize x / 4096 = c at *
    interval_cases c
    · exact allB_all low0 x h1.1 h1.2
    · exact allB_all low1 x h1.1 h1.2
    · exact allB_all low2 x h1.1 h1.2
    · exact allB_all low3 x h1.1 h1.2
    · exact allB_all low4 x h1.1 h1.2
    · exact allB_all low5 x h1.1 h1.2
    · exact allB_all low6 x h1.1 h1.2
    · exact allB_all low7 x h1.1 h1.2
    · exact allB_all low8 x h1.1 h1.2
    · exact allB_all low9 x h1.1 h1.2
    · exact allB_all low10 x h1.1 h1.2
    · exact allB_all low11 x h1.1 h1.2
    · exact allB_all low12 x h1.1 h1.2
    · exact allB_all low13 x h1.1 h1.2
    · exact allB_all low14 x h1.1 h1.2
    · exact allB_all low15 x h1.1 h1.2
  unfold lowOk at this
  split at this
  · rename_i e e'; rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at this; rw [e, e', this.1, this.2]; exact ⟨rfl, rfl⟩
  · cases this

theorem ex_mod (a : Nat) : f16.ex false (a % 65536) = f16.ex false a := by
  have : f16.model (a % 65536) = f16.model a := by
    unfold Fmt.model
    simp only [show f16.low = 0 from rfl, Nat.pow_zero, Nat.div_one]
    unfold FloatLib.Floats.Formats.BinaryInterchange.Model.ofNatBits
    congr 1
    apply BitVec.eq_of_toNat_eq
    exact Nat.mod_mod _ _
  unfold Fmt.ex Fmt.decode; rw [this]
theorem max_all (a : Nat) : f16.round .rn false false ((Arith.pick true true 2).eval .rn [f16.ex false a, f16.ex false 0]) = some (pos1 a) := by
  rw [← ex_mod a]
  refine (low_eq (Nat.mod_lt _ (by omega))).2.trans ?_
  unfold pos1; rw [show a % 65536 % 32768 = a % 32768 by omega, Nat.mod_mod]
theorem low_all (a b : Nat) (hb : b % 65536 = 31744) : f16.round .rn false false ((Arith.pick false true 2).eval .rn [f16.ex false a, f16.ex false b]) = some (nan1 a) := by
  rw [← ex_mod a, ← ex_mod b, hb]
  refine (low_eq (Nat.mod_lt _ (by omega))).1.trans ?_
  unfold nan1; rw [show a % 65536 % 32768 = a % 32768 by omega, Nat.mod_mod]

theorem min1_eq (x : Nat) : (min1.unspec [x, 31744]).isNone = true ∧ min1.apply [x, 31744] = nan1 x := by
  have hl : min1.lanes [x, 31744] = some (f16, [some (nan1 x)]) := by
    have e0 := low_all x 31744 rfl
    simp only [AluOp.lanes, List.range, List.range.loop, List.map, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.pow_zero, Nat.div_one, e0]
  exact ⟨by simp only [AluOp.unspec, hl]; rfl, by simp only [AluOp.apply, hl]; simp⟩
theorem min2_eq (x : Nat) : (min2.unspec [x, 2080406528]).isNone = true ∧ min2.apply [x, 2080406528] = nan2 x := by
  have hl : min2.lanes [x, 2080406528] = some (f16, [some (nan1 x), some (nan1 (x / 65536))]) := by
    have e0 := low_all x 2080406528 (by decide)
    have e1 := low_all (x / 65536) (2080406528 / 65536) (by decide)
    simp only [AluOp.lanes, List.range, List.range.loop, List.map, Bool.false_eq_true, ↓reduceIte, show f16.bits = 16 from rfl, Nat.zero_mul, Nat.pow_zero, Nat.div_one, Nat.one_mul, show (2 : Nat) ^ 16 = 65536 from rfl, e0, e1]
  exact ⟨by simp only [AluOp.unspec, hl]; rfl, by simp only [AluOp.apply, hl]; simp [show f16.bits = 16 from rfl, nan2]⟩
theorem max1_eq (x : Nat) : (max1.unspec [x, 0]).isNone = true ∧ max1.apply [x, 0] = pos1 x := by
  have hl : max1.lanes [x, 0] = some (f16, [some (pos1 x)]) := by
    have e0 := max_all x
    simp only [AluOp.lanes, List.range, List.range.loop, List.map, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.pow_zero, Nat.div_one, e0]
  exact ⟨by simp only [AluOp.unspec, hl]; rfl, by simp only [AluOp.apply, hl]; simp⟩
theorem max2_eq (x : Nat) : (max2.unspec [x, 0]).isNone = true ∧ max2.apply [x, 0] = pos2 x := by
  have hl : max2.lanes [x, 0] = some (f16, [some (pos1 x), some (pos1 (x / 65536))]) := by
    have e0 := max_all x
    have e1 := max_all (x / 65536)
    simp only [AluOp.lanes, List.range, List.range.loop, List.map, Bool.false_eq_true, ↓reduceIte, show f16.bits = 16 from rfl, Nat.zero_mul, Nat.pow_zero, Nat.div_one, Nat.one_mul, show (2 : Nat) ^ 16 = 65536 from rfl, Nat.zero_div, e0, e1]
  exact ⟨by simp only [AluOp.unspec, hl]; rfl, by simp only [AluOp.apply, hl]; simp [show f16.bits = 16 from rfl, pos2]⟩
end Lachesis.TopK
#print axioms Lachesis.TopK.max2_eq
