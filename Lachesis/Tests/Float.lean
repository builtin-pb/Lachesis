import Tests.Alu
import Front.Litmus

/-!
# Floating-point values decided on programs (`Tests/Float`)

Each rule of `Model/Float.lean` and the decode's `Front.fltArith` on small one-thread programs, decided through the checker
(`Runner.summary`: the program's faults and whether `final x = v` is admitted, or where a run meets an open value, the
runner's mark, `Alu.mark`): the value PTX gives admitted, a plausible wrong reading's not. The expected bits come from
an independent reference (exact rationals rounded by a search over the format's bit patterns, outside the repository),
checked against IEEE 754 by hand where noted.

* **Modes** (S:11644–11661): `1 + 1.5·2⁻²⁴` and its negative in each of `.rn`, `.rz`, `.rm`, `.rp` (`modes_pos`,
  `modes_neg`: each mode against the neighbour another mode gives).
* **Ties to even** (`tie_even`): `1 + 2⁻²⁴` is 1 (not away from zero), `(1 + 2⁻²³) + 2⁻²⁴` is `1 + 2⁻²²` (not truncated).
* **Subnormals and `.ftz`** (S:11208–11213): a subnormal product kept without `.ftz`, flushed to a zero of its sign with it
  (`subnormal_ftz`); a subnormal source flushed (`subnormal_src`); tininess after rounding, `(1 − 2⁻²⁵)·2⁻¹²⁶` rounding to
  the least normal under `.ftz` (`tiny_after_rounding`, T030, T085), where tininess before rounding would flush it.
* **Overflow** (IEEE 754 §7.4): `max + max` in each mode, both signs (`overflow_pos`, `overflow_neg`); `max + 2¹⁰³`, half
  an ulp, is the infinity under `.rn`, and a little less is `max` (`overflow_edge`).
* **NaN** (S:11218–11219): a NaN source, `∞ − ∞`, `0 · ∞`, `0 / 0`, plain `max` of two NaNs (T1168's payload kept
  among them) give any NaN, the machines' `0x7fffffff` (T1112) and `0x7fc00000` alike (`nan_any`), never a number or an
  infinity (`nan_only`); the checker proposes the machines' word (`nan_machine_word`); `abs` and `neg` of a NaN, `.f64`'s
  too, a NaN, never 0 (`abs_nan`, D-FL); `∞ + ∞` is the infinity, no other value (`inf_exact`).
* **One value per element** (S:3537–3588, T1459): a NaN element leaves its neighbour exact (`nan_lane`).
* **`min`, `max`** (S:12553–12583): a NaN gives way (`max_num`); under `.NaN` the result is the canonical NaN, the
  machines' word (`max_nan`, S:12538, T1112, T1459), so an amax's integer update sees the NaN, not a number (`amax_nan`,
  as in CUTLASS's SM100 FP8 amax GEMM, among the kernels studied); +0 above −0 (`max_zero`); three sources
  (`max_three`).
* **`.sat`** (S:11215–11216): above 1 is 1, below 0 is +0, a NaN +0, −0 +0 (`sat`).
* **Fused against unfused** (S:11964): `fma` rounds once, `mul` then `add` twice (`fused`).
* **Zero signs** (IEEE 754 §6.3): `1 + −1` is +0, −0 under `.rm`; `−0 + −0` is −0; `−1 · 0` is −0 (`zero_sign`).
* **`div`** (S:12185–12282): `1 / 3` in `.rn` and `.rz`; a nonzero over zero an infinity of the signs' product (`div`).
* **Comparisons** (Tables 23–25, S:7847–7935): ordered and unordered against a NaN, −0 equal to +0, `num`, `nan`
  (`setp_nan`, `setp_cmp`); `set` writes all ones or `1.0` (`set_cmp`).
* **Packed elements** (S:3537–3588, S:19690–19693): `add.rn.f16x2` lane by lane (`packed_add`); the two-source `cvt`
  puts `a` high (`cvt_pair`); `.satfinite` into E4M3 and back to `.f16x2` (`cvt_e4m3`); an overflow into E4M3 under
  `.satfinite` its largest finite value, into E5M2 without it its infinity (`overflow_f8`).
* **`cvt`** (S:19615–20436): from `.s32` rounded in its mode, a negative read signed, `.u32` unsigned (`cvt_int`); `.f16`
  to `.f32` exact; `.f32` to `.f16` rounded with a tie to even (`cvt_f16`); `.ftz` flushes `.f32` subnormal inputs and
  results only, keeping `.f16` subnormals (`cvt_ftz`, T253); `.sat` clamps `.f16`, `.f32` and `.f64` to `[+0, 1]`, a NaN
  and `-0` to `+0` (`cvt_sat`).
* **Unmarked** (`Front.fltArith`, D-UNF): an `add`, `sub` or `mul` without a rounding modifier is its `.rn` form, each
  counted in the decode (`unmarked_rn`), computed alone: an unmarked `mul` into an unmarked `add` gives the unfused
  value, not `fma`'s, which ptxas at its default options gives (`unmarked_unfused`; T914); a file whose expectation
  names D-UNF keeps its mark on a loss, the runner unable to check that the departure explains it, and its verdict
  says `departs D-UNF (may explain, not checked)` when the decode read unmarked operations (`unmarked_departs`, `unmarked_bar_count`,
  `departure_ids`).
* **Mixed precision** (S:14637–14935, `Front.mixed`): `add` and `sub` `.f32.{f16,bf16}` convert `a` to `.f32` exactly,
  subnormals kept, and compute in `.f32`, `c` the subtrahend, the result not rounded back to half precision, with
  `.sat`; `fma.rn.f32.bf16` converts `a` and `b` (`mixed_values`); the conversion is exact on every one of the 2^16 words
  of either format, in every mode alike, a NaN any NaN (`widen_exact`). The mixed scalar `mul`, unrounded mixed `fma`,
  mixed `.ftz` and packed sm_107f forms do not decode
  (`mixed_spelling`).
* **Refused or not read**: spellings PTX does not allow,
  a conversion to `.e4m3x2` without `.satfinite` or in `.rm`, one from it without `.rn`,
  `cvt`'s `.ftz` without an `.f32` side, `.sat` to `.bf16`, or either combined with `.satfinite` or on two-source `cvt`
  (`cvt_spelling_refused`), `rcp.rn.f16`, `rcp.rn.ftz.f64`, `div.rn.f16`, `add.rn.e4m3x2`, `max.NaN.f64`, each beside its allowed form
  (`spelling_refused`), and a
  kernel's (`spelling_refused_kernel`).
-/

namespace Lachesis.FloatTest

open Lachesis Runner

/-- A one-thread program, with 16-bit registers `%rs0`–`%rs3`, running `body`, then storing `%r9` to the global word `x`, with `final x = v`. -/
def prog (body : String) (v : Nat) : String :=
  s!"name flt\nexpect allowed\nblock 1\ndecl .global .u32 x;\nlocal .reg .b16 %rs<4>;\nlocal .reg .f64 %fd<4>;\nthread 0 0\n{body}  st.global.u32 [x], %r9;\nfinal x = {v}\n"

/-- `body` stores `yes`, not `no`: the first outcome admitted, the second not, without a fault. -/
abbrev Gives (body : String) (yes no : Nat) : Prop :=
  summary (prog body yes) = some ([], true) ∧ summary (prog body no) = some ([], false)

/-- `body` leaves `x` open: both values admitted, without a fault, each by a witness (`Alu.mark`: the search marks the
value open, `Found.opened`, so only a witness decides). -/
abbrev Open (body : String) (a b : Nat) : Prop :=
  Alu.mark (prog body a) = some ("PASS", "no fault found, outcome admitted") ∧
    Alu.mark (prog body b) = some ("PASS", "no fault found, outcome admitted")

/-- One instruction `op` on two `.f32` immediates into `%r9`. -/
def bin (op a b : String) : String := s!"  {op} %r9, 0f{a}, 0f{b};\n"

/-! ## Modes and ties -/

theorem modes_pos :
    Gives (bin "add.rn.f32" "3F800000" "33C00000") 0x3F800001 0x3F800000 ∧
    Gives (bin "add.rz.f32" "3F800000" "33C00000") 0x3F800000 0x3F800001 ∧
    Gives (bin "add.rm.f32" "3F800000" "33C00000") 0x3F800000 0x3F800001 ∧
    Gives (bin "add.rp.f32" "3F800000" "33C00000") 0x3F800001 0x3F800000 := by
  native_decide

theorem modes_neg :
    Gives (bin "add.rn.f32" "BF800000" "B3C00000") 0xBF800001 0xBF800000 ∧
    Gives (bin "add.rz.f32" "BF800000" "B3C00000") 0xBF800000 0xBF800001 ∧
    Gives (bin "add.rm.f32" "BF800000" "B3C00000") 0xBF800001 0xBF800000 ∧
    Gives (bin "add.rp.f32" "BF800000" "B3C00000") 0xBF800000 0xBF800001 := by
  native_decide

theorem tie_even :
    Gives (bin "add.rn.f32" "3F800000" "33800000") 0x3F800000 0x3F800001 ∧
    Gives (bin "add.rn.f32" "3F800001" "33800000") 0x3F800002 0x3F800001 := by
  native_decide

/-! ## Subnormals and `.ftz` -/

theorem subnormal_ftz :
    Gives (bin "mul.rn.f32" "00800000" "3F000000") 0x00400000 0 ∧
    Gives (bin "mul.rn.ftz.f32" "00800000" "3F000000") 0 0x00400000 ∧
    Gives (bin "mul.rn.ftz.f32" "80800000" "3F000000") 0x80000000 0 := by
  native_decide

theorem subnormal_src :
    Gives (bin "add.rn.f32" "00000001" "00000000") 1 0 ∧
    Gives (bin "add.rn.ftz.f32" "00000001" "00000000") 0 1 := by
  native_decide

/-- `18631·2⁻⁸⁰ · 1801·2⁻⁷¹ = (1 − 2⁻²⁵)·2⁻¹²⁶`, below the least normal, rounds to it with an unbounded exponent: not
tiny after rounding, so not flushed (T030, T085). -/
theorem tiny_after_rounding :
    Gives (bin "mul.rn.ftz.f32" "1E918E00" "21612000") 0x00800000 0 := by
  native_decide

/-! ## Overflow -/

theorem overflow_pos :
    Gives (bin "add.rn.f32" "7F7FFFFF" "7F7FFFFF") 0x7F800000 0x7F7FFFFF ∧
    Gives (bin "add.rz.f32" "7F7FFFFF" "7F7FFFFF") 0x7F7FFFFF 0x7F800000 ∧
    Gives (bin "add.rm.f32" "7F7FFFFF" "7F7FFFFF") 0x7F7FFFFF 0x7F800000 ∧
    Gives (bin "add.rp.f32" "7F7FFFFF" "7F7FFFFF") 0x7F800000 0x7F7FFFFF := by
  native_decide

theorem overflow_neg :
    Gives (bin "add.rn.f32" "FF7FFFFF" "FF7FFFFF") 0xFF800000 0xFF7FFFFF ∧
    Gives (bin "add.rz.f32" "FF7FFFFF" "FF7FFFFF") 0xFF7FFFFF 0xFF800000 ∧
    Gives (bin "add.rm.f32" "FF7FFFFF" "FF7FFFFF") 0xFF800000 0xFF7FFFFF ∧
    Gives (bin "add.rp.f32" "FF7FFFFF" "FF7FFFFF") 0xFF7FFFFF 0xFF800000 := by
  native_decide

/-- `max + 2¹⁰³` (`0x73000000`) is the tie between `max` and `2¹²⁸`, which ties to the even infinity; `max + (2¹⁰³ −
2⁸⁰)` (`0x72FFFFFE`) rounds to `max`. -/
theorem overflow_edge :
    Gives (bin "add.rn.f32" "7F7FFFFF" "73000000") 0x7F800000 0x7F7FFFFF ∧
    Gives (bin "add.rn.f32" "7F7FFFFF" "72FFFFFE") 0x7F7FFFFF 0x7F800000 := by
  native_decide

/-! ## NaN -/

theorem nan_any :
    Open (bin "add.rn.f32" "7FC00000" "3F800000") 0x7FFFFFFF 0x7FC00000 ∧
    Open (bin "sub.rn.f32" "7F800000" "7F800000") 0x7FFFFFFF 0x7FC00000 ∧
    Open (bin "mul.rn.f32" "00000000" "7F800000") 0x7FFFFFFF 0x7FC00000 ∧
    Open (bin "div.rn.f32" "00000000" "00000000") 0x7FFFFFFF 0x7FC00000 ∧
    Open (bin "max.f32" "7FC01234" "7FC00000") 0x7FC01234 0x7FFFFFFF := by
  native_decide

/-- `add.rn.f32` of a NaN and 1. -/
def addNaN : AluOp := .flt .add Float.f32 1 .rn false false

/-- What PTX allows of a NaN result: a NaN of either sign and any payload, not the number, not an infinity, not past
the width. -/
theorem nan_only :
    addNaN.gives [0x7FC00000, 0x3F800000] 0x7FFFFFFF = true ∧ addNaN.gives [0x7FC00000, 0x3F800000] 0xFFC01234 = true ∧
    addNaN.gives [0x7FC00000, 0x3F800000] 0x3F800000 = false ∧ addNaN.gives [0x7FC00000, 0x3F800000] 0x7F800000 = false ∧
    addNaN.gives [0x7FC00000, 0x3F800000] 0x17FC00000 = false := by
  decide

/-- T1112's word, `0x7fffffff`, XORed to 1: found (the checker proposes `AluOp.apply`'s canonical NaN), where the
program names no NaN word (`nan_xor_choice`). -/
theorem nan_machine_word :
    Alu.mark (prog "  add.rn.f32 %r1, 0f7FC01234, 0f3F800000;\n  xor.b32 %r9, %r1, 0x7FFFFFFE;\n" 1) =
      some ("PASS", "no fault found, outcome admitted") := by
  native_decide

/-- `abs` of a NaN: any NaN (S:12318), never a number; `.f64`'s too, its input passed through among them (D-FL). -/
theorem abs_nan :
    Open "  abs.f32 %r9, 0f7FC01234;\n" 0x7FFFFFFF 0xFFC00000 ∧
    (AluOp.flt .abs Float.f64 1 .rn false false).gives [0xFFF8123456789ABC] 0 = false ∧
    (AluOp.flt .abs Float.f64 1 .rn false false).gives [0xFFF8123456789ABC] 0xFFF8123456789ABC = true ∧
    (AluOp.flt .neg Float.f32 1 .rn false false).gives [0x7FC01234] 0x3F800000 = false := by
  constructor
  · native_decide
  · decide

/-- One value per element (T1459's 9,340 numeric lanes beside NaN ones): `cvt.rn.f16x2.f32` of a NaN and 1 is a NaN
high, `1.0` (`0x3C00`) low; never a wrong low element (`packed_neighbor_open`). -/
theorem nan_lane :
    Open (bin "cvt.rn.f16x2.f32" "7FC01234" "3F800000") 0x7FFF3C00 0xFE013C00 ∧
    Open (bin "cvt.rn.f16x2.f32" "3F800000" "7FC01234") 0x3C007FFF 0x3C00FE01 ∧
    (AluOp.fcvt (.flt Float.f32) Float.f16 2 1 .rn false false false).gives [0x7FC01234, 0x3F800000] 0x7FFF4000 = false ∧
    (AluOp.fcvt (.flt Float.f32) Float.f16 2 1 .rn false false false).gives [0x3F800000, 0x7FC01234] 0x40007FFF = false := by
  refine ⟨?_, ?_, ?_⟩
  · native_decide
  · native_decide
  · decide

theorem inf_exact : Gives (bin "add.rn.f32" "7F800000" "7F800000") 0x7F800000 0x7FFFFFFF := by
  native_decide

/-! ## `min`, `max` -/

theorem max_num :
    Gives (bin "max.f32" "7FC00000" "3F800000") 0x3F800000 0x7FC00000 ∧
    Gives (bin "min.f32" "3F800000" "7FC00000") 0x3F800000 0x7FC00000 := by
  native_decide

/-- `.NaN`'s canonical NaN is the machines' word, `0x7fffffff` (T1112), `0x7fff` per `.f16` element (T1459), the other
element exact. -/
theorem max_nan :
    Gives (bin "max.NaN.f32" "7FC00000" "3F800000") 0x7FFFFFFF 0x7FC00000 ∧
    Gives (bin "max.NaN.f32" "3F800000" "7FC01234") 0x7FFFFFFF 0x3F800000 ∧
    Gives (bin "min.NaN.f32" "3F800000" "7FC01234") 0x7FFFFFFF 0x3F800000 ∧
    Gives "  mov.b32 %r1, 0x7E003C00;\n  mov.b32 %r2, 0x40004000;\n  max.NaN.f16x2 %r9, %r1, %r2;\n" 0x7FFF4000 0x7E004000 := by
  native_decide

/-- The amax update of CUTLASS's SM100 FP8 amax GEMM, among the kernels studied (`amax_nan_branch`): `abs`
of a NaN, `max.NaN` with 0, then an integer `atom.max.s32` (or `atom.min.u32` where negative) into a word holding 1.0. -/
def amax (final : Nat) : String :=
  "name amax_nan_branch\nexpect allowed\nblock 1\ndecl .global .u32 x = 1065353216;\nthread 0 0\n" ++
  "  abs.f32 %f1, 0f7FC01234;\n  max.NaN.f32 %f2, %f1, 0f00000000;\n  mov.b32 %r1, %f2;\n  setp.lt.s32 %p1, %r1, 0;\n" ++
  "  @%p1 bra $NEG;\n  atom.global.max.s32 %r3, [x], %r1;\n  bra $END;\n  $NEG:\n  atom.global.min.u32 %r4, [x], %r1;\n" ++
  s!"  $END:\n  ret;\nfinal x = {final}\n"

/-- Whatever NaN `abs` gives, `max.NaN` makes it `0x7fffffff`, so the word becomes the NaN, never 2.0 (`amax_atomic_input_choice`, `amax_numeric_instead_of_nan`; the checker tries `abs`'s NaN at the written values only, so
its "not found" is backed by the model's `gives`). -/
theorem amax_nan :
    Alu.mark (amax 0x7FFFFFFF) = some ("PASS", "no fault found, outcome admitted") ∧
    (Runner.verdictOf (amax 0x40000000)).toOption.any (fun r => r.1.admits && r.1.faults.isEmpty) = false ∧
    (AluOp.flt (.pick true true 2) Float.f32 1 .rn false false).gives [0xFFC01234, 0] 0x7FFFFFFF = true ∧
    (AluOp.flt (.pick true true 2) Float.f32 1 .rn false false).gives [0x7FFFFFFF, 0] 0x40000000 = false := by
  refine ⟨?_, ?_, ?_⟩
  · native_decide
  · native_decide
  · decide

theorem max_zero :
    Gives (bin "max.f32" "80000000" "00000000") 0 0x80000000 ∧
    Gives (bin "max.f32" "00000000" "80000000") 0 0x80000000 ∧
    Gives (bin "min.f32" "00000000" "80000000") 0x80000000 0 := by
  native_decide

theorem max_three :
    Gives "  max.f32 %r9, 0f3F800000, 0f40400000, 0f40000000;\n" 0x40400000 0x40000000 ∧
    Gives "  min.f32 %r9, 0f40400000, 0f3F800000, 0f40000000;\n" 0x3F800000 0x40000000 := by
  native_decide

/-! ## `.sat` -/

theorem sat :
    Gives (bin "add.rn.sat.f32" "3F400000" "3F000000") 0x3F800000 0x3FA00000 ∧
    Gives (bin "add.rn.sat.f32" "BF400000" "3E800000") 0 0xBF000000 ∧
    Gives (bin "add.rn.sat.f32" "7FC00000" "3F800000") 0 0x7FFFFFFF ∧
    Gives (bin "mul.rn.sat.f32" "BF800000" "00000000") 0 0x80000000 := by
  native_decide

/-! ## Fused against unfused -/

/-- `a = 1 + 2⁻²³`, `c = −(1 + 2⁻²²)`: `a·a + c` is `2⁻⁴⁶` exactly, but `a·a` rounded is `1 + 2⁻²²`, so `mul` then `add`
gives 0. -/
theorem fused :
    Gives "  fma.rn.f32 %r9, 0f3F800001, 0f3F800001, 0fBF800002;\n" 0x28800000 0 ∧
    Gives "  mul.rn.f32 %r1, 0f3F800001, 0f3F800001;\n  add.rn.f32 %r9, %r1, 0fBF800002;\n" 0 0x28800000 := by
  native_decide

/-! ## Zero signs -/

theorem zero_sign :
    Gives (bin "add.rn.f32" "3F800000" "BF800000") 0 0x80000000 ∧
    Gives (bin "add.rm.f32" "3F800000" "BF800000") 0x80000000 0 ∧
    Gives (bin "add.rn.f32" "80000000" "80000000") 0x80000000 0 ∧
    Gives (bin "sub.rn.f32" "00000000" "00000000") 0 0x80000000 ∧
    Gives (bin "mul.rn.f32" "BF800000" "00000000") 0x80000000 0 := by
  native_decide

/-! ## `div` -/

theorem div :
    Gives (bin "div.rn.f32" "3F800000" "40400000") 0x3EAAAAAB 0x3EAAAAAA ∧
    Gives (bin "div.rz.f32" "3F800000" "40400000") 0x3EAAAAAA 0x3EAAAAAB ∧
    Gives (bin "div.rn.f32" "3F800000" "00000000") 0x7F800000 0xFF800000 ∧
    Gives (bin "div.rn.f32" "3F800000" "80000000") 0xFF800000 0x7F800000 := by
  native_decide

/-! ## `rcp`, `sqrt`, `rsqrt` -/

/-- `rcp.rnd` is `1 / a` rounded in its mode (`div` of one); `rcp.approx` stays open (D-FL). -/
theorem rcp :
    Gives "  rcp.rn.f32 %r9, 0f40400000;\n" 0x3EAAAAAB 0x3EAAAAAA ∧
    Gives "  rcp.rz.f32 %r9, 0f40400000;\n" 0x3EAAAAAA 0x3EAAAAAB ∧
    Gives "  rcp.rn.f32 %r9, 0f80000000;\n" 0xFF800000 0x7F800000 ∧
    Open "  rcp.approx.f32 %r9, 0f40400000;\n" 0x3EAAAAAB 0x3EAAAAAA := by
  native_decide

/-- `sqrt.rnd` (S:12854–12974): exact root rounded in `.rn`, `.rz`, `.rm`, `.rp` (`√2`, `√5`, and `√(1 − 2⁻²⁴)`
carrying to `1.0` under `.rp`); an exact root, `√9`, stays under `.rp`. -/
theorem sqrt_modes :
    Gives "  sqrt.rn.f32 %r9, 0f40000000;\n" 0x3FB504F3 0x3FB504F4 ∧
    Gives "  sqrt.rp.f32 %r9, 0f40000000;\n" 0x3FB504F4 0x3FB504F3 ∧
    Gives "  sqrt.rn.f32 %r9, 0f40A00000;\n" 0x400F1BBD 0x400F1BBC ∧
    Gives "  sqrt.rz.f32 %r9, 0f40A00000;\n" 0x400F1BBC 0x400F1BBD ∧
    Gives "  sqrt.rm.f32 %r9, 0f40A00000;\n" 0x400F1BBC 0x400F1BBD ∧
    Gives "  sqrt.rp.f32 %r9, 0f41100000;\n" 0x40400000 0x40400001 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

theorem sqrt_carry_and_f64 :
    Gives "  sqrt.rn.f32 %r9, 0f3F7FFFFF;\n" 0x3F7FFFFF 0x3F800000 ∧
    Gives "  sqrt.rp.f32 %r9, 0f3F7FFFFF;\n" 0x3F800000 0x3F7FFFFF ∧
    Gives "  sqrt.rn.f64 %fd1, 0d4000000000000000;\n  mov.b64 {%r9, %r8}, %fd1;\n" 0x667F3BCD 0x667F3BCC ∧
    Gives "  sqrt.rz.f64 %fd1, 0d4000000000000000;\n  mov.b64 {%r9, %r8}, %fd1;\n" 0x667F3BCC 0x667F3BCD := by
  native_decide

/-- `sqrt.rnd` special cases and `.ftz` (S:12882–12945): `+0`, `−0`, `+∞`, `.ftz` flushing `+2⁻¹⁴⁹` to `+0`
(`0x1A3504F3` without `.ftz`) and `−2⁻¹⁴⁹` to `−0` (a NaN without `.ftz`), and `−1`, `−∞`, `NaN` giving any NaN. -/
theorem sqrt_table :
    Gives "  sqrt.rn.f32 %r9, 0f00000000;\n" 0x00000000 0x80000000 ∧
    Gives "  sqrt.rn.f32 %r9, 0f80000000;\n" 0x80000000 0x00000000 ∧
    Gives "  sqrt.rn.f32 %r9, 0f7F800000;\n" 0x7F800000 0x7F7FFFFF ∧
    Gives "  sqrt.rn.f32 %r9, 0f00000001;\n" 0x1A3504F3 0x00000000 ∧
    Gives "  sqrt.rn.ftz.f32 %r9, 0f00000001;\n" 0x00000000 0x1A3504F3 := by
  native_decide

theorem sqrt_nan_and_approx :
    Gives "  sqrt.rn.ftz.f32 %r9, 0f80000001;\n" 0x80000000 0x00000000 ∧
    Open "  sqrt.rn.f32 %r9, 0f80000001;\n" 0x7FFFFFFF 0x7FC00000 ∧
    Open "  sqrt.rn.f32 %r9, 0fBF800000;\n" 0x7FFFFFFF 0x7FC00000 ∧
    Open "  sqrt.rn.f32 %r9, 0fFF800000;\n" 0x7FFFFFFF 0x7FC00000 ∧
    Open "  sqrt.rn.f32 %r9, 0f7FC00001;\n" 0x7FFFFFFF 0x7FC00000 ∧
    (AluOp.flt .sqrt Float.f32 1 .rn false false).gives [0xBF800000] 0 = false := by
  native_decide

/-- Approximate `sqrt.approx.f32` and `rsqrt.approx.f32` admit both neighbouring values, cleanly: the search tries their
proved candidates (`Tools/ApproxCheck.lean`, `sqrtCheck`, `rsqrtCheck`); the `.f64` forms stay open (D-FL,
S:12975–13140). -/
theorem sqrt_approx :
    Alu.mark (prog "  sqrt.approx.f32 %r9, 0f40000000;\n" 0x3FB504F3) = some ("PASS", "clean, outcome admitted") ∧
    Alu.mark (prog "  sqrt.approx.f32 %r9, 0f40000000;\n" 0x3FB504F4) = some ("PASS", "clean, outcome admitted") ∧
    Alu.mark (prog "  rsqrt.approx.f32 %r9, 0f40800000;\n" 0x3F000000) = some ("PASS", "clean, outcome admitted") ∧
    Alu.mark (prog "  rsqrt.approx.f32 %r9, 0f40800000;\n" 0x3EFFFFFF) = some ("PASS", "clean, outcome admitted") ∧
    Open "  rsqrt.approx.f64 %fd1, 0d4010000000000000;\n  mov.b64 {%r9, %r8}, %fd1;\n" 0x3FE00000 1 ∧
    Open "  rsqrt.approx.ftz.f64 %fd1, 0d4010000000000000;\n  mov.b64 {%r9, %r8}, %fd1;\n" 0x3FE00000 1 := by
  native_decide

/-! ## Comparisons -/

/-- `setp.cmp.f32 %p1, a, b`, then 1 or 0. -/
def cmpp (cmp a b : String) : String := s!"  setp.{cmp}.f32 %p1, 0f{a}, 0f{b};\n  selp.u32 %r9, 1, 0, %p1;\n"

theorem setp_nan :
    Gives (cmpp "lt" "7FC00000" "3F800000") 0 1 ∧
    Gives (cmpp "ltu" "7FC00000" "3F800000") 1 0 ∧
    Gives (cmpp "ne" "7FC00000" "3F800000") 0 1 ∧
    Gives (cmpp "neu" "7FC00000" "3F800000") 1 0 := by
  native_decide

theorem setp_cmp :
    Gives (cmpp "eq" "80000000" "00000000") 1 0 ∧
    Gives (cmpp "num" "3F800000" "3F800000") 1 0 ∧
    Gives (cmpp "nan" "3F800000" "7FC00000") 1 0 ∧
    Gives (cmpp "ge" "3F800000" "40000000") 0 1 := by
  native_decide

theorem set_cmp :
    Gives (bin "set.equ.u32.f32" "7FC00000" "7FC00000") 0xFFFFFFFF 1 ∧
    Gives (bin "set.lt.f32.f32" "3F800000" "40000000") 0x3F800000 1 := by
  native_decide

/-! ## Packed elements -/

theorem packed_add :
    Gives "  mov.b32 %r1, 0x3C004000;\n  mov.b32 %r2, 0x3C003C00;\n  add.rn.f16x2 %r9, %r1, %r2;\n" 0x40004200 0x42004000 := by
  native_decide

theorem cvt_pair :
    Gives (bin "cvt.rn.f16x2.f32" "3F800000" "40000000") 0x3C004000 0x40003C00 := by
  native_decide

/-- `1000` saturates to E4M3's largest finite value, 448 (`0x7E`), `1` is `0x38`; back to `.f16x2`, 448 is `0x5F00`. -/
theorem cvt_e4m3 :
    Gives "  cvt.rn.satfinite.e4m3x2.f32 %rs1, 0f447A0000, 0f3F800000;\n  mov.b16 %rs2, 0;\n  mov.b32 %r9, {%rs1, %rs2};\n"
      0x7E38 0x7F38 ∧
    Gives "  mov.b16 %rs1, 0x7E38;\n  cvt.rn.f16x2.e4m3x2 %r9, %rs1;\n" 0x5F003C00 0x3C005F00 := by
  native_decide

/-- An overflow into E4M3, which a conversion reaches only under `.satfinite` (S:19862–19866), is its largest finite
value, `0x7E`, an infinite source too (S:20115–20124); E5M2's overflow without it is its infinity, `0x7C`. -/
theorem overflow_f8 :
    Float.e4m3.round .rn false true (.num false 1000 1 0) = some 0x7E ∧
    Float.e4m3.round .rn false true (.inf false) = some 0x7E ∧
    Float.e5m2.round .rn false false (.num false 100000 1 0) = some 0x7C := by
  decide

/-! ## `cvt` -/

theorem cvt_int :
    Gives "  mov.u32 %r1, 16777219;\n  cvt.rn.f32.s32 %r9, %r1;\n" 0x4B800002 0x4B800001 ∧
    Gives "  mov.u32 %r1, 16777219;\n  cvt.rz.f32.s32 %r9, %r1;\n" 0x4B800001 0x4B800002 ∧
    Gives "  mov.u32 %r1, 0xFFFFFFFF;\n  cvt.rn.f32.s32 %r9, %r1;\n" 0xBF800000 0x4F800000 ∧
    Gives "  mov.u32 %r1, 0xFFFFFFFF;\n  cvt.rn.f32.u32 %r9, %r1;\n" 0x4F800000 0xBF800000 := by
  native_decide

theorem cvt_f16 :
    Gives "  mov.b16 %rs1, 0x3C00;\n  cvt.f32.f16 %r9, %rs1;\n" 0x3F800000 0x3C00 ∧
    Gives "  cvt.rn.f16.f32 %rs1, 0f3F801000;\n  mov.b16 %rs2, 0;\n  mov.b32 %r9, {%rs1, %rs2};\n" 0x3C00 0x3C01 ∧
    Gives "  cvt.rn.f16.f32 %rs1, 0f3F801800;\n  mov.b16 %rs2, 0;\n  mov.b32 %r9, {%rs1, %rs2};\n" 0x3C01 0x3C00 := by
  native_decide

/-- `.ftz` on `cvt` flushes `.f32` subnormal inputs and results to sign-preserving zero, leaving `.f16` subnormals intact
(S:20085–20090, T253), an `.f32` subnormal bound for `.f16` included. -/
theorem cvt_ftz :
    Gives "  cvt.ftz.f32.f32 %r9, 0f80400000;\n" 0x80000000 0x80400000 ∧
    Gives "  cvt.ftz.f64.f32 %fd1, 0f80400000;\n  mov.b64 {%r8, %r9}, %fd1;\n" 0x80000000 0xB8000000 ∧
    Gives "  cvt.rn.ftz.f32.f64 %r9, 0dB800000000000000;\n" 0x80000000 0x80400000 ∧
    Gives "  mov.b16 %rs1, 0x8040;\n  cvt.ftz.f32.bf16 %r9, %rs1;\n" 0x80000000 0x80400000 ∧
    Gives "  cvt.rn.ftz.f16.f32 %rs1, 0f35800000;\n  mov.b16 %rs2, 0;\n  mov.b32 %r9, {%rs1, %rs2};\n" 0x0010 0 ∧
    Gives "  mov.b16 %rs1, 0x0010;\n  cvt.ftz.f32.f16 %r9, %rs1;\n" 0x35800000 0 ∧
    Gives "  cvt.rp.ftz.f16.f32 %rs1, 0f00000001;\n  mov.b16 %rs2, 0;\n  mov.b32 %r9, {%rs1, %rs2};\n" 0 0x0001 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- `.sat` on `cvt` to `.f16`, `.f32` or `.f64` clamps to `[0.0, 1.0]`, NaN to `+0.0`
(S:20106–20107); `-0.0` gives `+0.0` too (`Ex.sat`'s reading). -/
theorem cvt_sat :
    Gives "  cvt.sat.f32.f32 %r9, 0f3FC00000;\n" 0x3F800000 0x3FC00000 ∧
    Gives "  cvt.sat.f32.f32 %r9, 0f80000000;\n" 0 0x80000000 ∧
    Gives "  cvt.sat.f32.f32 %r9, 0f7FC01234;\n" 0 0x7FFFFFFF ∧
    Gives "  cvt.rn.sat.f16.f32 %rs1, 0f3F000000;\n  mov.b16 %rs2, 0;\n  mov.b32 %r9, {%rs1, %rs2};\n" 0x3800 0x3C00 ∧
    Gives "  cvt.rn.sat.f16.f32 %rs1, 0f40000000;\n  mov.b16 %rs2, 0;\n  mov.b32 %r9, {%rs1, %rs2};\n" 0x3C00 0x4000 ∧
    Gives "  cvt.sat.f64.f32 %fd1, 0f40000000;\n  mov.b64 {%r8, %r9}, %fd1;\n" 0x3FF00000 0x40000000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-! ## Refused -/

/-- The front end refuses `body`'s program by name. -/
def refused (body : String) : Bool :=
  match Front.readLitmus (prog body 0) with
  | .error w => w.startsWith "refused"
  | .ok _ => false

/-- The front end does not read `body`'s program (refused by name or not covered). -/
def notRead (body : String) : Bool := (Front.readLitmus (prog body 0)).toOption.isNone

/-- The count of floating-point operations `body`'s program reads without a rounding modifier (`Warned.unfused`). -/
def unfused (body : String) : Option Nat := (Front.readLitmus (prog body 0)).toOption.map (·.warned.unfused)

/-- An unmarked `add`, `sub` or `mul` is its `.rn` form (`1 + 1.5·2⁻²⁴` to nearest, not toward zero; `(1 + 2⁻²³)²` to
nearest, not up), on the other types `fltLines` reads too (`.f64`'s `1 + 1.5·2⁻⁵³` and `.f16`'s `1 + 1.5·2⁻¹¹` to
nearest; `.bf16x2`), and the decode counts it, a marked one not. -/
theorem unmarked_rn :
    Gives (bin "add.f32" "3F800000" "33C00000") 0x3F800001 0x3F800000 ∧
    Gives (bin "sub.f32" "3F800000" "B3C00000") 0x3F800001 0x3F800000 ∧
    Gives (bin "mul.f32" "3F800001" "3F800001") 0x3F800002 0x3F800003 ∧
    Gives "  add.f64 %fd1, 0d3FF0000000000000, 0d3CA8000000000000;\n  mov.b64 {%r9, %r8}, %fd1;\n" 1 0 ∧
    Gives "  mov.b16 %rs1, 0x3C00;\n  mov.b16 %rs2, 0x1200;\n  add.f16 %rs3, %rs1, %rs2;\n  mov.b32 %r9, {%rs3, %rs2};\n"
      0x12003C01 0x12003C00 ∧
    Gives "  mov.b32 %r1, 0x3F813F81;\n  mul.bf16x2 %r9, %r1, %r1;\n" 0x3F823F82 0 ∧
    unfused (bin "add.f32" "3F800000" "33C00000") = some 1 ∧ unfused (bin "add.rn.f32" "3F800000" "33C00000") = some 0 ∧
    unfused "  mul.f32 %r1, 0f3F800001, 0f3F800001;\n  add.f32 %r9, %r1, 0fBF800002;\n  mul.rn.f32 %r2, %r1, %r1;\n" =
      some 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- `fused`'s pair unmarked: computed alone, `mul` then `add` give 0, not `fma`'s `2⁻⁴⁶`, which ptxas at its default
options returns for this pair (`litmus/numerics/unmarked-mul-into-add-f32-fused-by-ptxas`, T914: the witness D-UNF
gives up). -/
theorem unmarked_unfused :
    Gives "  mul.f32 %r1, 0f3F800001, 0f3F800001;\n  add.f32 %r9, %r1, 0fBF800002;\n" 0 0x28800000 := by
  native_decide

/-- Naming D-UNF changes no mark: a decided loss of the fused outcome stays `FAIL`, its verdict annotated
`departs D-UNF (may explain, not checked)` where the decode read unmarked operations, and so is an unrelated loss beside a dead
unmarked `add`, as the runner cannot check that the departure explains a loss. Marked operations, another departure,
a forbidden outcome or an independent program line get no annotation; an open outcome still fails, and a passing
expectation calls the label stale. -/
theorem unmarked_departs :
    let body := "  mul.f32 %r1, 0f3F800001, 0f3F800001;\n  add.f32 %r9, %r1, 0fBF800002;\n"
    let marked := (body.replace "mul.f32" "mul.rn.f32").replace "add.f32" "add.rn.f32"
    let as := fun (code e : String) (v : Nat) => (Alu.mark ((prog code v).replace "expect allowed" e)).map (·.1)
    as body "expect allowed" 0x28800000 = some "FAIL" ∧
    Alu.mark ((prog body 0x28800000).replace "expect allowed" "expect allowed departs D-UNF") =
      some ("FAIL", "clean, outcome forbidden, departs D-UNF (may explain, not checked)") ∧
    Alu.mark ((prog marked 0x28800000).replace "expect allowed" "expect allowed departs D-UNF") =
      some ("FAIL", "clean, outcome forbidden") ∧
    Alu.mark ((prog body 0x28800000).replace "expect allowed" "expect allowed departs D-WARP") =
      some ("FAIL", "clean, outcome forbidden") ∧
    Alu.mark ("expect allowed departs D-UNF\nblock 1\ndecl .global .u32 x;\nthread 0 0\n" ++
      "  add.f32 %f2, 0f3f800000, 0f3f800000;\nfinal x = 1\n") =
      some ("FAIL", "clean, outcome forbidden, departs D-UNF (may explain, not checked)") ∧
    as body "expect allowed departs D-UNF\nexpect allowed" 0x28800000 = some "FAIL" ∧
    as body "expect forbidden departs D-UNF" 0 = some "MISS" ∧
    as body "expect allowed departs D-UNF\nprogram bad" 0x28800000 = some "FAIL" ∧
    Alu.mark ("expect allowed departs D-UNF\nblock 1\ndecl .global .u32 x;\nthread 0 0\n" ++
      "  add.f32 %f2, 0f3f800000, 0f3f800000;\n  ex2.approx.f32 %f1, 0f3F800000;\n" ++
      "  mov.b32 %r1, %f1;\n  add.u32 %r9, %r1, 1;\n  st.global.u32 [x], %r9;\nfinal x = 0\n") =
      some ("FAIL", "UNDECIDED no fault found, outcome not found") ∧
    (Alu.mark ((prog body 0).replace "expect allowed" "expect allowed departs D-UNF")).any fun (m, v) =>
      m == "PASS" && v.endsWith ", departs D-UNF stale" := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- The count-32 barrier completes, so `expect bad [hang]` fails, annotated as a loss D-UNF may explain. With a fused residual,
the count is 64 and the only warp hangs. A separate `program` line keeps its own judgment, even when it reads the same
search verdict as `expect bad`. -/
theorem unmarked_bar_count :
    let body := include_str "../../litmus/numerics/unmarked-packed-mul-sub-bar-count.litmus"
    let fused := body.replace
      "  mov.b64 %rd3, 0x3f8000003f800000;\n  mul.f32x2 %rd4, %rd1, %rd2;\n  sub.f32x2 %rd5, %rd4, %rd3;"
      "  mov.b64 %rd3, 0xbf800000bf800000;\n  fma.rn.f32x2 %rd5, %rd1, %rd2, %rd3;"
    Alu.mark body = some ("FAIL", "clean, outcome admitted, departs D-UNF (may explain, not checked)") ∧
    (Alu.mark (body.replace "expect bad [hang] departs D-UNF" "expect bad [hang]")).map (·.1) = some "FAIL" ∧
    (Alu.mark (body.replace "expect bad [hang] departs D-UNF" "expect bad [hang] departs D-UNF\nprogram bad")).map (·.1) = some "FAIL" ∧
    (Alu.mark fused).any (fun (m, v) => m == "PASS" && v.startsWith "bad [hang]") ∧
    (Alu.mark (fused.replace "expect bad [hang] departs D-UNF" "expect bad [hang] departs D-UNF\nprogram clean")).map (·.1) =
      some "MISS" := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- The compiler bug's fused packed result stays forbidden with explicit `.rn`. The separately rounded result is
admitted on the same program. -/
theorem marked_packed_unfused :
    let body := include_str "../../litmus/numerics/marked-packed-mul-sub-rounds-separately.litmus"
    Alu.mark body = some ("PASS", "clean, outcome forbidden") ∧
    Alu.mark ((body.replace "expect forbidden" "expect allowed").replace "0xa8800000a8800000" "0") =
      some ("PASS", "clean, outcome admitted") := by
  refine ⟨?_, ?_⟩ <;> native_decide

/-- Only the build's SURFACE entries are recognised. The last `expect` line supplies the mark and its labels. -/
theorem departure_ids :
    isDeparture "D-UNF" ∧ isDeparture "D-WARP" ∧ !isDeparture "D-UN" ∧ !isDeparture "D-INVENTED" ∧
    (expectLines "expect bad departs D-WARP D12\n").toOption = some (.bad [], ["D-WARP", "D12"], none) ∧
    (expectLines "expect bad departs D-UNF\nexpect allowed\n").toOption = some (.allowed, [], none) ∧
    (expectLines "expect bad departs\n").toOption = none ∧ (expectLines "expect bad D-WARP\n").toOption = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- A `bad` line's fault kinds follow its word, before any departures, each a kind the verdict prints
(`Runner.faultKinds`) and none twice; other expectations and `program clean` name none. -/
theorem fault_kinds_read :
    (expectLines "expect bad [race, hang] departs D-WARP\nprogram bad [race]\n").toOption =
      some (.bad ["race", "hang"], ["D-WARP"], some (.bad ["race"])) ∧
    (expectLines "expect bad [races]\n").toOption = none ∧ (expectLines "expect bad [race, race]\n").toOption = none ∧
    (expectLines "expect bad []\n").toOption = none ∧ (expectLines "expect bad [race\n").toOption = none ∧
    (expectLines "expect allowed [race]\n").toOption = none ∧
    (expectLines "program clean [race]\n").toOption = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-! ## Mixed precision -/

/-- `add.f32.bf16` keeps `a`'s subnormal `2⁻¹³³` (not flushed); `sub.f32.f16` of the subnormal `2⁻²⁴` is its `.f32`
value, `a − c` and not `c − a`, the sum not rounded back to `.bf16`; `.sat` clamps; `fma.rn.f32.bf16` of
`(1 + 2⁻⁷)²` keeps the product's `2⁻¹⁴` (an `.f32`, not a `.bf16`, result), and `fma.rz` rounds toward zero. -/
theorem mixed_values :
    Gives "  mov.b16 %rs1, 0x0001;\n  add.f32.bf16 %r9, %rs1, 0f00000000;\n" 0x00010000 0 ∧
    Gives "  mov.b16 %rs1, 0x0001;\n  sub.rn.f32.f16 %r9, %rs1, 0f00000000;\n" 0x33800000 0 ∧
    Gives "  mov.b16 %rs1, 0x3F80;\n  sub.f32.bf16 %r9, %rs1, 0f40000000;\n" 0xBF800000 0x3F800000 ∧
    Gives "  mov.b16 %rs1, 0x3F81;\n  add.rn.f32.bf16 %r9, %rs1, 0f3B800000;\n" 0x3F818000 0x3F820000 ∧
    Gives "  mov.b16 %rs1, 0x3F80;\n  add.sat.f32.bf16 %r9, %rs1, 0f3F800000;\n" 0x3F800000 0x40000000 ∧
    Gives "  mov.b16 %rs1, 0x3F81;\n  fma.rn.f32.bf16 %r9, %rs1, %rs1, 0f00000000;\n" 0x3F820200 0x3F820000 ∧
    Gives "  mov.b16 %rs1, 0x3F81;\n  fma.rz.f32.bf16 %r9, %rs1, %rs1, 0f33C00000;\n" 0x3F820200 0x3F820201 ∧
    unfused "  mov.b16 %rs1, 0x3F80;\n  add.f32.bf16 %r9, %rs1, 0f3F800000;\n" = some 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- Word `x` of the half-precision format `e` widened to `.f32` as the mixed forms widen it (`Front.mixed`: `AluOp.fcvt`
in `.rn`), in each mode: a number gives one word of the same exact value and sign as the `.rn` one, a NaN any NaN. -/
def widenOk (e : Float.Fmt) (x : Nat) : Bool :=
  let v := e.ex false x
  let w := fun m => (AluOp.fcvt (.flt e) Float.f32 1 1 m false false false).lanes [x]
  [Float.Mode.rn, .rz, .rm, .rp].all fun m => w m == w .rn && match w m with
    | some (_, [some y]) => (Float.f32.ex false y).cmp v == some .eq && (Float.f32.ex false y).isNeg == v.isNeg
    | some (_, [none]) => (e.model x).isNaN
    | _ => false

/-- The mixed forms' conversion is exact for every input, subnormals, zeros of both signs and infinities included
(S:14668 "Converts input operands", read as PTX's `cvt.f32` of them, exact, S:20045–20048). -/
theorem widen_exact :
    (List.range (2 ^ 16)).all (widenOk Float.f16) ∧ (List.range (2 ^ 16)).all (widenOk Float.bf16) := by
  native_decide

/-- Not read: `mul.f32.bf16` (PTX's mixed `mul` is packed only, S:14944–14947), `fma.f32.bf16` without its rounding
modifier ("no default", S:14888), `.ftz` on a mixed form (none spelled, S:14669) and the packed forms
(sm_107f, S:14671–14673, S:14859). The marked scalar form is read. -/
theorem mixed_spelling :
    notRead "  mov.b16 %rs1, 0x3F80;\n  mul.f32.bf16 %r9, %rs1, 0f3F800000;\n" ∧
    notRead "  mov.b16 %rs1, 0x3F80;\n  fma.f32.bf16 %r9, %rs1, %rs1, 0f3F800000;\n" ∧
    notRead "  mov.b16 %rs1, 0x3F80;\n  add.ftz.f32.bf16 %r9, %rs1, 0f3F800000;\n" ∧
    notRead "  mov.b64 %rd1, 0;\n  add.rn.f32x2.bf16x2.f32x2 %rd2, %rd1, %rd1;\n" ∧
    notRead "  mov.b64 %rd1, 0;\n  fma.rn.f32x2.f16x2.f32x2.f32x2 %rd2, %rd1, %rd1, %rd1;\n" ∧
    ¬notRead "  mov.b16 %rs1, 0x3F80;\n  fma.rn.sat.f32.f16 %r9, %rs1, %rs1, 0f3F800000;\n" := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide


theorem cvt_spelling_refused :
    notRead "  cvt.rn.ftz.f16.f64 %rs1, 0d3FF0000000000000;\n  cvt.u32.u16 %r9, %rs1;\n" ∧
    ¬notRead "  cvt.rn.ftz.f16.f32 %rs1, 0f3F800000;\n  cvt.u32.u16 %r9, %rs1;\n" ∧
    notRead "  cvt.rn.sat.bf16.f32 %rs1, 0f3F800000;\n  cvt.u32.u16 %r9, %rs1;\n" ∧
    ¬notRead "  cvt.rn.sat.f16.f32 %rs1, 0f3F800000;\n  cvt.u32.u16 %r9, %rs1;\n" ∧
    ¬notRead "  cvt.sat.f64.f64 %fd1, 0d3FF0000000000000;\n  mov.u32 %r9, 0;\n" ∧
    notRead "  cvt.rn.satfinite.ftz.f16.f32 %rs1, 0f3F800000;\n  cvt.u32.u16 %r9, %rs1;\n" ∧
    notRead "  cvt.rn.ftz.f16x2.f32 %r9, 0f3F800000, 0f3F800000;\n" := by
  native_decide

/-- Spellings PTX does not allow, each beside the allowed one (S:19637–19640, S:19674, S:19862–19866, S:12191–12196,
S:12663–12665, S:19680). -/
theorem spelling_refused :
    notRead "  cvt.rn.e4m3x2.f32 %rs1, 0f3F800000, 0f3F800000;\n  cvt.u32.u16 %r9, %rs1;\n" ∧
    notRead "  cvt.rm.satfinite.e4m3x2.f32 %rs1, 0f3F800000, 0f3F800000;\n  cvt.u32.u16 %r9, %rs1;\n" ∧
    ¬notRead "  cvt.rz.satfinite.e4m3x2.f32 %rs1, 0f3F800000, 0f3F800000;\n  cvt.u32.u16 %r9, %rs1;\n" ∧
    notRead "  mov.b16 %rs1, 0x3C00;\n  cvt.f16x2.e4m3x2 %r9, %rs1;\n" ∧
    ¬notRead "  mov.b16 %rs1, 0x3C00;\n  cvt.rn.f16x2.e4m3x2 %r9, %rs1;\n" ∧
    notRead "  mov.b16 %rs1, 0x3C00;\n  rcp.rn.f16 %rs2, %rs1;\n  mov.u32 %r9, 0;\n" ∧
    notRead "  rcp.rn.ftz.f64 %fd1, 0d3FF0000000000000;\n  mov.u32 %r9, 0;\n" ∧
    ¬notRead "  rcp.rn.f64 %fd1, 0d3FF0000000000000;\n  mov.u32 %r9, 0;\n" ∧
    ¬notRead "  rcp.rn.ftz.f32 %r9, 0f3F800000;\n" ∧
    notRead "  mov.b16 %rs1, 0x3C00;\n  div.rn.f16 %rs2, %rs1, %rs1;\n  mov.u32 %r9, 0;\n" ∧
    notRead "  mov.b16 %rs1, 0x3C00;\n  add.rn.e4m3x2 %rs2, %rs1, %rs1;\n  mov.u32 %r9, 0;\n" ∧
    notRead "  max.NaN.f64 %fd1, 0d3FF0000000000000, 0d3FF0000000000000;\n  mov.u32 %r9, 0;\n" ∧
    ¬notRead "  max.f64 %fd1, 0d3FF0000000000000, 0d3FF0000000000000;\n  mov.u32 %r9, 0;\n" ∧
    notRead "  mov.b16 %rs1, 0x3C00;\n  copysign.f16 %rs2, %rs1, %rs1;\n  mov.u32 %r9, 0;\n" ∧
    notRead "  copysign.ftz.f32 %r9, 0f3F800000, 0f3F800000;\n" ∧
    notRead "  copysign.rn.f32 %r9, 0f3F800000, 0f3F800000;\n" ∧
    notRead "  copysign.b32 %r9, 1, 2;\n" := by
  native_decide

/-- `copysign.{f32,f64} d, a, b` (S:11575–11603): copies `a`'s sign bit into `b`'s value bits on both register and
literal operands (separating swapped operands `a`/`b`, subnormal flush, and NaN payload canonicalization). -/
theorem copysign_f32_f64 :
    Gives "  mov.f32 %f0, 0fBF800000;\n  mov.f32 %f1, 0f7F801234;\n  copysign.f32 %f2, %f0, %f1;\n  mov.b32 %r9, %f2;\n"
      0xFF801234 0xBF800000 ∧
    Gives ("  mov.f64 %fd1, 0dBFF0000000000000;\n  mov.f64 %fd2, 0d7FF0000000001234;\n" ++
      "  copysign.f64 %fd0, %fd1, %fd2;\n  mov.b64 {%r8, %r9}, %fd0;\n")
      0xFFF00000 0xBFF00000 ∧
    Gives (bin "copysign.f32" "BF800000" "40000000") 0xC0000000 0xBF800000 ∧
    Gives (bin "copysign.f32" "3F800000" "C0400000") 0x40400000 0xC0400000 ∧
    Gives (bin "copysign.f32" "80000000" "00000001") 0x80000001 0x80000000 ∧
    Gives (bin "copysign.f32" "80000000" "7F801234") 0xFF801234 0x7FFFFFFF ∧
    Gives ("  copysign.f64 %fd0, 0dBFF0000000000000, 0d7FF0000000001234;\n  mov.b64 {%r8, %r9}, %fd0;\n")
      0xFFF00000 0xBFF00000 ∧
    Gives ("  copysign.f64 %fd0, 0d8000000000000000, 0d7FF0000000001234;\n  mov.b64 {%r9, %r8}, %fd0;\n")
      0x00001234 0x00000000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- A kernel's text too (`missing_satfinite_kernel_decodes`): `cvt.rn.e4m3x2.f32` without `.satfinite` does
not decode. -/
theorem spelling_refused_kernel :
    (Front.decodeKernelText (".version 9.4\n.target sm_103a\n.address_size 64\n" ++
      ".visible .entry wider_than_grammar() {\n  .reg .f32 %fa, %fb;\n  .reg .b16 %out;\n" ++
      "  mov.f32 %fa, 0f7f800000;\n  mov.f32 %fb, 0fff800000;\n  cvt.rn.e4m3x2.f32 %out, %fa, %fb;\n  ret;\n}\n")).toOption.isSome =
      false := by
  native_decide

#print axioms modes_pos
#print axioms modes_neg
#print axioms tie_even
#print axioms subnormal_ftz
#print axioms subnormal_src
#print axioms tiny_after_rounding
#print axioms overflow_pos
#print axioms overflow_neg
#print axioms overflow_edge
#print axioms nan_any
#print axioms nan_only
#print axioms nan_machine_word
#print axioms abs_nan
#print axioms nan_lane
#print axioms inf_exact
#print axioms max_num
#print axioms max_nan
#print axioms amax_nan
#print axioms max_zero
#print axioms max_three
#print axioms sat
#print axioms fused
#print axioms zero_sign
#print axioms div
#print axioms rcp
#print axioms sqrt_modes
#print axioms sqrt_carry_and_f64
#print axioms sqrt_table
#print axioms sqrt_nan_and_approx
#print axioms sqrt_approx
#print axioms setp_nan
#print axioms setp_cmp
#print axioms set_cmp
#print axioms packed_add
#print axioms cvt_pair
#print axioms cvt_e4m3
#print axioms overflow_f8
#print axioms cvt_int
#print axioms cvt_f16
#print axioms cvt_ftz
#print axioms cvt_sat
#print axioms unmarked_rn
#print axioms unmarked_unfused
#print axioms unmarked_departs
#print axioms unmarked_bar_count
#print axioms marked_packed_unfused
#print axioms departure_ids
#print axioms mixed_values
#print axioms widen_exact
#print axioms mixed_spelling
#print axioms cvt_spelling_refused
#print axioms spelling_refused
#print axioms copysign_f32_f64
#print axioms spelling_refused_kernel

end Lachesis.FloatTest
