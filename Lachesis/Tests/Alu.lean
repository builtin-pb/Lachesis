import Tools.Runner

/-!
# EVT: register computations decided on programs

Each rule of the register computations (`AluOp`, `AluOp.unspec`, `AluOp.any`, `Instr.unpack`, and the front end's
`Compute.lean` forms, `mov` and `cvta` among them) on small one-thread programs, decided through the
checker (`Runner.summary`: the program's faults and whether `final x = v` is admitted; where a value is open, `mark`:
the runner's mark and verdict). The programs separate the rule from plausible wrong readings.

* **`.pred` is the 1-bit type** (S:16162–16321): `not.pred` of true is false (`not_pred`: a 32-bit `not` would leave it
  nonzero); `and.pred`, `or.pred` (`and_or_pred`).
* **`not`, `neg`** (S:16282–16321, S:10002–10064): `not_b32`, `neg_s32`; `neg.s16` of −32768 undefined (D-NEG,
  S:9309–9328: `neg_s16`, against −32767 and `neg.s32` of −2^31, both defined).
* **`abs`, `dp4a`, `dp2a`** (S:9966–10001, S:10732–10836): `abs_s32` (`abs.s32` of −2^31 is −2^31, as the B300
  gives, T1645; `abs.s16` of −32768 undefined, D-NEG through `neg`); `dp4a_types` (each operand extended by its own
  type, the sum wrapping at 32 bits); `dp2a_modes` (`.hi` takes `b`'s bytes 2 and 3).
* **`div`, `rem`** (S:9886–9964): unsigned on the type's bits (`div_u32`, `div_u32_high`: `0xFFFFFFF9 / 2` read
  unsigned); a signed quotient rounded toward zero (`div_s32_exact`; `div_s32_neg`: `-7 / 2` is -3, not -4 and not
  undefined; `div_s32_nn`: `-7 / -2` is 3, not the Euclidean 4); `rem_u32`, `rem_s32_exact`, `rem_s32_nn` (`-7 % -2` is
  -1 under both roundings, not the Euclidean 1); a signed remainder the truncated quotient's (D-REM: `rem_s32_neg`,
  `-7 % 2` is -1, not the floored 1 and not undefined; `rem_s32_pos_neg`, `7 % -2` is 1, not the floored -1); a zero
  divisor's quotient or remainder any value of the width, PTX's "unspecified, machine-specific value" (`div_zero`,
  `rem_zero`: all ones and another value both admitted, not undefined; signed too, `div_rem_zero_s32`, where Lean's
  `tdiv x 0 = 0` and `tmod x 0 = x` would exclude all ones; over `Valid`, `div_zero_any`, `rem_zero_s16_any` at 16 bits,
  not 32, and `div_nonzero_one`); the checker tries only the written values for it, so a race through it is undecided, not clean
  (`div_zero_race`).
* **`mad.wide`** (S:9615–9673): the whole product plus a 64-bit addend (`mad_wide_u32`: its high word; `.lo` would give
  a 32-bit result).
* **`bfe`, `bfi`, `brev`, `bfind`** (S:10333–10601): `bfe_u32`, `bfe_s32` (the field's sign bit fills),
  `bfe_s32_past_msb` (a field past bit 31 fills with bit 31), `bfe_s32_len0` (a zero-length field is 0, not the sign of
  bit `pos - 1`); `bfi_b32` (at `pos`, not at bit 0). D-FL's open 64-bit cases (`bitfield64_open`) keep the
  exact in-range result (`bitfield64_in_range`) and the 32-bit mask (`bitfield32_mask`). `brev_b32`; `bfind_u32`,
  `bfind_shiftamt`, `bfind_zero`, `bfind_shiftamt_zero` (no bit set is `0xFFFFFFFF` with `.shiftamt` too, not 32),
  `bfind_s32_neg` (a negative value complemented first).
* **`popc`, `clz`** (S:10251–10332): `popc_b32`, `popc_b64` (the high word counts), `clz_b32` (0 gives the width, not
  `bfind`'s all ones), `clz_b64`. A type the operation's table does not give is ill formed,
  not read (`bit_types`: `clz.b16`, `popc.u32`, `bfind.b32`, which `ptxas` rejects, against `clz.b32`,
  `bfind.u32`).
* **`fns`** (S:10387–10446): `fns_is_the_block`, PTX's own semantics; `fns_base_undefined`; `fns_least_offset`, any value
  (D-FL).
* **`shf`, `bmsk`, `prmt`** (S:16606–16631, S:10660–10731, S:17407–17440): `shf_l_wrap` (the high word's bits enter;
  the amount mod 32), `shf_l_bit31` (`b`'s bit 31 kept), `shf_l_clamp` (at most 32), `shf_r_wrap`, `shf_r_clamp` (at
  most 32, not past it); `bmsk_wrap` (position and width mod 32, the mask cut at bit 31), `bmsk_clamp` (a position past
  31 gives 0, a width of 32 or more every bit from the position), both read as `bfi` and shifts, PTX's results for every
  operand (`shf_lowered`, `bmsk_lowered`); `prmt_generic` (bytes picked low to high, a sign replicated); `prmt_modes`
  (each mode the generic form under its table's row for `c`'s two low bits).
* **`lop3`** (S:16359–16603): `lop3_table` (the table applied to `0xF0, 0xCC, 0xAA` gives itself: `0xF0` selects `a`,
  not `c`).
* **Pack and unpack** (S:17082–17166): `pack_unpack` (`a.x` the low half; swapped halves not admitted), four elements
  `pack_quarters`, and over `Valid`, `unpack_b16` (16-bit elements).
* **`selp` on `.f32`** copies bits (S:15785–15807): `selp_f32`.
* **`set` and `setp` on `.bf16x2` and `.f16x2`** compare each half alone, the low half first, a true `.u32` half
  `0xffff` (S:15895–16133, T1660): `set_x2`.
* **An approximate floating-point result is bounded** (`Instr.approx`): `approx_exact` and `approx_near`
  (`ex2.approx.f32` of 1.0: 2.0 and values within PTX's 2 ulp admitted, a far value not), `tanh_near`
  (`tanh.approx.f32` of 1.0: a value inside 2^-11 relative admitted), `approx_unwritten` (its sources are read: a
  never-written one faults, D82); over `Valid`, `any_width` (a 1-bit result is 0 or 1). The rounded computations are
  exact (`Tests/Float.lean`). The checker tries only the written values for it, so only a witness decides (`Found.opened`;
  no fault found reads so, not clean, `Runner.programOpen`):
  `open_race` (a race through an address computed from `sin.approx` of 3.0 is undecided, not clean), `exact_race` (the same
  race through `mov 3` or `cvt.rzi` of 3.0 is found). The outcome is judged only where the expectation asks for it: under `bad` a race found
  decides, the outcome not found and so open (`bad_open_outcome`, `float-bad-impossible-outcome`, and
  its twin open through a zero divisor); `unseen` asks nothing (`unseen_open`); a `forbidden` outcome no tried value
  reaches stays undecided (`forbidden_open`).
* **`cvta.to.global` and `cvta.global` are the identity** (S:5655–5661, S:19560–19563): a store through the converted
  address writes `x` (`cvta_to_global`, `cvta_global`); a conversion adding a window base would name nothing.
-/

namespace Lachesis.Alu

open Lachesis Runner

/-- A one-thread program running `body`, then storing `%r9` to the global word `x`, with `final x = v`. -/
def prog (body : String) (v : Nat) : String :=
  s!"name alu\nexpect allowed\nblock 1\ndecl .global .u32 x;\nthread 0 0\n{body}  st.global.u32 [x], %r9;\nfinal x = {v}\n"

/-- A litmus text's mark and verdict as the runner gives them (`Runner.markOf`, with `verdictOf`'s bounds). -/
def mark (text : String) : Option (String × String) := do
  let T ← (testOf text).toOption
  let (m, v) := markOf T (Id.run (searchOf T 400 64))
  pure (m.name, v)

/-! ## `.pred`, `not`, `neg` -/

def notPred (v : Nat) : String :=
  prog "  mov.u32 %r1, 0;\n  setp.eq.u32 %p1, %r1, 0;\n  not.pred %p2, %p1;\n  selp.u32 %r9, 7, 9, %p2;\n" v

theorem not_pred : summary (notPred 9) = some ([], true) ∧ summary (notPred 7) = some ([], false) := by
  constructor <;> native_decide

def andOrPred (v : Nat) : String :=
  prog ("  mov.u32 %r1, 0;\n  setp.eq.u32 %p1, %r1, 0;\n  setp.ne.u32 %p2, %r1, 0;\n  and.pred %p3, %p1, %p2;\n" ++
    "  or.pred %p4, %p1, %p2;\n  selp.u32 %r2, 1, 0, %p3;\n  selp.u32 %r3, 2, 0, %p4;\n  add.u32 %r9, %r2, %r3;\n") v

theorem and_or_pred : summary (andOrPred 2) = some ([], true) ∧ summary (andOrPred 3) = some ([], false) := by
  constructor <;> native_decide

def notB32 (v : Nat) : String := prog "  mov.u32 %r1, 0xF0F0F0F0;\n  not.b32 %r9, %r1;\n" v

theorem not_b32 : summary (notB32 0x0F0F0F0F) = some ([], true) ∧ summary (notB32 0) = some ([], false) := by
  constructor <;> native_decide

def negS32 (v : Nat) : String := prog "  mov.u32 %r1, 5;\n  neg.s32 %r9, %r1;\n" v

theorem neg_s32 : summary (negS32 4294967291) = some ([], true) ∧ summary (negS32 5) = some ([], false) := by
  constructor <;> native_decide

/-- `neg.s16` of `a`, the result widened by `cvt.u32.u16` and stored. -/
def negS16 (a v : Nat) : String :=
  s!"name alu\nexpect allowed\nblock 1\nlocal .reg .b16 %rs<4>;\ndecl .global .u32 x;\nthread 0 0\n  mov.u16 %rs1, {a};\n" ++
    s!"  neg.s16 %rs2, %rs1;\n  cvt.u32.u16 %r9, %rs2;\n  st.global.u32 [x], %r9;\nfinal x = {v}\n"

def negS32Min (v : Nat) : String := prog "  mov.u32 %r1, 0x80000000;\n  neg.s32 %r9, %r1;\n" v

/-- D-NEG: `neg.s16` of −32768 is undefined, so every outcome is admitted (the 16-bit −32768 and, through any
consumer, the promoted +32768 ptxas 12.9 and 13.0–13.2 gave, T923, T958, T1478), where a 16-bit meaning admits −32768
alone; −32767 negates to 32767 in range, defined, and nothing else (not every negative input); `neg.s32` of −2^31
wraps, defined (the rule is the 16-bit data path's, not every minimum's). -/
theorem neg_s16 :
    mark (negS16 0x8000 0x1234) = some ("PASS", "bad [undefined], outcome admitted") ∧
      summary (negS16 0x8001 0x7FFF) = some ([], true) ∧ summary (negS16 0x8001 0x8001) = some ([], false) ∧
      summary (negS32Min 0x80000000) = some ([], true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

/-! ## `abs` on signed integers, `dp4a`, `dp2a` -/

def absS32 (a v : Nat) : String := prog s!"  mov.u32 %r1, {a};\n  abs.s32 %r9, %r1;\n" v

/-- `abs.s16` of `a`, the result widened by `cvt.u32.u16` and stored. -/
def absS16 (a v : Nat) : String :=
  s!"name alu\nexpect allowed\nblock 1\nlocal .reg .b16 %rs<4>;\ndecl .global .u32 x;\nthread 0 0\n  mov.u16 %rs1, {a};\n" ++
    s!"  abs.s16 %rs2, %rs1;\n  cvt.u32.u16 %r9, %rs2;\n  st.global.u32 [x], %r9;\nfinal x = {v}\n"

/-- `abs.s32` of −5 is 5, not −5; of −2^31 it is −2^31 (`0x80000000`, `|a|` cut to 32 bits, as the B300 gives, T1645),
not the saturated `0x7FFFFFFF` and not undefined; `abs.s16` of −32768 is undefined, as `neg.s16`'s (D-NEG), and of
−32767 it is 32767. -/
theorem abs_s32 :
    summary (absS32 0xFFFFFFFB 5) = some ([], true) ∧ summary (absS32 0xFFFFFFFB 0xFFFFFFFB) = some ([], false) ∧
      summary (absS32 0x80000000 0x80000000) = some ([], true) ∧
      summary (absS32 0x80000000 0x7FFFFFFF) = some ([], false) ∧
      mark (absS16 0x8000 0x1234) = some ("PASS", "bad [undefined], outcome admitted") ∧
      summary (absS16 0x8001 0x7FFF) = some ([], true) ∧ summary (absS16 0x8001 0x8001) = some ([], false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- `op d, a, b, c` on `.u32` operands moved in, `d` stored. -/
def dot (op : String) (a b c v : Nat) : String :=
  prog s!"  mov.u32 %r1, {a};\n  mov.u32 %r2, {b};\n  mov.u32 %r3, {c};\n  {op} %r9, %r1, %r2, %r3;\n" v

/-- `dp4a` (S:10740–10766): `a`'s bytes `1, 0x7F, 0xFF, 0x80` against `2` each, plus 10, are `1 + 127 − 1 − 128` signed,
`2·(−1) + 10 = 8`, and unsigned `2·511 + 10 = 1032`, each type pair taking its own; `.u32.s32` reads `a` unsigned and
`b` signed (all `0xFF`, −1 each: −511, `0xFFFFFE01`, not `.s32.u32`'s −255 from the swapped roles, `0xFFFFFF01`); the
sum wraps at 32 bits (`0x7FFFFFFF + 4` is `0x80000003`, not saturated). -/
theorem dp4a_types :
    summary (dot "dp4a.s32.s32" 0x80FF7F01 0x02020202 10 8) = some ([], true) ∧
      summary (dot "dp4a.s32.s32" 0x80FF7F01 0x02020202 10 1032) = some ([], false) ∧
      summary (dot "dp4a.u32.u32" 0x80FF7F01 0x02020202 10 1032) = some ([], true) ∧
      summary (dot "dp4a.u32.s32" 0x80FF7F01 0xFFFFFFFF 0 0xFFFFFE01) = some ([], true) ∧
      summary (dot "dp4a.u32.s32" 0x80FF7F01 0xFFFFFFFF 0 0xFFFFFF01) = some ([], false) ∧
      summary (dot "dp4a.s32.s32" 0x01010101 0x01010101 0x7FFFFFFF 0x80000003) = some ([], true) ∧
      summary (dot "dp4a.s32.s32" 0x01010101 0x01010101 0x7FFFFFFF 0x7FFFFFFF) = some ([], false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- `dp2a` (S:10788–10818): `a`'s halves `2` and `0xFFFF` against `b`'s bytes `1, 2` under `.lo` and `3, 4` under `.hi`:
signed `2·3 − 4 + 5 = 7` under `.hi`, not `.lo`'s `2·1 − 2 + 5 = 5`; unsigned `.lo`, `2 + 65535·2 + 5 = 131077`. -/
theorem dp2a_modes :
    summary (dot "dp2a.hi.s32.s32" 0xFFFF0002 0x04030201 5 7) = some ([], true) ∧
      summary (dot "dp2a.hi.s32.s32" 0xFFFF0002 0x04030201 5 5) = some ([], false) ∧
      summary (dot "dp2a.lo.s32.s32" 0xFFFF0002 0x04030201 5 5) = some ([], true) ∧
      summary (dot "dp2a.lo.u32.u32" 0xFFFF0002 0x04030201 5 131077) = some ([], true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

/-! ## `div`, `rem` (D-REM) -/

def divU32 (v : Nat) : String := prog "  mov.u32 %r1, 7;\n  div.u32 %r9, %r1, 2;\n" v

theorem div_u32 : summary (divU32 3) = some ([], true) ∧ summary (divU32 4) = some ([], false) := by
  constructor <;> native_decide

def divU32High (v : Nat) : String := prog "  mov.u32 %r1, 0xFFFFFFF9;\n  div.u32 %r9, %r1, 2;\n" v

theorem div_u32_high :
    summary (divU32High 2147483644) = some ([], true) ∧ summary (divU32High 4294967293) = some ([], false) := by
  constructor <;> native_decide

def divS32Exact (v : Nat) : String := prog "  mov.u32 %r1, -8;\n  div.s32 %r9, %r1, 2;\n" v

theorem div_s32_exact : summary (divS32Exact 4294967292) = some ([], true) ∧ summary (divS32Exact 2147483644) = some ([], false) := by
  constructor <;> native_decide

def divS32Neg (v : Nat) : String := prog "  mov.u32 %r1, -7;\n  div.s32 %r9, %r1, 2;\n" v

/-- `-7 / 2` rounded toward zero is -3 (D-REM). -/
theorem div_s32_neg : summary (divS32Neg 4294967293) = some ([], true) ∧ summary (divS32Neg 4294967292) = some ([], false) := by
  constructor <;> native_decide

def divS32NN (v : Nat) : String := prog "  mov.u32 %r1, -7;\n  div.s32 %r9, %r1, -2;\n" v

theorem div_s32_nn : summary (divS32NN 3) = some ([], true) ∧ summary (divS32NN 4) = some ([], false) := by
  constructor <;> native_decide

def divZero (v : Nat) : String := prog "  mov.u32 %r1, 0;\n  mov.u32 %r2, 7;\n  div.u32 %r9, %r2, %r1;\n" v

/-- A zero divisor's quotient is any 32-bit value (S:9909): the machines' all ones (T930) and 5 alike, and the program is
not undefined. The checker marks the value open where a run meets it (`Found.opened`, `Search.choices`): an admitted
outcome is a witness, decided (`mark`). -/
theorem div_zero :
    mark (divZero 0xFFFFFFFF) = some ("PASS", "no fault found, outcome admitted") ∧
      mark (divZero 5) = some ("PASS", "no fault found, outcome admitted") := by
  constructor <;> native_decide

def remZero (v : Nat) : String := prog "  mov.u32 %r1, 0;\n  mov.u32 %r2, 7;\n  rem.u32 %r9, %r2, %r1;\n" v

/-- A zero divisor's remainder is any 32-bit value (S:9950): all ones (T930) and the dividend alike. -/
theorem rem_zero :
    mark (remZero 0xFFFFFFFF) = some ("PASS", "no fault found, outcome admitted") ∧
      mark (remZero 7) = some ("PASS", "no fault found, outcome admitted") := by
  constructor <;> native_decide

def divRemZeroS32 (op : String) (v : Nat) : String :=
  prog s!"  mov.u32 %r1, 0;\n  mov.u32 %r2, 7;\n  {op}.s32 %r9, %r2, %r1;\n" v

/-- A signed zero divisor is open too: all ones admitted for `div.s32` and `rem.s32`, where a reading opening only
unsigned division would give Lean's `tdiv 7 0 = 0` and `tmod 7 0 = 7`. -/
theorem div_rem_zero_s32 :
    mark (divRemZeroS32 "div" 0xFFFFFFFF) = some ("PASS", "no fault found, outcome admitted") ∧
      mark (divRemZeroS32 "rem" 0xFFFFFFFF) = some ("PASS", "no fault found, outcome admitted") := by
  constructor <;> native_decide

def remU32 (v : Nat) : String := prog "  mov.u32 %r1, 7;\n  rem.u32 %r9, %r1, 3;\n" v

theorem rem_u32 : summary (remU32 1) = some ([], true) ∧ summary (remU32 2) = some ([], false) := by
  constructor <;> native_decide

def remS32Exact (v : Nat) : String := prog "  mov.u32 %r1, 6;\n  rem.s32 %r9, %r1, -3;\n" v

theorem rem_s32_exact : summary (remS32Exact 0) = some ([], true) ∧ summary (remS32Exact 3) = some ([], false) := by
  constructor <;> native_decide

def remS32NN (v : Nat) : String := prog "  mov.u32 %r1, -7;\n  rem.s32 %r9, %r1, -2;\n" v

theorem rem_s32_nn : summary (remS32NN 4294967295) = some ([], true) ∧ summary (remS32NN 1) = some ([], false) := by
  constructor <;> native_decide

def remS32Neg (v : Nat) : String := prog "  mov.u32 %r1, -7;\n  rem.s32 %r9, %r1, 2;\n" v

/-- `-7 % 2` is -1, the remainder of the quotient rounded toward zero (D-REM), not 1, rounding toward negative infinity
(S:9947–9948), and not undefined. -/
theorem rem_s32_neg : summary (remS32Neg 4294967295) = some ([], true) ∧ summary (remS32Neg 1) = some ([], false) := by
  constructor <;> native_decide

def remS32PosNeg (v : Nat) : String := prog "  mov.u32 %r1, 7;\n  rem.s32 %r9, %r1, -2;\n" v

/-- `7 % -2` is 1, of the dividend's sign (D-REM), not -1, rounding toward negative infinity. -/
theorem rem_s32_pos_neg :
    summary (remS32PosNeg 1) = some ([], true) ∧ summary (remS32PosNeg 4294967295) = some ([], false) := by
  constructor <;> native_decide

/-! ## `mad.wide`, bit fields, `lop3` -/

def madWideU32 (v : Nat) : String :=
  prog ("  mov.u32 %r1, 0xFFFFFFFF;\n  mov.u64 %rd1, 1;\n  mad.wide.u32 %rd2, %r1, %r1, %rd1;\n" ++
    "  shr.u64 %rd3, %rd2, 32;\n  cvt.u32.u64 %r9, %rd3;\n") v

theorem mad_wide_u32 : summary (madWideU32 0xFFFFFFFE) = some ([], true) ∧ summary (madWideU32 0) = some ([], false) := by
  constructor <;> native_decide

/-- `mad.hi` adds `c` to the product's high half (S:9640): `.u32` `0x80000000 · 4` has high half 2, so 7, not `.lo`'s
5; `.s32` `−2 · 2^30` has high half −1, so 2, not the unsigned 0x40000002. `mad.hi.sat.s32` clamps the exact sum to
the signed range (S:9654–9658): `0x3FFFFFFF + 0x7FFFFFFF` gives `0x7FFFFFFF`, not the wrapped `0xBFFFFFFE`;
`0xC0000000 + 0x80000000` gives `0x80000000`, not `0x40000000`; a sum in range, 2, is kept. -/
def madHi (mode : String) (a b c v : Nat) : String :=
  prog s!"  mov.u32 %r1, {a};\n  mov.u32 %r2, {b};\n  mov.u32 %r3, {c};\n  mad.{mode} %r9, %r1, %r2, %r3;\n" v

theorem mad_hi : summary (madHi "hi.u32" 0x80000000 4 5 7) = some ([], true) ∧
    summary (madHi "hi.u32" 0x80000000 4 5 5) = some ([], false) ∧
    summary (madHi "hi.s32" 0xFFFFFFFE 0x40000000 3 2) = some ([], true) ∧
    summary (madHi "hi.s32" 0xFFFFFFFE 0x40000000 3 0x40000002) = some ([], false) ∧
    summary (madHi "hi.sat.s32" 0x7FFFFFFF 0x7FFFFFFF 0x7FFFFFFF 0x7FFFFFFF) = some ([], true) ∧
    summary (madHi "hi.sat.s32" 0x7FFFFFFF 0x7FFFFFFF 0x7FFFFFFF 0xBFFFFFFE) = some ([], false) ∧
    summary (madHi "hi.sat.s32" 0x80000000 0x7FFFFFFF 0x80000000 0x80000000) = some ([], true) ∧
    summary (madHi "hi.sat.s32" 0x80000000 0x7FFFFFFF 0x80000000 0x40000000) = some ([], false) ∧
    summary (madHi "hi.sat.s32" 0xFFFFFFFE 0x40000000 3 2) = some ([], true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

def bfeU32 (v : Nat) : String := prog "  mov.u32 %r1, 0x12345678;\n  bfe.u32 %r9, %r1, 8, 8;\n" v

theorem bfe_u32 : summary (bfeU32 0x56) = some ([], true) ∧ summary (bfeU32 0x78) = some ([], false) := by
  constructor <;> native_decide

def bfeS32 (v : Nat) : String := prog "  mov.u32 %r1, 0x0000F000;\n  bfe.s32 %r9, %r1, 12, 4;\n" v

theorem bfe_s32 : summary (bfeS32 0xFFFFFFFF) = some ([], true) ∧ summary (bfeS32 0xF) = some ([], false) := by
  constructor <;> native_decide

def bfeS32PastMsb (v : Nat) : String := prog "  mov.u32 %r1, 0x80000000;\n  bfe.s32 %r9, %r1, 40, 4;\n" v

theorem bfe_s32_past_msb : summary (bfeS32PastMsb 0xFFFFFFFF) = some ([], true) ∧ summary (bfeS32PastMsb 0) = some ([], false) := by
  constructor <;> native_decide

def bfeS32Len0 (v : Nat) : String := prog "  mov.u32 %r1, 1;\n  bfe.s32 %r9, %r1, 0, 0;\n" v

theorem bfe_s32_len0 : summary (bfeS32Len0 0) = some ([], true) ∧ summary (bfeS32Len0 0xFFFFFFFF) = some ([], false) := by
  constructor <;> native_decide

def bfiB32 (v : Nat) : String := prog "  mov.u32 %r1, 0xAB;\n  mov.u32 %r2, 0x12345678;\n  bfi.b32 %r9, %r1, %r2, 8, 8;\n" v

theorem bfi_b32 : summary (bfiB32 0x1234AB78) = some ([], true) ∧ summary (bfiB32 0x123456AB) = some ([], false) := by
  constructor <;> native_decide

/-- A one-thread program whose bit-field result is the 64-bit word `%rd9`. -/
private def prog64 (body : String) (v : Nat) : String :=
  s!"name alu64\nexpect allowed\ndecl .global .u64 x;\nthread 0 0\n{body}  st.global.u64 [x], %rd9;\nfinal x:8 = {v}\n"

/-- D-FL admits each measured result and another word in the same program (T1478). -/
theorem bitfield64_open :
    let u := "  mov.u64 %rd1, 0xffff;\n  bfe.u64 %rd9, %rd1, 0, 256;\n"
    let s := "  mov.u64 %rd1, 0xfffffffffffffffe;\n  bfe.s64 %rd9, %rd1, 256, 8;\n"
    let i := "  mov.u64 %rd1, 0xffffffff;\n  mov.u64 %rd2, 0x100;\n  bfi.b64 %rd9, %rd1, %rd2, 256, 1;\n"
    let admitted := some ("PASS", "no fault found, outcome admitted")
    mark (prog64 u 0xffff) = admitted ∧ mark (prog64 u 1) = admitted ∧
    mark (prog64 s 0xffffffffffffffff) = admitted ∧ mark (prog64 s 1) = admitted ∧
    mark (prog64 i 0x100) = admitted ∧ mark (prog64 i 2) = admitted := by
  native_decide

/-- The last in-range operands still give their exact results (S:10518–10538, S:10574–10587). -/
theorem bitfield64_in_range :
    let u := "  mov.u64 %rd1, 1;\n  bfe.u64 %rd9, %rd1, 0, 255;\n"
    let s := "  mov.u64 %rd1, 0x8000000000000000;\n  bfe.s64 %rd9, %rd1, 255, 1;\n"
    let i := "  mov.u64 %rd1, 1;\n  bfi.b64 %rd9, %rd1, 0, 255, 1;\n"
    summary (prog64 u 1) = some ([], true) ∧ summary (prog64 u 0) = some ([], false) ∧
    summary (prog64 s 0xffffffffffffffff) = some ([], true) ∧ summary (prog64 s 0) = some ([], false) ∧
    summary (prog64 i 0) = some ([], true) ∧ summary (prog64 i 1) = some ([], false) := by
  native_decide

/-- The 32-bit forms still take the low byte of the operands (T1110, S:10527–10528, S:10581–10582). -/
theorem bitfield32_mask :
    let u := "  mov.u32 %r1, 1;\n  mov.u32 %r2, 256;\n  bfe.u32 %r9, %r1, 0, %r2;\n"
    let s := "  mov.u32 %r1, 0x80;\n  mov.u32 %r2, 256;\n  bfe.s32 %r9, %r1, %r2, 8;\n"
    let i := "  mov.u32 %r1, 1;\n  mov.u32 %r2, 256;\n  bfi.b32 %r9, %r1, 0, %r2, 1;\n"
    summary (prog u 0) = some ([], true) ∧ summary (prog u 1) = some ([], false) ∧
    summary (prog s 0xffffff80) = some ([], true) ∧ summary (prog s 0) = some ([], false) ∧
    summary (prog i 1) = some ([], true) ∧ summary (prog i 0) = some ([], false) := by
  native_decide

theorem bfe64_outside_range (sg : Bool) (x pos len out : Nat)
    (outside : 256 ≤ bits pos 0 32 ∨ 256 ≤ bits len 0 32) (fits : out < 2 ^ 64) :
    (AluOp.bfe 64 sg).gives [x, pos, len] out = true := by
  simpa [AluOp.gives, AluOp.unspec, outside] using fits

theorem bfi64_outside_range (x y pos len out : Nat)
    (outside : 256 ≤ bits pos 0 32 ∨ 256 ≤ bits len 0 32) (fits : out < 2 ^ 64) :
    (AluOp.bfi 64).gives [x, y, pos, len] out = true := by
  simpa [AluOp.gives, AluOp.unspec, outside] using fits

theorem bfe64_result_width :
    (AluOp.bfe 64 false).gives [0xffff, 0, 256] (2 ^ 64) = false := by native_decide

def brevB32 (v : Nat) : String := prog "  mov.u32 %r1, 1;\n  brev.b32 %r9, %r1;\n" v

theorem brev_b32 : summary (brevB32 0x80000000) = some ([], true) ∧ summary (brevB32 1) = some ([], false) := by
  constructor <;> native_decide

/-- `popc` counts the one bits of the type's width (S:10251–10289): 9 in `0xF0F00001`, not its 23 zeros; a `.b64`
source's high word counts (2 in `0x8000000000000001`, not the low word's 1). -/
def popcB32 (v : Nat) : String := prog "  mov.u32 %r1, 0xF0F00001;\n  popc.b32 %r9, %r1;\n" v

theorem popc_b32 : summary (popcB32 9) = some ([], true) ∧ summary (popcB32 23) = some ([], false) := by
  constructor <;> native_decide

def popcB64 (v : Nat) : String := prog "  mov.u64 %rd1, 0x8000000000000001;\n  popc.b64 %r9, %rd1;\n" v

theorem popc_b64 : summary (popcB64 2) = some ([], true) ∧ summary (popcB64 1) = some ([], false) := by
  constructor <;> native_decide

/-- `clz` counts the zeros above the most significant one bit (S:10291–10332): 15 in `0x00010000` (not `bfind`'s
16), the whole width for 0 (32, not `bfind`'s `0xFFFFFFFF`), and at 64 bits 63 for 1 (not the 32-bit reading's 31). -/
def clzB32 (x v : Nat) : String := prog s!"  mov.u32 %r1, {x};\n  clz.b32 %r9, %r1;\n" v

theorem clz_b32 : summary (clzB32 0x00010000 15) = some ([], true) ∧ summary (clzB32 0x00010000 16) = some ([], false) ∧
    summary (clzB32 0 32) = some ([], true) ∧ summary (clzB32 0 0xFFFFFFFF) = some ([], false) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

def clzB64 (v : Nat) : String := prog "  mov.u64 %rd1, 1;\n  clz.b64 %r9, %rd1;\n" v

/-- PTX's search (S:10416–10430) from `pos` by steps of `inc`, `fuel` steps at most. -/
def fnsLoop (mask : Nat) (inc : Int) : (fuel : Nat) → (pos : Int) → (count : Nat) → Nat
  | 0, _, _ => 2 ^ 32 - 1
  | fuel + 1, pos, count =>
    if ¬(0 ≤ pos ∧ pos < 32) then 2 ^ 32 - 1
    else if mask.testBit pos.toNat then if count = 0 then pos.toNat else fnsLoop mask inc fuel (pos + inc) (count - 1)
    else fnsLoop mask inc fuel (pos + inc) count

/-- `fns`'s one value is the semantics block's: the search's, or for offset 0 the base where its bit is set
(S:10411–10414), from every base, by offsets past the mask's width both ways, on masks of several densities. -/
theorem fns_is_the_block : [0, 1, 0x80000000, 0xaaaaaaaa, 0xffffffff, 0x00f0c011].all (fun m => (List.range 32).all fun b =>
    (List.range 71).all fun j => let n : Int := j - 35
      let xs := [m, b, ofInt 32 n]
      (AluOp.fns.unspec xs).isNone && AluOp.fns.apply xs == if n = 0 then (if m.testBit b then b else 2 ^ 32 - 1) else
        fnsLoop m (if 0 < n then 1 else -1) 33 b (n.natAbs - 1)) = true := by native_decide

/-- A base outside 0..31, past 31 or negative, is undefined (S:10397, S:10406): `fns` has no value there. -/
theorem fns_base_undefined (m n v : Nat) :
    AluOp.fns.gives [m, 32, n] v = false ∧ AluOp.fns.gives [m, ofInt 32 (-1), n] v = false := ⟨rfl, rfl⟩

/-- At offset −2^31 PTX's block finds no bit and the B300 gives 0 (T1781): any 32-bit value is allowed (D-FL), and at the
offsets beside it only the block's. -/
theorem fns_least_offset : [0, 2 ^ 32 - 1].all (AluOp.fns.gives [1, 0, ofInt 32 (-2 ^ 31)]) = true ∧
    AluOp.fns.gives [1, 0, ofInt 32 (-2 ^ 31)] (2 ^ 32) = false ∧
    AluOp.fns.gives [1, 0, ofInt 32 (-2 ^ 31 + 1)] 0 = false ∧ AluOp.fns.gives [1, 0, ofInt 32 (2 ^ 31 - 1)] 0 = false := by
  native_decide

/-- A bit operation of type `ty` on `0x10` (`.b32`, `.b64` for `popc`, `clz`, `brev`, S:10259, S:10299, S:10459;
`.u32`, `.u64`, `.s32`, `.s64` for `bfind`, S:10344–10345). -/
def bitTy (op : String) (v : Nat) : String := prog s!"  {op} %r9, 16;\n" v

/-- Whether `bitTy op` is not read (the runner's NOTCOV: no form takes the type). -/
def illFormed (op : String) : Bool :=
  match verdictOf (bitTy op 0) with
  | .error e => e.startsWith "not covered"
  | .ok _ => false

theorem bit_types : illFormed "clz.b16" ∧ illFormed "popc.u32" ∧ illFormed "bfind.b32" ∧
    summary (bitTy "clz.b32" 27) = some ([], true) ∧ summary (bitTy "bfind.u32" 4) = some ([], true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

theorem clz_b64 : summary (clzB64 63) = some ([], true) ∧ summary (clzB64 31) = some ([], false) := by
  constructor <;> native_decide

/-- `shf` shifts the 64 bits `b:a` (S:16606–16631): `.l.wrap` by 36 is by 4 (`0x00000012:0x34000000` gives
`0x00000123`, not the 32-bit `shl`'s `0x00000120`, nor 0 for a shift past 32); `.l.clamp` by 36 is by 32 (`d = a`);
`.r.wrap` by 8 gives the low word (`0x56780000` from `0x00000056:0x78000000`, the high word's byte entering).
`.l.wrap` by 32 is by 0 (`d = b`), `.l.clamp` by 32 gives `a`; `.r.clamp` by 40 is by 32 (`d = b`), not 0 as `shr` past
the width would give, nor by 8 as `.wrap`. -/
def shfL (mode : String) (c v : Nat) : String :=
  prog s!"  mov.u32 %r1, 0x34000000;\n  mov.u32 %r2, 0x00000012;\n  mov.u32 %r3, {c};\n  shf.l.{mode}.b32 %r9, %r1, %r2, %r3;\n" v

theorem shf_l_wrap : summary (shfL "wrap" 36 0x00000123) = some ([], true) ∧
    summary (shfL "wrap" 36 0x00000120) = some ([], false) ∧ summary (shfL "wrap" 36 0) = some ([], false) ∧
    summary (shfL "wrap" 32 0x00000012) = some ([], true) ∧ summary (shfL "wrap" 32 0x34000000) = some ([], false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- `.l.wrap` by 0 gives `b` whole, its bit 31 included (`0x80000012`, not `0x00000012`). -/
def shfB31 (v : Nat) : String :=
  prog s!"  mov.u32 %r1, 0x34000000;\n  mov.u32 %r2, 0x80000012;\n  shf.l.wrap.b32 %r9, %r1, %r2, 0;\n" v

theorem shf_l_bit31 : summary (shfB31 0x80000012) = some ([], true) ∧ summary (shfB31 0x00000012) = some ([], false) := by
  constructor <;> native_decide

theorem shf_l_clamp : summary (shfL "clamp" 36 0x34000000) = some ([], true) ∧
    summary (shfL "clamp" 36 0x00000123) = some ([], false) ∧ summary (shfL "clamp" 32 0x34000000) = some ([], true) := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

def shfR (mode : String) (c v : Nat) : String :=
  prog s!"  mov.u32 %r1, 0x78000000;\n  mov.u32 %r2, 0x00000056;\n  shf.r.{mode}.b32 %r9, %r1, %r2, {c};\n" v

theorem shf_r_wrap : summary (shfR "wrap" 8 0x56780000) = some ([], true) ∧
    summary (shfR "wrap" 8 0x00780000) = some ([], false) := by
  constructor <;> native_decide

theorem shf_r_clamp : summary (shfR "clamp" 40 0x56) = some ([], true) ∧ summary (shfR "clamp" 40 0) = some ([], false) ∧
    summary (shfR "clamp" 40 0x56780000) = some ([], false) := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

/-- `bmsk` gives the mask of `b` bits from bit `a` (S:10660–10731). `.wrap` of `(1, 2)` is `0x6`, PTX's example (S:10729),
not `0x3` from bit 0; of `(4, 30)` every bit from 4 (`0xfffffff0`), the end past bit 31 cut there, not wrapped round to
bits 0 and 1 (`0xfffffff3`); of `(36, 2)` the position mod 32 (`0x30`); of `(3, 32)` 0, the width mod 32. `.clamp` of
`(36, 2)` is 0, no position past 31, not `0x30`; of `(3, 32)` every bit from 3 (`0xfffffff8`), not 0; of `(3, 0)` 0,
not every bit from 3. -/
def bmskOf (mode : String) (a b v : Nat) : String :=
  prog s!"  mov.u32 %r1, {a};\n  mov.u32 %r2, {b};\n  bmsk.{mode}.b32 %r9, %r1, %r2;\n" v

theorem bmsk_wrap :
    summary (bmskOf "wrap" 1 2 0x6) = some ([], true) ∧ summary (bmskOf "wrap" 1 2 0x3) = some ([], false) ∧
    summary (bmskOf "wrap" 4 30 0xFFFFFFF0) = some ([], true) ∧
    summary (bmskOf "wrap" 4 30 0xFFFFFFF3) = some ([], false) ∧
    summary (bmskOf "wrap" 36 2 0x30) = some ([], true) ∧ summary (bmskOf "wrap" 36 2 0) = some ([], false) ∧
    summary (bmskOf "wrap" 3 32 0) = some ([], true) ∧ summary (bmskOf "wrap" 3 32 0xFFFFFFF8) = some ([], false) := by
  native_decide

theorem bmsk_clamp :
    summary (bmskOf "clamp" 36 2 0) = some ([], true) ∧ summary (bmskOf "clamp" 36 2 0x30) = some ([], false) ∧
    summary (bmskOf "clamp" 3 32 0xFFFFFFF8) = some ([], true) ∧ summary (bmskOf "clamp" 3 32 0) = some ([], false) ∧
    summary (bmskOf "clamp" 3 0 0) = some ([], true) ∧ summary (bmskOf "clamp" 3 0 0xFFFFFFF8) = some ([], false) ∧
    summary (bmskOf "clamp" 1 2 0x6) = some ([], true) := by
  native_decide

/-! `shf` and `bmsk` are no operation of the model's: the front end reads them as `bfi`, a shift and `bfe` (`Front.shf`)
and as `bfi` (`Front.bmsk`), after the amounts `Front.amount` computes. Their results are PTX's for every operand
(`shf_lowered`, `bmsk_lowered`, against the text's semantics, S:16627–16632, S:10686–10711). -/

theorem ofBits_succ (w : Nat) (f : Nat → Bool) : ofBits (w + 1) f = ofBits w f + if f w then 2 ^ w else 0 := by
  simp only [ofBits, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  split <;> simp

theorem ofBits_lt (w : Nat) (f : Nat → Bool) : ofBits w f < 2 ^ w := by
  induction w with
  | zero => simp [ofBits]
  | succ w ih => rw [ofBits_succ, Nat.pow_succ]; split <;> omega

theorem testBit_ofBits (w : Nat) (f : Nat → Bool) (i : Nat) : (ofBits w f).testBit i = (decide (i < w) && f i) := by
  induction w with
  | zero => simp [ofBits]
  | succ w ih =>
    have hlt := ofBits_lt w f
    rw [ofBits_succ]
    rcases Nat.lt_trichotomy i w with h | rfl | h
    · have h' : i < w + 1 := by omega
      split
      · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt h, ih]; simp [h, h']
      · rw [Nat.add_zero, ih]; simp [h, h']
    · split <;> rename_i hf
      · rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]; simp [hf]
      · rw [Nat.add_zero, Nat.testBit_lt_two_pow hlt]; simp [hf]
    · have hp : 2 ^ (w + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h
      have hw : ofBits w f + (if f w then 2 ^ w else 0) < 2 ^ i := by
        rw [Nat.pow_succ] at hp; split <;> omega
      rw [Nat.testBit_lt_two_pow hw]; simp [show ¬i < w + 1 by omega]

/-- The amount `Front.amount` computes for `shf` and `bmsk`. -/
def amountOf (cl : Bool) (c : Nat) : Nat :=
  AluOp.apply (if cl then .min 32 false else .and 32) [c, if cl then 32 else 31]

theorem amountOf_eq (cl : Bool) (c : Nat) : amountOf cl c = if cl then min (c % 2 ^ 32) 32 else c % 32 := by
  cases cl
  · simp only [amountOf, AluOp.apply, Bool.false_eq_true, ite_false]
    rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  · simp only [amountOf, AluOp.apply, Cmp.on, Cmp.test, Bool.false_eq_true, ite_true, ite_false]
    split <;> simp_all <;> omega

theorem amountOf_le (cl : Bool) (c : Nat) : amountOf cl c ≤ 32 := by
  rw [amountOf_eq]; split <;> omega

/-- `bfi` builds the 64 bits `b:a`. -/
theorem bfi_cat (a b : Nat) : AluOp.apply (.bfi 64) [b, a, 32, 32] = cat 32 b a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [AluOp.apply, testBit_ofBits, cat, Nat.reduceMod, Nat.reduceAdd]
  rw [Nat.add_comm (a % 2 ^ 32), Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  have hm : ∀ x j, (x % 4294967296).testBit j = (decide (j < 32) && x.testBit j) := fun x j => Nat.testBit_mod_two_pow x 32 j
  by_cases h1 : i < 32
  · simp [hm, h1, show i < 64 by omega, show ¬32 ≤ i by omega]
  · by_cases h2 : i < 64
    · simp [hm, h1, h2, show 32 ≤ i by omega, show i - 32 < 32 by omega]
    · simp [hm, h1, h2, show ¬i - 32 < 32 by omega]

/-- `bfe.u64` of 32 bits from `p ≤ 32`. -/
theorem bfe_32 (y p : Nat) (hp : p ≤ 32) : AluOp.apply (.bfe 64 false) [y, p, 32] = y / 2 ^ p % 2 ^ 32 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [AluOp.apply, testBit_ofBits, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    Nat.mod_eq_of_lt (show p < 256 by omega), Bool.false_and]
  by_cases h : i < 32
  · simp [h, show i < 64 by omega, show p + i < 64 by omega, Nat.add_comm]
  · simp [h]

/-- `shf` (S:16617–16624): the 64 bits `b:a` shifted by `n`, the low 32 bits of a right shift, the high 32 of a left one. -/
theorem shf_lowered (r cl : Bool) (a b c : Nat) :
    AluOp.apply (.bfe 64 false) [AluOp.apply (if r then .shr 64 false else .shl 64)
      [AluOp.apply (.bfi 64) [b, a, 32, 32], amountOf cl c], if r then 0 else 32, 32] =
    (if r then cat 32 b a / 2 ^ amountOf cl c else cat 32 b a * 2 ^ amountOf cl c / 2 ^ 32) % 2 ^ 32 := by
  have hn := amountOf_le cl c
  have hx : cat 32 b a < 2 ^ 64 := by
    unfold cat; have := Nat.mod_lt a (Nat.two_pow_pos 32); have := Nat.mod_lt b (Nat.two_pow_pos 32); omega
  have hm : Nat.min (amountOf cl c % 2 ^ 32) 64 = amountOf cl c := by
    show min _ _ = _; rw [Nat.mod_eq_of_lt (by omega : amountOf cl c < 2 ^ 32)]; omega
  rw [bfi_cat]
  cases r
  · simp only [Bool.false_eq_true, ite_false]
    rw [bfe_32 _ _ (le_refl _)]
    simp only [AluOp.apply, hm, Nat.shiftLeft_eq]
    rw [show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 from rfl, Nat.mod_mul_right_div_self, Nat.mod_mod]
  · simp only [ite_true]
    rw [bfe_32 _ _ (Nat.zero_le _)]
    simp only [AluOp.apply, hm, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hx, Bool.false_eq_true, ite_false,
      pow_zero, Nat.div_one]

/-- `bmsk` (S:10686–10711): the bits from `a1 = a mod 32` up to `a1 + b mod 32`, none past bit 31; with `.clamp`, none
for `a ≥ 32` and every bit from `a1` for `b ≥ 32`. -/
theorem bmsk_lowered (cl : Bool) (a b : Nat) :
    AluOp.apply (.bfi 32) [2 ^ 32 - 1, 0, amountOf cl a, amountOf cl b] =
      ofBits 32 fun i => (if cl ∧ 32 ≤ a % 2 ^ 32 then 32 else a % 32) ≤ i ∧
        i < if 32 ≤ a % 32 + b % 32 ∨ cl ∧ 32 ≤ b % 2 ^ 32 then 32 else a % 32 + b % 32 := by
  have hT : ∀ j < 32, (2 ^ 32 - 1 : Nat).testBit j = true := fun j hj => by
    rw [Nat.testBit_two_pow_sub_one]; simpa using hj
  generalize (2 ^ 32 - 1 : Nat) = T at *
  have ea := amountOf_eq cl a
  have eb := amountOf_eq cl b
  have hp := amountOf_le cl a
  have hq := amountOf_le cl b
  generalize amountOf cl a = p at *
  generalize amountOf cl b = q at *
  apply Nat.eq_of_testBit_eq; intro i
  simp only [AluOp.apply, testBit_ofBits, Nat.zero_testBit, Nat.mod_eq_of_lt (show p < 256 by omega),
    Nat.mod_eq_of_lt (show q < 256 by omega)]
  by_cases hi : i < 32
  · rw [hT (i - p) (by omega)]
    simp only [hi, decide_true, Bool.true_and]
    cases cl <;> simp only [Bool.false_eq_true, ite_false, ite_true, false_and, or_false, true_and] at * <;>
      split_ifs <;> simp <;> omega
  · simp [hi]

/-- `prmt`'s generic form picks four of `b:a`'s bytes (S:17407–17440): selector `0x7531` gives bytes 1, 3, 5, 7 low
to high (`a = 0x44332211`, `b = 0x88776655`: `0x88664422`, not the reverse reading's `0x22446688`), and selector
`0x00FB` replicates byte 3's sign (`0x44`, so `0x00`) into byte 0 and byte 7's (`0x88`, so `0xFF`) into byte 1, where a
copy would give `0x44` and `0x88` (`0x1111FF00`, not `0x11118844`). -/
def prmtG (sel v : Nat) : String :=
  prog s!"  mov.u32 %r1, 0x44332211;\n  mov.u32 %r2, 0x88776655;\n  prmt.b32 %r9, %r1, %r2, {sel};\n" v

theorem prmt_generic : summary (prmtG 0x7531 0x88664422) = some ([], true) ∧
    summary (prmtG 0x7531 0x22446688) = some ([], false) ∧
    summary (prmtG 0x00FB 0x1111FF00) = some ([], true) ∧ summary (prmtG 0x00FB 0x11118844) = some ([], false) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

/-- `prmt`'s modes take `c`'s two low bits `k` and the row `k` of the mode's table (S:17462–17463, S:17487–17735; `a =
0x33221100`, `b = 0x77665544`, so byte `i` is `0x11·i`): `.f4e` at `c = 0xFFFFFFF5` (`k = 1`) gives bytes 1–4,
`0x44332211`, not the generic form's reading of `c`'s nibbles as selectors (`0x00000055`); each mode's row as its
table gives it, `.b4e` at 1 and 3, `.rc8` at 2, `.ecl` at 1, `.ecr` at 2 and `.rc16` at 1 and 2. -/
def prmtM (m : String) (c v : Nat) : String :=
  prog s!"  mov.u32 %r1, 0x33221100;\n  mov.u32 %r2, 0x77665544;\n  prmt.b32.{m} %r9, %r1, %r2, {c};\n" v

theorem prmt_modes : summary (prmtM "f4e" 0xFFFFFFF5 0x44332211) = some ([], true) ∧
    summary (prmtM "f4e" 0xFFFFFFF5 0x00000055) = some ([], false) ∧ summary (prmtM "f4e" 3 0x66554433) = some ([], true) ∧
    summary (prmtM "b4e" 1 0x66770011) = some ([], true) ∧ summary (prmtM "b4e" 3 0x00112233) = some ([], true) ∧
    summary (prmtM "rc8" 2 0x22222222) = some ([], true) ∧ summary (prmtM "ecl" 1 0x33221111) = some ([], true) ∧
    summary (prmtM "ecr" 2 0x22221100) = some ([], true) ∧ summary (prmtM "rc16" 1 0x33223322) = some ([], true) ∧
    summary (prmtM "rc16" 2 0x11001100) = some ([], true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

def bfindU32 (v : Nat) : String := prog "  mov.u32 %r1, 0x00010000;\n  bfind.u32 %r9, %r1;\n" v

theorem bfind_u32 : summary (bfindU32 16) = some ([], true) ∧ summary (bfindU32 15) = some ([], false) := by
  constructor <;> native_decide

def bfindShiftamt (v : Nat) : String := prog "  mov.u32 %r1, 0x00010000;\n  bfind.shiftamt.u32 %r9, %r1;\n" v

theorem bfind_shiftamt : summary (bfindShiftamt 15) = some ([], true) ∧ summary (bfindShiftamt 16) = some ([], false) := by
  constructor <;> native_decide

def bfindZero (v : Nat) : String := prog "  mov.u32 %r1, 0;\n  bfind.u32 %r9, %r1;\n" v

theorem bfind_zero : summary (bfindZero 0xFFFFFFFF) = some ([], true) ∧ summary (bfindZero 0) = some ([], false) := by
  constructor <;> native_decide

def bfindShiftamtZero (v : Nat) : String := prog "  mov.u32 %r1, 0;\n  bfind.shiftamt.u32 %r9, %r1;\n" v

theorem bfind_shiftamt_zero :
    summary (bfindShiftamtZero 0xFFFFFFFF) = some ([], true) ∧ summary (bfindShiftamtZero 32) = some ([], false) := by
  constructor <;> native_decide

def bfindS32Neg (v : Nat) : String := prog "  mov.u32 %r1, 0xFFFF0000;\n  bfind.s32 %r9, %r1;\n" v

theorem bfind_s32_neg : summary (bfindS32Neg 15) = some ([], true) ∧ summary (bfindS32Neg 31) = some ([], false) := by
  constructor <;> native_decide

def lop3Table (v : Nat) : String :=
  prog "  mov.u32 %r1, 0xF0;\n  mov.u32 %r2, 0xCC;\n  mov.u32 %r3, 0xAA;\n  lop3.b32 %r9, %r1, %r2, %r3, 0xF0;\n" v

theorem lop3_table : summary (lop3Table 0xF0) = some ([], true) ∧ summary (lop3Table 0xAA) = some ([], false) := by
  constructor <;> native_decide

/-- `lop3.BoolOp`'s predicate is `(d != 0) BoolOp q` (S:16380): `a & b & c` (`0x80`) of `1, 1, 1` is 1, so `.or` with
a false `q` gives true and `.and` with a true one true; of `1, 1, 0` it is 0, so `.and` gives false even with `q`
true; the sink `_` takes `d` (S:16382–16383). `%r9` is the predicate, 1 or 0, plus twice `d`. -/
def lop3P (op c q v : Nat) : String :=
  prog (s!"  mov.u32 %r1, 1;\n  mov.u32 %r3, {c};\n  setp.eq.u32 %p1, %r1, {q};\n" ++
    s!"  lop3.{if op == 0 then "or" else "and"}.b32 %r4|%p2, %r1, %r1, %r3, 0x80, %p1;\n  lop3.and.b32 _|%p3, %r1, %r1, %r3, 0x80, %p1;\n" ++
    "  selp.u32 %r5, 1, 0, %p2;\n  shl.b32 %r6, %r4, 1;\n  add.u32 %r9, %r5, %r6;\n") v

/-- `!q`, which ptxas 13.3 takes, is `q`'s complement: with `d` 1, `.and` gives `!q`, 1 where `q` is false. -/
def lop3N (q v : Nat) : String :=
  prog (s!"  mov.u32 %r1, 1;\n  setp.eq.u32 %p1, %r1, {q};\n  lop3.and.b32 %r4|%p2, %r1, %r1, %r1, 0x80, !%p1;\n" ++
    "  selp.u32 %r9, 1, 0, %p2;\n") v

theorem lop3_neg : summary (lop3N 0 1) = some ([], true) ∧ summary (lop3N 0 0) = some ([], false) ∧
    summary (lop3N 1 0) = some ([], true) ∧ summary (lop3N 1 1) = some ([], false) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

theorem lop3_pred : summary (lop3P 0 1 0 3) = some ([], true) ∧ summary (lop3P 0 1 0 2) = some ([], false) ∧
    summary (lop3P 1 1 1 3) = some ([], true) ∧ summary (lop3P 1 0 1 0) = some ([], true) ∧
    summary (lop3P 1 0 1 1) = some ([], false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- `setp`'s combining forms and second destination follow `t = (a CmpOp b) ? 1 : 0; p = BoolOp(t, c); q =
BoolOp(!t, c)` (S:15729–15731); `%r9` is `p + 2q`, with `%p1` true, `%p2` false and `3 < 5`. `!c` negates `c`
(`setp_neg`: 1, not 0); `q` is `BoolOp(!t, c)`, not `!p` (`setp_q`: 0, not 2); `c` is read before `p` is written, so a
`p` naming `c` leaves `q` the old `c`'s (`setp_alias`: 2, not 0); without `.BoolOp`, `q` is `!t`, true when an
operand is NaN, not the reversed comparison (`setp_nan`: 2, not 0). `set`'s combined result is `1.0` or all ones
(S:15630–15635): `.xor` of a true comparison with a true `c` is 0 (`set_xor`), `.or` of a false one with a true `c`
`1.0f` (`set_or`). -/
def setpC (line : String) (v : Nat) : String :=
  prog (s!"  mov.u32 %r1, 3;\n  mov.u32 %r2, 5;\n  setp.eq.u32 %p1, %r1, 3;\n  setp.ne.u32 %p2, %r1, 3;\n{line}" ++
    "  selp.u32 %r4, 1, 0, %p3;\n  selp.u32 %r5, 2, 0, %p4;\n  add.u32 %r9, %r4, %r5;\n") v

theorem setp_neg : summary (setpC "  setp.lt.and.s32 %p3|%p4, %r1, %r2, !%p2;\n" 1) = some ([], true) ∧
    summary (setpC "  setp.lt.and.s32 %p3|%p4, %r1, %r2, !%p2;\n" 0) = some ([], false) := by
  constructor <;> native_decide

theorem setp_q : summary (setpC "  setp.lt.and.s32 %p3|%p4, %r1, %r2, %p2;\n" 0) = some ([], true) ∧
    summary (setpC "  setp.lt.and.s32 %p3|%p4, %r1, %r2, %p2;\n" 2) = some ([], false) := by
  constructor <;> native_decide

theorem setp_alias :
    summary (setpC "  setp.eq.u32 %p3, %r1, 3;\n  setp.lt.and.s32 %p3|%p4, %r2, %r1, %p3;\n" 2) = some ([], true) ∧
    summary (setpC "  setp.eq.u32 %p3, %r1, 3;\n  setp.lt.and.s32 %p3|%p4, %r2, %r1, %p3;\n" 0) = some ([], false) := by
  constructor <;> native_decide

/-- `set` and `setp` on a packed type compare each half alone, the low halves first (S:15895–16133): `%r1` holds
`1.0` high and `2.0` low and `%r2` `2.0` high and `1.0` low. `set.lt.u32.bf16x2` gives `0xffff` high and 0 low
(`0xffff0000`, the semantics block's `0xffff` per half, S:15975–15977, as on the B300, T1660; not the prose's
`0xffffffff` for a true `.u32`, S:15943); `set.lt.bf16x2.bf16x2` `1.0` high (`0x3f800000`, not all ones);
`setp.lt.bf16x2 %p3|%p4` `p` false from the low halves and `q` true from the high (`%r9 = p + 2q` is 2, not 1,
S:16080–16092); `.f16x2` alike (`%r6`, `%r7`). With both halves less (`1.0` against `2.0` in each), `p` and `q` are
both true (3, not the scalar `q = !p`'s 1); `.and` with `!c`, `c` true, makes both false (0, not 3 with `c` taken
unnegated). -/
def setX2 (line : String) (v : Nat) : String :=
  prog (s!"  mov.u32 %r1, 0x3F804000;\n  mov.u32 %r2, 0x40003F80;\n  mov.u32 %r6, 0x3C004000;\n" ++
    s!"  mov.u32 %r7, 0x40003C00;\n{line}") v

/-- `%r3` `1.0` in both halves, `%r8` `2.0` in both. -/
def both : String := "  mov.u32 %r3, 0x3F803F80;\n  mov.u32 %r8, 0x40004000;\n"

/-- `setp…x2 %p3|%p4, a, b`, then `%r9 = p + 2q`. -/
def setpX2 (line : String) : String :=
  line ++ "  selp.u32 %r4, 1, 0, %p3;\n  selp.u32 %r5, 2, 0, %p4;\n  add.u32 %r9, %r4, %r5;\n"

theorem set_x2 :
    summary (setX2 "  set.lt.u32.bf16x2 %r9, %r1, %r2;\n" 0xFFFF0000) = some ([], true) ∧
    summary (setX2 "  set.lt.u32.bf16x2 %r9, %r1, %r2;\n" 0xFFFFFFFF) = some ([], false) ∧
    summary (setX2 "  set.lt.bf16x2.bf16x2 %r9, %r1, %r2;\n" 0x3F800000) = some ([], true) ∧
    summary (setX2 "  set.lt.bf16x2.bf16x2 %r9, %r1, %r2;\n" 0xFFFF0000) = some ([], false) ∧
    summary (setX2 "  set.lt.f16x2.f16x2 %r9, %r6, %r7;\n" 0x3C000000) = some ([], true) ∧
    summary (setX2 (setpX2 "  setp.lt.bf16x2 %p3|%p4, %r1, %r2;\n") 2) = some ([], true) ∧
    summary (setX2 (setpX2 "  setp.lt.bf16x2 %p3|%p4, %r1, %r2;\n") 1) = some ([], false) ∧
    summary (setX2 (setpX2 "  setp.lt.f16x2 %p3|%p4, %r6, %r7;\n") 2) = some ([], true) ∧
    summary (setX2 (setpX2 (both ++ "  setp.lt.bf16x2 %p3|%p4, %r3, %r8;\n")) 3) = some ([], true) ∧
    summary (setX2 (setpX2 (both ++ "  setp.lt.bf16x2 %p3|%p4, %r3, %r8;\n")) 1) = some ([], false) ∧
    summary (setX2 (setpX2 (both ++ "  setp.ne.u32 %p1, %r1, 0;\n  setp.lt.and.bf16x2 %p3|%p4, %r3, %r8, !%p1;\n")) 0) =
      some ([], true) ∧
    summary (setX2 (setpX2 (both ++ "  setp.ne.u32 %p1, %r1, 0;\n  setp.lt.and.bf16x2 %p3|%p4, %r3, %r8, !%p1;\n")) 3) =
      some ([], false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- The guard is read once (S:7741–7745): `@%p1 setp.gt.s32 %p1|%p2, 3, 5` writes `%p1` false and `%p2` true, 2, not
`%p2` left false by a guard re-read after `p`'s write. -/
theorem setp_guard :
    summary (setpC "  setp.eq.u32 %p3, %r1, 3;\n  setp.ne.u32 %p4, %r1, 3;\n  @%p3 setp.gt.s32 %p3|%p4, %r1, %r2;\n" 2) =
      some ([], true) ∧
    summary (setpC "  setp.eq.u32 %p3, %r1, 3;\n  setp.ne.u32 %p4, %r1, 3;\n  @%p3 setp.gt.s32 %p3|%p4, %r1, %r2;\n" 0) =
      some ([], false) := by
  constructor <;> native_decide

theorem setp_nan :
    summary (setpC "  mov.f32 %f1, 0f7FC00000;\n  setp.lt.f32 %p3|%p4, %f1, 0f3F800000;\n" 2) = some ([], true) ∧
    summary (setpC "  mov.f32 %f1, 0f7FC00000;\n  setp.lt.f32 %p3|%p4, %f1, 0f3F800000;\n" 0) = some ([], false) := by
  constructor <;> native_decide

def setC (line : String) (v : Nat) : String :=
  prog (s!"  mov.f32 %f1, 0f3F800000;\n  mov.f32 %f2, 0f40000000;\n  mov.u32 %r1, 3;\n  setp.eq.u32 %p1, %r1, 3;\n{line}") v

theorem set_xor : summary (setC "  set.lt.xor.u32.f32 %r9, %f1, %f2, %p1;\n" 0) = some ([], true) ∧
    summary (setC "  set.lt.xor.u32.f32 %r9, %f1, %f2, %p1;\n" 0xFFFFFFFF) = some ([], false) := by
  constructor <;> native_decide

theorem set_or : summary (setC "  set.gt.or.f32.f32 %f3, %f1, %f2, %p1;\n  mov.b32 %r9, %f3;\n" 0x3F800000) = some ([], true) ∧
    summary (setC "  set.gt.or.f32.f32 %f3, %f1, %f2, %p1;\n  mov.b32 %r9, %f3;\n" 1) = some ([], false) := by
  constructor <;> native_decide

/-! ## Pack, unpack, `selp.f32` -/

def packUnpack (v : Nat) : String :=
  prog ("  mov.u32 %r1, 0x11;\n  mov.u32 %r2, 0x22;\n  mov.b64 %rd1, {%r1, %r2};\n  mov.b64 {%r3, %r4}, %rd1;\n" ++
    "  shl.b32 %r5, %r4, 8;\n  add.u32 %r9, %r3, %r5;\n") v

theorem pack_unpack : summary (packUnpack 0x2211) = some ([], true) ∧ summary (packUnpack 0x1122) = some ([], false) := by
  constructor <;> native_decide

/-- `prog` with 16-bit registers `%rs0`–`%rs8`. -/
def prog16 (body : String) (v : Nat) : String :=
  (prog body v).replace "thread 0 0\n" "local .reg .b16 %rs<9>;\nthread 0 0\n"

/-- Four 16-bit quarters packed into `.b64` (`d = a.x | (a.y << 16) | (a.z << 32) | (a.w << 48)`, S:17111–17112): its
low word is `{x, y}`. -/
def packQuarters (v : Nat) : String :=
  prog16 ("  mov.u16 %rs1, 0x11;\n  mov.u16 %rs2, 0x22;\n  mov.u16 %rs3, 0x33;\n  mov.u16 %rs4, 0x44;\n" ++
    "  mov.b64 %rd1, {%rs1, %rs2, %rs3, %rs4};\n  mov.b64 {%r9, %r8}, %rd1;\n") v

/-- Four 16-bit quarters unpacked from `.b64` (S:17131–17134), the middle two packed again. -/
def unpackQuarters (v : Nat) : String :=
  prog16 ("  mov.u32 %r1, 0x22221111;\n  mov.u32 %r2, 0x44443333;\n  mov.b64 %rd1, {%r1, %r2};\n" ++
    "  mov.b64 {%rs5, %rs6, %rs7, %rs8}, %rd1;\n  mov.b32 %r9, {%rs6, %rs7};\n") v

/-- `mov`'s four-element pack and unpack keep PTX's element order. Wrong readings separated: the quarters reversed in
the pack (low word `0x00330044`) or in the unpack (`0x22223333`). -/
theorem pack_quarters :
    summary (packQuarters 0x00220011) = some ([], true) ∧ summary (packQuarters 0x00330044) = some ([], false) ∧
    summary (unpackQuarters 0x33332222) = some ([], true) ∧ summary (unpackQuarters 0x22223333) = some ([], false) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

def selpF32 (v : Nat) : String :=
  prog ("  mov.f32 %f1, 0f3F800000;\n  mov.f32 %f2, 0f40000000;\n  mov.u32 %r1, 0;\n  setp.eq.u32 %p1, %r1, 0;\n" ++
    "  selp.f32 %f3, %f1, %f2, %p1;\n  mov.b32 %r9, %f3;\n") v

theorem selp_f32 : summary (selpF32 0x3F800000) = some ([], true) ∧ summary (selpF32 0x40000000) = some ([], false) := by
  constructor <;> native_decide

/-! ## Approximate floating-point results (`Instr.approx`) -/

def approx (v : Nat) : String :=
  prog "  mov.f32 %f1, 0f3F800000;\n  ex2.approx.f32 %f2, %f1;\n  mov.b32 %r9, %f2;\n" v

/-- `2^1` is 2.0 (`0x40000000`): admitted (the correctly rounded value). -/
theorem approx_exact : mark (approx 0x40000000) = some ("PASS", "no fault found, outcome admitted") := by native_decide

/-- The front end now decodes `ex2.approx.f32` to `Instr.approx` (not `AluOp.any`): a value within PTX's 2 ulp (two steps
up) is admitted. A far value (e.g. `approx 7`) is no longer, the result being bounded. -/
theorem approx_near : mark (approx (0x40000000 + 2)) = some ("PASS", "no fault found, outcome admitted") := by
  native_decide

/-- `tanh.approx.f32` of 1.0 is decided, not refused: 6000 steps above `tanh 1`'s rounding `0x3f42f7d6`, inside PTX's
2^-11 relative (S:13540–13541), is admitted (the search proposes the outcome's value and the proved check certifies it,
`Tools/ApproxCheck.lean`). -/
theorem tanh_near :
    mark (prog "  mov.f32 %f1, 0f3F800000;\n  tanh.approx.f32 %f2, %f1;\n  mov.b32 %r9, %f2;\n" (0x3f42f7d6 + 6000)) =
      some ("PASS", "no fault found, outcome admitted") := by
  native_decide

/-- An approximate computation reads its sources: a never-written one faults (D82). -/
theorem approx_unwritten :
    mark (prog "  ex2.approx.f32 %f2, %f1;\n  mov.b32 %r9, %f2;\n" 0) = some ("PASS", "bad [undefined], outcome admitted") := by
  native_decide

/-- `nanosleep.u32 t` is its read of `t` (S:46307–46318): with `t` written, the program runs on (`nanosleep_runs`, also
guarded); with `t` never written, it is undefined (D82), as an `approx` source is (`nanosleep_unwritten`). -/
theorem nanosleep_runs :
    summary (prog "  mov.u32 %r1, 100;\n  nanosleep.u32 %r1;\n  setp.eq.u32 %p1, %r1, 100;\n  @%p1 nanosleep.u32 7;\n  mov.u32 %r9, 1;\n" 1) =
      some ([], true) := by
  native_decide

theorem nanosleep_unwritten :
    mark (prog "  nanosleep.u32 %r5;\n  mov.u32 %r9, 1;\n" 1) = some ("PASS", "bad [undefined], outcome admitted") := by
  native_decide

/-- Thread 0 stores `y[i]`, `i` computed from `%r1`'s value by `rem 4`; thread 32 stores `y[3]`: a data race when `i` is 3
(S:7116–7119). -/
def race (r1 : String) : String :=
  "name race\nexpect bad\nblock 64\ndecl .global .u32 y[4];\nthread 0 0\n" ++ r1 ++
    "  rem.u32 %r3, %r1, 4;\n  mul.wide.u32 %rd1, %r3, 4;\n  mov.u64 %rd2, y;\n  add.u64 %rd3, %rd2, %rd1;\n" ++
    "  mov.u32 %r2, 8;\n  st.global.u32 [%rd3], %r2;\nthread 0 32\n  mov.u32 %r2, 9;\n  st.global.u32 [y+12], %r2;\n"

/-- `sin.approx` of 3.0 is open (D-FL) and the search tries only the written values for it: no race found, and the
verdict undecided, not clean. -/
theorem open_race :
    mark (race "  mov.f32 %f1, 0f40400000;\n  sin.approx.f32 %f2, %f1;\n  mov.b32 %r1, %f2;\n") =
      some ("FAIL", "UNDECIDED no fault found, outcome admitted") := by
  native_decide

/-- The same race through an exact 3, and through 3.0 converted to an integer, is found. -/
theorem exact_race :
    mark (race "  mov.u32 %r1, 3;\n") = some ("PASS", "bad [race], outcome admitted") ∧
    mark (race "  mov.f32 %f1, 0f40400000;\n  cvt.rzi.u32.f32 %r1, %f1;\n") =
      some ("PASS", "bad [race], outcome admitted") := by
  constructor <;> native_decide

/--: two CTAs store to `y` (a race, S:7116–7119), an unused
approximate floating-point computation leaves a value open, and no store writes `x`, so `final x = 1` is not reached. `expect bad` needs only
the race, which a witness shows: passed and decided; the same with the value left open by an unused zero divisor. -/
def badOutcome (add : String) : String :=
  "name bad\nexpect bad\ngrid 2\nblock 1\ndecl .global .u32 x;\ndecl .global .u32 y;\nthread 0 0\n" ++ add ++
    "  st.global.u32 [y], 1;\nthread 1 0\n  st.global.u32 [y], 2;\nfinal x = 1\n"

theorem bad_open_outcome :
    mark (badOutcome "  ex2.approx.f32 %r1, 0f3F800000;\n") = some ("PASS", "bad [race], outcome not found") ∧
      mark (badOutcome "  mov.u32 %r5, 0;\n  div.u32 %r1, 7, %r5;\n") = some ("PASS", "bad [race], outcome not found") := by
  constructor <;> native_decide

/-- `unseen` asks nothing of the outcome: an outcome no witness reaches under an open value (an unused zero divisor;
`final x = 1`, only 2 stored) passes; a search that ends at a gap (an unrecognized loop) is undecided under `unseen`
too. `dead-tc-and-warp-collectives` (`g`) has no gap: its dead branch's meetings are never reached, since a
warp's instances are found as its runs reach them, and its store gives the outcome; its membermask here the
full one, for the file's partial 1, which the front end refuses (D-WARP). -/
theorem unseen_open :
    mark ("name u\nexpect unseen\nblock 1\ndecl .global .u32 x;\nthread 0 0\n" ++
      "  mov.u32 %r1, 0;\n  div.u32 %r2, 7, %r1;\n  st.global.u32 [x], 2;\nfinal x = 1\n") =
      some ("PASS", "no fault found, outcome not found") ∧
    mark ("name h\nexpect unseen\nblock 1\ndecl .global .u32 out;\nthread 0 0\n  st.global.u32 [out], 1;\n" ++
      "  LOOP:\n  bra LOOP;\nfinal out = 1\n") =
      some ("FAIL", "UNDECIDED no fault found, outcome not found") ∧
    mark ("name g\nexpect unseen\nblock 1\ndecl .global .u32 out;\nthread 0 0\n  setp.ne.u32 %p0, 0, 0;\n" ++
      "  @%p0 bra UNUSED;\n  st.global.u32 [out], 1;\n  ret;\n  UNUSED:\n  bar.warp.sync 0xffffffff;\n" ++
      "  tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;\nfinal out = 1\n") =
      some ("PASS", "clean, outcome admitted") := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

/-- A `forbidden` outcome only an untried value reaches: `x = 0` needs `2^1` to be `0xFFFFFFFF`, which is not among
the values the search tries, so none is found, and under the open value that is undecided, not passed. -/
theorem forbidden_open :
    mark ("name f\nexpect forbidden\nblock 1\ndecl .global .u32 x;\nthread 0 0\n" ++
      "  ex2.approx.f32 %f1, 0f3F800000;\n  mov.b32 %r1, %f1;\n  add.u32 %r9, %r1, 1;\n" ++
      "  st.global.u32 [x], %r9;\nfinal x = 0\n") = some ("FAIL", "UNDECIDED no fault found, outcome not found") := by
  native_decide

/-- The race through a zero divisor's quotient, which is open: no value the search tries reaches `y[3]`, so undecided,
not clean; through `7 / 2`, 3, it is found. -/
theorem div_zero_race :
    mark (race "  mov.u32 %r5, 2;\n  mov.u32 %r6, 0;\n  div.u32 %r1, %r5, %r6;\n") =
      some ("FAIL", "UNDECIDED no fault found, outcome admitted") ∧
    mark (race "  mov.u32 %r5, 7;\n  mov.u32 %r6, 2;\n  div.u32 %r1, %r5, %r6;\n") =
      some ("PASS", "bad [race], outcome admitted") := by
  constructor <;> native_decide

/-! ## `cvta` -/

def cvtaToGlobal (v : Nat) : String :=
  "name alu\nexpect allowed\nblock 1\ndecl .global .u32 x;\nthread 0 0\n  mov.u64 %rd1, x;\n" ++
    s!"  cvta.to.global.u64 %rd2, %rd1;\n  st.global.u32 [%rd2], 1;\nfinal x = {v}\n"

theorem cvta_to_global : summary (cvtaToGlobal 1) = some ([], true) ∧ summary (cvtaToGlobal 0) = some ([], false) := by
  constructor <;> native_decide

def cvtaGlobal (v : Nat) : String :=
  "name alu\nexpect allowed\nblock 1\ndecl .global .u32 x;\nthread 0 0\n" ++
    s!"  cvta.global.u64 %rd2, x;\n  st.u32 [%rd2], 1;\nfinal x = {v}\n"

theorem cvta_global : summary (cvtaGlobal 1) = some ([], true) ∧ summary (cvtaGlobal 0) = some ([], false) := by
  constructor <;> native_decide

/-! ## Over `Valid` -/

/-- One instruction at pc 0, registers `Fin 4`. -/
def env1 (i : Instr (Fin 4)) : Env (Fin 4) Nat :=
  { code := [(none, i)], tid := 0, locate := fun _ _ _ => none, wgLanes := 1, ctaSize := 1, cluSize := 1, leader := fun _ => 0, policy := cachePolicies.contains,
    round := fun _ => 0, bar := fun _ => 0, meet := fun _ _ => 0 }

/-- `mov.b32 {%h1, %h2}, 0x12345678`: `%h1` the low 16 bits, `%h2` the high (S:17082–17166). -/
theorem unpack_b16 : Valid (env1 (.unpack 16 [1, 2] (.imm 0x12345678))) {} ⟨[], []⟩
    ((((({} : TState (Fin 4)).set 1 0x5678).set 2 0x1234)).adv) := by
  refine ⟨.all, .all, ?_⟩
  simp [step, Guard.eval, Instr.step, env1, TState.val, TState.num, TState.set,
    List.zipIdx, bits]

/-- An ALU line's step puts a number its operation gives (`AluOp.gives`) in its destination, and does nothing else. -/
private theorem valid_alu {o : AluOp} {srcs : List (Src (Fin 4))} {vs : List Nat} {r : StepOut Nat} {s' : TState (Fin 4)}
    (hv : srcs.mapM (TState.val (env1 (.alu o 1 srcs)) {}) = some vs) (ha : srcs.length = o.arity) :
    Valid (env1 (.alu o 1 srcs)) {} r s' ↔
      r = ⟨[], []⟩ ∧ ∃ n, o.gives vs n ∧ s' = ((({} : TState (Fin 4)).set 1 n)).adv := by
  constructor
  · rintro ⟨told, pick, h⟩
    simp [step, Guard.eval, Instr.step, hv, ha, Option.bind_eq_some_iff] at h
    obtain ⟨hg, rfl, rfl⟩ := h
    exact ⟨rfl, _, hg, rfl⟩
  · rintro ⟨rfl, n, hg, rfl⟩
    exact ⟨.all, .all n, by simp [step, Guard.eval, Instr.step, hv, ha, hg]⟩

/-- A zero divisor's quotient is any value of the width, and only such a value (S:9909). -/
theorem div_zero_any (r : StepOut Nat) (s' : TState (Fin 4)) :
    Valid (env1 (.alu (.div 32 false) 1 [.imm 7, .imm 0])) {} r s' ↔
      r = ⟨[], []⟩ ∧ ∃ n < 2 ^ 32, s' = ((({} : TState (Fin 4)).set 1 n)).adv :=
  (valid_alu rfl rfl).trans (by simp [AluOp.gives, AluOp.unspec])

/-- A zero divisor's signed 16-bit remainder is any 16-bit value, and only such a value (S:9950): the width is the
instruction type's, not a fixed 32 bits. -/
theorem rem_zero_s16_any (r : StepOut Nat) (s' : TState (Fin 4)) :
    Valid (env1 (.alu (.rem 16 true) 1 [.imm 7, .imm 0])) {} r s' ↔
      r = ⟨[], []⟩ ∧ ∃ n < 2 ^ 16, s' = ((({} : TState (Fin 4)).set 1 n)).adv :=
  (valid_alu rfl rfl).trans (by simp [AluOp.gives, AluOp.unspec])

/-- A nonzero divisor's quotient is the one PTX gives: `7 / 2` is 3. -/
theorem div_nonzero_one (r : StepOut Nat) (s' : TState (Fin 4)) :
    Valid (env1 (.alu (.div 32 false) 1 [.imm 7, .imm 2])) {} r s' ↔
      r = ⟨[], []⟩ ∧ s' = ((({} : TState (Fin 4)).set 1 3)).adv :=
  (valid_alu rfl rfl).trans (by simp [AluOp.gives, AluOp.unspec, AluOp.apply])

/-- A 1-bit open value (`AluOp.any`) leaves 0 or 1. -/
theorem any_width {r : StepOut Nat} {s' : TState (Fin 4)} (h : Valid (env1 (.alu (.any 1 0) 1 [])) {} r s') :
    ∃ n < 2, s' = ((({} : TState (Fin 4)).set 1 n)).adv :=
  let ⟨_, n, hn, h⟩ := (valid_alu rfl rfl).1 h
  ⟨n, by simpa [AluOp.gives, AluOp.unspec] using hn, h⟩

#print axioms not_pred
#print axioms and_or_pred
#print axioms not_b32
#print axioms neg_s32
#print axioms neg_s16
#print axioms abs_s32
#print axioms dp4a_types
#print axioms dp2a_modes
#print axioms div_u32
#print axioms div_u32_high
#print axioms div_s32_exact
#print axioms div_s32_neg
#print axioms div_s32_nn
#print axioms rem_s32_nn
#print axioms bfe_s32_len0
#print axioms bfind_shiftamt_zero
#print axioms open_race
#print axioms exact_race
#print axioms div_zero
#print axioms rem_zero
#print axioms div_rem_zero_s32
#print axioms div_zero_race
#print axioms bad_open_outcome
#print axioms forbidden_open
#print axioms unseen_open
#print axioms rem_zero_s16_any
#print axioms div_zero_any
#print axioms div_nonzero_one
#print axioms rem_u32
#print axioms rem_s32_exact
#print axioms rem_s32_neg
#print axioms rem_s32_pos_neg
#print axioms mad_wide_u32
#print axioms bfe_u32
#print axioms bfe_s32
#print axioms bfe_s32_past_msb
#print axioms bfi_b32
#print axioms bitfield64_open
#print axioms bitfield64_in_range
#print axioms bitfield32_mask
#print axioms bfe64_outside_range
#print axioms bfi64_outside_range
#print axioms bfe64_result_width
#print axioms brev_b32
#print axioms popc_b32
#print axioms popc_b64
#print axioms clz_b32
#print axioms clz_b64
#print axioms fns_is_the_block
#print axioms fns_base_undefined
#print axioms fns_least_offset
#print axioms bit_types
#print axioms shf_l_wrap
#print axioms shf_l_bit31
#print axioms shf_l_clamp
#print axioms shf_r_clamp
#print axioms shf_r_wrap
#print axioms bmsk_wrap
#print axioms bmsk_clamp
#print axioms shf_lowered
#print axioms bmsk_lowered
#print axioms prmt_generic
#print axioms prmt_modes
#print axioms mad_hi
#print axioms lop3_pred
#print axioms setp_neg
#print axioms set_x2
#print axioms setp_q
#print axioms setp_alias
#print axioms setp_nan
#print axioms set_xor
#print axioms set_or
#print axioms bfind_u32
#print axioms bfind_shiftamt
#print axioms bfind_zero
#print axioms bfind_s32_neg
#print axioms lop3_table
#print axioms pack_unpack
#print axioms pack_quarters
#print axioms selp_f32
#print axioms approx_exact
#print axioms tanh_near
#print axioms approx_near
#print axioms approx_unwritten
#print axioms nanosleep_runs
#print axioms nanosleep_unwritten
#print axioms cvta_to_global
#print axioms cvta_global
#print axioms unpack_b16
#print axioms any_width
#print axioms setp_guard
#print axioms lop3_neg

end Lachesis.Alu
