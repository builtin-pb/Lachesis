import Front.Prog
import Tools.Runner

/-!
# `cvt` to E2M1 and UE8M0, and to an integral value, decided on programs (`Tests/Cvt`)

Each reading decided on one-thread programs through the checker (`Runner.summary`: the faults found and whether
`final x = v` is admitted), the value PTX gives admitted and a plausible wrong reading's not, and on the model's
definitions directly where a value is open (a NaN) or a property spans a whole format.

* **`cvt.rn.satfinite.e2m1x2.f32 d, a, b`** (S:19643, S:19723–19727, S:19901–19904; `Float.e2m1`, `AluOp.fcvt`): `a` in
  the high four bits (`e2m1_order`); ties to even, not away (`e2m1_ties`); `.rz` (`e2m1_rz`); an overflow and an
  infinity the largest finite value of their sign (`e2m1_satfinite`, S:20122–20124); a NaN, of either sign, the positive
  largest (`e2m1_nan`, S:20120–20121); signs, `−0` included (`e2m1_signs`); every E2M1 word its own value
  (`e2m1_words`); back to `.f16x2`, the high four bits high (`e2m1_widen`, S:19733–19737).
* **`cvt.frnd3{.satfinite}.ue8m0x2.f32 d, a, b`** (S:19655, S:19675, S:19781–19785; `Float.ue8m0`, `AluOp.ue8m0`): `a`
  in the high byte (`ue8m0_order`); `.rp` up and `.rz` down to a power of two (`ue8m0_modes`); a negative source by its
  magnitude (`ue8m0_negative`, S:20122–20124); a magnitude below `2^-127`, zero included, the least code (`ue8m0_tiny`);
  past `2^127` and an infinity `0xfe` under `.satfinite`, the NaN without (`ue8m0_overflow`); a NaN the NaN
  (`ue8m0_nan`); every code's number its own code (`ue8m0_codes`).
* **`cvt.{rni,rzi,rmi,rpi}{.ftz}{.sat}` between one floating-point type** (S:19972–19994, S:20078–20080;
  `Float.Arith.rint`): ties to even under `.rni` (`rint_ties`); each mode's direction on both signs (`rint_modes`); a
  zero result keeps its sign (`rint_zero_sign`); an integral or infinite source kept (`rint_kept`); `.ftz` flushes a
  subnormal source first (`rint_ftz`, S:20010–20013); `.sat` clamps (`rint_sat`, S:20106–20107); `.f64`, `.f16` and
  `.bf16` (`rint_types`); a NaN any NaN, never a number (`rint_nan`, S:11218–11219); stored exactly, by `Fmt.round` in
  every mode, for every `.f16` and `.bf16` word (`rint_exact`).
* **`.relu`** (S:19626–19661, S:20109–20114): a negative result `+0`, `−0` and a negative rounding to it included, a
  positive one kept (`relu_f16`), a NaN, which the conversion leaves any NaN, the canonical NaN (`relu_nan`); each element of a pair alone (`relu_pair`); after
  `.satfinite`, so a NaN into `.e2m1x2` is the positive largest (`relu_e2m1`).
* **Spellings** (`spellings`): `.satfinite` required to `.e2m1x2` (S:19862–19866), `.rn` or `.rz` only (S:19674),
  `.relu` read there and from `.f16x2` to `.e4m3x2`, not by `.rm`, to `.f32`, from an integer or from `.f64` (S:19626–19661); `.ue8m0x2` in `.rz` or `.rp` (S:19675), with or without `.satfinite`, a `.b16` destination
  (S:19781), its `.bf16x2` source not read; an integer rounding modifier between one type of `.f16`, `.bf16`, `.f32`,
  `.f64` read, not between `.f16` and `.bf16` or from another size (S:19974–19976, S:20079), not with `.sat` on
  `.bf16` (S:20106–20107).
-/

namespace Lachesis.CvtTest

open Lachesis Runner

/-- A one-thread program with 8- and 16-bit registers running `body`, then storing `%r9` to the global word `x`, with
`final x = v`. -/
def prog (body : String) (v : Nat) : String :=
  s!"name cvt\nexpect allowed\nblock 1\ndecl .global .u32 x;\nlocal .reg .b8 %b<4>;\nlocal .reg .b16 %rs<4>;\n" ++
  s!"local .reg .f64 %fd<4>;\nthread 0 0\n{body}  st.global.u32 [x], %r9;\nfinal x = {v}\n"

/-- `body` stores `yes`, not `no`: the first outcome admitted, the second not, without a fault. -/
abbrev Gives (body : String) (yes no : Nat) : Prop :=
  summary (prog body yes) = some ([], true) ∧ summary (prog body no) = some ([], false)

/-- `cvt.op d, 0f<a>, 0f<b>` into an 8-bit register, read out as a `.u32`. -/
def pair8 (op a b : String) : String := s!"  {op} %b1, 0f{a}, 0f{b};\n  cvt.u32.u8 %r9, %b1;\n"

/-- `cvt.op d, 0f<a>, 0f<b>` into a 16-bit register, read out as a `.u32`. -/
def pair16 (op a b : String) : String := s!"  {op} %rs1, 0f{a}, 0f{b};\n  cvt.u32.u16 %r9, %rs1;\n"

/-- `cvt.op d, 0f<a>` into `%r9`. -/
def un (op a : String) : String := s!"  {op} %r9, 0f{a};\n"

/-- `cvt.op d, 0f<a>` into a 16-bit register, read out as a `.u32`. -/
def un16 (op a : String) : String := s!"  {op} %rs1, 0f{a};\n  cvt.u32.u16 %r9, %rs1;\n"

/-- A kernel running `body`: whether the front end reads it (`read`), refuses it by name (`refused`) or fails
(`fail`). -/
def verdict (body : String) : String :=
  let src := ".version 9.0\n.target sm_100a\n.address_size 64\n.visible .entry k()\n{\n" ++
    "  .reg .b8 %b<4>;\n  .reg .b16 %h<4>;\n  .reg .b32 %r<4>;\n  .reg .f32 %f<4>;\n  .reg .f64 %fd<4>;\n" ++
    "  mov.f32 %f1, 0f3F800000;\n  mov.f32 %f2, 0f3F800000;\n" ++ body ++ "  ret;\n}\n"
  match Front.decodeKernelText src with
  | .ok _ => "read"
  | .error m => if m.startsWith "refused" then "refused" else "fail"

/-! ## E2M1 (codes: `0`, `0.5`, `1`, `1.5`, `2`, `3`, `4`, `6`; bit 3 the sign) -/

/-- `(1, 0.5)` is `0x21`, `a` high (S:19725–19727), not `0x12`. -/
theorem e2m1_order : Gives (pair8 "cvt.rn.satfinite.e2m1x2.f32" "3F800000" "3F000000") 0x21 0x12 := by native_decide

/-- Ties to even: `0.25` is `0` and `0.75` is `1` (`0x02`, not `0x12` away from zero); `5` is `4` and `2.5` is `2`
(`0x64`, not `0x75`); `1.25` is `1` and `5.5` is `6` (`0x27`, not `0x37`). -/
theorem e2m1_ties :
    Gives (pair8 "cvt.rn.satfinite.e2m1x2.f32" "3E800000" "3F400000") 0x02 0x12 ∧
    Gives (pair8 "cvt.rn.satfinite.e2m1x2.f32" "40A00000" "40200000") 0x64 0x75 ∧
    Gives (pair8 "cvt.rn.satfinite.e2m1x2.f32" "3FA00000" "40B00000") 0x27 0x37 := by native_decide

/-- `.rz`: `0.75` is `0.5` and `5` is `4` (`0x16`, not `.rn`'s `0x26`); `1.25` is `1` and `5.5` is `4` (`0x26`, not
`0x27`). -/
theorem e2m1_rz :
    Gives (pair8 "cvt.rz.satfinite.e2m1x2.f32" "3F400000" "40A00000") 0x16 0x26 ∧
    Gives (pair8 "cvt.rz.satfinite.e2m1x2.f32" "3FA00000" "40B00000") 0x26 0x27 := by native_decide

/-- `.satfinite`: `100` and `−100` are `6` and `−6` (`0x7F`, not `0x77`), and so are `+∞` and `−∞`; `7`, past `6`, is
`6`, the tie to even going to `8`, which E2M1 lacks. -/
theorem e2m1_satfinite :
    Gives (pair8 "cvt.rn.satfinite.e2m1x2.f32" "42C80000" "C2C80000") 0x7F 0x77 ∧
    Gives (pair8 "cvt.rn.satfinite.e2m1x2.f32" "7F800000" "FF800000") 0x7F 0x77 ∧
    Gives (pair8 "cvt.rn.satfinite.e2m1x2.f32" "40E00000" "40E00000") 0x77 0x66 := by native_decide

/-- A NaN is the positive largest value, a negative NaN too (`0x77`, not the sign kept, `0x7F`); a format without a NaN
leaves no NaN to give (S:3469). -/
theorem e2m1_nan :
    Gives (pair8 "cvt.rn.satfinite.e2m1x2.f32" "7FC00000" "FFC00000") 0x77 0x7F ∧
    Gives (pair8 "cvt.rn.satfinite.e2m1x2.f32" "FF800001" "3F800000") 0x72 0xF2 := by native_decide

/-- `−1.5` and `−0` are `0xB` and `0x8` (`0xB8`, not the signs dropped, `0x30`); `−0.2` rounds to `−0` and `0.2` to `+0`
(`0x80`, not `0x00`). -/
theorem e2m1_signs :
    Gives (pair8 "cvt.rn.satfinite.e2m1x2.f32" "BFC00000" "80000000") 0xB8 0x30 ∧
    Gives (pair8 "cvt.rn.satfinite.e2m1x2.f32" "BE4CCCCD" "3E4CCCCD") 0x80 0x00 := by native_decide

/-- Every E2M1 word, read and rounded back in every mode under `.satfinite`, is itself. -/
theorem e2m1_words :
    (List.range 16).all (fun c => [Float.Mode.rn, .rz, .rm, .rp].all fun m =>
      Float.e2m1.round m false true (Float.e2m1.ex false c) == some c) = true := by native_decide

/-- Back to `.f16x2`: `0x7B` is `6` high and `−1.5` low (`0x4600BE00`, not `0xBE004600`). -/
theorem e2m1_widen :
    Gives "  mov.u32 %r1, 0x7B;\n  cvt.u8.u32 %b1, %r1;\n  cvt.rn.f16x2.e2m1x2 %r9, %b1;\n" 0x4600BE00 0xBE004600 := by
  native_decide

/-! ## UE8M0 (code `c` is `2^(c − 127)`, `0xff` the NaN) -/

/-- `(1, 3)` under `.rp` is `0x7F81`, `a` high (S:19784–19785), not `0x817F`. -/
theorem ue8m0_order : Gives (pair16 "cvt.rp.satfinite.ue8m0x2.f32" "3F800000" "40400000") 0x7F81 0x817F := by
  native_decide

/-- `3` and `0.75`: `.rp` gives `4` and `1` (`0x817F`), `.rz` `2` and `0.5` (`0x807E`), each not the other's; `1` is
itself in both. -/
theorem ue8m0_modes :
    Gives (pair16 "cvt.rp.satfinite.ue8m0x2.f32" "40400000" "3F400000") 0x817F 0x807E ∧
    Gives (pair16 "cvt.rz.satfinite.ue8m0x2.f32" "40400000" "3F400000") 0x807E 0x817F ∧
    Gives (pair16 "cvt.rz.ue8m0x2.f32" "3F800000" "3F800000") 0x7F7F 0x7E7E := by native_decide

/-- `−3` and `−0.75` by their magnitudes: `.rp` gives `0x817F`, not the least code each (`0x0000`), as rounding a
negative up into a format of positive numbers would. -/
theorem ue8m0_negative :
    Gives (pair16 "cvt.rp.satfinite.ue8m0x2.f32" "C0400000" "BF400000") 0x817F 0x0000 ∧
    Gives (pair16 "cvt.rz.satfinite.ue8m0x2.f32" "C0400000" "BF400000") 0x807E 0x0000 := by native_decide

/-- `0` and `2^-149` are the least code in both modes (`0x0000`, not the NaN); just above `2^-127` is `2^-126` up and
`2^-127` down (`0x0100` against `0x0000`), and `2^-127` itself code 0; `2^-128` up is `2^-127`, code 0. -/
theorem ue8m0_tiny :
    Gives (pair16 "cvt.rp.satfinite.ue8m0x2.f32" "00000000" "00000001") 0x0000 0xFFFF ∧
    Gives (pair16 "cvt.rz.satfinite.ue8m0x2.f32" "00000000" "00000001") 0x0000 0xFFFF ∧
    Gives (pair16 "cvt.rp.satfinite.ue8m0x2.f32" "00400001" "00400000") 0x0100 0x0000 ∧
    Gives (pair16 "cvt.rz.satfinite.ue8m0x2.f32" "00400001" "00400000") 0x0000 0x0100 ∧
    Gives (pair16 "cvt.rp.satfinite.ue8m0x2.f32" "00200000" "00200000") 0x0000 0x0101 := by native_decide

/-- The largest `.f32` and `+∞`: `.rp` gives `0xFEFE` under `.satfinite` and the NaN, `0xFFFF`, without; `.rz` takes the
largest `.f32` down to `2^127`, `0xFE`, and `+∞` to `0xFE` or the NaN; `2^127` is `0xFE` in every case. -/
theorem ue8m0_overflow :
    Gives (pair16 "cvt.rp.satfinite.ue8m0x2.f32" "7F7FFFFF" "7F800000") 0xFEFE 0xFFFF ∧
    Gives (pair16 "cvt.rp.ue8m0x2.f32" "7F7FFFFF" "7F800000") 0xFFFF 0xFEFE ∧
    Gives (pair16 "cvt.rz.ue8m0x2.f32" "7F7FFFFF" "7F800000") 0xFEFF 0xFEFE ∧
    Gives (pair16 "cvt.rz.satfinite.ue8m0x2.f32" "7F7FFFFF" "FF800000") 0xFEFE 0xFEFF ∧
    Gives (pair16 "cvt.rp.ue8m0x2.f32" "7F000000" "FF000000") 0xFEFE 0xFFFF := by native_decide

/-- A NaN, of either sign, is the NaN, `0xFF` (S:20118–20119, S:3492), not the largest code. -/
theorem ue8m0_nan :
    Gives (pair16 "cvt.rp.satfinite.ue8m0x2.f32" "7FC00000" "FFC00001") 0xFFFF 0xFEFE := by native_decide

/-- Code `c`'s number, `2^(c − 127)`, converts to `c` in both modes, with or without `.satfinite`. -/
theorem ue8m0_codes :
    (List.range 255).all (fun c => [true, false].all fun up => [true, false].all fun sf =>
      Float.ue8m0 up sf (.num false 1 1 ((c : Int) - 127)) == c) = true := by native_decide

/-! ## Rounding to an integral value -/

/-- `.rni` ties to even: `2.5` is `2`, not `3`; `3.5` is `4`, not `3`; `−2.5` is `−2`, not `−3`. -/
theorem rint_ties :
    Gives (un "cvt.rni.f32.f32" "40200000") 0x40000000 0x40400000 ∧
    Gives (un "cvt.rni.f32.f32" "40600000") 0x40800000 0x40400000 ∧
    Gives (un "cvt.rni.f32.f32" "C0200000") 0xC0000000 0xC0400000 := by native_decide

/-- `2.7` and `−2.7` in each mode: `.rzi` `2`, `−2`; `.rmi` `2`, `−3`; `.rpi` `3`, `−2`; `.rni` `3`, `−3`; each against
the neighbour another mode gives. -/
theorem rint_modes :
    Gives (un "cvt.rzi.f32.f32" "402CCCCD") 0x40000000 0x40400000 ∧
    Gives (un "cvt.rzi.f32.f32" "C02CCCCD") 0xC0000000 0xC0400000 ∧
    Gives (un "cvt.rmi.f32.f32" "402CCCCD") 0x40000000 0x40400000 ∧
    Gives (un "cvt.rmi.f32.f32" "C02CCCCD") 0xC0400000 0xC0000000 ∧
    Gives (un "cvt.rpi.f32.f32" "402CCCCD") 0x40400000 0x40000000 ∧
    Gives (un "cvt.rpi.f32.f32" "C02CCCCD") 0xC0000000 0xC0400000 ∧
    Gives (un "cvt.rni.f32.f32" "402CCCCD") 0x40400000 0x40000000 ∧
    Gives (un "cvt.rni.f32.f32" "C02CCCCD") 0xC0400000 0xC0000000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- A zero result keeps the source's sign: `−0.3` is `−0` under `.rzi`, `.rpi` and `.rni`, not `+0`, and `−1` under
`.rmi`; `0.3` under `.rmi` is `+0`; `−0` is `−0`. -/
theorem rint_zero_sign :
    Gives (un "cvt.rzi.f32.f32" "BE99999A") 0x80000000 0 ∧
    Gives (un "cvt.rpi.f32.f32" "BE99999A") 0x80000000 0 ∧
    Gives (un "cvt.rni.f32.f32" "BE99999A") 0x80000000 0 ∧
    Gives (un "cvt.rmi.f32.f32" "BE99999A") 0xBF800000 0x80000000 ∧
    Gives (un "cvt.rmi.f32.f32" "3E99999A") 0 0x80000000 ∧
    Gives (un "cvt.rpi.f32.f32" "80000000") 0x80000000 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- An integral source is itself (`10^10`, the largest `.f32`), an infinity too. -/
theorem rint_kept :
    Gives (un "cvt.rpi.f32.f32" "501502F9") 0x501502F9 0x501502FA ∧
    Gives (un "cvt.rmi.f32.f32" "FF7FFFFF") 0xFF7FFFFF 0xFF800000 ∧
    Gives (un "cvt.rni.f32.f32" "FF800000") 0xFF800000 0xFF7FFFFF := by native_decide

/-- `.ftz` flushes a subnormal source to the zero of its sign before rounding (S:20010–20013): the least positive
subnormal is `1` up, `+0` up when flushed; its negative `−1` down, `−0` down when flushed. -/
theorem rint_ftz :
    Gives (un "cvt.rpi.f32.f32" "00000001") 0x3F800000 0 ∧
    Gives (un "cvt.rpi.ftz.f32.f32" "00000001") 0 0x3F800000 ∧
    Gives (un "cvt.rmi.f32.f32" "80000001") 0xBF800000 0x80000000 ∧
    Gives (un "cvt.rmi.ftz.f32.f32" "80000001") 0x80000000 0xBF800000 := by native_decide

/-- `.sat` clamps to `[+0, 1]`: `2.5` is `1`, `−2.5` and `−0.3` `+0`, `0.7` up `1`. -/
theorem rint_sat :
    Gives (un "cvt.rni.sat.f32.f32" "40200000") 0x3F800000 0x40000000 ∧
    Gives (un "cvt.rni.sat.f32.f32" "C0200000") 0 0xC0000000 ∧
    Gives (un "cvt.rzi.sat.f32.f32" "BE99999A") 0 0x80000000 ∧
    Gives (un "cvt.rpi.sat.f32.f32" "3F333333") 0x3F800000 0 := by native_decide

/-- `.f64`'s `2.5` is `2` (high word `0x40000000`, not `3`'s `0x40080000`); `.f16`'s `2.5` is `2` (`0x4000`, not
`0x4200`); `.bf16`'s `2.6875` toward zero is `2` (`0x4000`, not `0x4040`). -/
theorem rint_types :
    Gives "  cvt.rni.f64.f64 %fd1, 0d4004000000000000;\n  mov.b64 {%r1, %r9}, %fd1;\n" 0x40000000 0x40080000 ∧
    Gives "  mov.b16 %rs1, 0x4100;\n  cvt.rni.f16.f16 %rs2, %rs1;\n  cvt.u32.u16 %r9, %rs2;\n" 0x4000 0x4200 ∧
    Gives "  mov.b16 %rs1, 0x402C;\n  cvt.rzi.bf16.bf16 %rs2, %rs1;\n  cvt.u32.u16 %r9, %rs2;\n" 0x4000 0x4040 := by
  native_decide

/-- A NaN source gives any NaN (the computation's open value, `AluOp.unspec`), never a number. -/
theorem rint_nan :
    (AluOp.flt .rint Float.f32 1 .rn false false).gives [0x7FC00000] 0x7FFFFFFF = true ∧
    (AluOp.flt .rint Float.f32 1 .rz false false).gives [0xFF800001] 0x7FC00000 = true ∧
    (AluOp.flt .rint Float.f32 1 .rn false false).gives [0x7FC00000] 0 = false ∧
    (AluOp.flt .rint Float.f32 1 .rp false false).gives [0x7FC00000] 0x7F800000 = false := by native_decide

/-- The rounded value, every `.f16` and `.bf16` word but a NaN in every mode, is stored by `Fmt.round` as exactly that
value, its sign kept: an integral value needs no rounding in its source's format. -/
theorem rint_exact :
    [Float.f16, Float.bf16].all (fun f => (List.range (2 ^ 16)).all fun x =>
      [Float.Mode.rn, .rz, .rm, .rp].all fun m =>
        let y := Float.Arith.eval m .rint [f.ex false x]
        (f.model x).isNaN || (f.round m false false y).any fun r =>
          (f.ex false r).cmp y == some .eq && (f.ex false r).isNeg == y.isNeg) = true := by native_decide

/-! ## Spellings -/

theorem spellings :
    verdict "  cvt.rn.satfinite.e2m1x2.f32 %b1, %f1, %f2;\n" = "read" ∧
    verdict "  cvt.rz.satfinite.e2m1x2.f32 %b1, %f1, %f2;\n" = "read" ∧
    verdict "  cvt.rn.e2m1x2.f32 %b1, %f1, %f2;\n" = "fail" ∧
    verdict "  cvt.rm.satfinite.e2m1x2.f32 %b1, %f1, %f2;\n" = "fail" ∧
    verdict "  cvt.rn.satfinite.relu.e2m1x2.f32 %b1, %f1, %f2;\n" = "read" ∧
    verdict "  cvt.rm.relu.f16.f32 %h1, %f1;\n" = "fail" ∧
    verdict "  cvt.rn.relu.f32.f16 %f1, %h1;\n" = "fail" ∧
    verdict "  cvt.rn.relu.f16.s32 %h1, %r1;\n" = "fail" ∧
    verdict "  cvt.rn.f16.f64 %h1, %fd1;\n" = "read" ∧ verdict "  cvt.rn.relu.f16.f64 %h1, %fd1;\n" = "fail" ∧
    verdict "  cvt.rn.satfinite.relu.e4m3x2.f16x2 %h1, %r1;\n" = "read" ∧
    verdict "  cvt.rn.relu.f16.f32 %r1, %f1;\n" = "refused" ∧
    verdict "  cvt.rp.satfinite.ue8m0x2.f32 %h1, %f1, %f2;\n" = "read" ∧
    verdict "  cvt.rz.ue8m0x2.f32 %h1, %f1, %f2;\n" = "read" ∧
    verdict "  cvt.rn.satfinite.ue8m0x2.f32 %h1, %f1, %f2;\n" = "fail" ∧
    verdict "  cvt.rp.satfinite.ue8m0x2.bf16x2 %h1, %r1;\n" = "fail" ∧
    verdict "  cvt.rp.satfinite.ue8m0x2.f32 %r1, %f1, %f2;\n" ≠ "read" ∧
    verdict "  cvt.rni.f32.f32 %f1, %f2;\n" = "read" ∧
    verdict "  cvt.rpi.ftz.sat.f32.f32 %f1, %f2;\n" = "read" ∧
    verdict "  cvt.rmi.f64.f64 %fd1, %fd2;\n" = "read" ∧
    verdict "  cvt.rzi.bf16.bf16 %h1, %h2;\n" = "read" ∧
    verdict "  cvt.rni.sat.bf16.bf16 %h1, %h2;\n" = "fail" ∧
    verdict "  cvt.rni.f16.bf16 %h1, %h2;\n" = "fail" ∧
    verdict "  cvt.rni.f16.f32 %h1, %f2;\n" = "fail" ∧
    verdict "  cvt.rni.f32.s32 %f1, %r2;\n" = "fail" ∧
    verdict "  cvt.rni.f16x2.f16x2 %r1, %r2;\n" = "fail" ∧
    verdict "  cvt.rzi.s32.f32 %r1, %f2;\n" = "read" := by native_decide

/-! ## `.relu` -/

/-- `.f16` from `.f32`: `−1` is `+0` (not `0xbc00`), `−0` is `+0` (not `0x8000`), `−1e-10`, which rounds to `−0`, is
`+0`, and `2` stays `0x4000`. -/
theorem relu_f16 :
    Gives (un16 "cvt.rn.relu.f16.f32" "BF800000") 0 0xBC00 ∧ Gives (un16 "cvt.rn.relu.f16.f32" "80000000") 0 0x8000 ∧
    Gives (un16 "cvt.rn.relu.f16.f32" "AEDBE6FF") 0 0x8000 ∧ Gives (un16 "cvt.rz.relu.f16.f32" "40000000") 0x4000 0 := by
  native_decide

/-- A NaN, of either sign, which the conversion leaves any NaN (`AluOp.unspec`), is the canonical `0x7fff` after the
`max.NaN` with `+0` that `.relu` lowers to, not the NaN kept (`0xfe00`). -/
theorem relu_nan :
    (AluOp.flt (.pick true true 2) Float.f16 1 .rn false false).gives [0xFE00, 0] 0x7FFF = true ∧
    (AluOp.flt (.pick true true 2) Float.f16 1 .rn false false).gives [0x7C01, 0] 0x7FFF = true ∧
    (AluOp.flt (.pick true true 2) Float.f16 1 .rn false false).gives [0xFE00, 0] 0xFE00 = false := by native_decide

/-- `.f16x2` from `−1` and `3`: the high half `+0`, the low `0x4200` (not `0xbc004200`); `.bf16x2` alike. -/
theorem relu_pair :
    Gives (un "cvt.rn.relu.f16x2.f32" "BF800000, 0f40400000") 0x4200 0xBC004200 ∧
    Gives (un "cvt.rn.relu.bf16x2.f32" "BF800000, 0f40400000") 0x4040 0xBF804040 := by native_decide

/-- `.e2m1x2` from `−1` and `1`: `0x02`, not `0xa2`; from a NaN and `1`: the NaN the positive largest `6` (`.satfinite`),
which `.relu` keeps, `0x72`. -/
theorem relu_e2m1 :
    Gives (pair8 "cvt.rn.satfinite.relu.e2m1x2.f32" "BF800000" "3F800000") 0x02 0xA2 ∧
    Gives (pair8 "cvt.rn.satfinite.relu.e2m1x2.f32" "7FC00000" "3F800000") 0x72 0x02 := by native_decide

#print axioms relu_f16
#print axioms relu_nan
#print axioms relu_pair
#print axioms relu_e2m1
#print axioms e2m1_order
#print axioms e2m1_ties
#print axioms e2m1_rz
#print axioms e2m1_satfinite
#print axioms e2m1_nan
#print axioms e2m1_signs
#print axioms e2m1_words
#print axioms e2m1_widen
#print axioms ue8m0_order
#print axioms ue8m0_modes
#print axioms ue8m0_negative
#print axioms ue8m0_tiny
#print axioms ue8m0_overflow
#print axioms ue8m0_nan
#print axioms ue8m0_codes
#print axioms rint_ties
#print axioms rint_modes
#print axioms rint_zero_sign
#print axioms rint_kept
#print axioms rint_ftz
#print axioms rint_sat
#print axioms rint_types
#print axioms rint_nan
#print axioms rint_exact
#print axioms spellings

end Lachesis.CvtTest
