import Front.Prog
import Tools.Runner

/-!
# `cvt` to E2M1, E2M3, E3M2 and UE8M0, from UE8M0, stochastically and to an integral value, decided on programs (`Tests/Cvt`)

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
* **E2M3 and E3M2** (S:3473–3487, S:19750–19762; `Float.e2m3`, `e3m2`, `Fmt.high`): `a` high (`fp6_order`); ties to
  even (`fp6_ties`); `.satfinite`'s largest values, the sign in bit 5, a NaN the positive largest (`fp6_satfinite`);
  back to `.f16x2` and `.bf16x2`, the pad bits unread (`fp6_widen`). **`cvt.rn.bf16x2.ue8m0x2`** (S:19657,
  S:19787–19791; `CvtSrc.scale`): each code's number exactly, code 0 a subnormal, `0xFF` a NaN (`ue8m0_widen`).
* **`cvt.rs`** (S:19628–19653, S:19833–19848, S:20073–20076; `Float.Mode.rs`, `AluOp.rs`): a pair's element by its own
  half of `rbits`, `.f16` by its 13 low bits, a subnormal result too, a subnormal source not flushed and a negative one
  rounded away from zero (`rs_pairs`); an overflow the infinity, or the largest finite value under `.satfinite`
  (`rs_overflow`); an element of four by its pair's 16 bits, reversed for the higher, and `.e2m1x4`'s pairs by bytes of
  both halves (`rs_fours`, D-RS).
* **`cvt.{rni,rzi,rmi,rpi}{.ftz}{.sat}` between one floating-point type** (S:19972–19994, S:20078–20080;
  `Float.Arith.rint`): ties to even under `.rni` (`rint_ties`); each mode's direction on both signs (`rint_modes`); a
  zero result keeps its sign (`rint_zero_sign`); an integral or infinite source kept (`rint_kept`); `.ftz` flushes a
  subnormal source first (`rint_ftz`, S:20010–20013); `.sat` clamps (`rint_sat`, S:20106–20107); `.f64`, `.f16` and
  `.bf16` (`rint_types`); a NaN any NaN, never a number (`rint_nan`, S:11218–11219); stored exactly, by `Fmt.round` in
  every mode, for every `.f16` and `.bf16` word (`rint_exact`).
* **`cvt.{rni,rzi,rmi,rpi}{.ftz}{.sat}` to an integer type** (S:19972–20042; `AluOp.fint`): each mode on both signs, ties to
  even (`int_modes`); the clamp at both ends, signed and unsigned, not a wrap, an infinity too, the same under `.sat`
  (`int_clamp`, S:20041–20042); a NaN 0, but from `.f64` or into 64 bits `1 << (w - 1)` (`int_nan`, S:19996–20002); a
  register wider than the type filled by the sign when signed, by zeros otherwise (`int_wide`, S:20134–20137); `.ftz`
  flushes a subnormal first (`int_ftz`, S:20010–20013); `.f64`, `.f16` and `.bf16` (`int_types`).
* **`.relu`** (S:19626–19661, S:20109–20114): a negative result `+0`, `−0` and a negative rounding to it included, a
  positive one kept (`relu_f16`), a NaN, which the conversion leaves any NaN, the canonical NaN (`relu_nan`); each element of a pair alone (`relu_pair`); after
  `.satfinite`, so a NaN into `.e2m1x2` is the positive largest (`relu_e2m1`).
* **`.tf32`, `cvt.pack`, `.scaled::n2::ue8m0`** (T1660): `.tf32`'s code in the high 19 bits, the low 13 zero, by `.rn`
  or `.rz`, with `.satfinite` and `.relu` (`tf32_round`, S:19634–19635); `cvt.pack.sat` clamps both sources, `b` low
  and `c` above (`pack_sat`, S:20437–20510); each element times two to its own byte of the scale less 127, rounded once,
  with `.satfinite` and `.relu` (`scaled`, S:19716–19722).
* **Spellings** (`spellings`): `.rna` to `.tf32` refused, `.tf32` from `.f32` by `.rn` or `.rz` only and not a source
  (S:19634–19635); `cvt.pack` with `.sat` only (S:20445–20449); `.scaled::n2::ue8m0` with `.relu` and `.satfinite` to
  `.bf16x2` read, with or without the scale, and to `.f16x2`, which PTX does not spell, not read; and `.satfinite` to `.bf16x2` from a pair of 8 bits (S:19640–19652);
  `.satfinite` required to `.e2m1x2` (S:19862–19866), `.rn` or `.rz` only (S:19674),
  `.relu` read there and from `.f16x2` to `.e4m3x2`, not by `.rm`, to `.f32`, from an integer or from `.f64`
  (S:19626–19661); `.ue8m0x2` in `.rz` or `.rp` (S:19675), with or without `.satfinite`, a `.b16` destination (S:19781),
  its `.bf16x2` source not read, and from it to `.bf16x2` in `.rn` only, the destination's type first (S:19657);
  `.e2m3x2` and `.e3m2x2` likewise, `.satfinite` required, and from them to `.f16x2` or `.bf16x2` in `.rn` only
  (S:19638–19652); `cvt.rs` to a pair or four, `.satfinite` required to four (S:19641), `.relu` not read; an integer
  rounding modifier between one type of `.f16`, `.bf16`, `.f32`, `.f64` read, not between `.f16` and `.bf16` or from
  another size (S:19974–19976, S:20079), not with `.sat` on `.bf16` (S:20106–20107), and required to an integer from one
  of them, no pair (S:19850–19854, S:19974).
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

/-! ## E2M3 and E3M2 (each in a byte whose two high bits pad it, S:3473–3487), and UE8M0 to `.bf16x2` -/

/-- `(1, 0.5)`: E2M3 `0x0804` and E3M2 `0x0C08`, `a` in the high byte (S:19750–19755), not `0x0408`, `0x080C`. -/
theorem fp6_order :
    Gives (pair16 "cvt.rn.satfinite.e2m3x2.f32" "3F800000" "3F000000") 0x0804 0x0408 ∧
    Gives (pair16 "cvt.rn.satfinite.e3m2x2.f32" "3F800000" "3F000000") 0x0C08 0x080C := by native_decide

/-- Ties to even: E2M3 `1.0625` is `1` and `1.1875` is `1.25` (`0x080A`, not away from zero, `0x090A`); E3M2 `1.125` is
`1` and `1.375` is `1.5` (`0x0C0E`, not `0x0D0E`). -/
theorem fp6_ties :
    Gives (pair16 "cvt.rn.satfinite.e2m3x2.f32" "3F880000" "3F980000") 0x080A 0x090A ∧
    Gives (pair16 "cvt.rn.satfinite.e3m2x2.f32" "3F900000" "3FB00000") 0x0C0E 0x0D0E := by native_decide

/-- `.satfinite`: `100` and `−∞` are E2M3's largest finite values of their signs, `7.5` and `−7.5`, the sign in bit 5
and the pad bits zero (`0x1F3F`, not a sign in bit 7, `0x1F9F`); a NaN of either sign is E3M2's positive largest, `28`
(`0x1F1F`, S:20120–20121), not its sign kept (`0x1F3F`). The B300 gives these words (T1645). -/
theorem fp6_satfinite :
    Gives (pair16 "cvt.rn.satfinite.e2m3x2.f32" "42C80000" "FF800000") 0x1F3F 0x1F9F ∧
    Gives (pair16 "cvt.rn.satfinite.e3m2x2.f32" "7FC00000" "FFC00000") 0x1F1F 0x1F3F := by native_decide

/-- Back to `.f16x2` and `.bf16x2`: E2M3 `0x1F08` is `7.5` high and `1` low (`0x47803C00`, not `0x3C004780`); a byte's
two pad bits are not read, so `0xC808` is `0x0808`'s `1` and `1` (as on the B300, T1645); E3M2 `0x1F01` is `28` high and
its least subnormal, `2^-4`, low (`0x41E03D80`). -/
theorem fp6_widen :
    Gives "  mov.b16 %rs1, 0x1F08;\n  cvt.rn.f16x2.e2m3x2 %r9, %rs1;\n" 0x47803C00 0x3C004780 ∧
    Gives "  mov.b16 %rs1, 0xC808;\n  cvt.rn.f16x2.e2m3x2 %r9, %rs1;\n" 0x3C003C00 0xBC003C00 ∧
    Gives "  mov.b16 %rs1, 0x1F01;\n  cvt.rn.bf16x2.e3m2x2 %r9, %rs1;\n" 0x41E03D80 0x3D8041E0 := by native_decide

/-- `cvt.rn.bf16x2.ue8m0x2` (S:19657, S:19787–19791; `CvtSrc.scale`): `0x7F80` is `1` high and `2` low (`0x3F804000`,
not `0x40003F80`); code 0 is `2^-127`, a `.bf16` subnormal (`0x0040` each), not flushed to zero; `0xFE01` is `2^127`
and `2^-126`; code `0xFF` is a NaN, its bits left open (the B300 gives `0x7FFF`, T1645). -/
theorem ue8m0_widen :
    Gives "  mov.b16 %rs1, 0x7F80;\n  cvt.rn.bf16x2.ue8m0x2 %r9, %rs1;\n" 0x3F804000 0x40003F80 ∧
    Gives "  mov.b16 %rs1, 0x0000;\n  cvt.rn.bf16x2.ue8m0x2 %r9, %rs1;\n" 0x00400040 0 ∧
    Gives "  mov.b16 %rs1, 0xFE01;\n  cvt.rn.bf16x2.ue8m0x2 %r9, %rs1;\n" 0x7F000080 0x7F800080 ∧
    Float.bf16.round .rn false false ((CvtSrc.scale .ue8m0).ex false 0xFF) = none := by native_decide

/-! ## Stochastic rounding (`cvt.rs`; `Float.Mode.rs`, `AluOp.rs`) -/

/-- `cvt.op %r9, 0f<a>, 0f<b>, rbits` with `rbits = r`. -/
def rs2 (op a b : String) (r : Nat) : String := s!"  mov.b32 %r1, {r};\n  {op} %r9, 0f{a}, 0f{b}, %r1;\n"

/-- `cvt.op %r9, \{x, x, x, x}, rbits` with `rbits = r`, into `%rs1` and read out as a `.u32` when `half`. -/
def rs4 (op x : String) (r : Nat) (half : Bool) : String :=
  let d := if half then "%rs1" else "%r9"
  s!"  mov.b32 %r1, {r};\n  {op} {d}, \{0f{x}, 0f{x}, 0f{x}, 0f{x}}, %r1;\n" ++
    if half then "  cvt.u32.u16 %r9, %rs1;\n" else ""

/-- A pair's element takes its own half of `rbits`, `a` the upper (S:19839–19840): `1 + 2^-8`, half a `.bf16` place,
rounds up with `0x8000` and down with `0x7FFF` (`0x3F813F80`, not the halves exchanged, `0x3F803F81`). `.f16` adds a
half's low 13 bits (S:19835–19837): `1 + 2^-11` rounds down with `0xE000` and up with `0x1000` (`0x3C003C01`, not all
16 bits added, `0x3C013C01`), and `1.5 · 2^-24` between the least two subnormals likewise, down with `0x0FFF` and up
with `0x1000`. A subnormal `.f32` source is not flushed: `(2^22 + 1) · 2^-149` is `64 + 2^-16` places of a subnormal
`.bf16`, kept as `0x0040` with `0` (not flushed, `0x0000`) and carried to `0x0041` by `0xFFFF`; a negative source
rounds away from zero, `-(1 + 2^-8)` to `0xBF81` with `0x8000`. The B300 gives these words (T1645). -/
theorem rs_pairs :
    Gives (rs2 "cvt.rs.bf16x2.f32" "3F808000" "3F808000" 0x80007FFF) 0x3F813F80 0x3F803F81 ∧
    Gives (rs2 "cvt.rs.f16x2.f32" "3F801000" "3F801000" 0xE0001000) 0x3C003C01 0x3C013C01 ∧
    Gives (rs2 "cvt.rs.f16x2.f32" "33C00000" "33C00000" 0x0FFF1000) 0x00010002 0x00020001 ∧
    Gives (rs2 "cvt.rs.bf16x2.f32" "00400001" "BF808000" 0x00008000) 0x0040BF81 0x0000BF81 ∧
    Gives (rs2 "cvt.rs.bf16x2.f32" "00400001" "BF808000" 0xFFFF8000) 0x0041BF81 0x0040BF81 := by native_decide

/-- An overflow is the infinity, the largest `.f32` rounding up past `.bf16`'s largest finite value (`0x7F807F7F`, not
`0x7F7F7F7F`), and under `.satfinite` the largest finite value (`0x7F7F7F7F`). -/
theorem rs_overflow :
    Gives (rs2 "cvt.rs.bf16x2.f32" "7F7FFFFF" "7F7FFFFF" 0x00010000) 0x7F807F7F 0x7F7F7F7F ∧
    Gives (rs2 "cvt.rs.satfinite.bf16x2.f32" "7F7FFFFF" "7F7FFFFF" 0x00010000) 0x7F7F7F7F 0x7F807F7F := by
  native_decide

/-- An element of four takes the 16 bits its pair shares, the higher element reversed (D-RS): with `rbits` `0x00018000`,
`1.0625`, half an E4M3 or E2M3 place, rounds up in `f` (bit 15 of the lower half) and `a` (bit 0 of the upper,
reversed), and down in `e` and `b` (`0x39383839`, not the bits unreversed, `0x38383939`; E2M3 `0x09080809`). Under
`.e2m1x4` the pair `{e, f}` shares bytes 2 and 0, byte 2 above: with `0x00800000`, `1.25`, half an E2M1 place, rounds
up in `f` alone (`0x2223`, not the halves read as above, `0x2222`), and with `1` in `e` alone, its bits reversed
(`0x2232`, not byte 0 above, `0x2222`). The B300 gives these words (T1645). -/
theorem rs_fours :
    Gives (rs4 "cvt.rs.satfinite.e4m3x4.f32" "3F880000" 0x00018000 false) 0x39383839 0x38383939 ∧
    Gives (rs4 "cvt.rs.satfinite.e2m3x4.f32" "3F880000" 0x00018000 false) 0x09080809 0x08080909 ∧
    Gives (rs4 "cvt.rs.satfinite.e2m1x4.f32" "3FA00000" 0x00800000 true) 0x2223 0x2222 ∧
    Gives (rs4 "cvt.rs.satfinite.e2m1x4.f32" "3FA00000" 1 true) 0x2232 0x2222 := by native_decide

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

/-! ## To an integer -/

/-- `2.5` is `2` by `.rni` (even, not `3`), `.rzi` and `.rmi`, `3` by `.rpi`; `3.5` is `4` by `.rni`; `−2.5` is `−2` by
`.rni`, `.rzi` and `.rpi`, `−3` by `.rmi`; each against its neighbour. -/
theorem int_modes :
    Gives (un "cvt.rni.s32.f32" "40200000") 2 3 ∧ Gives (un "cvt.rzi.s32.f32" "40200000") 2 3 ∧
    Gives (un "cvt.rmi.s32.f32" "40200000") 2 3 ∧ Gives (un "cvt.rpi.s32.f32" "40200000") 3 2 ∧
    Gives (un "cvt.rni.s32.f32" "40600000") 4 3 ∧ Gives (un "cvt.rni.s32.f32" "C0200000") 0xFFFFFFFE 0xFFFFFFFD ∧
    Gives (un "cvt.rzi.s32.f32" "C0200000") 0xFFFFFFFE 0xFFFFFFFD ∧
    Gives (un "cvt.rmi.s32.f32" "C0200000") 0xFFFFFFFD 0xFFFFFFFE ∧
    Gives (un "cvt.rpi.s32.f32" "C0200000") 0xFFFFFFFE 0xFFFFFFFD := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- Past the range the nearer end, not the low bits: `±2^32 ± 2^10` to `.s32`; `2^32 + 2^10`, `−1.125` and `−∞` to `.u32`;
`300` to `.u8`, with `.sat` or without, and `.s8`; `+∞` to `.s32`. -/
theorem int_clamp :
    Gives (un "cvt.rzi.s32.f32" "4F800002") 0x7FFFFFFF 0x400 ∧
    Gives (un "cvt.rzi.s32.f32" "CF800002") 0x80000000 0xFFFFFC00 ∧
    Gives (un "cvt.rzi.u32.f32" "4F800002") 0xFFFFFFFF 0x400 ∧
    Gives (un "cvt.rzi.u32.f32" "BF900000") 0 0xFFFFFFFF ∧ Gives (un "cvt.rzi.u32.f32" "FF800000") 0 0xFFFFFFFF ∧
    Gives (un "cvt.rzi.u8.f32" "43960000") 0xFF 0x2C ∧ Gives (un "cvt.rzi.sat.u8.f32" "43960000") 0xFF 0x2C ∧
    Gives (un "cvt.rzi.s8.f32" "43960000") 0x7F 0x2C ∧ Gives (un "cvt.rzi.s32.f32" "7F800000") 0x7FFFFFFF 0x80000000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- A NaN of either sign: from `.f32` `0` in `.s32`, `.u32` and `.s16`, not `1 << (w - 1)`, which it is in `.s64` and
`.u64`, and from `.f64` in `.s32`, `.u32` and, its sign extended, `.s16`; from `.f16` and `.bf16` `0` in `.s32`. -/
theorem int_nan :
    Gives (un "cvt.rzi.s32.f32" "7FC00000") 0 0x80000000 ∧ Gives (un "cvt.rzi.u32.f32" "FFC00000") 0 0x80000000 ∧
    Gives (un "cvt.rzi.s16.f32" "7FC00000") 0 0xFFFF8000 ∧
    Gives "  cvt.rzi.s64.f32 %rd1, 0f7FC00000;\n  mov.b64 {%r1, %r9}, %rd1;\n" 0x80000000 0 ∧
    Gives "  cvt.rzi.u64.f32 %rd1, 0fFFC00000;\n  mov.b64 {%r1, %r9}, %rd1;\n" 0x80000000 0 ∧
    Gives "  cvt.rzi.s32.f64 %r9, 0d7FF8000000000000;\n" 0x80000000 0 ∧
    Gives "  cvt.rzi.u32.f64 %r9, 0dFFF8000000000000;\n" 0x80000000 0 ∧
    Gives "  cvt.rzi.s16.f64 %r9, 0d7FF8000000000000;\n" 0xFFFF8000 0x8000 ∧
    Gives "  mov.b16 %rs1, 0x7E00;\n  cvt.rzi.s32.f16 %r9, %rs1;\n" 0 0x80000000 ∧
    Gives "  mov.b16 %rs1, 0x7FC0;\n  cvt.rzi.s32.bf16 %r9, %rs1;\n" 0 0x80000000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- In a 32-bit register `−2.5` to `.s16` is `−2` in 32 bits, not `0xFFFE`, and `40000` to `.u16` `0x9C40`, not its top
bit extended; a `.s32` in 64 bits has the sign in its high word. -/
theorem int_wide :
    Gives (un "cvt.rzi.s16.f32" "C0200000") 0xFFFFFFFE 0xFFFE ∧
    Gives (un "cvt.rzi.u16.f32" "471C4000") 0x9C40 0xFFFF9C40 ∧
    Gives "  cvt.rzi.s32.f32 %rd1, 0fC0200000;\n  mov.b64 {%r1, %r9}, %rd1;\n" 0xFFFFFFFF 0 ∧
    Gives "  cvt.rzi.u32.f32 %rd1, 0f4F000000;\n  mov.b64 {%r1, %r9}, %rd1;\n" 0 0xFFFFFFFF := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

/-- The least positive subnormal is `1` up, `0` when flushed; its negative `−1` down, `0` when flushed. -/
theorem int_ftz :
    Gives (un "cvt.rpi.s32.f32" "00000001") 1 0 ∧ Gives (un "cvt.rpi.ftz.s32.f32" "00000001") 0 1 ∧
    Gives (un "cvt.rmi.s32.f32" "80000001") 0xFFFFFFFF 0 ∧ Gives (un "cvt.rmi.ftz.s32.f32" "80000001") 0 0xFFFFFFFF := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

/-- `.f64`'s least number above one half is nearest `1`; `.f16`'s `2.5` is `2` and `.bf16`'s `−2.5` down is `−3`. -/
theorem int_types :
    Gives "  cvt.rni.s32.f64 %r9, 0d3FE0000000000001;\n" 1 0 ∧
    Gives "  mov.b16 %rs1, 0x4100;\n  cvt.rni.s32.f16 %r9, %rs1;\n" 2 3 ∧
    Gives "  mov.b16 %rs1, 0xC020;\n  cvt.rmi.s32.bf16 %r9, %rs1;\n" 0xFFFFFFFD 0xFFFFFFFE := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

/-! ## Spellings -/

theorem spellings :
    verdict "  cvt.rna.tf32.f32 %r1, %f1;\n" = "refused" ∧
    verdict "  cvt.rz.satfinite.relu.tf32.f32 %r1, %f1;\n" = "read" ∧
    verdict "  cvt.rm.tf32.f32 %r1, %f1;\n" = "fail" ∧
    verdict "  cvt.rn.f32.tf32 %f1, %r1;\n" = "refused" ∧
    verdict "  cvt.pack.sat.s8.s32.b32 %r1, %r2, %r3, %r1;\n" = "read" ∧
    verdict "  cvt.pack.s8.s32.b32 %r1, %r2, %r3, %r1;\n" = "fail" ∧
    verdict "  cvt.rn.relu.satfinite.scaled::n2::ue8m0.bf16x2.e5m2x2 %r1, %h1, %h2;\n" = "read" ∧
    verdict "  cvt.rn.satfinite.bf16x2.e4m3x2 %r1, %h1;\n" = "read" ∧
    verdict "  cvt.rn.scaled::n2::ue8m0.f16x2.e4m3x2 %r1, %h1, %h2;\n" = "fail" ∧
    verdict "  cvt.rn.scaled::n2::ue8m0.f16x2.e4m3x2 %r1, %h1;\n" = "fail" ∧
    verdict "  cvt.rn.scaled::n2::ue8m0.bf16x2.e4m3x2 %r1, %h1;\n" = "read" ∧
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
    verdict "  cvt.rzi.s32.f32 %r1, %f2;\n" = "read" ∧
    verdict "  cvt.s32.f32 %r1, %f2;\n" = "fail" ∧ verdict "  cvt.rz.s32.f32 %r1, %f2;\n" = "fail" ∧
    verdict "  cvt.rzi.s32.f16x2 %r1, %r2;\n" = "fail" ∧ verdict "  cvt.rzi.ftz.s32.f16 %r1, %h2;\n" = "fail" ∧
    verdict "  cvt.rn.satfinite.e2m3x2.f32 %h1, %f1, %f2;\n" = "read" ∧
    verdict "  cvt.rz.satfinite.e3m2x2.f32 %h1, %f1, %f2;\n" = "read" ∧
    verdict "  cvt.rn.e3m2x2.f32 %h1, %f1, %f2;\n" = "fail" ∧
    verdict "  cvt.rn.f16x2.e2m3x2 %r1, %h1;\n" = "read" ∧
    verdict "  cvt.rn.bf16x2.ue8m0x2 %r1, %h1;\n" = "read" ∧
    verdict "  cvt.rz.bf16x2.ue8m0x2 %r1, %h1;\n" = "fail" ∧
    verdict "  cvt.rn.ue8m0x2.bf16x2 %r1, %h1;\n" = "fail" ∧
    verdict "  cvt.rn.satfinite.e2m3x2.e3m2x2 %h1, %h2;\n" = "fail" ∧
    verdict "  cvt.rz.f16x2.e2m3x2 %r1, %h1;\n" = "fail" ∧
    verdict "  cvt.rs.f16x2.f32 %r1, %f1, %f2, %r2;\n" = "read" ∧
    verdict "  cvt.rs.satfinite.e4m3x4.f32 %r1, {%f1, %f2, %f1, %f2}, %r2;\n" = "read" ∧
    verdict "  cvt.rs.satfinite.e2m1x4.f32 %h1, {%f1, %f2, %f1, %f2}, %r2;\n" = "read" ∧
    verdict "  cvt.rs.e4m3x4.f32 %r1, {%f1, %f2, %f1, %f2}, %r2;\n" = "fail" ∧
    verdict "  cvt.rs.relu.bf16x2.f32 %r1, %f1, %f2, %r2;\n" = "fail" ∧
    verdict "  cvt.rn.satfinite.e4m3x4.f32 %r1, {%f1, %f2, %f1, %f2};\n" ≠ "read" := by native_decide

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

/-! ## `.tf32`, `cvt.pack` and `.scaled::n2::ue8m0` (T1660) -/

/-- `cvt.{rn,rz}.tf32.f32` puts the code in the high 19 bits, the low 13 zero (`Float.tf32`, `Fmt.round`): `1 + 2^-11`,
a tie, is `1.0`, `0x3f800000` (not the code at bit 0, `0x1fc00`); `1 + 3·2^-11` is `1 + 2^-9` under `.rn`, ties to
even, and `1 + 2^-10` under `.rz`; the tie past the largest value an infinity under `.rn` and the largest value,
`0x7f7fe000`, under `.rz` and `.satfinite`; `−1` is `+0` under `.relu`. -/
theorem tf32_round :
    Gives (un "cvt.rn.tf32.f32" "3F801000") 0x3F800000 0x1FC00 ∧
    Gives (un "cvt.rn.tf32.f32" "3F803000") 0x3F804000 0x3F802000 ∧
    Gives (un "cvt.rz.tf32.f32" "3F803000") 0x3F802000 0x3F804000 ∧
    Gives (un "cvt.rn.tf32.f32" "7F7FF000") 0x7F800000 0x7F7FE000 ∧
    Gives (un "cvt.rz.tf32.f32" "7F7FF000") 0x7F7FE000 0x7F800000 ∧
    Gives (un "cvt.rn.satfinite.tf32.f32" "7F7FF000") 0x7F7FE000 0x7F800000 ∧
    Gives (un "cvt.rn.relu.tf32.f32" "BF800000") 0 0xBF800000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- `cvt.pack.sat.{s8,u8}.s32.b32 d, a, b, c` and `cvt.pack.sat.u16.s32 d, a, b` with the registers `a`, `b`, `c`. -/
def packP (op : String) (a b c : Nat) : String :=
  s!"  mov.u32 %r1, {a};\n  mov.u32 %r2, {b};\n  mov.u32 %r3, {c};\n  {op} %r9, %r1, %r2, %r3;\n"

/-- `cvt.pack.sat` (S:20437–20510): `a` and `b` each clamped to the type's range, `b` low, `a` above it, `c`'s low bits
above both: `.s8` of `−300`, `200` and `0x1234` is `0x1234807f`, not the semantics block read literally, where the
second assignment leaves `a` unclamped below (`0x1234d47f`), which the B300 refuted (T1660); `.u8` of `−5` and `300`
is `0x123400ff` (not `0x1234fbff`); `.u16`, without `c`, of `−5` and `70000` is `0xffff`, `a` high (not `0xffff0000`). -/
theorem pack_sat :
    Gives (packP "cvt.pack.sat.s8.s32.b32" 0xFFFFFED4 200 0x1234) 0x1234807F 0x1234D47F ∧
    Gives (packP "cvt.pack.sat.u8.s32.b32" 0xFFFFFFFB 300 0x1234) 0x123400FF 0x1234FBFF ∧
    Gives "  mov.u32 %r1, 0xFFFFFFFB;\n  mov.u32 %r2, 70000;\n  cvt.pack.sat.u16.s32 %r9, %r1, %r2;\n" 0xFFFF 0xFFFF0000 := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

/-- `cvt…scaled::n2::ue8m0.bf16x2.e4m3x2 d, a, s` with the 16-bit registers `a` and `s`. -/
def scaledP (op : String) (a sc : Nat) : String :=
  s!"  mov.b16 %rs1, {a};\n  mov.b16 %rs2, {sc};\n  {op} %r9, %rs1, %rs2;\n"

/-- `.scaled::n2::ue8m0` (S:19640, S:19716–19722, S:19821–19831): each element times two to its own byte of `s` less
127, the high element by the high byte: `1.0` and `1.0` by `0x81` and `0x80` are `4.0` high and `2.0` low
(`0x40804000`, not the bytes exchanged, `0x40004080`); `448` by `2^127` overflows to the infinity, or under `.satfinite`
the largest value (`0x7f7f`); `−1` is `+0` under `.relu` (not `0xbf80`); as the B300 gives (T1660). -/
theorem scaled :
    Gives (scaledP "cvt.rn.scaled::n2::ue8m0.bf16x2.e4m3x2" 0x3838 0x8180) 0x40804000 0x40004080 ∧
    Gives (scaledP "cvt.rn.scaled::n2::ue8m0.bf16x2.e4m3x2" 0x7E38 0xFE7F) 0x7F803F80 0x7F7F3F80 ∧
    Gives (scaledP "cvt.rn.satfinite.scaled::n2::ue8m0.bf16x2.e4m3x2" 0x7E38 0xFE7F) 0x7F7F3F80 0x7F803F80 ∧
    Gives (scaledP "cvt.rn.relu.scaled::n2::ue8m0.bf16x2.e4m3x2" 0xB838 0x7F7F) 0x3F80 0xBF803F80 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

#print axioms tf32_round
#print axioms pack_sat
#print axioms scaled
#print axioms relu_f16
#print axioms relu_nan
#print axioms relu_pair
#print axioms relu_e2m1
#print axioms e2m1_order
#print axioms fp6_order
#print axioms fp6_ties
#print axioms fp6_satfinite
#print axioms fp6_widen
#print axioms ue8m0_widen
#print axioms rs_pairs
#print axioms rs_overflow
#print axioms rs_fours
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
#print axioms int_modes
#print axioms int_clamp
#print axioms int_nan
#print axioms int_wide
#print axioms int_ftz
#print axioms int_types
#print axioms spellings

end Lachesis.CvtTest
