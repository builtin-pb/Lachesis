import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog
import FloatLib.Floats.Formats.BinaryInterchange.Model.Carrier

/-!
# Floating-point values

This module defines how the model computes on floating-point elements, in the register computations (`AluOp.flt`, `fcvt`
and `fsetp`, `Model/Alu.lean`) and in each element of an MMA (`Model/Numerics.lean`, D15). It follows one rule of
PTX: "Instructions that support rounding modifiers are IEEE-754 compliant" (S:11208).

1. **Exact values.** An element read in its format (`Fmt`) is a NaN, a signed infinity or a signed number `n / d · 2^q`
   (`Ex`, `Fmt.ex`); a zero keeps its sign. Under `.ftz` a subnormal is the zero of its sign (S:11208–11213). The
   formats, `.f16` to `.e2m1`, are defined here once.
2. **The operation** is computed exactly (`Arith.eval`): a sum, difference, product, fused product and sum (no rounding
   between, S:11964), quotient, square root, negation, magnitude, the larger or smaller operand (PTX's `max_num` and
   `max_nan`, with +0 above −0, S:12553–12583), or the operand rounded to an integral value (`cvt.rni`, S:20078–20080).
   IEEE 754's special cases and signs of zero come with it.
3. **One rounding** (`Fmt.round`) takes the exact result into the destination format in the instruction's mode (`Mode`,
   S:11644–11661). Under `.ftz`, a result below the least normal after rounding is the zero of its sign (tininess after
   rounding, as on the machines: T030, T085, T1481). An overflow is the infinity, or the largest finite value where the
   mode rounds away from that infinity or under `.satfinite` (S:20115–20124). `.sat` clamps the exact result to [+0, 1]
   and a NaN to +0 (S:11215–11216); clamping before rounding equals clamping after, since 0 and 1 are representable and
   rounding is monotone. `.ue8m0`, which keeps no sign and no fraction, is not a `Fmt`: it has its own rounding
   (`ue8m0`), and with `.ue4m3` it is a block scale factor's format (`Scale`).
4. **NaNs.** A NaN result is any NaN of the format, which PTX leaves unspecified (S:11218–11219, S:12372,
   S:13583–13584), except where PTX names the canonical NaN (`max`, `min` under `.NaN`, S:12406, S:12538), whose bits
   are the machines' (`Fmt.canon`), and under `.satfinite` into a format without a NaN, where it is the largest finite
   value (S:20120–20121).
5. **Comparisons** (`setp`, `set`) order exact values, with −0 equal to +0 and a NaN unordered (`Ex.cmp`). Each of PTX's
   comparisons is the set of outcomes it holds on (`Rel`; Tables 23–25, S:7847–7935).

The rounding is this module's own (`Fmt.mag`). FloatLib supplies the formats' layouts and constants, not its arithmetic:
that would have to be trusted through its runtime code or its proofs' specification, and would still need this module
for `.ftz`, `.sat`, `.satfinite`, PTX's NaN rule and the MMA's measured overflow.
-/

namespace Lachesis.Float

open FloatLib.Floats.Formats.BinaryInterchange

/-! ## Formats and their elements -/

/-- A floating-point format: its exponent and fraction widths and special codes (FloatLib's `FloatFormat`), and the
bits around an element that its reader ignores: `low` below it, 13 for `.tf32`, which is read from a 32-bit register,
and `high` above it, 2 for `.e2m3` and `.e3m2`, each held in a byte "where each .b8 element has 6-bit floating point
value and 2 MSB bits padded with zeros" (S:3473–3487); 0 for every other format. -/
structure Fmt extends FloatFormat where
  low : Nat := 0
  high : Nat := 0
  deriving DecidableEq, Repr

/-- The width an element occupies: for `.tf32`, its 32-bit register; for `.e2m3` and `.e3m2`, a byte. -/
def Fmt.bits (f : Fmt) : Nat := f.bitWidth + f.low + f.high

/-! The formats (S:3433–3487): `.f16`, `.bf16`, `.tf32` (read in a 32-bit register's high 19 bits), `.f32`,
`.f64`, `.e4m3` (no infinity, one NaN code per sign, S:3446–3451), `.e5m2`, `.e2m1` (two exponent bits and one
fraction bit, no infinity and no NaN, S:3466–3471: every code a number; FloatLib's layout, the OCP MX one, bias 1, its
largest value 6), and `.e2m3` and `.e3m2` (two exponent bits and three fraction bits, three and two, likewise without
infinity or NaN, S:3473–3487; the OCP MX layouts, biases 1 and 3, largest values 7.5 and 28). -/
def f16 : Fmt := { toFloatFormat := .binary16 }
def bf16 : Fmt := { toFloatFormat := .bfloat16 }
def tf32 : Fmt := { toFloatFormat := .tf32, low := 13 }
def f32 : Fmt := { toFloatFormat := .binary32 }
def f64 : Fmt := { toFloatFormat := .binary64 }
def e4m3 : Fmt := { toFloatFormat := .e4m3 }
def e5m2 : Fmt := { toFloatFormat := .e5m2 }
def e2m1 : Fmt := { toFloatFormat := .e2m1 }
-- each in a byte, its two high bits padding (S:3473–3480)
def e2m3 : Fmt := { toFloatFormat := .e2m3, high := 2 }
-- (S:3481–3487)
def e3m2 : Fmt := { toFloatFormat := .e3m2, high := 2 }

/-- A term of a sum, `sig · 2^(exp − frac)`: a signed significand `sig` and MMA-Sim's raw exponent `exp`, the exponent
of the significand's place `2^frac`. -/
structure Term where
  sig : Int
  exp : Int
  frac : Nat
  deriving DecidableEq, Repr

/-- A product: significands multiply, raw exponents add (the MMA's products, `Numerics.dot`). -/
def Term.mul (x y : Term) : Term := ⟨x.sig * y.sig, x.exp + y.exp, x.frac + y.frac⟩

/-- Bits `x` in FloatLib's layout of `f`, with the ignored low and high bits dropped. -/
def Fmt.model (f : Fmt) (x : Nat) : Model f.toFloatFormat := .ofNatBits (x / 2 ^ f.low)

/-- The number bits `x` encode, as a term, in IEEE 754's layout with the format's special codes; none for a NaN or an
infinity. -/
def Fmt.decode (f : Fmt) (x : Nat) : Option Term :=
  let v := f.model x
  let sig : Int := (if v.expField == 0 then 0 else 2 ^ f.fracWidth) + v.fracField
  if v.isNaN || v.isInfinite then none
  else some ⟨if v.signBit then -sig else sig, ((max v.expField 1 : Nat) : Int) - f.exponentBias, f.fracWidth⟩

/-- The sign bit of the bits `neg` names (S:3433–3464), and the largest finite magnitude's bits. -/
def Fmt.sign (f : Fmt) (neg : Bool) : Nat := if neg then f.signMaskNat else 0
def Fmt.maxFin (f : Fmt) : Nat := (Model.maxFinite f.toFloatFormat false).toNatBits

/-- The infinity of sign `neg`, `none` in a format without one (`.e4m3`). -/
def Fmt.inf (f : Fmt) (neg : Bool) : Option Nat := (Model.infinity? f.toFloatFormat neg).map (·.toNatBits)

/-- The canonical NaN, which PTX names (S:12406, S:12538) but does not encode: every bit set but the sign, the word the
machines write (`0x7fffffff` for `.f32`, T1112; `0x7fff` for `.f16` and `.bf16`, T1459; `cvt`'s NaN in each format,
T983). -/
def Fmt.canon (f : Fmt) : Nat := f.signMaskNat - 1

/-! ## Exact values and the rounding -/

/-- A rounding direction (S:11644–11661): to nearest, ties to even (`.rn`); toward zero (`.rz`); toward −∞ (`.rm`);
toward +∞ (`.rp`); or stochastic (`.rs`), away from zero when the "integer addition of the supplied random bits" to the
discarded bits carries out of them (S:20073–20076): the `w` random bits `r` are added just below the last place kept,
so the value rounds away when its discarded fraction plus `r / 2^w` reaches one (T1645). -/
inductive Mode | rn | rz | rm | rp | rs (w r : Nat)
  deriving DecidableEq, Repr

/-- An exact value: a NaN, PTX's canonical one when `canon` (S:12406, S:12538) and otherwise one PTX leaves unspecified
(S:11218–11219); an infinity; or the number `n / d · 2^q` (`d > 0`). Numbers and infinities carry their sign `neg`,
zeros included. -/
inductive Ex
  | nan (canon : Bool)
  | inf (neg : Bool)
  | num (neg : Bool) (n d : Nat) (q : Int)
  deriving DecidableEq, Repr

/-- Element bits `x` of `f` as an exact value. With `ftz`, a subnormal is the zero of its sign (S:11208–11213). -/
def Fmt.ex (f : Fmt) (ftz : Bool) (x : Nat) : Ex :=
  let v := f.model x
  match f.decode x with
  | some t => .num v.signBit (if ftz && t.sig.natAbs < 2 ^ t.frac then 0 else t.sig.natAbs) 1 (t.exp - t.frac)
  | none => if v.isNaN then .nan false else .inf v.signBit

/-- Magnitude of `n / d · 2^k` rounded to an integer, with sign `neg` (S:11644–11661, S:19972–19994).
The exponent shifts the numerator or denominator. An exact result never steps up. -/
def Mode.rint (m : Mode) (neg : Bool) (n d : Nat) (k : Int) : Nat :=
  let N := n * 2 ^ k.toNat
  let D := d * 2 ^ (-k).toNat
  let r := N / D
  let t := N % D
  let up := t != 0 && match m with
    | .rn => D < 2 * t || (2 * t == D && r % 2 == 1)
    | .rz => false
    | .rm => neg
    | .rp => !neg
    | .rs w x => (2 ^ w - x) * D ≤ 2 ^ w * t
  r + up.toNat

/-- The magnitude's bits of `n / d · 2^q` (`n`, `d` positive, sign `neg`) rounded in mode `m` to `f`'s fraction bits
below its leading place. There is no largest exponent: an overflowing value gives bits past `f.maxFin`. Without `ftz`,
the leading place is taken no lower than the least normal exponent's, which gives the subnormals. With `ftz` there is no
least exponent, and a result below the least normal after rounding is zero: PTX flushes a subnormal result
(S:11208–11213), read as the rounded one (tininess after rounding). T085 shows tininess after rounding, not before, for
directed `mul.ftz.f32`, and a B300 run shows it for `mul.rn.ftz.f32` and `fma.rn.ftz.f32`; ptxas 12.9 and 13.3 compile
`cvt.{rn,rz,rm,rp}.ftz.f32.f64` with that threshold. The two never differ for a sum, exact so low, or a quotient, which
rounds to the least normal only from above it. The half-precision operations are untested.
Tests: `litmus/numerics/ftz-rn-mul-fma-tiny-after-rounding-keeps-least-normal.litmus`. -/
def Fmt.mag (f : Fmt) (m : Mode) (neg ftz : Bool) (n d : Nat) (q : Int) : Nat :=
  let a := n.log2
  let b := d.log2
  -- the leading place `2^e`, `e = ⌊log₂ (n / d · 2^q)⌋`, and the place the rounding keeps the fraction bits below
  let e : Int := (a : Int) - b - (if n * 2 ^ b < d * 2 ^ a then 1 else 0) + q
  let lead := if ftz then e else max e (1 - (f.exponentBias : Int))
  let sig := m.rint neg n d (q - lead + f.fracWidth)
  -- the biased exponent times the fraction's unit plus the significand: the encoding, past the least normal's too
  let v : Int := (lead + f.exponentBias - 1) * 2 ^ f.fracWidth + sig
  if ftz && v < 2 ^ f.fracWidth then 0 else v.toNat

/-- Exact value `x` rounded into `f` in mode `m` (`Fmt.mag`), with `.ftz` and `.satfinite` (`sf`). An overflow is the
infinity of its sign (`Fmt.inf`), or the largest finite value where the mode rounds away from that infinity (`.rz`,
`.rm` of a positive value, `.rp` of a negative one: IEEE 754 §7.4) or under `.satfinite`, which also takes an infinity
there (S:20115–20124). A zero keeps its sign. A canonical NaN gives `Fmt.canon`; an unspecified one gives `none`,
meaning any NaN of `f` (`AluOp.lanes`), but under `.satfinite` into a format without a NaN (`.e2m1`, `.e2m3`, `.e3m2`)
the positive largest finite value: "NaN results are converted to positive MAX_NORM" (S:20120–20121). An overflow in a
format without an infinity also gives `none`; only `.satfinite` conversions reach such a format (S:19862–19866). The
code lies above the `low` bits its reader ignores (`Fmt.model`), which are zero (an unspecified NaN, `none`, may have
any): on the B300, `cvt.rn.tf32.f32` and
`cvt.rz.tf32.f32` cleared the 13 low bits of every result, the canonical NaN `0x7fffe000` included (T1660). -/
def Fmt.round (f : Fmt) (m : Mode) (ftz sf : Bool) (x : Ex) : Option Nat :=
  (match x with
  | .nan c => if c then some f.canon else if sf && !f.supportsNaN then some f.maxFin else none
  | .inf neg => if sf then some (f.sign neg + f.maxFin) else f.inf neg
  | .num neg n d q =>
    let b := if n = 0 then 0 else f.mag m neg ftz n d q
    if b ≤ f.maxFin then some (f.sign neg + b)
    else if sf || m == Mode.rz || m == (if neg then Mode.rp else Mode.rm) then some (f.sign neg + f.maxFin) else f.inf neg).map
    (· * 2 ^ f.low)

namespace Ex

/-- The sign. -/
def isNeg : Ex → Bool
  | .num s .. | .inf s => s
  | .nan _ => false

/-- Set the sign of a number or infinity (`neg` flips it, `abs` clears it, S:12353, S:12299).
A NaN gives an unspecified NaN (S:12372, S:12318, S:14160). PTX passes a `.f64` NaN through `abs` unchanged,
which the model reads as any NaN (D-FL, `AluOp.unspec`). -/
def withSign (s : Bool) : Ex → Ex
  | .nan _ => .nan false
  | .inf _ => .inf s
  | .num _ n d q => .num s n d q

/-- The signed numerator `±n · d' · 2^k` of `±(n / d) · 2^k` over the common denominator `d · d'`. -/
def over (s : Bool) (n d' : Nat) (k : Int) : Int := (if s then -1 else 1) * (n * d' * 2 ^ k.toNat : Nat)

/-- `x + y` (IEEE 754 §6.1, §6.3): a NaN, or infinities of opposite signs, give a NaN; an exact zero sum of operands of
opposite signs is +0, or −0 rounding toward −∞ (`m`), and of operands of one sign that sign. -/
def add (m : Mode) : Ex → Ex → Ex
  | .nan _, _ | _, .nan _ => .nan false
  | .inf s, .inf t => if s == t then .inf s else .nan false
  | .inf s, .num .. | .num .., .inf s => .inf s
  | .num s n d q, .num t n' d' q' =>
    let e := min q q'
    let v := over s n d' (q - e) + over t n' d (q' - e)
    .num (if v = 0 then (if s == t then s else m == .rm) else decide (v < 0)) v.natAbs (d * d') e

/-- `x · y`: an infinity times a zero is a NaN; the sign is the operands' signs' product. -/
def mul : Ex → Ex → Ex
  | .nan _, _ | _, .nan _ => .nan false
  | .inf s, .inf t => .inf (s != t)
  | .inf s, .num t n _ _ | .num t n _ _, .inf s => if n = 0 then .nan false else .inf (s != t)
  | .num s n d q, .num t n' d' q' => .num (s != t) (n * n') (d * d') (q + q')

/-- `x / y`: two infinities, two zeros or a NaN give a NaN; a nonzero number over a zero an infinity; the sign is the
operands' signs' product. -/
def div : Ex → Ex → Ex
  | .nan _, _ | _, .nan _ | .inf _, .inf _ => .nan false
  | .inf s, .num t .. => .inf (s != t)
  | .num s .., .inf t => .num (s != t) 0 1 0
  | .num s n d q, .num t n' d' q' =>
    if n' = 0 then (if n = 0 then .nan false else .inf (s != t)) else .num (s != t) (n * d') (d * n') (q - q')

/-- `√x`: `−∞` and the negative numbers give a NaN, `±0` keeps its sign, and `+∞` gives `+∞` (S:12882–12909). A positive
root is truncated to 64 binary places, plus half a unit of the last place where the truncation is inexact. `Fmt.round`
rounds this value as it would the exact root: in units of `2^(q/2)` a float's root has its leading place at 1 or above,
and no format keeps more than 52 fraction bits. -/
def sqrt : Ex → Ex
  | .inf false => .inf false
  | .num s 0 _ _ => .num s 0 1 0
  | .num false n d q =>
    let m := n * d * 2 ^ (q % 2).toNat * 4 ^ 64
    let r := m.sqrt
    .num false (2 * r + if r * r = m then 0 else 1) (d * 2 ^ 65) (q / 2)
  | _ => .nan false

/-- The order of `x` and `y`, `none` when one is a NaN (unordered); −0 equals +0 (S:7847–7935). -/
def cmp : Ex → Ex → Option Ordering
  | .nan _, _ | _, .nan _ => none
  | .inf s, .inf t => some (if s == t then .eq else if s then .lt else .gt)
  | .inf s, .num .. => some (if s then .lt else .gt)
  | .num .., .inf t => some (if t then .gt else .lt)
  | .num s n d q, .num t n' d' q' =>
    let e := min q q'
    some (compare (over s n d' (q - e)) (over t n' d (q' - e)))

/-- PTX's `max` (`hi`) or `min` of `x` and `y` (S:12553–12583): a NaN gives way to the other operand (`max_num`), two
give a NaN, or under `.NaN` (`nan`) one makes the result the canonical NaN (`max_nan`, S:12406, S:12538); of equal
operands +0 is the larger ("+0.0 > -0.0 here"). In the left fold `y` is always a decoded operand
(`Fmt.ex`), so returning it when both are NaNs leaves the payload open. -/
def pick (hi nan : Bool) (x y : Ex) : Ex :=
  match x.cmp y with
  | none => if nan then .nan true else if x matches .nan _ then y else x
  | some .lt => if hi then y else x
  | some .gt => if hi then x else y
  | some .eq => if hi == x.isNeg then y else x

/-- `.sat`: `x` clamped to [0.0, 1.0], and a NaN to +0 (S:11215–11216): the larger of `x` and +0, then the smaller of it and
1 (`pick`: a NaN gives way, and +0 is above −0, S:12563). No hardware record decides −0. -/
def sat (x : Ex) : Ex := (x.pick true false (.num false 0 1 0)).pick false false (.num false 1 1 0)

end Ex

/-- Exact value `x` converted to `.ue8m0` (S:3489–3494): "an 8-bit unsigned floating-point format with 8 bits for
exponent and 0 bits for mantissa", with no infinity and the one NaN `0xff`. Code `c` below `0xff` is the number
`2^(c − 127)`: the code `0x7f` is "value 1" (S:19721). It has no sign, no fraction and so no zero; FloatLib's layouts
all have a sign bit and a fraction bit, so it is no `Fmt`, and this is its rounding.

The conversion takes `x`'s magnitude (`Ex.withSign`): `.satfinite` measures "the absolute value of input (ignoring
sign)", giving "a positive MAX_NORM in .ue8m0x2 ... for which the destination sign is not supported" (S:20122–20124),
and the model reads a number within range the same way (D-UE8). The magnitude rounds up (`up`, `.rp`) to the least code
whose number is at least it, or down (`.rz`) to the greatest at most it, PTX's two modes here (`.frnd3`, S:19675). A
magnitude below `2^-127`, zero included, which no code reaches downward, is the least number, `2^-127` (code 0; D-UE8).
Above `2^127` upward, or an infinity, has no code: under `.satfinite` it is the largest, `0xfe` (S:20122–20124), and
without it the NaN (D-UE8), as `Fmt.round` gives an overflow in a format without an infinity any NaN. A NaN gives the
NaN (S:20118–20119).

Departure from PTX (choice, looser): D-UE8. A zero and a magnitude below `2^-127` give code 0, a negative number within
range its magnitude's code, and without `.satfinite` an infinity and a magnitude rounded past `2^127` the NaN. PTX gives
no case for these, so a program may rely on a code another machine would not give. PTX: S:19655, S:19675, S:20115–20124. Basis: NVIDIA's
header for the same conversion, `cuda_fp8.h` of CUDA 13.3 (lines 384–393, `__nv_cvt_bfloat16raw_to_e8m0`, whose rule
`__nv_cvt_float_to_e8m0` shares): the "absolute value is rounded to the closest power of two in the direction specified",
a result below 2^-127 is "clipped to 2^-127", and one above 2^127 converts to NaN unless saturated. No hardware record has
this conversion. Tests: `Tests/Cvt.lean`, `ue8m0_tiny`, `ue8m0_negative`, `ue8m0_overflow`. -/
def ue8m0 (up sf : Bool) (x : Ex) : Nat :=
  let num := fun (c : Nat) => Ex.num false 1 1 ((c : Int) - 127)
  match x.withSign false with
  | .nan _ => 0xff
  | .inf _ => if sf then 0xfe else 0xff
  | y =>
    if up then ((List.range 255).find? fun c => y.cmp (num c) != some .gt).getD (if sf then 0xfe else 0xff)
    else ((List.range 255).reverse.find? fun c => y.cmp (num c) != some .lt).getD 0

/-- The formats of a block-scaled MMA's scale factors, one byte each: `.ue8m0` (S:3489–3494), whose code `c` below
`0xff` is the number `2^(c − 127)` (the codes `ue8m0` converts into), and `.ue4m3`, "a 7-bit unsigned floating-point
format with 4 bits for exponent and 3 bits for mantissa" (S:3496–3501), `.e4m3` without its sign. Each has one NaN,
`0xff` and `0x7f`. -/
inductive Scale | ue8m0 | ue4m3
  deriving DecidableEq, Repr

/-- The number scale-factor byte `x` encodes, as a term; none for the NaN. A `.ue4m3` byte is read in its low 7 bits:
PTX pads its "MSB bit" with zero (S:3500–3501), and on the B300 a block-scaled MMA ignored it, as MMA-Sim does
(`truncate_e4m3_to_ue4m3`); reading it as a sign mispredicted 61,335 or more cells in each configuration (T1570). -/
def Scale.decode : Scale → Nat → Option Term
  | .ue8m0, x => if x = 0xff then none else some ⟨1, (x : Int) - 127, 0⟩
  | .ue4m3, x => e4m3.decode (x % 128)

/-! ## The computations -/

/-- An element operation (S:11605–12654, S:13557–14414): its operands' exact values in, the exact result out. -/
inductive Arith
  /-- `x + y` (S:11605–11718, S:13587–13696). -/
  | add
  /-- `x − y` (S:11719–11832, S:13697–13807). -/
  | sub
  /-- `x · y` (S:11833–11947, S:13808–13918). -/
  | mul
  /-- `x · y + z`, one rounding (S:11948–12058, S:13919–14046). -/
  | fma
  /-- `x / y` (S:12185–12282). -/
  | div
  /-- `√x` (S:12854–12974). -/
  | sqrt
  /-- `−x` (S:12337–12389, S:14047–14113). -/
  | neg
  /-- `|x|` (S:12283–12336, S:14114–14180). -/
  | abs
  /-- `max` (`hi`) or `min` of `k` operands, folded from the left (S:12577–12594), a NaN absorbing under `.NaN`. -/
  | pick (hi nan : Bool) (k : Nat)
  /-- `x` rounded to an integral value in the instruction's mode, `cvt.{rni,rzi,rmi,rpi}` between one floating-point
  type (S:19972–19994, S:20078–20080). -/
  | rint
  deriving DecidableEq, Repr

def Arith.arity : Arith → Nat
  | .add | .sub | .mul | .div => 2
  | .fma => 3
  | .sqrt | .neg | .abs | .rint => 1
  | .pick _ _ k => k

/-- The exact result on operands `xs` (of `o.arity`), rounding mode `m` fixing an exact zero sum's sign and `rint`'s
direction. An integral conversion preserves the sign of zero and infinities (S:20078–20080,
IEEE 754 §5.9). The integer fits the source format exactly. Either the input's last place is at least one or the
integer is at most `2^frac`. A NaN is unspecified (S:11218–11219). -/
def Arith.eval (m : Mode) : Arith → List Ex → Ex
  | .add, [x, y] => x.add m y
  | .sub, [x, y] => x.add m (y.withSign !y.isNeg)
  | .mul, [x, y] => x.mul y
  | .fma, [x, y, z] => (x.mul y).add m z
  | .div, [x, y] => x.div y
  | .sqrt, [x] => x.sqrt
  | .neg, [x] => x.withSign !x.isNeg
  | .abs, [x] => x.withSign false
  | .pick hi nan _, x :: xs => xs.foldl (Ex.pick hi nan) x
  | .rint, [.inf s] => .inf s
  | .rint, [.num s n d q] => .num s (m.rint s n d q) 1 0
  | _, _ => .nan false

/-- A comparison: the outcomes of `Ex.cmp` it holds on, less, equal, greater, unordered (Tables 23–25, S:7847–7935):
`eq` is `⟨false, true, false, false⟩`, `ltu` `⟨true, false, false, true⟩`, `num` `⟨true, true, true, false⟩`. -/
structure Rel where
  lt : Bool
  eq : Bool
  gt : Bool
  un : Bool
  deriving DecidableEq, Repr

def Rel.holds (r : Rel) : Option Ordering → Bool
  | some .lt => r.lt
  | some .eq => r.eq
  | some .gt => r.gt
  | none => r.un

/-! ## The approximate functions -/

/-- An approximate floating-point function, whose result PTX gives within a stated error rather than exactly (`div` with
`.full` or `.approx`; S:12185–12282, S:12655–12769, S:12854–13066, S:13327–13489, S:13490–13542). Its real function and
error bound are in `Model/Approx.lean`; the names are here so that `Instr.approx` can use them without the reals. -/
inductive Fn
  | rcp | div (full : Bool) | sqrt | rsqrt | ex2 | lg2 | tanh
  deriving DecidableEq, Repr

/-- The number of sources (`rcp`, `sqrt`, `rsqrt`, `ex2`, `lg2`, `tanh` one; `div` two): a premise of the step, as
`Arith.arity` is of `AluOp`'s. -/
def Fn.arity : Fn → Nat
  | .div _ => 2
  | _ => 1

end Lachesis.Float
