import Model.Float

/-!
# Register computations

What each register-only instruction computes on its sources' values: integers as bit patterns, comparisons, and
`AluOp`, whose `AluOp.gives` says which values PTX admits.
-/

namespace Lachesis

/-- `x`'s low `w` bits read as a signed (two's complement) integer. -/
def toInt (w x : Nat) : Int := if x % 2 ^ w < 2 ^ (w - 1) then (x % 2 ^ w : Nat) else (x % 2 ^ w : Nat) - 2 ^ w

/-- `x` as a `w`-bit pattern. -/
def ofInt (w : Nat) (x : Int) : Nat := (x % 2 ^ w).toNat

/-- A comparison of `setp` (S:15697–15784). The unsigned `lo`, `ls`, `hi` and `hs` are `lt`, `le`, `gt` and `ge`
(S:7773–7779). -/
inductive Cmp
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

/-- The comparison on two integers. -/
def Cmp.test : Cmp → Int → Int → Bool
  | .eq, x, y => x == y
  | .ne, x, y => x != y
  | .lt, x, y => decide (x < y)
  | .le, x, y => decide (x ≤ y)
  | .gt, x, y => decide (y < x)
  | .ge, x, y => decide (y ≤ x)

/-- `setp.c` on `w`-bit values, signed when `sg`. -/
def Cmp.on (c : Cmp) (w : Nat) (sg : Bool) (x y : Nat) : Bool :=
  if sg then c.test (toInt w x) (toInt w y) else c.test (x % 2 ^ w : Nat) (y % 2 ^ w : Nat)

/-- The `2w` bits `hi:lo`, with `lo` the low `w`: `mov`'s packing (S:17082–17166), `prmt`'s `b:a`, and
`ldmatrix`'s register pair (S:34886–34893). -/
def cat (w hi lo : Nat) : Nat := lo % 2 ^ w + 2 ^ w * (hi % 2 ^ w)

/-- The most significant one bit among `x`'s low `w` bits, if any: `bfind`'s and `clz`'s scan (S:10291–10360). -/
def msb? (w x : Nat) : Option Nat := (List.range w).reverse.find? x.testBit

/-- The `w`-bit number whose bit `i` is `f i`. -/
def ofBits (w : Nat) (f : Nat → Bool) : Nat := (List.range w).foldl (fun acc i => if f i then acc + 2 ^ i else acc) 0

/-- Bits `lo … lo + w − 1` of `x`. -/
def bits (x lo w : Nat) : Nat := x / 2 ^ lo % 2 ^ w

/-- A floating-point conversion's source (S:19615–19661): an element of format `f`, an integer of `w` bits, signed
when `sg`, or a scale factor's byte of format `s` (`cvt.rn.bf16x2.ue8m0x2`, S:19657, S:19787–19791). -/
inductive CvtSrc
  | flt (f : Float.Fmt)
  | int (w : Nat) (sg : Bool)
  | scale (s : Float.Scale)
  deriving DecidableEq, Repr

/-- The width in bits of one source element: a scale factor's code is a byte (S:3489–3494). -/
def CvtSrc.bits : CvtSrc → Nat
  | .flt f => f.bits
  | .int w _ => w
  | .scale _ => 8

/-- Whether `cvt`'s `.ftz` flushes an element of format `f`: it "applies only to single precision (.f32) inputs and
results" (S:20085–20090). -/
def cvtFtz (ftz : Bool) (f : Float.Fmt) : Bool := ftz && decide (f = Float.f32)

/-- A source element `x`, cut to its format's bits (a scale factor's code to its byte, S:3489–3494), as an exact value,
flushed under `.ftz` (`cvtFtz`). -/
def CvtSrc.ex (ftz : Bool) : CvtSrc → Nat → Float.Ex
  | .flt f, x => f.ex (cvtFtz ftz f) x
  | .int w sg, x => let v : Int := if sg then toInt w x else (x % 2 ^ w : Nat)
    .num (decide (v < 0)) v.natAbs 1 0
  | .scale s, x => match s.decode (x % 2 ^ 8) with
    | some t => .num (decide (t.sig < 0)) t.sig.natAbs 1 (t.exp - t.frac)
    | none => .nan false

/-- `cvt` of a floating-point element to an integer of `w` bits, signed when `sg` (S:19972–20042): `x`, of format `f` and
flushed under `.ftz` (`cvtFtz`), rounded to an integer in mode `m` (`Float.Mode.rint`), then clamped to the type's range,
as `.sat` is there by default (S:20041–20042). A NaN is 0 where `f` is not `.f64` and `w` not 64, and otherwise
`1 << (w - 1)`: `MININT` signed, `(MAXINT >> 1) + 1` unsigned (S:19996–20002). -/
def fltInt (w : Nat) (sg : Bool) (f : Float.Fmt) (m : Float.Mode) (ftz : Bool) (x : Nat) : Int :=
  let lo : Int := if sg then -2 ^ (w - 1) else 0
  let hi : Int := lo + 2 ^ w - 1
  match f.ex (cvtFtz ftz f) x with
  | .nan _ => if f ≠ Float.f64 ∧ w ≠ 64 then 0 else if sg then lo else 2 ^ (w - 1)
  | .inf neg => if neg then lo else hi
  | .num neg n d q => max lo (min hi ((if neg then -1 else 1) * m.rint neg n d q))

/-- A register computation: the integer, bit and predicate instructions (S:9337–10836, S:15540–15885,
S:16134–16775), `mov` (S:16997–17166), `prmt` (S:17407–17440), `cvt`, and the floating-point instructions
whose result PTX gives exactly or by rounding (`flt`, `fcvt`, `fint`, `ue8m0`, `fsetp`; `Model/Float.lean`). Approximate
floating-point instructions are `Instr.approx` or `any`. A source is cut to the instruction type's `w` bits and
read as that type, signed when `sg` (S:8661–8667). The result is the type's bits, except for `bfind`, `popc` and `clz`,
whose result is a `.u32` count. `.pred` is the 1-bit type: `and`, `or`, `xor` and `not` list it among their types
(S:16162–16321), and these four, with `mov` and `selp` on a predicate, are the operations at `w = 1`. -/
inductive AluOp
  /-- `mov` (S:17023–17030). -/
  | mov
  /-- `add` and `sub` (S:9393–9564); `mul.lo` and `mad.lo`, the low half of the product, plus `c` for `mad`
  (S:9565–9641; `d = t<n-1..0>`). -/
  | add (w : Nat) | sub (w : Nat) | mulLo (w : Nat) | madLo (w : Nat)
  /-- `mul.hi` and `mul.wide`: the product's high half and the whole product (S:9586–9589). -/
  | mulHi (w : Nat) (sg : Bool) | mulWide (w : Nat) (sg : Bool)
  /-- `and`, `or` and `xor` (S:16162–16280); `shl` and `shr` (S:16689–16772). A shift count is an unsigned 32-bit value
  clamped to `w` (S:16703, S:16711, S:16745, S:16754), and a signed `shr` fills with the sign bit (S:16746). -/
  | and (w : Nat) | or (w : Nat) | xor (w : Nat) | shl (w : Nat) | shr (w : Nat) (sg : Bool)
  /-- `min` and `max` (S:10065–10250). -/
  | min (w : Nat) (sg : Bool) | max (w : Nat) (sg : Bool)
  /-- `selp`: `d = (c == 1) ? a : b` (S:15785–15807). -/
  | selp
  /-- `setp.c`: 1 or 0 (S:15697–15784). -/
  | setp (c : Cmp) (w : Nat) (sg : Bool)
  /-- `cvt` between integer types: the source's `sw` bits, sign-extended when `sg`, cut to `dw` bits (S:8661–8667,
  S:19615–19700). -/
  | cvt (dw sw : Nat) (sg : Bool)
  /-- `cvt` from floating point to an integer type (`fltInt`), extended to a register of `dw` bits, at least `w`, by its
  sign when signed and by zeros otherwise (S:20134–20137). -/
  | fint (dw w : Nat) (sg : Bool) (f : Float.Fmt) (m : Float.Mode) (ftz : Bool)
  /-- `not`: `d = ~a` (S:16282–16321). -/
  | not (w : Nat)
  /-- `neg`: `d = -a` (S:10002–10064). -/
  | neg (w : Nat)
  /-- `div` and `rem`: `d = a / b` and `d = a % b` (S:9886–9964). The value for a zero divisor is left open
  (`AluOp.unspec`).

  Departure from PTX (choice, looser): D-REM. Signed division rounds toward zero. The quotient is `Int.tdiv`'s
  (`-7 / 2` is -3), and the remainder is the one it leaves, with the dividend's sign (`Int.tmod`: `-7 % 2` is -1). PTX
  leaves the rounding to the machine: `div`'s text names none (S:9905), and "The behavior for negative numbers is
  machine-dependent and depends on whether divide rounds towards zero or negative infinity" (S:9947–9948). So a program
  may rely on a quotient or remainder that another machine would not give. PTX: S:9905, S:9947–9948. Basis: hardware,
  as compiled. On the B300, A100 and H200, signed `div` and `rem` truncated toward zero in every nonzero-divisor form
  at 16, 32 and 64 bits (660 of 660 cases, T930; also T360). -/
  | div (w : Nat) (sg : Bool) | rem (w : Nat) (sg : Bool)
  /-- `mad.wide`: `d = t + c`, where `t` is the whole product and `c` and `d` are twice as wide (S:9615–9673). -/
  | madWide (w : Nat) (sg : Bool)
  /-- `bfe` (S:10486–10552): `len` bits of `a` from `pos`, the remaining bits filled with the field's sign bit. That is
  `a`'s bit `min(pos+len-1, w-1)` when signed and `len ≠ 0`, and 0 otherwise. The result masks `b` and `c` as
  S:10527–10528 does (see D-FL). -/
  | bfe (w : Nat) (sg : Bool)
  /-- `bfi` (S:10553–10601): `b` with the `len` bits from `pos` replaced by `a`'s low bits, ending at the most
  significant bit. The result masks `c` and `d` as S:10581–10582 does (see D-FL). -/
  | bfi (w : Nat)
  /-- `brev`: `a`'s bits reversed, `d[i] = a[w-1-i]` (S:10449–10485). -/
  | brev (w : Nat)
  /-- `bfind{.shiftamt}`: the position of `a`'s most significant non-sign bit, that is, its most significant one bit
  after complementing a negative signed `a`; `0xffffffff` if there is none. With `.shiftamt` (`sh`), the result is that
  bit's distance from bit `w-1` (S:10333–10386). -/
  | bfind (w : Nat) (sg sh : Bool)
  /-- `popc`: the number of one bits among `a`'s `w` bits (S:10251–10275; `d` is a `.u32`). -/
  | popc (w : Nat)
  /-- `clz`: the number of zeros among `a`'s `w` bits above its most significant one bit, or `w` if there is none
  (S:10291–10319; `d` is a `.u32`). -/
  | clz (w : Nat)
  /-- `fns.b32`: the position of the `|c|`-th set bit of `a` from bit `b`, `b`'s own counted, upwards for a positive
  signed `c` and downwards for a negative one; for `c = 0`, `b` if its own bit is set. `0xffffffff` if there is none
  (S:10387–10446). -/
  | fns
  /-- `prmt.b32` in its generic form: byte `i` of `d` is selected by `s`, bits `4i`–`4i+3` of `c`. It is byte `s mod 8`
  of `b:a` (`a` holds bytes 0–3), copied when `s < 8` and with its sign replicated when `s ≥ 8` (S:17407–17440). -/
  | prmt
  /-- `lop3.b32`: bit `i` of `d` is bit `4·a[i] + 2·b[i] + c[i]` of the table `immLut` (S:16359–16603: `immLut =
  F(0xF0, 0xCC, 0xAA)`). -/
  | lop3
  /-- `dp4a` and `dp2a` (S:10732–10836): `d = c + Σ Va[i] · Vb[s + i]` over the `n` elements of `a`, its bytes for
  `dp4a` (`n = 4`) or its 16-bit halves for `dp2a` (`n = 2`), and the bytes of `b` from `s`, 0, or 2 under `dp2a.hi`
  (`hi`); each element zero- or sign-extended by its operand's type, `.s32` when `sa` or `sb`, and the sum cut to 32
  bits. -/
  | dp (n : Nat) (hi sa sb : Bool)
  /-- `mov` packing two `w`-bit elements: `d = a.x | (a.y << w)` (S:17082–17166). -/
  | pack (w : Nat)
  /-- Operation `o` on each of the `k` elements of format `f` in a register, lowest first (S:3537–3588; the semantics
  blocks' `d[i] = fA[i] + fB[i]`). Each source element is read as an exact value (`Float.Fmt.ex`, flushed under
  `.ftz`), and the exact result, clamped under `.sat`, is rounded once in mode `m` (`Float.Fmt.round`). The operations
  are `add`, `sub`, `mul`, `fma`, `div`, `sqrt`, `neg`, `abs`, `min` and `max` (S:11605–12974, S:13557–14414), and
  `cvt`'s rounding to an integral value (S:20078–20080). -/
  | flt (o : Float.Arith) (f : Float.Fmt) (k : Nat) (m : Float.Mode) (ftz sat : Bool)
  /-- `cvt` to floating point (S:19615–20436): each element of `n` sources of `k` elements of `s`, clamped to `[0, 1]`
  under `.sat` (S:20106–20107) and rounded into format `f` in mode `m`, with `.ftz` (`cvtFtz`) and `.satfinite`. The
  result lists the last source's elements lowest: a single source's elements keep their places, and the two-source
  form puts `a` high and `b` low (S:19690–19693). -/
  | fcvt (s : CvtSrc) (f : Float.Fmt) (n k : Nat) (m : Float.Mode) (ftz sat sf : Bool)
  /-- `cvt.rs` (S:19628–19653): each of `k` `.f32` sources rounded into `f` stochastically (`Float.Mode.rs`), with
  `.satfinite` (`sf`), the last source lowest as in `fcvt`; the last operand, `rbits`, holds the random bits
  (S:19833–19848). An element of a pair takes its own 16-bit half of `rbits`, `a` the upper and `b` the lower, of
  which `.f16` adds the low 13 bits. An element of four takes the 16 bits its pair shares, `{e, f}` the lower half and
  `{a, b}` the upper; under `.e2m1x4` the pair `{e, f}` shares the lower bytes of both halves and `{a, b}` the upper
  ones, the higher half's byte above.

  Departure from PTX (choice, looser): D-RS. An element's random bits are added just below its last place kept
  (`Float.Mode.rs`); `.e2m1x4`'s 16 come from two bytes, the higher half's above; and of the 16 bits a pair of four
  shares, the pair's lower element (`f` or `b`) adds them and its higher (`e` or `a`) adds them in reverse order. PTX's
  text adds the random bits to the discarded ones without placing them, gives each pair its 16 bits but not how the two
  elements use them, and leaves the rest to its figures (S:19950–19970), so a program may rely on a rounding another
  machine would not give. PTX: S:19841–19848, S:19950–19970, S:20073–20076. Basis: hardware, as compiled. On the B300,
  every form of `cvt.rs` rounded as this reads it in every row (T1645: ptxas 13.3 and 12.9 and the driver JIT, three
  seeds), and none of the production kernels has `cvt.rs`. -/
  | rs (f : Float.Fmt) (k : Nat) (sf : Bool)
  /-- `cvt.frnd3{.satfinite}.ue8m0x2.f32 d, a, b` (S:19655): each `.f32` source converted to `.ue8m0` (`Float.ue8m0`),
  rounding up under `.rp` (`up`) and down under `.rz` (S:19675), with `.satfinite` (`sf`); `a`'s code in the high byte,
  `b`'s in the low (S:19781–19785, S:19882–19885). `.ue8m0` is no `Float.Fmt`, so it is not `fcvt`'s destination. -/
  | ue8m0 (up sf : Bool)
  /-- `setp` and `set` comparing a floating-point type: `t` where relation `r` holds of the two sources' exact values
  (flushed under `.ftz`), and 0 otherwise (S:15559–15784). -/
  | fsetp (r : Float.Rel) (f : Float.Fmt) (ftz : Bool) (t : Nat)
  /-- A computation of `n` sources whose value the model leaves open: any `w`-bit value (`AluOp.unspec`).

  Departure from PTX (both): D-FL. Stricter (more outcomes): where the model does not compute the value PTX
  gives, the result is any of a set that holds it, and the machines' too. An approximate result that `Instr.approx`
  does not cover, which PTX bounds by a stated error, is any value of the destination's width; so is each read of a
  `%envreg<n>`, which the driver sets once before the launch (S:47565–47573; `Front.varying`). A `.f64`
  NaN is any NaN, where PTX keeps an input's payload (S:11216–11218, S:12318; `AluOp.unspec`). A 64-bit `bfe` or `bfi`
  with a position or length outside 0..255 is any 64-bit value: PTX's operand ranges exclude it, while its semantics
  blocks mask it to the low byte (S:10504–10505, S:10527–10528, S:10571–10572, S:10581–10582) and the machines take it
  whole (T1110, T1478; `AluOp.unspec`). `fns` at offset −2^31 is any `.b32`: PTX's block finds no bit so far down and
  gives `0xffffffff`, but the machine gives 0 (S:10410–10431; T1781). Looser: a floating-point atomic `.add` (`atom`,
  `red`, `cp.reduce.async.bulk`) is the exact sum rounded to nearest even (`AluOp.flt`, S:27498, S:27533–27543). It flushes subnormals as
  `Front/Memory.lean`'s `fltAtomFtz` decides for `atom` and `red`, and never for `cp.reduce.async.bulk` (S:21500–21503).
  Where that exact sum is a NaN (`+∞ + −∞`, or a NaN operand), the word written is the model's single canonical `AluOp`
  NaN of the format (`AtomOp.apply`). This is looser (fewer outcomes) for a single-precision or 16-bit add, whose NaN
  PTX leaves unspecified (S:11218–11221), so hardware may write another. It is both for a `.f64` add, whose NaN
  operand's payload PTX keeps: the model admits the canonical word where PTX forbids it, and forbids the payload PTX
  gives. A register add instead admits any NaN (`AluOp.unspec`). The NaN word is an open corner (`Tests/Approx.lean`'s
  `atom_add_nan`). The `.f32` approximate forms (`rcp.approx`, `sqrt.approx`, `rsqrt.approx`, `ex2`, `lg2`, `tanh`,
  `div.approx`, `div.full`) are not covered here: PTX bounds their error (S:12210–12219, S:12679–12697, S:12878–12881,
  S:12996–13028, S:13347–13387, S:13431–13466, S:13514–13542), and the model takes a result within that bound
  (`Instr.approx`, `Model/Approx.lean`). PTX: S:47565–47573, S:10410–10431, S:10504–10582, S:11216–11221,
  S:27498, S:27533–27543, S:21499–21503. Basis: simplicity: the model has no NaN payload and no driver; the
  stricter parts admit every value PTX or the machine gives. The canonical NaN word changes no verdict: no litmus
  verdict and no kernel claim reads a NaN's bits, and any NaN the machine writes is still a NaN. In the production
  kernels studied, the float atomic adds either never read their destination (`atom.global.add.f32`) or return no
  register (`red…add.noftz.f16x2`, `cp.reduce…add.f32`); no float-atomic litmus test has an infinity or NaN operand; and
  no `.f64` atomic `.add` appears in the kernels or the litmus tests, so the stricter half of the `.f64` case reaches no
  program either.

  The checker tries only the values written for it, so its search decides only what a witness shows
  (`Search.Found.opened`). -/
  | any (w n : Nat)
  deriving DecidableEq, Repr

/-- The number of sources. -/
def AluOp.arity : AluOp → Nat
  | .mov | .cvt .. | .fint .. | .not _ | .neg _ | .brev _ | .bfind .. | .popc _ | .clz _ => 1
  | .madLo _ | .selp | .madWide .. | .bfe .. | .fns | .prmt | .dp .. => 3
  | .bfi _ | .lop3 => 4
  | .flt o .. => o.arity
  | .fcvt _ _ n .. | .any _ n => n
  | .rs _ k _ => k + 1
  | _ => 2

/-- The whole product of `x` and `y` read as `w`-bit values, signed when `sg` (S:9586–9589: `t = a * b`). -/
def product (w : Nat) (sg : Bool) (x y : Nat) : Int :=
  if sg then toInt w x * toInt w y else ((x % 2 ^ w) * (y % 2 ^ w) : Nat)

/-- A floating-point computation's result elements on sources `xs`, lowest first, with their format (S:11976–11985,
S:19692–19708). Each element is its bits, or `none` where it is a NaN whose bits PTX leaves unspecified (`Float.Fmt.round`). The result is `none` for
any other computation. -/
def AluOp.lanes : AluOp → List Nat → Option (Float.Fmt × List (Option Nat))
  | .flt o f k m ftz sat, xs => some (f, (List.range k).map fun i =>
    let x := o.eval m (xs.map fun x => f.ex ftz (x / 2 ^ (i * f.bits)))
    f.round m ftz false (if sat then x.sat else x))
  | .fcvt s f _ k m ftz sat sf, xs => some (f, xs.reverse.flatMap fun x =>
    (List.range k).map fun i => let y := s.ex ftz (x / 2 ^ (i * s.bits))
      f.round m (cvtFtz ftz f) sf (if sat then y.sat else y))
  | .rs f k sf, xs => some (f, (List.range k).map fun i =>
    let r := xs.getD k 0
    -- the 16 bits of an element's half of `rbits`, or of its pair's, `.e2m1x4`'s a byte of each half (S:19835–19848)
    let p := if k = 2 then bits r (16 * i) 16
      -- (S:19846–19848)
      else if f = Float.e2m1 then bits r (8 * (i / 2)) 8 + 2 ^ 8 * bits r (16 + 8 * (i / 2)) 8
      -- (S:19842–19844)
      else bits r (16 * (i / 2)) 16
    -- reversed for a pair's higher element (D-RS)
    let u := if k = 4 ∧ i % 2 = 1 then ofBits 16 fun j => p.testBit (15 - j) else p
    -- `.f16` adds the low 13 (S:19835–19837)
    let w := if f = Float.f16 then 13 else 16
    -- added just below the last place kept (S:20073–20076)
    f.round (.rs w (u % 2 ^ w)) false sf (Float.f32.ex false (xs.getD (k - 1 - i) 0)))
  | _, _ => none

/-- The result on sources `xs`, which hold `o.arity` values (`Instr.step` requires it). A floating-point result packs
its elements, lowest first. Where `AluOp.unspec` admits several answers, this is one of them. For instance an
unspecified NaN element is the canonical NaN above the format's low bits, as `Float.Fmt.round` places a code (PTX
leaves `.tf32`'s layout to the implementation, S:3458–3464), which the machines give (T1112, T1660) and the checker
proposes first (`Search.choices`). -/
def AluOp.apply : AluOp → List Nat → Nat
  | .mov, [x] => x
  | .add w, [x, y] => (x + y) % 2 ^ w
  | .sub w, [x, y] => ofInt w ((x : Int) - y)
  | .mulLo w, [x, y] => (x * y) % 2 ^ w
  | .madLo w, [x, y, z] => (x * y + z) % 2 ^ w
  | .mulHi w sg, [x, y] => ofInt w (product w sg x y / 2 ^ w)
  | .mulWide w sg, [x, y] => ofInt (2 * w) (product w sg x y)
  | .madWide w sg, [x, y, z] => ofInt (2 * w) (product w sg x y + z)
  | .and w, [x, y] => (x &&& y) % 2 ^ w
  | .or w, [x, y] => (x ||| y) % 2 ^ w
  | .xor w, [x, y] => (x ^^^ y) % 2 ^ w
  | .shl w, [x, y] => (x <<< Nat.min (y % 2 ^ 32) w) % 2 ^ w
  | .shr w sg, [x, y] =>
    if sg then ofInt w (toInt w x / 2 ^ Nat.min (y % 2 ^ 32) w) else (x % 2 ^ w) >>> Nat.min (y % 2 ^ 32) w
  | .min w sg, [x, y] => if Cmp.lt.on w sg y x then y % 2 ^ w else x % 2 ^ w
  | .max w sg, [x, y] => if Cmp.gt.on w sg y x then y % 2 ^ w else x % 2 ^ w
  | .selp, [x, y, z] => if z = 0 then y else x
  | .setp c w sg, [x, y] => if c.on w sg x y then 1 else 0
  | .cvt dw sw sg, [x] => if sg then ofInt dw (toInt sw x) else (x % 2 ^ sw) % 2 ^ dw
  | .fint dw w sg f m ftz, [x] => ofInt dw (fltInt w sg f m ftz x)
  | .not w, [x] => 2 ^ w - 1 - x % 2 ^ w
  | .neg w, [x] => ofInt w (-(x : Int))
  | .div w sg, [x, y] => if sg then ofInt w ((toInt w x).tdiv (toInt w y)) else x % 2 ^ w / (y % 2 ^ w)
  | .rem w sg, [x, y] => if sg then ofInt w ((toInt w x).tmod (toInt w y)) else x % 2 ^ w % (y % 2 ^ w)
  | .bfe w sg, [x, b, c] =>
    let s := sg && c % 256 != 0 && x.testBit (Nat.min (b % 256 + c % 256 - 1) (w - 1))
    ofBits w fun i => if i < c % 256 ∧ b % 256 + i < w then x.testBit (b % 256 + i) else s
  | .bfi w, [a, b, c, d] => ofBits w fun i => if c % 256 ≤ i ∧ i < c % 256 + d % 256 then a.testBit (i - c % 256) else b.testBit i
  | .brev w, [x] => ofBits w fun i => x.testBit (w - 1 - i)
  | .bfind w sg sh, [x] =>
    let a := if sg && x.testBit (w - 1) then 2 ^ w - 1 - x % 2 ^ w else x
    match msb? w a with
    | some i => if sh then w - 1 - i else i
    | none => 2 ^ 32 - 1
  | .popc w, [x] => ((List.range w).filter x.testBit).length
  | .clz w, [x] => ((msb? w x).map (w - 1 - ·)).getD w
  | .fns, [a, b, c] =>
    let (p, n) := (b % 2 ^ 32, toInt 32 c)
    let is := (List.range 32).filter fun i => a.testBit i && if n = 0 then i == p else if 0 < n then p ≤ i else i ≤ p
    (if n < 0 then is.reverse else is).getD (n.natAbs - 1) (2 ^ 32 - 1)
  | .prmt, [a, b, c] =>
    -- S:17414–17440: result byte `k` follows `c`'s 4-bit selector `k`: its 3 low bits pick a byte of `{b, a}`, and its
    -- high bit replicates that byte's sign (bit 7)
    let x := cat 32 b a
    ofBits 32 fun i => let s := c / 16 ^ (i / 8) % 16
      x.testBit (8 * (s % 8) + if s < 8 then i % 8 else 7)
  | .lop3, [x, y, z, t] =>
    ofBits 32 fun i => t.testBit (4 * (x.testBit i).toNat + 2 * (y.testBit i).toNat + (z.testBit i).toNat)
  | .dp n hi sa sb, [a, b, c] =>
    let ext := fun (sg : Bool) (w x : Nat) => if sg then toInt w x else (x : Int)
    -- `a`'s `n` elements of `32 / n` bits (S:10740–10751, S:10788–10804)
    ofInt 32 (c + ((List.range n).map fun i => ext sa (32 / n) (bits a (i * (32 / n)) (32 / n)) *
      -- times `b`'s bytes from 0, or 2 under `.hi` (S:10803–10804)
      ext sb 8 (bits b (8 * (i + if hi then 2 else 0)) 8)).sum)
  | .pack w, [x, y] => cat w y x
  | .fsetp r f ftz t, [x, y] => if r.holds ((f.ex ftz x).cmp (f.ex ftz y)) then t else 0
  -- two 8-bit codes, `a`'s high (S:19781–19785)
  | .ue8m0 up sf, [x, y] => cat 8 (Float.ue8m0 up sf (Float.f32.ex false x)) (Float.ue8m0 up sf (Float.f32.ex false y))
  | o, xs => match o.lanes xs with
    | some (f, es) => es.foldr (fun e acc => e.getD (f.canon * 2 ^ f.low) + 2 ^ f.bits * acc) 0
    | none => 0

/-- The values the model allows on sources `xs` where it leaves the result open, and `none` where the result is
`AluOp.apply`'s. Seven cases are open:
* `any`'s value (D-FL);
* a zero divisor's quotient or remainder, "an unspecified, machine-specific value" (S:9909, S:9950), is any value of
  the operation's `w` bits. The machines give all ones: the B300, A100 and H200 at every width and divisor form
  (T930), under every ptxas version and option tried (T958);
* a 64-bit `bfe` or `bfi` with a position or length outside 0..255 is any 64-bit value, as the 64-bit forms take it
  whole where the 32-bit forms mask it as PTX does (0 mismatches in 56,790 cases, T1110; D-FL, at `any`);
* a floating-point result with an unspecified NaN element (`AluOp.lanes`) has any NaN of its format in each such
  element, and the exact elements elsewhere;
* `fns` at offset −2^31 is any 32-bit value (D-FL);
* `fns` from a base outside 0..31, a negative one among them, has no value, so the program is undefined there
  (S:10397–10406);
* `neg` at 16 bits of −32768 has no value, so the program is undefined there, as is `abs.s16`, read through it
  (D-NEG, `AluOp.gives`).

Departure from PTX (choice, stricter): D-NEG. `neg` at 16 bits of −32768 (0x8000) has no value, so the program is
undefined there, and so is `abs.s16`'s, which the front end reads as a `neg` and a `max` (`Front.negAbs`). PTX makes
16-bit computation machine-specific: on a 32-bit data path "16-bit computations are promoted to 32-bit computations"
whose "extra precision bits can become visible" (S:9309–9328). −(−32768) is the one 16-bit negation whose promoted
result, +32768, is not its 16-bit result sign-extended. Other 16-bit computations keep their 16-bit results, an open
corner (`SURFACE.md`). PTX: S:9309–9328. Basis: as compiled by ptxas 12.9 and 13.0–13.2, the promoted negation reached
`setp.gt.s16` and `cvt.s32.s16`, which a 16-bit result forbids (T923, T958, T1478); the B300 gave `abs.s16` of 0x8000 as
0x8000 (T1645). Of the 16-bit `add`, `sub`, `mul.lo`, `mad.lo`, `shl`, `not`, `neg`, `abs` and `cvt.s16.s32`, each
compiled by ptxas 12.9 to 13.3 into 20 readers and evaluated on edge values, only `neg` and `abs` of −32768 reached a
reader as another value than their 16-bit result, `abs` under 13.3 too (into `cvt.u32.u16`; compiled code, not run). An
undefined program admits every outcome, the machines' included, and none of the production kernels studied or the
example kernels proved has `neg.s16` or `abs.s16`. -/
def AluOp.unspec (o : AluOp) (xs : List Nat) : Option (Nat → Bool) :=
  match o, xs with
  | .any w _, _ => some (decide <| · < 2 ^ w)
  | .div w _, [_, y] | .rem w _, [_, y] => if y % 2 ^ w = 0 then some (decide <| · < 2 ^ w) else none
  | .bfe 64 _, [_, pos, len] | .bfi 64, [_, _, pos, len] =>
    if 256 ≤ bits pos 0 32 ∨ 256 ≤ bits len 0 32 then some (decide <| · < 2 ^ 64) else none
  | .fns, [_, b, c] => if 32 ≤ b % 2 ^ 32 then some fun _ => false
    else if c % 2 ^ 32 = 2 ^ 31 then some (decide <| · < 2 ^ 32) else none
  | .neg 16, [x] => if x % 2 ^ 16 = 2 ^ 15 then some fun _ => false else none
  | _, _ => match o.lanes xs with
    | some (f, es) => if es.all (·.isSome) then none else some fun n =>
      decide (n < 2 ^ (f.bits * es.length)) && es.zipIdx.all fun (e, i) =>
        let b := bits n (i * f.bits) f.bits
        match e with
        | some v => b == v
        | none => (f.model b).isNaN
    | none => none

/-- Whether `n` is a value the model gives the computation on `xs`: one it allows where it leaves the value open
(`AluOp.unspec`), and otherwise `AluOp.apply`'s. -/
def AluOp.gives (o : AluOp) (xs : List Nat) (n : Nat) : Bool :=
  match o.unspec xs with
  | some ok => ok n
  | none => n == o.apply xs

/-- What `multimem.ld_reduce` computes of the values it loads, one from each memory (S:18863–18866): an integer operation
(S:18831), associative and commutative, or the sum of numbers of format `f`, "the precision of intermediate accumulation"
(S:18943–18968) being format `acc`. -/
inductive Reduction | int (o : AluOp) | sum (f acc : Float.Fmt)
  deriving DecidableEq, Repr

/-- Whether `n` is a reduction of the values `xs`. PTX names no order, no rounding and no flush of subnormals for a sum
(S:18943–18968), so any two addends may be added next, partial sums among them (`add`), and each addition and the last
conversion may round either way: `n` is no less than a sum rounded down throughout (`near g` rounds into format `g`, a
subnormal to zero where that is lower) and no greater than one rounded up throughout. A bound that is no number bounds
nothing, so a NaN or an infinity among the values allows any `n`. On the B300 a `bf16` sum is either neighbour of the
exact one, not always the nearest, and equal elements of one register can differ, while an `.f32` or `.f64` sum is the
exact one rounded once (T1859); all lie between the bounds. -/
def Reduction.gives : Reduction → List Nat → Nat → Bool
  | .int o, xs, n => n == xs.tail.foldl (fun a b => o.apply [a, b]) (xs.headD 0)
  | .sum f acc, xs, n => [(Float.Mode.rm, Ordering.gt), (.rp, .lt)].all fun (m, out) =>
    let near := fun (g : Float.Fmt) (x : Float.Ex) => ((g.round m (x.isNeg == (m == .rp)) false x).map (g.ex false)).getD (.nan false)
    let add := fun (ys : List Float.Ex) => (ys.sublists.filter (·.length = 2)).map fun p => near acc (p.foldl (·.add m ·) (.num false 0 1 0)) :: ys.diff p
    let sums := (·.flatMap add)^[xs.length - 1] [xs.map fun x => near f (f.ex false x)]
    sums.flatten.any fun b => !(near f b matches .num ..) || ![none, some out].contains ((near f b).cmp (f.ex false n))

end Lachesis
