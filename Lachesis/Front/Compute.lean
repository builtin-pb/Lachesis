import Front.Kit

/-!
# Register computations

Entries for the PTX instructions that only write registers from their operands: integer, bit and floating-point
arithmetic, comparisons, moves and conversions. Each cites its syntax block, reads the qualifiers the block spells and
the operands in its order, at its types, and gives the model's lines.
-/

namespace Lachesis.Front

def us16to64 : List String := ["u16", "u32", "u64", "s16", "s32", "s64"]
def i16to64 : List String := ["b16", "b32", "b64"] ++ us16to64

/-- A register computation `o`: a destination of type `dt`, then sources of types `sts`, in order. -/
def alu (o : AluOp) (dt : PTX.Ty) (sts : List PTX.Ty) : Form := do
  let d ← dst dt
  pure (.ins [.alu o d (← sts.mapM src)])

/-- `.ftz` where the instruction's line at type `t` spells it: every floating-point line spells it at `.f32` and the
`.f16` forms, none at `.f64` or the `.bf16` forms (`add` S:11613–11620, S:13595–13599; `abs`, `neg` S:12291–12292,
S:12345–12346; `div` S:12193–12196; `min` S:12398–12400). Elsewhere it is left unread, failing the statement
(`done`). -/
def ftzOn (t : PTX.Ty) : R Bool :=
  match t with
  | .f f _ => if f == Float.f32 || f == Float.f16 then flag "ftz" else pure false
  | _ => pure false

/-- The four IEEE rounding modifiers (S:11644–11661, S:20049–20060). -/
def rnds : List (String × Float.Mode) := [("rn", .rn), ("rz", .rz), ("rm", .rm), ("rp", .rp)]

/-- The floating-point types of `add`, `sub`, `mul` and `fma` (S:11613–11620, S:11841–11843, S:11955–11959,
S:13595–13599, S:13820–13824, S:13926–13932). -/
def fltLines : List String := ["f32", "f32x2", "f64", "f16", "f16x2", "bf16", "bf16x2"]

/-- The half-precision source types of the mixed-precision `add`, `sub` and `fma` (S:14669–14675, S:14764–14769,
S:14858–14861). -/
def halfs : List (String × Float.Fmt) := [("f16", Float.f16), ("bf16", Float.bf16)]

/-- A mixed-precision computation `o` in mode `m` (S:14637–14935): an `.f32` destination `d`, sources but the last in
the half-precision format `e`, and an `.f32` source `c`. Each half-precision source is converted exactly to `.f32` in a
fresh register (`AluOp.fcvt` in `.rn`), as `cvt.f32` does (S:20045–20048; `Tests/Float.lean`'s `widen_exact`), a NaN to
any NaN, as in `cvt.f32.bf16` (S:20141). Then `o` is the `.f32` computation, with `.sat`: "d = convert(a) + c"
(S:14691), "convert(a) * convert(b) + c" (S:14876). The forms spell no `.ftz` (S:14669, S:14764, S:14858). -/
def mixed (o : Float.Arith) (e : Float.Fmt) (m : Float.Mode) : Form := do
  let sat ← flag "sat"
  let d ← dst (.f Float.f32 1)
  let ws ← (List.replicate (o.arity - 1) ()).mapM fun _ => do pure (← src (.f e 1), ← freshReg)
  let c ← src (.f Float.f32 1)
  pure (.ins (ws.map (fun (a, r) => .alu (.fcvt (.flt e) Float.f32 1 1 .rn false false false) r [a]) ++
    [.alu (.flt o Float.f32 1 m false sat) d (ws.map (Src.reg ·.2) ++ [c])]))

/-- `add`, `sub`, `mul` or `fma` at one of `fltLines`: each element rounded once in the mode its `.rnd`
names, with `.ftz` and `.sat` where its line takes them (`AluOp.flt`). In the mixed forms the sources before the last are in
half precision (`mixed`, S:14669, S:14764, S:14858). PTX spells no such `mul` (S:14944–14947). The packed mixed forms (sm_107f)
leave qualifiers unread (S:14671–14673, S:14765–14767, S:14944–14947).

Departure from PTX (premise, looser): D-UNF. An `add`, `sub` or `mul` without a rounding modifier is read as its `.rn`
form computed alone, where PTX lets the optimizer fuse it: it "defaults to round-to-nearest-even and may be optimized
aggressively by the code optimizer. In particular, mul/add sequences with no rounding modifiers may be optimized to use
fused-multiply-add instructions on the target device" (S:11662–11667). Every verdict holds of the unfused program. The
premise is that the compiled program keeps the operations separate. Each such operation is counted and reported with a
warning (`Warned.unfused`). PTX: S:11662–11667, S:11776–11781, S:11892–11897, S:13638–13643, S:13748–13753,
S:13859–13864, S:14720–14725, S:14814–14819. Basis: PTX's stated default. The contraction witnesses and
compiler-specific evidence are in `SURFACE.md` (D-UNF). -/
def fltArith (o : Float.Arith) (t : PTX.Ty) : Form := do
  let .f fm k := t | throw "a floating-point type expected"
  let scalar32 := fm == Float.f32 && k == 1
  let half ← if scalar32 && !(o matches .mul) then one halfs else pure none
  let rnds := if fm.bits == 16 then [("rn", Float.Mode.rn)] else rnds
  let md ← if o matches .fma then need "rounding modifier" rnds else match ← one rnds with
    | some md => pure md
    | none => do modifyThe DState fun st => { st with warned.unfused := st.warned.unfused + 1 }; pure .rn
  if let some e := half then return ← mixed o e md
  let ftz ← ftzOn t
  let sat ← if scalar32 || fm == Float.f16 then flag "sat" else pure false
  alu (.flt o fm k md ftz sat) t (.replicate o.arity t)

/-- `add.type d, a, b` (S:9400–9407; `.sat` and the packed integer types not read) and `sub.type d, a, b` (S:9393–9564;
`.sat` not read): `o` (`a + b`, `a - b`) at the type's width; on a floating-point type, `fltArith` with `f`. -/
def addSub (o : Nat → AluOp) (f : Float.Arith) : Form := do
  let t ← ty (us16to64 ++ fltLines)
  if t.int then alu (o t.width) t [t, t] else fltArith f t

/-- `mul.mode.type d, a, b` (S:9565–9574): `.lo` the low half of the product, `.hi` the high half, `.wide` the whole
product of 16- or 32-bit sources, `d` twice as wide (S:9586–9589); on a floating-point type, `fltArith`. -/
def mul : Form := do
  let t ← ty (us16to64 ++ fltLines)
  if !t.int then return ← fltArith .mul t
  match ← need "mode" (["lo", "hi", "wide"].map fun s => (s, s)) with
  | "lo" => alu (.mulLo t.width) t [t, t]
  | "hi" => alu (.mulHi t.width t.signed) t [t, t]
  | _ => do
    if t.width == 64 then throw "not covered: mul.wide.{u64,s64}"
    alu (.mulWide t.width t.signed) (t.at (2 * t.width)) [t, t]

/-- `mad.mode.type d, a, b, c` (S:9615–9627): `.lo` the low half of `a·b` plus `c`; `.wide` the whole product of 16- or
32-bit sources plus `c`, `c` and `d` twice as wide (S:9640–9673); `.hi` the high half plus `c` (S:9640), the high half
taken first into a fresh register (`AluOp.mulHi`, then `add`). `mad.hi.sat.s32` (S:9624) limits the sum to the 32-bit
signed range (S:9654–9658): the high half and `c`, sign-extended, are added exactly at 64 bits, clamped to
[−2^31, 2^31 − 1] and cut to 32 bits. -/
def mad : Form := do
  let t ← ty us16to64
  match ← need "mode" (["lo", "hi", "wide"].map fun s => (s, s)) with
  | "lo" => alu (.madLo t.width) t [t, t, t]
  | "hi" =>
    let sat ← if t == .s 32 then flag "sat" else pure false
    let d ← dst t
    let (a, b, c) := (← src t, ← src t, ← src t)
    let h ← freshReg
    let mh := Instr.alu (.mulHi t.width t.signed) h [a, b]
    if !sat then return .ins [mh, .alu (.add t.width) d [.reg h, c]]
    let (x, y, s, lo, hi) := (← freshReg, ← freshReg, ← freshReg, ← freshReg, ← freshReg)
    pure (.ins [mh, .alu (.cvt 64 32 true) x [.reg h], .alu (.cvt 64 32 true) y [c], .alu (.add 64) s [.reg x, .reg y],
      .alu (.min 64 true) lo [.reg s, .imm (2 ^ 31 - 1)], .alu (.max 64 true) hi [.reg lo, .imm (2 ^ 64 - 2 ^ 31)],
      .alu (.cvt 32 64 false) d [.reg hi]])
  | _ =>
    if t.width == 64 then throw "not covered: mad.wide.{u64,s64}"
    let wide := t.at (2 * t.width)
    alu (.madWide t.width t.signed) wide [t, t, wide]

/-- `1.0` in format `f` (FloatLib's). -/
def oneIn (f : Float.Fmt) : Nat := (FloatLib.Floats.Formats.BinaryInterchange.Model.posOne f.toFloatFormat).toNatBits

/-! ## Moves and conversions -/

/-- `mov.type d, a` (S:16997–17081): a copy (`AluOp.mov`) of a register, a literal, a variable's address (S:17023–17030)
or a launched special register. One `varying` lists reads as any value of the type's width (D-ENV for `%envreg`).
`mov.b{16,32,64,128} d, {a, b}` packs two halves (`AluOp.pack`), and `mov.b{32,64,128} d, {a, b, c, e}` four
quarters, as the halves `{a, b}` and `{c, e}` packed (fresh registers) and then packed; `mov.b{16,32,64,128} {d0, d1}`
or `mov.b{32,64,128} {d0, d1, d2, d3}, a` unpacks one (`Instr.unpack`), a sink `_` element going to a fresh register
(S:17082–17166), elements of 8 bits at least (S:17108–17125). -/
def mov : Form := do
  let (s, t) ← tyNamed ["pred", "b16", "b32", "b64", "b128", "u16", "u32", "u64", "s16", "s32", "s64", "f32", "f64"]
  let dO ← next
  let aO ← next
  let vec := fun (o : Opd) => match o with | .vec xs => xs.length == 2 || xs.length == 4 | _ => false
  if (vec dO || vec aO) && (!s.startsWith "b" || t.width < 16) then
    throw "a pack or unpack is read at .b16, .b32, .b64 or .b128 only"
  if [dO, aO].any (· matches .vec [_, _, _, _]) && t.width < 32 then
    throw "ill-formed: a .b16 of four elements, under 8 bits each (S:17108-17125)"
  let half := PTX.Ty.b (t.width / 2)
  let quarter := PTX.Ty.b (t.width / 4)
  match dO, aO with
  | .vec xs, a =>
    if !vec dO then throw "an unpack of two or four elements"
    let e := PTX.Ty.b (t.width / xs.length)
    pure (.ins [.unpack e.width (← xs.mapM (dstOf e.kind)) (← srcOf t a)])
  | d, .vec [x, y] =>
    let d ← dstOf t.kind d
    pure (.ins [.alu (.pack half.width) d [← srcOf half x, ← srcOf half y]])
  | d, .vec [x, y, z, u] =>
    let d ← dstOf t.kind d
    let (lo, hi) := (← freshReg, ← freshReg)
    pure (.ins [.alu (.pack quarter.width) lo [← srcOf quarter x, ← srcOf quarter y],
      .alu (.pack quarter.width) hi [← srcOf quarter z, ← srcOf quarter u], .alu (.pack half.width) d [.reg lo, .reg hi]])
  | d, a =>
    if t.width == 128 then uncovered
    if let .word n := a then
      -- a special register read at its own width: as `varying` gives it, or as the launch fixes it (`srcS`)
      if let some w := varying.lookup n then
        if w != t.width then throw s!"{n} is read at {w} bits"
        return .ins [.havoc t.width (← dstOf t.kind d) []]
    let d ← dstOf t.kind d
    pure (.ins [.alu .mov d [← srcS t a]])

/-- `.ue8m0x2`'s two forms the reader takes. `cvt.frnd3{.satfinite}.ue8m0x2.f32 d, a, b` (S:19655, S:19675): `d` a
`.b16` (S:19781), each `.f32` source converted to `.ue8m0` and `a` packed high (`AluOp.ue8m0`). `cvt.rn.bf16x2.ue8m0x2
d, a` (S:19657), the one form in `.rn`: each byte of the `.b16` `a` converted to `.bf16`, the high byte's high
(S:19787–19791; `CvtSrc.scale`). The types are read in order, the destination's first. Not covered: the `.bf16x2`
source (S:19656). -/
def cvtUe8m0 : Form := do
  if ← flag "rn" then
    unless ← need "type" [("bf16x2", true), ("ue8m0x2", false)] do throw "cvt.rn to .bf16x2 from .ue8m0x2 (S:19657)"
    need "type" [("ue8m0x2", ())]
    let d ← dst (.b 32)
    return .ins [.alu (.fcvt (.scale .ue8m0) Float.bf16 1 2 .rn false false false) d [← src (.b 16)]]
  let up ← need "rounding modifier (S:19675)" [("rz", false), ("rp", true)]
  let sf ← flag "satfinite"
  unless ← need "type" [("ue8m0x2", true), ("f32", false)] do throw "cvt to .ue8m0x2 from .f32 (S:19655)"
  let t ← ty ["f32"]
  let d ← dst (.b 16)
  pure (.ins [.alu (.ue8m0 up sf) d [← src t, ← src t]])

/-- `cvt.rs{.satfinite}.{f16x2,bf16x2}.f32 d, a, b, rbits` and `cvt.rs.satfinite.f8x4type.f32 d, {a, b, e, f}, rbits`
with the `.f6x4type` and `.f4x4type` forms (S:19628–19653, S:19683–19685): each `.f32` source rounded stochastically
by the random bits `rbits` (`AluOp.rs`) and packed, `a` highest (S:19921–19939), into a `.b32` `d`, or a `.b16` for
`.e2m1x4` (S:19745). Not covered: `.relu`. -/
def cvtRs : Form := do
  let (_, t) ← tyNamed ["f16x2", "bf16x2", "e4m3x4", "e5m2x4", "e2m3x4", "e3m2x4", "e2m1x4"]
  let .f f k := t | throw "cvt.rs to a floating-point type"
  let sf ← if k == 4 then need "satfinite (S:19641)" [("satfinite", true)] else flag "satfinite"
  let s ← ty ["f32"]
  let d ← dst t
  let xs ← if k == 2 then pure [← next, ← next] else match ← next with
    | .vec xs => if xs.length == 4 then pure xs else throw "four sources (S:19641)"
    | _ => throw "four sources in braces (S:19641)"
  let srcs ← xs.mapM (srcS s)
  pure (.ins [.alu (.rs f k sf) d (srcs ++ [← src (.b 32)])])

/-- `cvt.pack.sat.{u16,s16}.s32 d, a, b` and `cvt.pack.sat.{u8,s8,u4,s4,u2,s2}.s32.b32 d, a, b, c` (S:20437–20510):
`a` and `b` limited to the type's range, `MIN(convertType)`–`MAX(convertType)`, as `.sat` states (S:20490–20492), by
signed `max` then `min`; `b`'s low bits in `d`'s lowest, `a`'s above them, and `c`'s low bits above both (`bfi`).
PTX's semantics block limits `a` below and then overwrites that with its upper limit of `a` (S:20468–20469), which
would not limit below; on the B300 both are limited in every row of every form (T1660). -/
def cvtPack : Form := do
  need "sat (S:20445-20449)" [("sat", ())]
  let (sg, w) ← need "type" [("u16", (false, 16)), ("s16", (true, 16)), ("u8", (false, 8)), ("s8", (true, 8)),
    ("u4", (false, 4)), ("s4", (true, 4)), ("u2", (false, 2)), ("s2", (true, 2))]
  need "type" [("s32", ())]
  if w < 16 then need "type" [("b32", ())]
  let d ← dst (.b 32)
  let a ← src (.s 32)
  let b ← src (.s 32)
  let (lo, hi) := if sg then (2 ^ 32 - 2 ^ (w - 1), 2 ^ (w - 1) - 1) else (0, 2 ^ w - 1)
  -- `x` clamped to `[lo, hi]` through `r` into `t`
  let lim := fun (x : Src Reg) (r t : Reg) => [Instr.alu (.max 32 true) r [x, .imm lo], .alu (.min 32 true) t [.reg r, .imm hi]]
  let (ra, ta, rb, tb) := (← freshReg, ← freshReg, ← freshReg, ← freshReg)
  let ls := lim a ra ta ++ lim b rb tb
  if w == 16 then return .ins (ls ++ [.alu (.bfi 32) d [.reg ta, .reg tb, .imm 16, .imm 16]])
  let c ← src (.b 32)
  let t ← freshReg
  pure (.ins (ls ++ [.alu (.bfi 32) t [.reg ta, .reg tb, .imm w, .imm w],
    .alu (.bfi 32) d [c, .reg t, .imm (2 * w), .imm (32 - 2 * w)]]))

/-- `cvt{.frnd|.irnd}{.ftz}{.sat}{.satfinite}.dtype.atype d, a`, and `cvt.frnd{.satfinite}.f16x2.f32 d, a, b` with the
other packed destinations (S:19615–20436), in registers of the types' width or, for an integer or bit-size type, wider
(S:8053–8067):
* between integer types, without a modifier, the source's bits sign-extended or truncated, a signed destination narrower
  than its register sign-extended to it (`AluOp.cvt`, S:6441–6445);
* to a floating-point type, element by element in the mode its rounding modifier names, or `.rn` where none is given and
  no precision is lost (S:20045–20048), with `.ftz`, `.sat` and `.satfinite` (`AluOp.fcvt`); the two-source pack puts
  `a` high, `b` low (S:19690–19693, S:19723–19727); with `.relu`, to 16 bits or fewer from `.f32`, or between a pair
  of 16-bit elements and a pair of 8 bits or fewer, by `.rn` or `.rz` (S:19626–19661), each element then clamped to +0
  if negative and a NaN made the canonical NaN (S:20109–20114), `max.NaN` with +0 (`Float.Arith.pick`, +0 above −0),
  so −0 is counted negative by its sign, which the text leaves open: on the B300, `.relu` took −0 to +0 into `.e2m3x2`
  and `.e3m2x2` and in every `cvt.rs` form (T1645);
* between one floating-point type of `.dtype`'s, `.f16`, `.bf16`, `.f32` or `.f64`, with an integer rounding modifier,
  the source rounded to an integral value in the mode it names (`.rni` as `.rn`, …; S:19972–19994, S:20078–20080), with
  `.ftz` and `.sat` (`AluOp.flt`, `Float.Arith.rint`);
* from a floating-point type to an integer one, any value of the register's width (`Instr.havoc`, D-FL);
* to `.bf16x2` from a pair of 8 bits or fewer with `.scaled::n2::ue8m0` and a scale factor `s`: each element
  converted, then multiplied by its `.ue8m0` code of `s`, the high element's the high byte (S:19716–19722, S:19821–
  19831): the conversion, `s`'s widening (`CvtSrc.scale`) and a `mul.rn.bf16x2`, which rounds the exact product
  once, then under `.satfinite` an exact conversion that takes an infinity to the largest finite value, and `.relu`'s
  clamp, as the B300 gives in every row (T1660); without `s`, the plain conversion (scale 1, S:19721–19722);
* to or from `.ue8m0x2`, `cvtUe8m0`;
* in `.rs`, `cvtRs`.

`.tf32` is a destination from `.f32` only, by `.rn` or `.rz` with `.satfinite` and `.relu` (S:19634–19635): its
code in a 32-bit register's high 19 bits, the low 13 zero (`Float.tf32`, `Fmt.round`), as the B300 gives (T1660).
Refused by name: the bit-size types, `.pred` and `.f32x2`, which the syntax omits (S:19623–19680), `.tf32` as a
source, and `.rna`, whose only form is to `.tf32` (S:19634): ptxas 13.3 and 12.9 lower it to integer operations
that take a NaN whose payload lies in the 13 dropped bits to an infinity, or under `.satfinite` to the largest
finite value (T1660), where PTX gives a NaN (S:20118–20119).

Not covered: an integer rounding modifier to a floating-point type from an integer or from another size, which is
illegal (S:19974–19976), or between `.f16` and `.bf16`, and a modifier between integer types. -/
def cvt : Form := do
  if (← getThe Rest).quals.contains "ue8m0x2" then return ← cvtUe8m0
  if ← flag "rs" then return ← cvtRs
  if ← flag "pack" then return ← cvtPack
  if ← flag "rna" then refuse "cvt.rna.tf32.f32: ptxas lowers it to integer operations that take some NaNs to an infinity (T1660; S:20118-20119)"
  -- one rounding modifier, `.frnd` or `.irnd`: its mode, and whether it rounds to an integer (S:19623–19624,
  -- S:19672–19673)
  let rd ← one (rnds.map (fun (s, m) => (s, (m, false))) ++ rnds.map fun (s, m) => (s ++ "i", (m, true)))
  let dt ← need "type" PTX.types
  let st ← need "type" PTX.types
  let tf := dt == .f Float.tf32 1
  if [dt, st].any (fun t => (t matches .b _ | .pred) || t == .f Float.f32 2) || st == .f Float.tf32 1 then
    refuse "cvt at a bit-size type, .pred or .f32x2, or from .tf32 (S:19623-19680)"
  if tf && (st != .f Float.f32 1 || !(rd matches some (.rn, false) | some (.rz, false))) then
    throw "cvt to .tf32 is from .f32 by .rn or .rz (S:19634-19635)"
  let dO ← next
  let aO ← next
  let bO ← next?
  let f32 := fun (t : PTX.Ty) => t.shape == some (Float.f32, 1)
  let pair := fun (t : PTX.Ty) (p : Nat → Bool) => t.shape.any fun (e, k) => k == 2 && p e.bits
  -- `.satfinite` in the narrowing forms from `.f32` (or `.f16x2`) to 16 bits or fewer or to `.tf32`, and to `.bf16x2`
  -- from a pair of 8 bits or fewer, required to the pairs of 8-bit or narrower elements (S:19626–19652,
  -- S:19862–19868); `.ftz` and `.sat` only in the one-source form without it (S:19623–19624), `.ftz` beside an `.f32`
  -- but not to `.tf32` (S:20086–20089, S:19634–19635), `.sat` to an integer or to `.f16`, `.f32`, `.f64` (S:20034,
  -- S:20106–20107)
  let sf ← if dt.shape.any (·.1.bits ≤ 8) then need "satfinite (S:19637)" [("satfinite", true)]
    else if dt.shape.any (·.1.bits == 16) && (f32 st || st.shape == some (Float.f16, 2)) || tf ||
      dt.shape == some (Float.bf16, 2) && pair st (· ≤ 8) then flag "satfinite"
    else pure false
  -- `.relu` from `.f32` to 16 bits or fewer or to `.tf32`, or between a pair of 16-bit elements and a pair of 8 bits or
  -- fewer (S:19626–19661)
  let relu ← if dt.shape.any (·.1.bits ≤ 16) && f32 st || tf ||
      [(dt, st), (st, dt)].any fun (a, b) => pair a (· == 16) && pair b (· ≤ 8) then flag "relu" else pure false
  if relu && !(rd matches some (.rn, false) | some (.rz, false)) then throw "cvt .relu rounds by .rn or .rz (S:19626-19661)"
  -- `.scaled::n2::ue8m0` only to `.bf16x2` from a pair of 8 bits or fewer (S:19639–19669)
  let sc ← if dt.shape == some (Float.bf16, 2) && pair st (· ≤ 8) then flag "scaled::n2::ue8m0" else pure false
  let gen := bO.isNone && !sf && !relu
  let ftz ← if gen && !tf && (f32 dt || f32 st) then flag "ftz" else pure false
  let sat ← if gen && (dt.int || [Float.f16, Float.f32, Float.f64].any fun f => dt.shape == some (f, 1)) then flag "sat"
    else pure false
  let rw ← regWidth dt [dO]
  let d ← dstOf (.bits rw) dO
  let srcT := fun (o : Opd) => do srcS (st.at (max st.width ((← regBits o).getD 0))) o
  let a ← srcT aO
  match dt.shape, st.shape, bO with
  | none, some _, none => pure (.ins [.havoc rw d [a]])
  | none, none, none =>
    if rd.isSome || sat then uncovered
    let (dw, sw, sg) := (dt.width, st.width, st.signed)
    let o := if dt.signed && dw != rw then AluOp.cvt rw (min dw sw) (sg || dw ≤ sw) else .cvt dw sw sg
    pure (.ins [.alu o d [a]])
  | some (f, k), src, b? =>
    if let some (m, true) := rd then
      unless dt == st && b?.isNone && k == 1 do uncovered
      return .ins [.alu (.flt .rint f 1 m ftz sat) d [a]]
    -- a source of eight bits or fewer converts in `.rn` to `.f16x2` or `.bf16x2` only (S:19638–19652)
    if src.any (·.1.bits ≤ 8) && !(rd == some (.rn, false) && (f == Float.f16 || f == Float.bf16)) then
      throw "a narrow source converts in .rn to .f16x2 or .bf16x2 (S:19638-19652)"
    -- the instructions `xs`, then `last` into `d`, through `.relu`'s clamp when it is given
    let tail (xs : List (Instr Reg)) (last : Reg → Instr Reg) : Form := do
      if !relu then return .ins (xs ++ [last d])
      let r ← freshReg
      pure (.ins (xs ++ [last r, .alu (.flt (.pick true true 2) f k .rn false false) d [.reg r, .imm 0]]))
    if let (true, some sO, some (e, _)) := (sc, b?, src) then
      let (r, t) := (← freshReg, ← freshReg)
      let xs := [.alu (.fcvt (.flt e) f 1 2 .rn false false false) r [a],
        .alu (.fcvt (.scale .ue8m0) f 1 2 .rn false false false) t [← srcS (.b 16) sO]]
      let mul := fun o => Instr.alu (.flt .mul f 2 .rn false false) o [.reg r, .reg t]
      if !sf then return ← tail xs mul
      let p ← freshReg
      return ← tail (xs ++ [mul p]) fun o => .alu (.fcvt (.flt f) f 1 2 .rn false false true) o [.reg p]
    let (g, k', n, exact) ← match src, b? with
      | some (e, k'), none => pure (CvtSrc.flt e, k', 1, decide (e.expWidth ≤ f.expWidth ∧ e.fracWidth ≤ f.fracWidth))
      | none, none => pure (.int st.width st.signed, 1, 1, false)
      | some (e, 1), some _ => pure (.flt e, 1, 2, false)
      | _, _ => uncovered
    if k != k' * n then uncovered
    if k == 2 && !(rd matches some (.rn, _) | some (.rz, _)) then throw "a pair's conversion is .rn or .rz (S:19627, S:19631, S:19637, S:19674)"
    let m ← match rd with
      | some (m, _) => pure m
      | none => if exact then pure Float.Mode.rn else uncovered
    let srcs ← match b? with | some b => do pure [a, ← srcT b] | none => pure [a]
    tail [] fun o => .alu (.fcvt g f n k' m ftz sat sf) o srcs
  | _, _, _ => uncovered

/-- The state space an address form's qualifier names (`cvta`, `isspacep`), with its window (`windowOf`). `.shared` is
`.shared::cta` (S:19487, S:19572–19573); `.param` is `.param::entry` (S:19480–19481, S:19575). -/
def spaceWindow : R (Space × Option (Src Reg × Src Reg × Src Reg × List (Instr Reg))) := do
  let (s, own) ← need "state space" [("global", (Space.global, false)), ("shared", (.shared, true)),
    ("shared::cta", (.shared, true)), ("shared::cluster", (.shared, false)), ("param", (.param, false)),
    ("param::entry", (.param, false)), ("local", (.local, false))]
  pure (s, ← windowOf s own)

/-- `cvta.space.size d, a` and `cvta.to.space.size d, a` (S:19528–19614): for `.global` the identity, a `mov`; for the
other spaces, at 64 bits, `a`'s offset in its space at the same offset in the space's generic window (`spaceWindow`,
`cvtaInto`), and `.to` the reverse. Open: an operand outside the window converts to an address `2^31` past the result
window's start, where a displacement or a separate launch allocation (`KLaunch.locate`) may still yield a byte. A
variable operand is taken only without `.to`, in the space named. Refused by name: a 32-bit conversion of a `.shared`,
`.param` or `.local` address, as a generic address has the module's address size, 64 (S:48416–48426,
`decodeKernelText`), and the front end's windows lie past 2^32 (`sharedGeneric`). -/
def cvta : Form := do
  let toS ← flag "to"
  let (want, win) ← spaceWindow
  let t ← ty ["u32", "u64"]
  let dO ← next
  let aO ← next
  let sym := match aO with | .word s | .sum s _ => some s | _ => none
  if let some s := sym then
    if let some (.var v) := (← read).name s then
        if toS then throw "cvta.to takes a register operand, not a symbol (S:19546)"
        if v.space != want then throw s!"cvta space mismatch on {v.name} (S:19560-19576)"
  if win.isSome && t.width != 64 then
    refuse "a 32-bit cvta of a .shared, .param or .local address (the module's address size is 64, S:48416-48426)"
  let a ← srcOf t aO
  let lines ← cvtaInto toS win a
  pure (.ins (lines (← dstOf t.kind dO)))

/-- `isspacep.space p, a` (S:19469–19477): whether the generic address `a` lies in the space's window (`spaceWindow`;
D-BASE, at `sharedGeneric`), for `.shared{::cta}` the executing CTA's part of the cluster's (S:19487, S:19491–19493),
for `.param{::entry}` the kernel parameters' (S:19478–19480); for `.global`, whether it lies outside the cluster's
shared window and the `.local` one, the generic space less the windows of `.const`, which the front end does not place
(`genericWindow`), `.local` and `.shared`, `.param`'s included (S:5655–5659, S:19487–19490). `a` is a 64-bit register;
a literal or a variable is not covered. Refused by name: a 32-bit address, which PTX allows (S:19476–19477), since the
module's address size is 64 (S:48416–48426); `.const`. -/
def isspacep : Form := do
  refuseQ (· == "const") "isspacep .const (S:19471)"
  let (_, win) ← spaceWindow
  let p ← dst .pred
  let .word r ← next | throw "isspacep: an address register expected"
  let (a, k) ← regNamed (fun k => k == (PTX.Ty.u 64).kind || k == (PTX.Ty.u 32).kind) r
  if k != (PTX.Ty.u 64).kind then
    refuse "isspacep of a .u32 address (S:19476-19477; the module's address size is 64, S:48416-48426)"
  -- `q`: whether `a`'s offset `off` from `base` compares by `c` with `size`
  let offset := fun (c : Cmp) (q off : Reg) (base size : Src Reg) =>
    ([.alu (.sub 64) off [.reg a, base], .alu (.setp c 64 false) q [.reg off, size]] : List (Instr Reg))
  if let some (_, base, size, sized) := win then return .ins (sized ++ offset .lt p (← freshReg) base size)
  let (some (_, bs, zs, sized), some (_, bl, zl, _)) := (← windowOf .shared false, ← windowOf .local false) |
    throw "isspacep .global: no shared or .local window (genericWindow)"
  let (sh, lo, o1, o2) := (← freshReg, ← freshReg, ← freshReg, ← freshReg)
  pure (.ins (sized ++ (offset .ge sh o1 bs zs ++ offset .ge lo o2 bl zl ++ [.alu (.and 1) p [.reg sh, .reg lo]])))

/-! ## Integer and bit computations -/

/-- `div.type d, a, b` and `rem.type d, a, b` (S:9886–9964, S:12193–12200): `AluOp.div`, `rem` (D-REM); `div.rnd{.ftz}`
on floats rounded once (`AluOp.flt`). `div.approx.f32` and `div.full.f32` use `Instr.approx` with the bounds in
`Fn.bound`. Open for `div.approx` with `2^126 < |b| < 2^128` (S:12210–12219, `SURFACE.md`). -/
def divRem (rem : Bool) : Form := do
  if rem then
    let t ← ty us16to64
    return ← alu (.rem t.width t.signed) t [t, t]
  if let some which := (← oneOf ["approx", "full"]) then
    let ftz ← flag "ftz"
    let t ← ty ["f32"]
    let d ← dst t
    return .ins [.approx (.div (which == "full")) ftz d [← src t, ← src t]]
  match ← one rnds with
  | some m =>
    let t ← ty ["f32", "f64"]
    let ftz ← ftzOn t
    let .f f k := t | uncovered
    alu (.flt .div f k m ftz false) t [t, t]   -- `div` takes no `.sat` (S:12193–12196; ptxas rejects it)
  | none =>
    let t ← ty us16to64
    alu (.div t.width t.signed) t [t, t]

/-- `neg.type d, a` and `abs.type d, a` (S:9966–10064, S:12283–12389, S:14055–14058, S:14122–14125). On a signed
integer type, `neg` is `AluOp.neg`, and `abs`, `d = |a|` (S:9983), is the larger of `a` and `−a` (`AluOp.max` after
`AluOp.neg` into a fresh register), `|a|` cut to the type's width as every integer result is: the type's least value is
its own magnitude (on the B300, T1645), and at 16 bits it has none, as `neg`'s (D-NEG). On a floating-point type, each
half of `.f16x2` and `.bf16x2` (S:14064–14066, S:14131–14133), exactly, with `.ftz` (`AluOp.flt`). -/
def negAbs (isNeg : Bool) : Form := do
  let t ← ty ["f16", "bf16", "f32", "f64", "f16x2", "bf16x2", "s16", "s32", "s64"]
  if let .f f k := t then alu (.flt (if isNeg then .neg else .abs) f k .rn (← ftzOn t) false) t [t]
  else if isNeg then alu (.neg t.width) t [t]
  else
    let d ← dst t
    let a ← src t
    let r ← freshReg
    pure (.ins [.alu (.neg t.width) r [a], .alu (.max t.width true) d [a, .reg r]])

/-- `min` and `max` (S:10065–10250, S:12390–12654, S:14181–14414). On an integer type, at its width, signed when the
type is (`AluOp.min`, `max`); `.relu.s32` then clamps a negative result to 0 (S:10074, S:10127, S:10166, S:10219). On a
floating-point type, with `.ftz` and `.NaN`, of two sources or, at `.f32`, three (`Float.Arith.pick`). `.xorsign.abs` of
two sources (S:12398, S:12530, S:14305–14308) is as PTX's text gives it (S:12544–12551, S:12585–12603, S:14338–14353):
the pick of the sources' absolute values (`Float.Arith.abs`), each element's sign bit then flipped where the sources'
signs differ; `.abs` alone, of three `.f32` sources (S:12399, S:12531), the pick of their absolute values (S:12409,
S:12541–12542, S:12456–12466, S:12588–12598; T1684). A NaN result's modifiers are ignored (S:12551): a pick of two NaNs is any NaN, still any NaN after the
flip, and under `.NaN` the flipped result is picked with itself under `.NaN`, so a NaN element is the canonical NaN
(S:12538), unflipped, and any other is kept. On the B300 every lane of every form gave this, a NaN lane beside a flipped
one included; the canonical NaN flipped was refuted (T1682). The packed semantics block tests `fA[i]` where the text
and the scalar blocks test the result (S:14373, against S:12551, S:12601, S:14352); the model follows the text, as the
B300 did (T1682). -/
def minMax (isMax : Bool) : Form := do
  let t ← ty (us16to64 ++ ["f16", "bf16", "f32", "f64", "f16x2", "bf16x2"])
  let .f f k := t | do
    let o := if isMax then AluOp.max t.width t.signed else .min t.width t.signed
    let relu ← if t == .s 32 then flag "relu" else pure false
    if !relu then return ← alu o t [t, t]
    let d ← dst t
    let r ← freshReg
    return .ins [.alu o r [← src t, ← src t], .alu (.max t.width t.signed) d [.reg r, .imm 0]]
  let ftz ← ftzOn t
  -- Neither modifier at .f64 (S:12400, S:12532).
  let (nan, xorsign) ← if f == Float.f64 then pure (false, false)
                        else do pure (← flag "NaN", ← flag "xorsign")
  if xorsign then
    need "abs (S:12548)" [("abs", ())]
    let (d, a, b) := (← dst t, ← src t, ← src t)
    let (x, y, m, s, sm) := (← freshReg, ← freshReg, ← freshReg, ← freshReg, ← freshReg)
    let r ← if nan then freshReg else pure d
    let signs := (List.range k).foldl (fun acc i => acc + f.sign true * 2 ^ (i * f.bits)) 0
    let abs := AluOp.flt .abs f k .rn ftz false
    let pick := AluOp.flt (.pick isMax nan 2) f k .rn ftz false
    return .ins ([.alu abs x [a], .alu abs y [b], .alu pick m [.reg x, .reg y], .alu (.xor t.width) s [a, b],
      .alu (.and t.width) sm [.reg s, .imm signs], .alu (.xor t.width) r [.reg m, .reg sm]] ++
      if nan then [.alu pick d [.reg r, .reg r]] else [])
  let absolute ← flag "abs"
  let d ← dst t
  let a ← src t
  let b ← src t
  let c ← (← next?).mapM (srcOf t)
  if c.isSome && f != Float.f32 then throw "a third min or max source only at .f32 (S:12399, S:12531)"
  let pick := AluOp.flt (.pick isMax nan (2 + c.toList.length)) f k .rn ftz false
  if !absolute then return .ins [.alu pick d ([a, b] ++ c.toList)]
  let some c := c | throw "`.abs` without `.xorsign` only of three sources (S:12399, S:12531)"
  let abs := AluOp.flt .abs f k .rn ftz false
  let (x, y, z) := (← freshReg, ← freshReg, ← freshReg)
  pure (.ins [.alu abs x [a], .alu abs y [b], .alu abs z [c], .alu pick d [.reg x, .reg y, .reg z]])

/-- `fma.rnd{.ftz}{.sat}.type d, a, b, c` (S:11948–12058, S:13919–14046), rounded once (`AluOp.flt`), and
`fma.rnd{.sat}.f32.{f16,bf16} d, a, b, c`, `a` and `b` in half precision (`mixed`); the rounding modifier is required
("no default", S:14888). The packed mixed form (sm_107f) leaves qualifiers unread (S:14859). -/
def fma : Form := do
  fltArith .fma (← ty fltLines)

/-- `rcp`, `sqrt`, `rsqrt`, `ex2`, `lg2` and `tanh` (S:12655–13140, S:13327–13542, S:14423–14425, S:14516–14520), in
their syntax's forms. An `.approx` `.f32` gives a result within PTX's stated error (`Instr.approx`,
`Model/Approx.lean`), another type any value of its width (D-FL, `Instr.havoc`); `rcp.rnd` the division of one and
`sqrt.rnd` the root, rounded once (`AluOp.flt`). `tanh` has no `.ftz` form (S:13498, S:14423–14425), so a subnormal
source is read as itself, as PTX supports (S:13542). -/
def approxUn (name : String) (g : Float.Fn) : Form := do
  let ap ← flag "approx"
  let m ← if ap then pure none else one rnds
  let ftz ← flag "ftz"
  let t ← ty (match g with
    | .ex2 => ["f32", "f16", "bf16"]
    | .tanh => ["f32", "f16", "f16x2", "bf16", "bf16x2"]
    | _ => ["f32", "f64"])
  let .f f _ := t | uncovered
  let f32 := f == Float.f32
  let (approxOk, exact) : Bool × Option Float.Arith := match g with
    | .rcp => (f32 || ftz, some .div)
    | .sqrt => (f32, some .sqrt)
    | .rsqrt => (true, none)
    | .ex2 => (f32 || f == Float.f16 && !ftz || f == Float.bf16 && ftz, none)
    | .lg2 => (f32, none)
    | .tanh => (!ftz, none)
    | .div _ => (false, none)
  let rounded := if f32 || !ftz then Prod.mk <$> m <*> exact else none
  unless ap && approxOk || rounded.isSome do throw s!"{name} outside its syntax's forms"
  let d ← dst t
  let a ← src t
  match rounded with
  | none => pure (.ins [if f32 then .approx g ftz d [a] else .havoc t.width d [a]])
  | some (md, o) =>
    pure (.ins [.alu (.flt o f 1 md ftz false) d (if o matches .div then [.imm (oneIn f), a] else [a])])

/-- `sin.approx{.ftz}.f32 d, a` and `cos.approx{.ftz}.f32 d, a` (S:13149, S:13242): any 32-bit value (D-FL,
`Instr.havoc`), which `.ftz` does not narrow. -/
def havocUn : Form := do
  needs ["approx"]
  ignore ["ftz"]
  let t ← ty ["f32"]
  let d ← dst t
  pure (.ins [.havoc t.width d [← src t]])

/-- `copysign.{f32,f64} d, a, b` (S:11575–11603): `a`'s sign bit into `b`'s value (`AluOp.bfi`). -/
def copysign : Form := do
  let t ← ty ["f32", "f64"]
  let d ← dst t
  let a ← src t
  let b ← src t
  pure (.ins [.alu (.bfi t.width) d [b, a, .imm 0, .imm (t.width - 1)]])

/-- `and`, `or`, `xor`, `not` on `.pred`, `.b16`, `.b32`, `.b64` (S:16162–16321), `.pred` the 1-bit type. -/
def logic (o : Nat → AluOp) (n : Nat) : Form := do
  let t ← ty ["pred", "b16", "b32", "b64"]
  alu (o t.width) t (.replicate n t)

/-- `shl.{b16,b32,b64}`, `shr.{b,u,s}{16,32,64}` (S:16689–16772): the count a `.u32` (`AluOp.shl`, `shr`). -/
def shift (right : Bool) : Form := do
  let t ← ty (if right then i16to64 else ["b16", "b32", "b64"])
  alu (if right then .shr t.width t.signed else .shl t.width) t [t, .u 32]

/-- `selp.type d, a, b, c` (S:15785–15807): `c ? a : b` (`AluOp.selp`). -/
def selp : Form := do
  let t ← ty (i16to64 ++ ["f32", "f64"])
  alu .selp t [t, t, .pred]

/-- The comparison operators (S:7769–7935): on an integer type `eq ne lt le gt ge` (`intCmps`) and, unsigned only,
`lo ls hi hs`, the unsigned `lt le gt ge` (`unsCmps`, Table 22); on a floating-point type the relations of Tables
23–25 (`fltCmps`): the six ordered ones, each unordered `u` form its ordered counterpart also holding where either
operand is NaN (S:7880–7883), and `num`, `nan`. -/
def intCmps : List (String × Cmp) := [("eq", .eq), ("ne", .ne), ("lt", .lt), ("le", .le), ("gt", .gt), ("ge", .ge)]
def unsCmps : List (String × Cmp) := [("lo", .lt), ("ls", .le), ("hi", .gt), ("hs", .ge)]
def fltCmps : List (String × Float.Rel) :=
  let ord : List (String × Float.Rel) := [("eq", ⟨false, true, false, false⟩), ("ne", ⟨true, false, true, false⟩),
    ("lt", ⟨true, false, false, false⟩), ("le", ⟨true, true, false, false⟩), ("gt", ⟨false, false, true, false⟩),
    ("ge", ⟨false, true, true, false⟩)]
  ord ++ ord.map (fun (s, r) => (s ++ "u", { r with un := true })) ++
    [("num", ⟨true, true, true, false⟩), ("nan", ⟨false, false, false, true⟩)]

/-- A comparison's register computation (`setp`, `set`): integer or floating-point, `t` the value where it holds. -/
def cmpOp (c : String) (ftz : Bool) (t : PTX.Ty) (v : Nat) : R AluOp := do
  let op : Option AluOp := match t with
    | .f f 1 => (fltCmps.lookup c).map fun r => .fsetp r f ftz v
    | _ => do
      let k ← intCmps.lookup c <|> (if t.signed then none else unsCmps.lookup c)
      guard (!(t matches .b _) || k == .eq || k == .ne)
      pure (.setp k t.width t.signed)
  let some op := op | uncovered
  pure op

/-- `.CmpOp{.ftz}` of two sources of type `st` into `d` (`setp`, `set`). On an integer type, `AluOp.setp`, `lo ls hi hs`
the unsigned `lt le gt ge` (S:7773–7779), only `eq` and `ne` on a bit-size type; on a floating-point type, `AluOp.fsetp`
with the relations of Tables 24 and 25 (S:7847–7935), giving `v` where it holds. The destinations come as their reader
`d`, read after the qualifiers as the syntax writes them (S:15567, S:15705–15706): `p`, and `setp`'s second, `q`; the
operation they name (`cmpOp`) is formed after the sources.

A combining operation `.BoolOp` with `{!}c` (S:15569, S:15707), or a second destination, follows PTX's semantics
blocks, `t = (a CmpOp b) ? 1 : 0; p = BoolOp(t, c); q = BoolOp(!t, c)` (S:15729–15731) and `d = BoolOp(t, c) ? 1.0f :
0x00000000`, all ones to an integer type (S:15630–15635): `t` and `c`, negated where written `!c` (`predInto`), are taken
first into fresh predicates, so a destination naming a source changes no later line; `p` receives `v` where its value holds and `0`
elsewhere (through `selp` unless `v` is 1), last, after `q`, so that a guard naming `p` holds for every line (one
naming `q` is refused, `readStmt`). Without `.BoolOp`, the operation is `.and` and `c` is 1, the value `t`. -/
def compare (st : PTX.Ty) (v : Nat) (d : R (Reg × Option Reg)) : Form := do
  -- The floating-point names include all six signed comparisons (S:7773–7779, S:7847–7883).
  let names := fltCmps.map (·.1) ++ unsCmps.map (·.1)
  let c ← need "comparison" (names.map fun s => (s, s))
  let bo ← one [("and", AluOp.and 1), ("or", AluOp.or 1), ("xor", AluOp.xor 1)]
  let ftz ← ftzOn st
  let (p, q) ← d
  let a ← src st
  let b ← src st
  if bo.isNone && q.isNone then return .ins [.alu (← cmpOp c ftz st v) p [a, b]]
  let cmp ← cmpOp c ftz st 1
  let (o, cR, neg) ← match bo with
    | some o => do let (cR, neg) ← predSrc; pure (o, cR, neg)
    | none => pure (AluOp.and 1, Src.imm 1, false)
  let t ← freshReg
  let cc ← freshReg
  let nt ← freshReg
  let u ← if v == 1 then pure p else freshReg
  pure (.ins ([.alu cmp t [a, b], predInto cc cR neg] ++
    (q.toList.flatMap fun q => [predInto nt (.reg t) true, .alu o q [.reg nt, .reg cc]]) ++
    .alu o u [.reg t, .reg cc] :: if v == 1 then [] else [.alu .selp p [.imm v, .imm 0, .reg u]]))

/-- `set` and `setp` comparing the packed type of `f`, `.f16x2` or `.bf16x2` (S:15895–16133), as PTX's semantics blocks
give: in each half, the low (`i = 0`) and the high (`i = 1`, both sources shifted down), the element comparison
`fA[i] CmpOp fB[i]` (`cmpOp`, with `.ftz` for `.f16x2` only) combined with `{!}c` by `.BoolOp` as `compare` combines
it; `set` writes `v` or 0 into each half of `d` (`d[i] = BoolOp(t[i], c) ? v : 0`: 1.0 to the packed type, `0xffff`
to `.u32` or `.s32`), and `setp`, given `p|q`, half 0's value to `p` and half 1's to `q`. On the B300 an integer
destination took `0xffff` in each half, as the block's packed branch gives (S:15975–15977), not the prose's
`0xffffffff` (S:15943) nor the 1.0 the block's test `stype == .bf16x2` would give (S:15971), every row in every form
as this reads it (T1660). -/
def compareX2 (f : Float.Fmt) (v : Nat) (d : R (Reg × Option Reg)) : Form := do
  let c ← need "comparison" (fltCmps.map fun (s, _) => (s, s))
  let bo ← one [("and", AluOp.and 1), ("or", AluOp.or 1), ("xor", AluOp.xor 1)]
  let ftz ← ftzOn (.f f 1)
  let (p, q) ← d
  let a ← src (.b 32)
  let b ← src (.b 32)
  let cmp ← cmpOp c ftz (.f f 1) 1
  let (o, cR, neg) ← match bo with
    | some o => do let (cR, neg) ← predSrc; pure (o, cR, neg)
    | none => pure (AluOp.and 1, Src.imm 1, false)
  let (a1, b1, t0, t1, cc, u0, u1) := (← freshReg, ← freshReg, ← freshReg, ← freshReg, ← freshReg, ← freshReg, ← freshReg)
  let tests := [.alu (.shr 32 false) a1 [a, .imm 16], .alu (.shr 32 false) b1 [b, .imm 16], .alu cmp t0 [a, b],
    .alu cmp t1 [.reg a1, .reg b1], predInto cc cR neg]
  match q with
  | some q => pure (.ins (tests ++ [.alu o p [.reg t0, .reg cc], .alu o q [.reg t1, .reg cc]]))
  | none =>
    let (e0, e1) := (← freshReg, ← freshReg)
    pure (.ins (tests ++ [.alu o u0 [.reg t0, .reg cc], .alu o u1 [.reg t1, .reg cc], .alu .selp e0 [.imm v, .imm 0, .reg u0],
      .alu .selp e1 [.imm v, .imm 0, .reg u1], .alu (.pack 16) p [.reg e0, .reg e1]]))

/-- `setp.CmpOp{.BoolOp}{.ftz}.type p[|q], a, b{, {!}c}` (S:15697–15784, S:16047–16050): `compare` into a predicate,
and its complement's into `q` where written. -/
def setp : Form := do
  let t ← ty (i16to64 ++ ["f16", "bf16", "f32", "f64", "f16x2", "bf16x2"])
  let d := do
    match ← next with
    | .pipe p q => do pure (← dstOf .pred p, some (← dstOf .pred q))
    | o => do pure (← dstOf .pred o, none)
  if let .f f 2 := t then
    return ← compareX2 f 1 do
      let (p, q) ← d
      let some _ := q | throw "setp of a packed type writes p|q (S:16053-16057)"
      pure (p, q)
  compare t 1 d

/-- `set.CmpOp{.BoolOp}{.ftz}.dtype.stype d, a, b{, {!}c}` (S:15559–15696, S:15904–15906) comparing a floating-point
type: `compare` into `d`, `1.0` to a floating-point destination, all ones to an integer one, where the comparison holds
(S:15588–15590); comparing a packed type, `compareX2` into `d`, of `.u32`, `.s32` or the packed type (S:15919–15923). -/
def set : Form := do
  let dt ← ty ["u32", "s32", "f32", "f16x2", "bf16x2"]
  let st ← ty ["f16", "bf16", "f32", "f64", "f16x2", "bf16x2"]
  if let .f f 2 := st then
    unless dt == st || dt matches .u 32 | .s 32 do throw "set of a packed type into .u32, .s32 or its own type (S:15919-15923)"
    return ← compareX2 f (if dt == st then oneIn f else 2 ^ 16 - 1) do pure (← dst dt, none)
  if dt matches .f _ 2 then throw "set into a packed type compares that type (S:15919-15923)"
  compare st (match dt with | .f f _ => oneIn f | t => 2 ^ t.width - 1) do pure (← dst dt, none)

/-- `lop3.b32 d, a, b, c, immLut` (S:16367): `AluOp.lop3`; with `.BoolOp`, `lop3.BoolOp.b32 d|p, a, b, c, immLut, q`
(S:16368–16370), also `p = (d != 0) BoolOp q` (S:16380, S:16582), `d` a fresh register where the sink `_` stands
(S:16382–16383), and `q` taken into a fresh predicate, its complement where written `!q` (`predInto`, as `setp`'s `{!}c`,
S:15707; ptxas 13.3 takes it). -/
def lop3 : Form := do
  let bo ← one [("and", AluOp.and 1), ("or", AluOp.or 1)]
  needs ["b32"]
  let some o := bo | alu .lop3 (.b 32) (.replicate 4 (.b 32))
  let .pipe dO pO ← next | throw "lop3.BoolOp: d|p expected"
  let d ← dstOf (.bits 32) dO
  let p ← dstOf .pred pO
  let xs ← (List.replicate 4 (PTX.Ty.b 32)).mapM src
  let (q, neg) ← predSrc
  let t ← freshReg
  let c ← freshReg
  pure (.ins [.alu .lop3 d xs, .alu (.setp .ne 32 false) t [.reg d, .imm 0],
    predInto c q neg, .alu o p [.reg t, .reg c]])

/-- `shf`'s and `bmsk`'s amount `c` into `n`: `min(c, 32)` with `.clamp` (`cl`), `c & 0x1f` with `.wrap` (S:16627,
S:10686–10703). -/
def amount (cl : Bool) (n : Reg) (c : Src Reg) : Instr Reg :=
  .alu (if cl then .min 32 false else .and 32) n [c, .imm (if cl then 32 else 31)]

/-- `shf.{l,r}.{clamp,wrap}.b32 d, a, b, c` (S:16606–16632): the 64 bits `b:a` (`bfi`) shifted by `c`'s `amount`, `c`
"the unsigned 32-bit value" (S:16615–16616); a right shift (`r`) keeps the 32 least significant bits, a left one the 32
most (`bfe`). `Tests/Alu.lean`'s `shf_lowered` shows these operations give PTX's result for every operand. -/
def shf : Form := do
  let r ← need "direction" [("l", false), ("r", true)]
  let cl ← need "mode" [("clamp", true), ("wrap", false)]
  needs ["b32"]
  let (d, a, b, c) := (← dst (.b 32), ← src (.b 32), ← src (.b 32), ← src (.u 32))
  let (n, x, y) := (← freshReg, ← freshReg, ← freshReg)
  pure (.ins [amount cl n c, .alu (.bfi 64) x [b, a, .imm 32, .imm 32],
    .alu (if r then .shr 64 false else .shl 64) y [.reg x, .reg n],
    .alu (.bfe 64 false) d [.reg y, .imm (if r then 0 else 32), .imm 32]])

/-- `bmsk.{clamp,wrap}.b32 d, a, b` (S:10660–10731): all ones inserted into 0 (`bfi`) from `a`'s `amount`, `b`'s
`amount` of them, ending at bit 31. `Tests/Alu.lean`'s `bmsk_lowered` shows these operations give PTX's result for every
operand. -/
def bmsk : Form := do
  let cl ← need "mode" [("clamp", true), ("wrap", false)]
  needs ["b32"]
  let (d, a, b) := (← dst (.b 32), ← src (.b 32), ← src (.b 32))
  let (p, q) := (← freshReg, ← freshReg)
  pure (.ins [amount cl p a, amount cl q b, .alu (.bfi 32) d [.imm (2 ^ 32 - 1), .imm 0, .reg p, .reg q]])

/-- `prmt.b32{.mode} d, a, b, c` (S:17407–17440): `AluOp.prmt`, the generic form. A `.mode` takes `c`'s two low bits
`k` as every byte's selector (S:17462–17463, S:17749), and its table gives, for each `k`, the source byte of each
destination byte, all below 8 (S:17487–17735), so no sign is replicated (S:17429–17430). That row is the generic form's
selector `s_k`, its byte `i`'s source in bits `4i` to `4i + 3`: the mode reads as the generic form under `s_k`, the
16 bits of `modes`' word `m` at `16k` (`m >> 16k`, whose higher bits the generic form does not read). -/
def prmt : Form := do
  let m ← one modes
  needs ["b32"]
  let some m := m | alu .prmt (.b 32) [.b 32, .b 32, .b 32]
  let d ← dst (.b 32)
  let a ← src (.b 32)
  let b ← src (.b 32)
  let c ← src (.b 32)
  let (k, sh, s) := (← freshReg, ← freshReg, ← freshReg)
  pure (.ins [.alu (.and 32) k [c, .imm 3], .alu (.shl 32) sh [.reg k, .imm 4], .alu (.shr 64 false) s [.imm m, .reg sh],
    .alu .prmt d [a, b, .reg s]])
where
  /-- Each mode's table (S:17487–17735), its rows `s_0`, …, `s_3` from the low 16 bits up. -/
  modes : List (String × Nat) := [("f4e", 0x6543543243213210), ("b4e", 0x0123701267015670),
    ("rc8", 0x3333222211110000), ("ecl", 0x3333322232113210), ("ecr", 0x3210221011100000),
    ("rc16", 0x3232101032321010)]

/-- `bfe.{u,s}{32,64} d, a, b, c` and `bfi.b{32,64} d, f, b, c, d` (S:10486–10601): the field's position and length
`.u32`s (`AluOp.bfe`, `bfi`). -/
def bfe : Form := do
  let t ← ty ["u32", "u64", "s32", "s64"]
  alu (.bfe t.width t.signed) t [t, .u 32, .u 32]
def bfi : Form := do
  let t ← ty ["b32", "b64"]
  alu (.bfi t.width) t [t, t, .u 32, .u 32]

/-- `popc.b{32,64}` (S:10251–10286), `clz.b{32,64}` (S:10291–10330) and `brev.b{32,64}` (S:10451–10485): the operation
`o` at the type's width, a count's destination (`count`) a `.u32`. -/
def bitUn (o : Nat → AluOp) (count : Bool) : Form := do
  let t ← ty ["b32", "b64"]
  alu (o t.width) (if count then .u 32 else t) [t]

/-- `dp4a.atype.btype d, a, b, c` and `dp2a.mode.atype.btype d, a, b, c` (S:10740, S:10788): `AluOp.dp` of `n`
elements, `c` and `d` a `.u32` if both types are, else an `.s32` (S:10750–10751, S:10803–10804). -/
def dp (n : Nat) : Form := do
  let hi ← if n == 2 then need "mode" [("lo", false), ("hi", true)] else pure false
  let a ← ty ["u32", "s32"]
  let b ← ty ["u32", "s32"]
  let c : PTX.Ty := if a.signed || b.signed then .s 32 else .u 32
  alu (.dp n hi a.signed b.signed) c [a, b, c]

/-- `bfind{.shiftamt}.{u,s}{32,64}` (S:10335–10384): the position's destination a `.u32`. -/
def bfind : Form := do
  let sh ← flag "shiftamt"
  let t ← ty ["u32", "u64", "s32", "s64"]
  alu (.bfind t.width t.signed sh) (.u 32) [t]
end Lachesis.Front
