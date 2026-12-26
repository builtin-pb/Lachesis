import Model.Float
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Approximate floating-point results

What an approximate `.f32` instruction (`Instr.approx`, `Model/Syntax.lean`) gives, as PTX states it: a value within
PTX's stated error of the real function. The half-precision and `.f64` approximate forms, `sin` and `cos` give any value of
the destination's width instead (`AluOp.any`, D-FL).

1. **The exact result.** The sources are read with the instruction's `.ftz` (`Fmt.ex`). On a corner case the
   instruction's table gives the result exactly (`Fn.special`). For `rcp`, `sqrt` and `rsqrt` those tables are IEEE's
   division and root (S:12684–12700, S:12885–12897, S:12998–13025); `ex2`, `lg2` and `tanh` have their own
   (S:13433–13456, S:13349–13376, S:13514–13538), and `div.approx` has a zero or a NaN by a divisor above `2^126`
   (S:12213–12215). Elsewhere PTX bounds the result against `y`, the real function of the sources' values (`Fn.real`,
   over Mathlib's `Real`).
2. **The bound** (`Fn.bound`, an `Err`) is PTX's statement for the input, or none where PTX states none, and then the
   result is any value of the width, flushed (4). It admits a result within `steps` steps of the correct rounding of some `z` within
   `abs + rel·|y|` of `y` (`Err.Holds`). "The maximum ulp error is k" is `⟨k, 0, 0⟩` (`z = y`); "the maximum absolute
   (relative) error is e" is `⟨0, e, 0⟩` (`⟨0, 0, e⟩`), the rounding of a value within the error. An ulp is read as a
   step between adjacent representable values (`Fmt.ord`; D-ULP, at `Err`).
3. **Correctly rounded** means the model's one rounding, `Fmt.round` (to nearest even, an overflow to the infinity),
   applied to a real through rationals on each side of it (`Rounds`). There is no second rounding.
4. **`.ftz`** flushes a subnormal result to the zero of its sign, after the bound (`Fmt.flush`, S:13466).

The relation `Holds` is part of what the step picks (`Pick`, `Model/Step.lean`), so `Instr.step` stays one
computable function. Two runs of one instruction on equal sources may differ (T909). The checker and the proved check
(`Tools/`) decide a step with a given result by computable checks proved to imply `Holds`.
-/

namespace Lachesis.Float

open Lachesis

/-! ## Reals and rationals of exact values -/

/-- A rational as an exact value, its sign the rational's (a zero is +0). -/
def ofRat (a : ℚ) : Ex := .num (decide (a < 0)) a.num.natAbs a.den 0

/-- The rational a number names, `±n / d · 2^q`; 0 for a NaN or an infinity (never read there: `Fn.special`). -/
def Ex.toRat : Ex → ℚ
  | .num neg n d q => (if neg then -1 else 1) * ((n : ℚ) / d) * (2 : ℚ) ^ q
  | _ => 0

/-- A finite number (any sign, zero included). -/
def Ex.fin (x : Ex) : Bool := x matches .num ..

/-- A finite nonzero number, and a finite positive one. -/
def Ex.finNZ (x : Ex) : Bool := x matches .num _ (_ + 1) _ _

def Ex.pos (x : Ex) : Bool := x matches .num false (_ + 1) _ _

/-- One, exactly. -/
def one : Ex := .num false 1 1 0

/-! ## Correct rounding, steps and the flush -/

/-- The real `y` rounds to nearest even into `f` as bits `c`: some rationals `a ≤ y ≤ b` both round to `c` by the
model's rounding (`Fmt.round`, an overflow to the infinity). For a rational `y`, `a = b = y` will do. Rounding
boundaries are dyadic rationals, so an irrational `y` lies strictly inside one value's interval. -/
def Rounds (f : Fmt) (y : ℝ) (c : Nat) : Prop :=
  ∃ a b : ℚ, (a : ℝ) ≤ y ∧ y ≤ b ∧ f.round .rn false false (ofRat a) = some c ∧ f.round .rn false false (ofRat b) = some c

/-- The position of bits `r` among `f`'s values in order: its magnitude's bits, negative with its sign; ±0 are both 0
and each infinity is next to the largest finite value (the encoding's own order). -/
def Fmt.ord (f : Fmt) (r : Nat) : Int :=
  if r / f.signMaskNat % 2 = 1 then -((r % f.signMaskNat : Nat) : Int) else ((r % f.signMaskNat : Nat) : Int)

/-- Under `.ftz` a subnormal result becomes the zero of its sign (S:13466); on the machines no `.ftz` form returns a
subnormal (T908). The flush is `Fmt.round`'s own `.ftz` rounding of the word, which flushes a subnormal and leaves a
normal value, a zero or an infinity unchanged. -/
def Fmt.flush (f : Fmt) (ftz : Bool) (y : Nat) : Nat :=
  if ftz then (f.round .rn true false (f.ex false y)).getD y else y

/-! ## The bound -/

/-- PTX's statement of an approximate result's error: the result lies within `steps` steps (`Fmt.ord`) of the correct
rounding of some value within `abs + rel·|y|` of the exact result `y`.

Departure from PTX (choice, both): D-ULP. A maximum error of `k` ulps is read as at most `k` steps between adjacent
values of the format, counted from the correctly rounded result. PTX defines no ulp, and only `ex2`'s bound says that it
is taken "from correctly rounded result". If an ulp is the distance between the values at the exact result, and the
error is taken from that result, the reading is stricter (more outcomes) by the half ulp the rounding moves, and looser
(fewer outcomes) just below a power of two, where the values lie half as far apart: `1 − 2^-22` is two ulps of 1 from
`1.0 / 1.0`, but four steps, and the model excludes it, so a program may rely on a result another machine would not give.
PTX: S:12212–12219, S:12682, S:13457–13458. Basis: hardware. On the B300, H200 and A100 `ex2.approx` and `rcp.approx`,
with and without `.ftz`, over all 2^32 inputs, and `div.full.f32` over a sample of 2^32 pairs of its 2^64, came no
further than 2 steps, `rcp` 1, from the correctly rounded result, while `ex2` came 2.38 ulps and `div.full` 2.12 from the
exact one (T908). `div.approx` has no run of its own; ptxas compiles it to `div.full`'s `MUFU.RCP` and `FMUL`.
Tests: `Tests/Approx.lean`, `ulp_below_one`. -/
structure Err where
  steps : Nat
  abs : ℝ
  rel : ℝ

/-- Bits `r` of `f` meet error `e` for the exact result `y`: `r` is not a NaN, and some `z` within `e.abs + e.rel · |y|`
of `y` rounds to a value `c` within `e.steps` steps of `r`. One statement covers both kinds of bound: an ulp bound
(`abs = rel = 0`, so `z = y` and `r` is within `steps` of `y`'s rounding) and an absolute or relative bound
(`steps = 0`, so `r` is the rounding of some `z` inside the bound). For the latter, `r` may lie up to half an ulp past
the bound. Bounding `r`'s own value against `y` instead would need a statement for each kind; for an absolute or relative
bound this one admits a superset of PTX's results, and for ulps D-ULP says what it admits. -/
def Err.Holds (e : Err) (f : Fmt) (y : ℝ) (r : Nat) : Prop :=
  (f.model r).isNaN = false ∧
    ∃ z c, |z - y| ≤ e.abs + e.rel * |y| ∧ Rounds f z c ∧ |f.ord r - f.ord c| ≤ (e.steps : Int)

/-- `2^e`, PTX's way of stating an error ("2-22.9" in the text: 2^-22.9). -/
noncomputable def tp (e : ℝ) : ℝ := (2 : ℝ) ^ e

/-! ## The functions, their corner cases and their bounds -/

/-- The real function each computes ("Semantics", e.g. `d = 2 ^ a`, S:13425; `d = log(a) / log(2)`, S:13343;
`d = tanh(a)`, S:13508). -/
noncomputable def Fn.real : Fn → List ℝ → ℝ
  | .rcp, [x] => x⁻¹
  | .div _, [a, b] => a / b
  | .sqrt, [x] => √x
  | .rsqrt, [x] => (√x)⁻¹
  | .ex2, [x] => (2 : ℝ) ^ x
  | .lg2, [x] => Real.logb 2 x
  | .tanh, [x] => Real.tanh x
  | _, _ => 0

/-- The corner tables on the inputs outside the functions' finite domains. `rcp`, `sqrt` and `rsqrt` use IEEE
division and root (`Ex.div`, `Ex.sqrt`, S:12684–12700, S:12882–12909, S:12996–13028). `ex2`, `lg2` and `tanh`
have their own tables (S:13433–13456, S:13349–13376, S:13514–13538). The three functions whose finite domain
is positive return a NaN on negative inputs, including subnormals when unflushed (S:12934–12939, S:13029–13035,
S:13381–13387). With `.ftz` such a subnormal enters as −0 (`Fmt.ex`).

`div.approx` by a finite `|b| > 2^126` is `a` times a zero of `b`'s sign: "computed as d = a * (1/b)", it "returns NaN" if
`a` is an infinity and otherwise "a sign-preserving zero" (S:12212–12215). A NaN `a` gives a NaN, as in every
computation, which that sentence leaves out. The machines do this from the least such `b`: `div.approx` is one
`MUFU.RCP` of `b` and one `FMUL` (ptxas 12.9 to 13.3, `sm_80` to `sm_103a`), and `rcp.approx.ftz`, that `MUFU.RCP`
alone, gave a zero of `b`'s sign for all 2^25 − 2 of them on the B300, A100 and H200 (T908). -/
def Fn.special : Fn → List Ex → Option Ex
  | .rcp, [x] => if x.finNZ then none else some (one.div x)
  | .sqrt, [x] => if x.pos then none else some x.sqrt
  | .rsqrt, [x] => if x.pos then none else some (one.div x.sqrt)
  | .ex2, [x] => match x with
    | .inf true => some (.num false 0 1 0)
    | .num _ 0 _ _ => some one
    | .num _ (_ + 1) _ _ => none
    | x => some x
  | .lg2, [x] => match x with
    | .num _ 0 _ _ => some (.inf true)
    | .num false (_ + 1) _ _ => none
    | .inf false => some (.inf false)
    | _ => some (.nan false)
  | .tanh, [x] => match x with
    | .inf neg => some (.num neg 1 1 0)
    | .num _ (_ + 1) _ _ => none
    | x => some x
  | .div false, [a, b] => if b.fin ∧ (2 : ℚ) ^ (126 : ℤ) < |b.toRat| then some (a.mul (.num b.isNeg 0 1 0)) else none
  | _, _ => none

/-- Bounds on the remaining inputs after `Fn.special`. With no bound the result is any value of the width.
* `rcp`, 1 step (S:12682), and `ex2`, 2 steps (S:13457–13458);
* `div.full`, 2 steps (S:12217–12219), and `div.approx`, 2 steps for `|b|` in [2^-126, 2^126] (S:12212–12213; above it,
  `Fn.special`), each on a finite numerator and a finite nonzero divisor, so `0/b` keeps its bound;
* `sqrt`, 2^-23 relative (S:12879–12880), and `rsqrt`, 2^-22.9 relative (S:13026–13027), each on a positive finite
  input;
* `lg2` on a positive finite input, 2^-22 absolute on (0.5, 2) and 2^-22 relative elsewhere (S:13377–13379);
* `tanh`, 2^-11 relative "over the entire floating point range" (S:13540–13541). -/
noncomputable def Fn.bound : Fn → List Ex → Option Err
  | .rcp, _ => some ⟨1, 0, 0⟩
  | .div full, [a, b] =>
    if a.fin ∧ b.finNZ ∧ (full ∨ (2 : ℚ) ^ (-126 : ℤ) ≤ |b.toRat|) then some ⟨2, 0, 0⟩ else none
  | .sqrt, _ => some ⟨0, 0, tp (-23)⟩
  | .rsqrt, _ => some ⟨0, 0, tp (-22.9)⟩
  | .ex2, _ => some ⟨2, 0, 0⟩
  | .tanh, _ => some ⟨0, 0, tp (-11)⟩
  | .lg2, [x] => some (if 1 / 2 < x.toRat ∧ x.toRat < 2 then ⟨0, tp (-22), 0⟩ else ⟨0, 0, tp (-22)⟩)
  | _, _ => none

/-! ## The result -/

/-- Bits `r` are a result PTX admits for the `.f32` approximate instruction `g`, with `.ftz` when `ftz`, on source bits
`xs`, read under `ftz` (`Fmt.ex`). The result has 32 bits. On a source the corner-case table lists, it is the table's
exact value rounded (`Fmt.round`), a NaN being any NaN (S:11218–11219). Elsewhere it is the flush of a value meeting
PTX's bound, or of any value where `Fn.bound` gives none. The operand count is a premise of the step (`Instr.step`,
`Fn.arity`). -/
def Holds (g : Fn) (ftz : Bool) (xs : List Nat) (r : Nat) : Prop :=
  let es := xs.map (f32.ex ftz)
  r < 2 ^ 32 ∧
  match g.special es with
  | some e => match f32.round .rn ftz false e with
    | some c => r = c
    | none => (f32.model r).isNaN = true
  | none => ∃ r', f32.flush ftz r' = r ∧
    ∀ e, g.bound es = some e → e.Holds f32 (g.real (es.map fun x => (x.toRat : ℝ))) r'

end Lachesis.Float
