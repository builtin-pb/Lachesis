import Model.Float
import Batteries.Data.List.Basic

/-!
# MMA arithmetic (`Numerics`)

This module defines what a matrix multiply-accumulate computes. PTX leaves it open for `mma.sync`'s floating-point
types ("the accumulation order, rounding and handling of subnormal inputs are unspecified", S:34253–34277), defines it for
its integer types (an exact `.s32` accumulation, limited or wrapped on overflow, S:34294–34299), and says nothing for
`tcgen05.mma` (S:43942–44200). The model uses the function the hardware records measured: MMA-Sim's (Xie et al., arXiv
2511.10909, at commit 44b3ac0), its fused dot-product-add with each architecture's parameters (`Arch`) or, at `.f64`,
its chain of fused multiply-adds (`fmaChain`), on the measured paths only (`paths`), except `mma.sync`'s FP8 forms on the B300, which ptxas compiles to two f16 MMAs and an add (`fp8Sync`); and PTX's on
the integer ones, `tcgen05.mma`'s `.kind::i8` included. `dot` computes one element of D, as the next sections describe, and `Key.check` gives a path's
function.

Departure from PTX (premise, both): D15. An MMA computes the measured function, MMA-Sim's with its architecture's
parameters or, for `mma.sync`'s FP8 forms on the B300, ptxas's lowering of it, where PTX leaves accumulation order,
rounding and subnormal handling open; `tcgen05.mma`'s `.kind::i8`, which no record measures (ptxas builds it for no
B300, T1620), computes integer `mma.sync`'s exact sum, limited or wrapped (S:34294–34299; `wgmma`'s alike,
S:37714–37719), which T1622 measured for `mma.sync` (open: whether a limited sum is limited only at its end). An integer
path is PTX's rule on the devices whose instruction the model reads: `mma.sync`'s A100, H200 and B300, and for
`.kind::i8`, which no device both runs and has a `tcgen05` record for, the targets PTX gives it. A path the records leave open has no function
(`Key.check`), so the MMA has no step there and the program is undefined (`Mma.arith`), as at a form PTX defines and
the model does not read (D229, at `Desc.of`). The open paths are mixed A and B types other than `mma.sync`'s FP8 pairs,
`.kind::mxf8f6f4`'s E4M3 and E2M1 and the integers' signedness, an `.f16` D on `tcgen05.mma`, `.f64` but m8n8k4 on the B300, other values of K,
`tcgen05.mma` off the B300 but `.kind::i8`, which has paths only off it, and `mma.sync` off the A100, the H200 and the
B300 (its FP8 and m16n8k8 16-bit paths off the B300). fp6 operands under `kind::f8f6f4` and `kind::mxf8f6f4`, and fp4
ones under the first, have no function either, since their instruction-descriptor codes name no format here (`MmaKind.elt`). A block-scaled
MMA has a function only on its measured paths; sparse kinds are left to the decoder to refuse by name.
PTX: S:34253–34277, S:43942–44200. Basis: hardware records of `tcgen05.mma` on the B300 (T032b, T087, T091, T106, T324,
R30, T1570, T1571, T1574, T1575, T1576, T1620, T1621, T1760), of `mma.sync` on the B300 and the H200 (T017, T020, T058, T212,
T263, T298, T493, T945, mma-sync-edges; on the B300 T1622) and of `mma.sync` on the A100 (L1091, L1205, T298, T493,
T945). On the B300, the chain of eight MMAs in Triton's Gluon blocked-matmul tutorial matched the model in all
1,114,112 output words of 272 launches, and a chain of two MMAs was truncated after each instruction (T1458, ptxas
13.3.73).

Departure from PTX (stricter): D37. An element of D that a nonfinite value enters is any word of D's type, chosen
independently at each execution, even for equal operands. The value can enter as an operand in the element's row of A or
column of B, or as a running value, C first (`dot`); `mma.sync` and `tcgen05.mma` are treated alike. An overflow of the
last sum is no such value but D's infinity; in `fp8Sync` that is the second MMA's, to which the addition of C then adds.
Any word includes whatever PTX's arithmetic or the machine gives. PTX: S:34253–34277, S:43942–44200. These passages give
the products and the accumulation a precision, and give no rule for a NaN or an infinity. Basis: an overapproximation
that needs no analysis across lanes. The measured nonfinite outputs are among the words it allows: beside zero products,
an infinite `.f32` C stayed infinite and a NaN one became 0x7fffffff (T493, R30), and the A100 kept an overflow in the
first half through the finite products of the second (T017, T020).
-/

namespace Lachesis.Numerics

open FloatLib.Floats.Formats.BinaryInterchange
open Lachesis.Float (Fmt Term Mode f16 bf16 tf32 f32 f64 e4m3 e5m2 e2m1)

/-! ## The measured function

`dot` computes one element of D from A's row, B's column and C's element in four steps; the architecture fixes their
parameters.

1. **Terms.** Each element is `±sig · 2^(exp − frac)`, where `exp` is MMA-Sim's raw exponent. A subnormal keeps its
   fraction at its format's minimum normal exponent (T212, T263, T298; mma-sync-edges probes 6–9). A product's
   significand is the product of the operands' significands, in [0, 4) of its leading place, and its exponent is the
   sum of theirs; renormalizing the product mispredicts 211,253 cells (T032b). A `.tf32` element is its 32-bit register
   with the low 13 bits ignored (mma-sync-edges probes 10–13).
2. **The window.** K splits into chunks of consecutive products, each covering `chunk` bytes of A's elements (at most
   K). The chunks are summed in order, and the running value (C first) enters each chunk's sum (MMA-Sim's
   `MMA_T_FDPA.dpa`). In a chunk, `E` is the largest raw exponent of a nonzero term (or of a block-scaled group that
   anchors at zero, as Block scaling says), or D's floor (MMA-Sim's zero-term exponent) when that is larger. The floor
   is at most −127, since products of 2^-152 survive beside a zero C (T212, T263); no fixed test vector decides its
   exact value. Every term, the running value included, is truncated toward zero to a multiple of `2^(E − F)`, and the
   results are summed exactly (`fused`). On the B300, F is 25 bits: neither 24 nor an exact sum fits (T324;
   mma-sync-edges probes 2–3). A subnormal C anchors at its format's minimum exponent (T298). Products that cancel
   within a chunk never overflow (T017, T020).
3. **Rounding.** Each chunk's sum is rounded into D's type: toward zero for `.f32` (T020), to nearest even for `.f16`
   (mma-sync-edges probes 0–5, T945). A magnitude beyond the format's largest finite value becomes an infinity (T017,
   T087, mma-sync-edges probe 4). A zero is +0, even from a negative sum (T058, T020, T324). An integer D takes the
   exact sum limited to its range under saturation, wrapped otherwise (S:34294–34299). The last chunk's result is D.
4. **Nonfinite values.** If a nonfinite value enters an element's sum, the element is any value of D's type (D37). The
   value can be an operand in A's row or B's column, or a running value: C, or on the A100 the first half's result, or
   in `fp8Sync` the first f16 MMA's, or in `fmaChain` an earlier step's.

**The architecture** fixes F, the chunk size and the floors, from MMA-Sim's table (`nv_ptx/sim.py:7–43`). Ampere has
F = 24 and 16-byte chunks (so 16-bit elements split K into halves), with floors −20 for an `.f16` D and −132 for an
`.f32` D. Hopper and Blackwell have F = 25 and 32-byte chunks (one chunk on every measured path), with floors −21 and
−133. On the A100 the two halves are joined through D's type, not through an `.f32` value, and products cancelling
across the halves overflow (L1091, T945; for an `.f16` D, T298's and T058's rows compared by counts rather than cell by
cell, L1205). A block-scaled kind may fix its own (`nv_ptx/sim.py:178–193`): on the B300, `.kind::mxf4nvf4` and
`.kind::mxf4` have F = 35, 64 elements to a chunk and a floor of −139 (Block scaling). The integer paths' window is
exact (`exactInt`).
-/

/-- MMA-Sim's fused sum of the terms `ts`. The exponent `q` lies `F` bits below the largest raw exponent of a nonzero
term, or below `floor` when that is larger. Every term is truncated toward zero to a multiple of `2^q`, and the results
are summed exactly. The result `(s, q)` stands for `s · 2^q`. -/
def fused (F : Nat) (floor : Int) (ts : List Term) : Int × Int :=
  let q := ts.foldl (fun e t => if t.sig == 0 then e else max e t.exp) floor - F
  (ts.foldl (fun s t =>
    let sh := t.exp - t.frac - q
    s + (t.sig * 2 ^ sh.toNat).tdiv (2 ^ (-sh).toNat)) 0, q)

/-- The two MMA instructions: `mma.sync` (S:34104–34316) of `m` rows, which with K names its shape (S:34112–34184), and
`tcgen05.mma` (S:43942–44200). -/
inductive Instr where
  | sync (m : Nat) | tc
  deriving DecidableEq, Repr

/-- An MMA's element type (S:3433–3488): a floating-point format, or a `w`-bit integer, signed or not, as `.s8`, `.u8`,
`.s4` and `.u4` operands and an `.s32` accumulator are (S:34173–34184; Table 51, S:40017–40122). -/
inductive Elt where
  | fl (f : Fmt)
  | int (signed : Bool) (w : Nat)
  deriving DecidableEq, Repr

instance : Coe Fmt Elt := ⟨.fl⟩

/-- The `.s32` accumulator of integer `mma.sync` (S:34173–34184) and of `tcgen05.mma`'s `.kind::i8` (Table 48). -/
def s32 : Elt := .int true 32

/-- The width of an element (`Float.Fmt.bits` for a format). -/
def Elt.bits : Elt → Nat | .fl f => f.bits | .int _ w => w

/-- The number bits `x` encode, as a term (`Float.Fmt.decode`; none for a NaN or an infinity). An integer is its value
at raw exponent 0 with no fraction, in two's complement when signed, as the B300 read them (T1622; the types, Table 8,
S:3381–3396). -/
def Elt.decode : Elt → Nat → Option Term
  | .fl f, x => f.decode x
  | .int s w, x => some ⟨if s && 2 ^ (w - 1) ≤ x % 2 ^ w then (x % 2 ^ w : Nat) - (2 ^ w : Int) else x % 2 ^ w, 0, 0⟩

/-- D's rounding mode, which its type fixes: to nearest even for `.f16`, toward zero for `.f32`. These are the only
floating-point D types of `dot`'s paths (`paths`). -/
def mode (d : Fmt) : Mode := if d = f16 then .rn else .rz

/-- `s · 2^q` as an element of D's type `d`. A floating-point D takes it rounded in its mode, by the model's one
rounding function (`Float.Fmt.mag`); a magnitude that rounds past the largest finite value is an infinity, whatever the
mode (T017, T087, mma-sync-edges probe 4), and a zero is +0, even from a negative sum (T058, T020, T324). An integer D
takes the value (an integer on the integer paths, whose terms all lie at raw exponent 0, `paths`) "limited to the range
MIN_INT32..MAX_INT32" when the MMA saturates, and otherwise "wrapped" (S:34294–34299). -/
def roundD (sat : Bool) : Elt → Int → Int → Option Nat
  | .fl d, s, q =>
    let b := if s = 0 then 0 else d.mag (mode d) (decide (s < 0)) false s.natAbs 1 q
    if b ≤ d.maxFin then some (if b = 0 then 0 else d.sign (decide (s < 0)) + b) else d.inf (decide (s < 0))
  | .int _ w, s, q =>
    let v := s * 2 ^ q.toNat
    some ((if sat then max (-2 ^ (w - 1)) (min (2 ^ (w - 1) - 1) v) else v) % (2 ^ w : Int)).toNat

/-- A path's parameters, MMA-Sim's for its architecture (`nv_ptx/sim.py:7–43`) or its block-scaled kind
(`sim.py:178–193`): the window's fraction bits `F`, the bytes of A's elements one chunk takes, the floor for each D
type, and on a block-scaled path its groups: none where each product times its block's scales is a term (MMA-Sim's
`st_fdpa`), `G` where the exact sum of G consecutive products times their block's scales is one (`gst_fdpa`; `dot`). The
floor tells only `.f16` from the rest, since `dot`'s paths have no D type but `.f16` and `.f32`. -/
structure Arch where
  F : Nat
  chunk : Nat
  floor : Elt → Int
  group : Option Nat := none

/-- MMA-Sim's parameters for Ampere; `blackwell` holds those for Hopper and Blackwell. -/
def ampere : Arch := { F := 24, chunk := 16, floor := fun d => if d = f16 then -20 else -132 }
def blackwell : Arch := { F := 25, chunk := 32, floor := fun d => if d = f16 then -21 else -133 }

/-- What an MMA's arithmetic depends on: the instruction, the element types of A, B and D, which C shares (`Elt`), the number of
products per element (K), the device's architecture (`Env.arch`), for a block-scaled MMA its scale factors' format and
how many consecutive elements of K share one (Tables 68 and 69, S:43229–43360), and for an integer MMA whether it
saturates (`.satfinite`, S:34294–34299; the instruction descriptor's bit 3, Table 51). -/
structure Key where
  instr : Instr
  a : Elt
  b : Elt
  d : Elt
  k : Nat
  arch : Nat
  scale : Option (Float.Scale × Nat) := none
  sat : Bool := false
  deriving DecidableEq, Repr

/-- `mma.sync`'s path on `arch`: A's and B's types, the accumulator type of C and D, the shape's M and K, and
saturation (S:34113–34184). -/
def Key.sync (a b acc : Elt) (m k : Nat) (sat : Bool) (arch : Nat) : Key :=
  { instr := .sync m, a, b, d := acc, k, arch, sat }

/-- The integer MMA's parameters: its terms all lie at raw exponent 0 with no fraction (`Elt.decode`), so a window of
F = 0 bits at E = 0 holds each exactly and the sum is exact, PTX's `.s32` accumulation (S:34294–34299), in one chunk of
the 32 bytes of A's row (`roundD` then limits or wraps it). -/
def exactInt : Arch := { F := 0, chunk := 32, floor := fun _ => 0 }

/-- How a measured path computes D's element (D15). -/
inductive Op where
  /-- MMA-Sim's fused dot-product-add with parameters `p` (`dot`, `arithmetic/fdpa.py`; D15). -/
  | fdpa (p : Arch)
  /-- MMA-Sim's chain of fused multiply-adds (`fmaChain`, `arithmetic/fma.py`), the precision PTX gives `.f64`
  (S:34280–34284). -/
  | fma
  /-- ptxas's lowering of an FP8 `mma.sync` on the B300 (`fp8Sync`; D15). -/
  | fp8

/-- The measured paths, each with its function (`Op`), and the integer ones, whose arithmetic PTX defines.

* `mma.sync` m16n8k16 and m16n8k8 at `.tf32` were measured on the B300 (103) and the H200 (90) (T017, T020, T058, T212,
  T263, T298, T493, T945, mma-sync-edges) and on the A100 (80) (L1091, L1205); on the B300 also m16n8k8 at `.f16` and
  `.bf16` (T1622); its FP8 m16n8k32 paths there are ptxas's lowering (`fp8Sync`), and m8n8k4 at `.f64` the chain of
  fused multiply-adds PTX's precision names (S:34280–34284; `fmaChain`), as the B300 computed them (T1622).
* Integer `mma.sync` (`.s8` and `.u8` at K of 16 and 32, `.s4` and `.u4` at 32 and 64, S:34173–34184) computes the exact
  sum, limited or wrapped (`exactInt`, `roundD`), as PTX defines it (S:34294–34299) and the B300 computed it (T1622).
  `tcgen05.mma`'s `.kind::i8` (`.s8` and `.u8` into `.s32`, 256 bits of A's row, Table 48, S:39058–39092), whose
  overflow PTX does not state, is read so, limited when its instruction descriptor's bit 3 asks it (Table 51,
  S:40058–40067), on the targets PTX gives it, `sm_100a` and `sm_110a` (S:44300–44306); no record measures it (D15).
* `tcgen05.mma.ws` BF16 into f32 (S:38766–38788, S:44750–44757) uses that same Blackwell dot (D15).
  `hardware/b300-2026-12-26/weight-stationary/ws.cu` on B300 separated its window, rounding and exponent choice with and without D.
* `tcgen05.mma` `kind::f16` (N from 16 to 256, `cta_group::1` and `::2`) and `kind::f8f6f4` with E4M3 were measured on
  the B300 (T032b, T087, T091, T106, T324, R30; `kind::f8f6f4` paired in T1571, every cell as on one CTA), and
  `kind::f8f6f4` with E5M2 on one CTA (T1576); the paired E5M2 MMA is read as the one-CTA one, as T1571 found for E4M3
  on the same `UTCQMMA.2CTA`, whose element types travel in the instruction descriptor. `kind::tf32` was measured one
  CTA and paired, with A in shared or Tensor Memory (T1620). The dense `tcgen05.mma` paths hold 256 bits of A's row and
  of B's column (S:38714–38720, S:38744–38752, S:38886–38927, S:38934–38948).
* The block-scaled ones, on the B300 into `.f32` (T1570), are `.kind::mxf8f6f4` with E4M3 or E2M1 elements in each of
  A and B (T1760) and a UE8M0 scale per 32 (MMA-Sim's `st_fdpa` with `blackwell`'s parameters) and E2M1 elements with a UE4M3 or UE8M0 scale per 16
  (`.kind::mxf4nvf4`) or a UE8M0 scale per 32 (`.kind::mxf4`, one CTA and paired) (`gst_fdpa`: groups of 16, F = 35,
  64 elements to a chunk, floor −139; T1621 for UE8M0). -/
def paths : List (Key × Op) :=
  let gst : Op := .fdpa { F := 35, chunk := 32, floor := fun _ => -139, group := some 16 }
  ([(f16, f32), (bf16, f32), (tf32, f32), (f16, f16)].flatMap fun (elt, acc) =>
    [(80, ampere), (90, blackwell), (103, blackwell)].map fun (arch, p) =>
      (Key.sync elt elt acc 16 (256 / elt.bits) false arch, .fdpa p)) ++
  ([(f16, f32), (bf16, f32), (f16, f16)].map fun ((a, acc) : Fmt × Fmt) =>
    (Key.sync a a acc 16 8 false 103, .fdpa blackwell)) ++
  (([e4m3, e5m2] ×ˢ [e4m3, e5m2] ×ˢ [f32, f16]).map fun (a, b, d) => (Key.sync a b d 16 32 false 103, .fp8)) ++
  (Key.sync f64 f64 f64 8 4 false 103, .fma) ::
  (([8, 4].flatMap fun w => ([true, false] ×ˢ [true, false] ×ˢ [(8, 128 / w), (16, 128 / w), (16, 256 / w)]).map
      fun (s, t, m, k) => ((.int s w, .int t w, m, k) : Elt × Elt × Nat × Nat)) ×ˢ [false, true] ×ˢ [80, 90, 103]).map
    (fun (((a, b, m, k), sat, arch) : (Elt × Elt × Nat × Nat) × Bool × Nat) =>
      (Key.sync a b s32 m k sat arch, .fdpa exactInt)) ++
  (([true, false] ×ˢ [true, false] ×ˢ [false, true] ×ˢ [100, 110]).map fun (s, t, sat, arch) =>
    ({ instr := .tc, a := .int s 8, b := .int t 8, d := s32, k := 256 / 8, arch, sat }, .fdpa exactInt)) ++
  ([f16, bf16, tf32, e4m3, e5m2].map fun elt =>
    ({ instr := .tc, a := elt, b := elt, d := f32, k := 256 / elt.bits, arch := 103 }, .fdpa blackwell)) ++
  (([e4m3, e2m1] ×ˢ [e4m3, e2m1]).map fun (a, b) =>
    ({ instr := .tc, a, b, d := f32, k := 32, arch := 103, scale := some (.ue8m0, 32) }, .fdpa blackwell)) ++
  ([(.ue4m3, 16), (.ue8m0, 16), (.ue8m0, 32)].map fun scale =>
    ({ instr := .tc, a := e2m1, b := e2m1, d := f32, k := 64, arch := 103, scale := some scale }, gst))

/-- One chunk: the running value `c` (its bits) and the chunk's terms `ps`, fused in the window, anchored no lower than
`floor`, and taken into D's type (`roundD`, limited under saturation `sat`). Any value (`none`) when the running value
is nonfinite. -/
def addChunk (d : Elt) (sat : Bool) (F : Nat) (floor : Int) (c : Nat) (ps : List Term) : Option Nat := do
  let (s, q) := fused F floor ((← d.decode c) :: ps)
  roundD sat d s q

theorem operand_length {k : Nat} {elem : Nat → Nat} : ((List.range k).map elem).length = k :=
  (List.length_map elem).trans List.length_range

/-! ## Block scaling

A `tcgen05.mma` with `.block_scale` computes `(A · scale_A) · (B · scale_B) + D` (S:43195–43228): A's row and B's
column are cut into blocks of consecutive elements (`Key.scale`), each multiplied by its row's or column's scale factor
for that block. The model takes MMA-Sim's block-scaled functions (`arithmetic/fdpa.py:157–331`, chosen in
`nv_ptx/sim.py:178–193`) on the measured paths (`paths`). On the B300 they matched every cell, 1,327,104 for
`.kind::mxf8f6f4` with E4M3 and 2,949,120 for `.kind::mxf4nvf4`, one CTA and paired, under ptxas 13.3.73 and 12.9.86, and each
alternative failed (T1570), as did each neighbour of T1574's edge vectors.

* Without groups (`st_fdpa`, `.kind::mxf8f6f4`): each product times its block's two scales is a term, significands
  multiplying and raw exponents adding (`Term.mul`), fused as an unscaled product is.
* With groups of G (`Arch.group`; `gst_fdpa`, `.kind::mxf4nvf4`, G = 16): each group's exact sum (`exact`) times its
  block's scales is one term whose raw exponent is the scales'. That exponent enters the window's maximum unless all
  the group's products or a scale are zero (T1575), even where the products cancel (T1570: taking the floor for a
  cancelled group mispredicts 397 to 993 cells per configuration; T1574). -/

/-- The exact sum `s · 2^q` of the terms `ts`, at the least place among them and 1. -/
def exact (ts : List Term) : Int × Int :=
  let q := ts.foldl (fun q t => min q (t.exp - (t.frac : Int))) 0
  (ts.foldl (fun s t => s + t.sig * 2 ^ (t.exp - (t.frac : Int) - q).toNat) 0, q)

/-- The terms an element of D sums, from its products `ps` and the codes of its row's and its column's scale factors
`sa` and `sb` (one per block, in order), each with whether it anchors the window even at zero: without block scaling the
products; with it, each product times its block's scales, or with groups each group's exact sum times them, anchoring
unless its products are all zero or a scale is zero (T1575). None where a scale is the NaN (D37). -/
def Key.terms (x : Key) (p : Arch) (ps : List Term) (sa sb : List Nat) : Option (List (Term × Bool)) :=
  match x.scale with
  | none => some (ps.map (·, false))
  | some (f, block) => do
    let ss ← (sa.zip sb).mapM fun (u, v) => do pure ((← f.decode u).mul (← f.decode v))
    match p.group with
    | none => ps.zipIdx.mapM fun (t, i) => do pure (t.mul (← ss[i / block]?), false)
    | some g => (ps.toChunks g).zipIdx.mapM fun (qs, j) => do
      let σ ← ss[j * g / block]?
      let (s, q) := exact qs
      pure (⟨s * σ.sig, σ.exp, σ.frac + (-q).toNat⟩, qs.any (·.sig != 0) && σ.sig != 0)

/-- D's element under parameters `p`, from the codes of the row's and the column's scale factors `sa` and `sb` (unused
without block scaling), A's row and B's column (K elements each, paired in order, S:34188–34189, S:44111–44114) and C's
element's bits (+0 without accumulation, as R30's predicate-clear row shows). The chunks of terms (`Key.terms`) are
summed in order, starting from C. On every measured path (`paths`) a group divides K and fits the chunk.
Each chunk's window is anchored no lower than the raw exponent of a term in it that
anchors even at zero. Any value (`none`) when a nonfinite value enters, a NaN scale included (D37). -/
def dot (x : Key) (p : Arch) (sa sb : List Nat) (a b : { xs : List Nat // xs.length = x.k }) (c : Nat) :
    Option Nat := do
  let ps ← (a.val.zip b.val).mapM fun (u, v) => do pure ((← x.a.decode u).mul (← x.b.decode v))
  let ts ← x.terms p ps sa sb
  let n := 8 * p.chunk / x.a.bits / p.group.getD 1
  (ts.toChunks n).foldlM (fun c us =>
    addChunk x.d x.sat p.F (((us.filter (·.2)).map (·.1.exp)).foldl max (p.floor x.d)) c (us.map (·.1))) c

/-- `mma.sync`'s m16n8k32 with E4M3 and E5M2 A and B, in each combination, into `.f32` or `.f16` on the B300, as ptxas
13.3.73 and 12.9.86 compile it for `sm_103a`: two f16 m16n8k16 MMAs into D's type and an add, not one fused sum
(T1622; D15). A's and B's elements are converted exactly to `.f16`; the f16 path of half the K (`paths`) takes the
elements `k` with `k mod 4 < 2` from +0, then the others from its result; and C is added last, in D's type to nearest
even (`Float.Ex.add`). The B300 computed this in every cell, where MMA-Sim's fused sum missed (T1622). Any value (`none`)
where a nonfinite value enters, the first MMA's result included (D37); an overflow of the second MMA is an infinity, and
so is D. -/
def fp8Sync (x : Key) (a b : { xs : List Nat // xs.length = x.k }) (c : Nat) : Option Nat := do
  let .fl d := x.d | none
  let y := { x with a := f16, b := f16, k := x.k / 2 }
  let some (.fdpa p) := paths.lookup y | none
  let cvt (e : Elt) (u : Nat) : Option Nat := match e with
    | .fl f => f16.round .rn false false (f.ex false u)
    | .int .. => none
  let a ← a.val.mapM (cvt x.a)
  let b ← b.val.mapM (cvt x.b)
  let pass (j : Nat) (xs : List Nat) : { xs : List Nat // xs.length = y.k } :=
    ⟨(List.range y.k).map fun i => xs.getD (4 * (i / 2) + 2 * j + i % 2) 0, operand_length⟩
  let h ← dot y p [] [] (pass 1 a) (pass 1 b) (← dot y p [] [] (pass 0 a) (pass 0 b) 0)
  let _ ← d.decode c
  d.round .rn false false (.add .rn (d.ex false c) (d.ex false h))

/-- MMA-Sim's chain of fused multiply-adds (`arithmetic/fma.py:66–71`), `mma.sync`'s m8n8k4 `.f64` path, its A, B, C
and D of D's format: from C through K's products in order, each step `fma.rn`'s (`Float.Arith.fma`: one rounding, to
nearest even), as PTX gives its precision (S:34280–34284). The B300 computed it in every cell, where the reversed chain,
rounded products and an exact sum each missed (T1622). Any value (`none`) where a nonfinite value enters, a running
value included (D37). -/
def fmaChain (x : Key) (a b : List Nat) (c : Nat) : Option Nat := do
  let .fl d := x.d | none
  (a.zip b).foldlM (fun c (u, v) => do
    let _ ← [u, v, c].mapM d.decode
    d.round .rn false false (Float.Arith.eval .rn .fma ([u, v, c].map (d.ex false)))) c

/-- A measured path's function (`paths`, `Op`); a path the records leave open has none (D15). -/
def Key.check (x : Key) :
    Except String (List Nat → List Nat → (a b : { xs : List Nat // xs.length = x.k }) → Nat → Option Nat) :=
  match paths.lookup x with
  | some (.fdpa p) => pure (dot x p)
  | some .fma => pure fun _ _ a b => fmaChain x a b
  | some .fp8 => pure fun _ _ => fp8Sync x
  | none => throw s!"mma numerics: unmeasured path {(repr x).pretty 1000}"

end Lachesis.Numerics
