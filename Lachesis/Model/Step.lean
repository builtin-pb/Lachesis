import Model.Model
import Model.Numerics
import Model.Approx

/-!
# The thread step

This module defines one thread's step at one instruction, and what is judged of a program built from such steps.

`step env s g i c` executes the line `(g, i)` at the thread's pc in state `s`, on choice `c`, and gives the record it
emits and the state it leaves, or none. `Instr.step` has one arm per instruction (`Syntax.lean`'s `Instr`). A record
(`StepOut`) holds the thread's own events, stage by stage, and the work of each unit its issues start. Each read carries
the value it read, so a record is all the thread exchanges with the rest of the execution. A choice (`Choice`) is what
the step takes from outside the thread, such as the value each read returns; its type depends on the instruction's
constructor alone. `Valid env s r s'`, the relation everything else is stated over, holds when some choice gives
`(r, s')`. It holds for no thread that has exited, since no instruction is at its pc.

Warp-synchronous instructions are rendezvous: each lane meets the other lanes of its warp at an instance, arrives at
the instance's word, and waits until the word counts every participant the launch gives (`syncEvs`, `meetStep`).
Completion is the memory model's own, so the model has no separate rendezvous relation. An exited thread never
arrives, so a rendezvous that needs it hangs (D-EX).

A program (`Prog`) gives each thread's environment and the launch's layout. `Prog.Executes` relates an execution to
the records its threads emit. The judgments are whether the program is undefined (`Prog.Undefined`), whether it hangs
(`Prog.Hangs`), and whether it is safe (`Prog.Safe`). Only `Undefined` counts effects issued past a failure,
none past a `trap` the thread executes (`Prog.Past`).
-/

namespace Lachesis

set_option linter.unusedSectionVars false

/-- An atomic operation with its operands; none unless their number is the operation's: two for `cas`, one for the
others (S:27533–27543). -/
def AtomUpd.of : AtomOp → List Nat → Option AtomUpd
  | .alu o, [b] => some (.alu o b)
  | .exch, [b] => some (.exch b)
  | .cas, [b, c] => some (.cas b c)
  | .inc, [b] => some (.inc b)
  | .dec, [b] => some (.dec b)
  | _, _ => none

/-- An `mbarrier.init` count in its range (S:29127–29130). -/
def mbCount (n : Nat) : Option MbCount := if h : 0 < n ∧ n < 2 ^ 20 then some ⟨n, h⟩ else none

/-- The state that an `mbarrier.arrive` returns on reading `v`. Bit 63 is the parity of the phase it captured, the phase
before its arrive-on (S:29480–29484); the other bits are `n`, the step's choice.

Departure from PTX (choice, looser): D-TK. The state's bit 63 is the captured phase's parity, and a wait on a state
tests the phase of that parity (`Phase.odd`). PTX leaves the state's contents to the implementation, and has the state
name the phase it was returned in, the current or the immediately preceding one. PTX: S:29482–29483 ("Contents of the
state operand are implementation specific"), S:29895–29898. Basis: a choice that matches the machines: on the B300 and
the H200, states answer by the parity in bit 63 and name no phase (`hardware/ledger/decided.md`, F-mbarrier-10; on the
B300, T1404 and T1417). Within PTX's window (S:29910–29914), the parity names the phase exactly. Open: a state from
another object, or from no arrive, is undefined in PTX; here it answers by its bit 63, as on the machines. Tests:
`litmus/mbarrier/token-high-word-one-pending`. -/
def Phase.state (v : Val) (n : Nat) : Nat := n % 2 ^ 63 + 2 ^ 63 * (v.phase % 2)

/-! ## Values a step takes -/

/-- The register value that a read of `k` bytes gives: the low `k` bytes of the number read (a read of leftover contents
returns a number, `Exec.Returns`). Any value for an object's state, whose load is undefined (`Exec.Invalid`), or for
the checker's `.leftover` (some number, `Check.onLeftover`). -/
def Loaded (k : Nat) : Val → Nat → Prop
  | .num n, v => v = n % 2 ^ (8 * k)
  | _, _ => True

instance (k : Nat) (v : Val) (n : Nat) : Decidable (Loaded k v n) := by
  cases v <;> simp only [Loaded] <;> infer_instance

/-! ## `tcgen05.mma`'s operands

This section states an MMA's descriptors and geometry; its arithmetic is in `Model/Numerics.lean` (D15, D37). -/

/-- The width in bits of A's and B's elements on the paths read (`Numerics.paths`, D15). -/
def MmaKind.bits : MmaKind → Nat | .f16 => 16 | .tf32 => 32 | .mxf4 | .mxf4nvf4 => 4 | _ => 8

/-- K counts the elements of each 256-bit row of A and column of B
(S:38714–38720, S:38744–38752, S:38886–38927, S:38934–38948). -/
def MmaKind.k (m : MmaKind) : Nat := 256 / m.bits

/-- The bytes occupied by an element for `Desc.address` (S:39490–39644). The 4-bit elements of `.kind::mxf4` and
`.kind::mxf4nvf4` share a byte, the first in the low half. The order changes no element of D since both operands pair
alike and `Numerics.dot` sums each group of 16 exactly (T1570). -/
def MmaKind.bytes (m : MmaKind) : Nat := (m.bits + 7) / 8

/-- The element type that an instruction descriptor's code names under the kind: under `kind::f16`, 0 is f16 and 1 is
bf16, under `kind::tf32` 2 is tf32, under `kind::f8f6f4` 0 is E4M3 and 1 is E5M2, under `kind::i8` 0 is `.u8` and 1 is
`.s8`, and under `kind::mxf8f6f4` only E4M3 is measured (Table 51, S:40017, S:40106–40122; Table 52, S:40286–40296); under `kind::mxf4` and `kind::mxf4nvf4` 1 is
E2M1 (Table 53, S:40460–40472). The 6- and 4-bit types under the two f8 kinds name no format here: in shared memory
they are packed, 16 to a 16-byte granule at K = 32 (S:42788–42815), as the B300 read them (T1576), where
`Desc.address` places one element a byte. Which combinations have arithmetic is `Numerics.paths` (D15). -/
def MmaKind.elt : MmaKind → Nat → Option Numerics.Elt
  | .f16, 0 => some Float.f16
  | .f16, 1 => some Float.bf16
  | .tf32, 2 => some Float.tf32
  | .f8f6f4, 0 | .mxf8f6f4, 0 => some Float.e4m3
  | .f8f6f4, 1 => some Float.e5m2
  | .mxf4, 1 | .mxf4nvf4, 1 => some Float.e2m1
  | .i8, 0 => some (.int false 8)
  | .i8, 1 => some (.int true 8)
  | _, _ => none

/-- How many consecutive elements of A's row and of B's column share one scale factor under a block-scaled kind (Table
68, S:43229–43332; `.block32` and `.block16`, S:44198–44220); none for the others. -/
def MmaKind.block : MmaKind → Option Nat | .mxf8f6f4 | .mxf4 => some 32 | .mxf4nvf4 => some 16 | _ => none

/-- The scale factors' format that an instruction descriptor's code (bit 23, or bits 23–24 under `kind::mxf4` and
`kind::mxf4nvf4`) names under a measured block-scaled kind (Tables 52 and 53, S:40345–40352, S:40521–40532; Table 69,
S:43333–43380): UE8M0 is 1 under `kind::mxf8f6f4`, `kind::mxf4` and `kind::mxf4nvf4`, and UE4M3 is 0 under
`kind::mxf4nvf4` (T1570, T1621, `Numerics.paths`). -/
def MmaKind.scale : MmaKind → Nat → Option Float.Scale
  | .mxf8f6f4, 1 | .mxf4, 1 | .mxf4nvf4, 1 => some .ue8m0
  | .mxf4nvf4, 0 => some .ue4m3
  | _, _ => none

/-- A shared memory matrix descriptor, by Table 49's fields (S:39875–39968): the matrix start address, the leading and
stride dimension byte offsets, the matrix base offset, and the swizzling mode as its span in bytes. -/
structure Desc where
  start : Nat
  leading : Nat
  stride : Nat
  base : Nat
  swizzle : Nat

/-- The descriptor a 64-bit value gives. The start address and the leading and stride offsets come from bits 0–14, 16–30
and 32–45, as 16 times their fields; each field is `matrix-descriptor-encode`'s 14 bits, so bits 14 and 30 are zero
(S:39967). The base offset comes from bits 49–51, and the span from bits 61–63 (code 0 none, 2 128 bytes, 4 64, 6 32;
S:39954–39963). None outside PTX's fixed bits: bit 15 zero (S:39889–39893), bit 31 zero (S:39907–39911), bits 46–48
`0b001` (S:39920–39924), bits 54–60 zero (S:39948–39952, its "0xb00000000" read as seven zero bits), and no swizzling
code 3, 5 or 7 (S:39965).

Departure from PTX (stricter): D229. Three valid descriptor forms are not read, so a descriptor in one of them gives
none and its instruction has no step: an absolute leading address (bit 52, S:39932–39938), `lut::b`'s offset (bit 53,
S:39940–39946), and 128-byte swizzling with 32-byte atoms (code 1, S:39960). PTX: S:39932–39946, S:39960. Basis:
`Desc.address` places only the relative offset and the other four swizzling modes. The absolute mode is `sm_103a`'s
(S:40008), and `lut::b` belongs to `.decompress::lut::b` (S:39972, S:44079–44095), which the front end does not decode.
Each descriptor of the production kernels studied has bits 52–60 clear and swizzling code 0, 2 or 4. -/
def Desc.of (x : Nat) : Option Desc := do
  guard (bits x 14 2 == 0 && bits x 30 2 == 0 && bits x 46 3 == 1 && bits x 52 9 == 0)
  let w ← match bits x 61 3 with | 0 => some 0 | 2 => some 128 | 4 => some 64 | 6 => some 32 | _ => none
  pure ⟨16 * bits x 0 14, 16 * bits x 16 14, 16 * bits x 32 14, bits x 49 3, w⟩

/-- The byte address of element `(r, k)` of `e`-byte elements in PTX's canonical layouts (S:39490–39644), then swizzled
(Table 50): `L xor 16·((L/128 − base) mod (span/16))`. -/
def Desc.address (d : Desc) (mnMajor : Bool) (e r k : Nat) : Nat :=
  let w := d.swizzle
  let L := if mnMajor then
      if w = 0 then d.start + e * (r % (16 / e)) + d.stride * (r / (16 / e)) + 16 * (k % 8) + d.leading * (k / 8)
      else d.start + e * (r % (w / e)) + d.leading * (r / (w / e)) + w * (k % 8) + d.stride * (k / 8)
    else if w = 0 then d.start + d.stride * (r / 8) + 16 * (r % 8) + d.leading * (e * k / 16) + e * k % 16
    else d.start + d.stride * (r / 8) + w * (r % 8) + e * k
  if w = 0 then L else L ^^^ (16 * ((L / 128 + 8 - d.base) % (w / 16)))

/-- An instruction descriptor, by the fields of Table 51 the model reads (S:40017–40226): D's type, A's and B's types,
whether A and B are transposed (their major-ness, S:43050–43056), N and M (S:42514–42685), and whether an integer MMA
saturates. -/
structure IDesc where
  (dtype atype btype : Nat)
  (transA transB : Bool)
  (n m : Nat)
  (sat : Bool)

/-- The instruction descriptor a 32-bit value gives, for `.kind::f16`, `.kind::tf32`, `.kind::f8f6f4` and `.kind::i8`:
D's type from bits 4–5, A's and B's from bits 7–9 and 10–12, the transposes from bits 15 and 16, N from bits 17–22
(`N >> 3`), M from bits 24–28 (`M >> 4`) and saturation from bit 3, "Saturate for integer types" (S:40058–40189), which
PTX fixes at "0 (NA)" for the floating-point kinds (S:40062–40067): a key that saturates has no path there
(`Numerics.paths`), so such an MMA has no step. None unless the other fields are zero: the reserved bits
6 and 23 (S:40086–40092, S:40174–40180) and, at K = 8, 16 or 32, the K-dimension bit 29 (S:40191–40208). The sparsity
selector (bits 0–1) applies only when sparse (S:40039–40046).

Departure from PTX (stricter): D182. An instruction descriptor that is sparse (bit 2), negates A or B (bits 13, 14),
selects `.kind::f8f6f4`'s K = 64 (bit 29, S:38917–38927, S:40210–40211) or sets the maximum shift that `.ws` reads
(bits 30–31) gives none, so its `tcgen05.mma` has no step; so does a block-scaled one that is sparse or negates
(`IDesc.scaled`). PTX: S:40052–40056, S:40124–40144, S:40191–40225, S:40252–40318, S:40425–40496. Basis:
`Numerics.dot` has no negation, and the records measure no K = 64 path. `.sp` and `.ws` are
refused by name. No production kernel studied sets these bits in `idesc` but FlashInfer's NVFP4 GEMM, which sets bits 13
and 14 from two flags of its first parameter (`fi-mm-fp4-cutedsl.ptx:48–53`, `:689–691`); a launch with them clear has
steps. -/
def IDesc.of (x : Nat) : Option IDesc := do
  guard (bits x 2 1 == 0 && bits x 6 1 == 0 && bits x 13 2 == 0 && bits x 23 1 == 0 && bits x 29 3 == 0)
  pure ⟨bits x 4 2, bits x 7 3, bits x 10 3, bits x 15 1 == 1, bits x 16 1 == 1, 8 * bits x 17 6, 16 * bits x 24 5,
    bits x 3 1 == 1⟩

/-- The instruction descriptor of `.kind::mxf8f6f4`, `.kind::mxf4` or `.kind::mxf4nvf4` that a 32-bit value gives (Tables 52 and 53,
S:40230–40582), with its scale factors' type code from bits 23–24 (`MmaKind.scale`) and the byte at which A's and B's
factors start in each 32-bit cell ("Scale Factor Data ID", bits 29–30 and 4–5). D's type, which neither table
names, is `.f32` (Table 48, S:38984–38992). A's and B's types come from bits 7–9 and 10–12 (under `.kind::mxf4` and `.kind::mxf4nvf4` bit 12 is the sparsity
version, so a set one names no type, `MmaKind.elt`), the transposes from bits 15 and 16, N from bits 17–22 (`N >> 3`)
and M from bits 27–28 (`M >> 7`). None unless bits 0–1, 3, 6, 25, 26 and 31 are zero: reserved, or given a meaning
only from `sm_107f` (A's 128-lane scale layout, bit 26; the K dimension, bits 3 and 31; S:40591–40599). Under
`.kind::mxf8f6f4` bit 24 is reserved too, and a set one gives a type code naming no format (`MmaKind.scale`). D182 (at
`IDesc.of`) also covers these tables' sparsity (bit 2) and negations (bits 13 and 14). -/
def IDesc.scaled (x : Nat) : Option (IDesc × Nat × Nat × Nat) := do
  guard (bits x 0 4 == 0 && bits x 6 1 == 0 && bits x 13 2 == 0 && bits x 25 2 == 0 && bits x 31 1 == 0)
  pure (⟨1, bits x 7 3, bits x 10 3, bits x 15 1 == 1, bits x 16 1 == 1, 8 * bits x 17 6, 128 * bits x 27 2, false⟩,
    bits x 23 2, bits x 29 2, bits x 4 2)

/-- A block-scaled MMA's scale factors (S:43195–43228, S:44194–44202): the Tensor Memory addresses of scale_A and
scale_B, their type's code (`MmaKind.scale`), and the byte of each 32-bit cell at which A's and B's factors start. -/
structure Scales where
  (a b code idA idB : Nat)

/-- An MMA's operands at issue: its instruction descriptor's fields, its kind, whether A is in Tensor Memory, D's Tensor
Memory address, A's address or descriptor, B's descriptor, `enable-input-d`, the words of the disable-output-lane
mask, and a block-scaled MMA's scale factors. -/
structure Mma extends IDesc where
  kind : MmaKind
  aTmem : Bool
  d : Nat
  a : Nat
  b : Nat
  accumulate : Bool
  masks : List Nat
  scales : Option Scales := none

namespace Mma

/-- The Tensor Memory addresses of the MMA's A and metadata reads, which a copy to one of them precedes (S:41183;
`pipes`): A's when A is in Tensor Memory, and a block-scaled MMA's scale_A and scale_B. -/
def feeds (x : Mma) : List Nat :=
  (if x.aTmem then [x.a] else []) ++ match x.scales with | none => [] | some s => [s.a, s.b]

/-- The forms read beyond those of the descriptors (`Desc.of`, `IDesc.of`). Outside them the MMA has no step, so the
program is undefined there. `k` is the number of CTAs given by `Env.sides`, one or two. Only an unscaled A in
shared memory can use the smaller M or be MN-major. On one CTA:

* An A in Tensor Memory only for `.kind::f16` and `.kind::tf32` (T1620), M = 128, K-major, at lane 0.
* M of 64 or 128.
* N up to 256 in steps of 8, or of 16 for an MN-major 8-bit B or a `.kind::i8` N above 32 (Table 48, S:38700–39092;
  Table 63, S:42596–42609).
* A `.kind::tf32` A and B K-major: PTX transposes them "only with 128B swizzling mode with 32B swizzle-atomicity"
  (Table 62, S:42588–42590), a descriptor `Desc.of` does not read (D229).
* D at lane 0, or for M = 64 at lane 16, with its N columns there (`dRow`).
* No mask, or one word per 32 lanes of each CTA it spans (S:44181–44189; `on`).
* Scale factors for a block-scaled kind, none for another (`MmaKind.block`, `Instr.mma`). A block-scaled MMA has M of
  128 on each CTA it spans, A and B K-major, no mask, and scale_A and scale_B at lane 0 with their columns there: four
  for scale_A's 128 rows, one per 32 of B's N columns for scale_B (`Env.mmaReads`), as the B300 read them (T1570).
  Each factor's first byte in its cell ("Scale Factor Data ID") is a multiple of the factors a row takes, K over the
  block, so that they lie in the cell: any of 0–3 for `.kind::mxf8f6f4`, 0 or 2 for `.kind::mxf4` (Table 53's "0 or 2"
  for two factors, S:40448–40450, S:40564–40566; T1621), and 0 for `.kind::mxf4nvf4.block16` ("The SFA_ID value must be
  0", S:43454; S:43571).

Open: D's lane is a reading. PTX gives Layouts D and F as figures (S:42996–43032), and says in words only that the
half-lane layouts, F among them, keep one lane alignment across A and D (S:42949–42952). The B300 placed an M = 64 D at
lane 16 in each sub-partition's upper 16 lanes as at lane 0 in its lower 16 (T1146), and no record tried another lane.

Spanning `k` CTAs (`.cta_group::k`, `Env.sides`), each CTA's unit computes its `M/k` rows. The paired forms read are M
128 or 256 with N a multiple of 16, or of 32 for an MN-major 8-bit B or `.kind::i8` (Table 48, S:38700–39092; Table 63, S:42596–42609),
A K-major, an A in Tensor Memory only at M = 256 (each CTA's half is then the one-CTA M = 128 form), and D at lane 0
with its columns there (`dAt`). Each placement is a reading: PTX gives the paired layouts by figure only, choosing among
them by M, the CTA group and A's sparsity, not by kind (S:42833–42990). The B300 settled them for `.kind::f16`: in 12
modes, an odd issuer and an N-major B included, every cell lay where `dAt` and `Env.mmaReads` place it (T1544). It
placed `.kind::f8f6f4`'s so too, its elements one byte where `.kind::f16`'s are two, and computed the one-CTA path's
function in every cell (T1571), and the block-scaled kinds' at M = 256 (T1570). An MN-major A is not read until a
hardware run settles it, nor a paired block-scaled MMA of M = 128.

Departure from PTX (stricter): D135. An A in Tensor Memory is read only for `.kind::f16` and `.kind::tf32` at M = 128
per CTA, K-major, from lane 0. PTX: S:42385, S:42719–42830, S:42996–43008. Basis: `Env.mmaReads` places A's row `r` at
lane `r`, 32 bits a cell, which is Layout D's placement; no other placement is modeled. The B300 read a `.kind::tf32` A
so, and at M = 64 at D's lanes (Layout F, T1620). -/
def ok (x : Mma) (k : Nat := 1) : Bool :=
  let step := 8 * k * (if x.kind.bits == 8 && x.transB || x.kind == .i8 && (k == 2 || 32 < x.n) then 2 else 1)
  let unscaledShared := !x.aTmem && x.scales.isNone
  (!x.aTmem || (x.kind == .f16 || x.kind == .tf32) && tmemLane x.a == 0 && tmemCol x.a + 8 ≤ tmemCols) &&
  (x.m == 64 * k && unscaledShared || x.m == 128 * k) && (!x.transA || k == 1 && unscaledShared) &&
  (x.kind != .tf32 || !x.transA && !x.transB) &&
  step ≤ x.n && x.n ≤ 256 && x.n % step == 0 &&
  (tmemLane x.d == 0 || x.m == 64 && tmemLane x.d == 16) &&
  tmemCol x.d + (if k == 2 && x.m == 128 then x.n / 2 else x.n) ≤ tmemCols &&
  (match x.kind.block, x.scales with
    | none, none => x.masks.isEmpty || x.masks.length == 4 * k
    | some b, some s => !x.transB && x.masks.isEmpty && tmemLane s.a == 0 &&
        tmemLane s.b == 0 && tmemCol s.a + 4 ≤ tmemCols && tmemCol s.b + (x.n + 31) / 32 ≤ tmemCols &&
        s.idA % (x.kind.k / b) == 0 && s.idB % (x.kind.k / b) == 0
    | _, _ => false)

/-- How many lanes past D's address D's row `r` lies (S:42996–43050): `32·(r/16) + r mod 16` for an M = 64 D, and `r`
for an M = 128 D. -/
def dRow (x : Mma) (r : Nat) : Nat := if x.m == 64 then 32 * (r / 16) + r % 16 else r

/-- The lane and column, past D's address, of a CTA's local row `r` and column `n`, for an MMA spanning `k` CTAs. On one
CTA it is `(dRow r, n)`, and likewise for each CTA's half of a paired M = 256 D (Layout A, S:42958–42965: CTA `c`'s
lane `L` holds D's row `128·c + L`). A paired M = 128 D (Layout B, S:42966–42973) holds its CTA's 64 rows of N columns
at lane `r + 64·h` and column `n mod N/2`, where `h = n / (N/2)`; the B300 placed every cell so (T1544's modes 3, 9
and 10). -/
def dAt (x : Mma) (r n : Nat) (k : Nat := 1) : Nat × Nat :=
  if k == 2 && x.m == 128 then (r + 64 * (n / (x.n / 2)), n % (x.n / 2)) else (x.dRow r, n)

/-- Whether the disable-output-lane mask leaves lane `l` of the `h`-th CTA the MMA spans (`Env.sides`, the even CTA
first) enabled: bit `128·h + l` of the mask clear. Each bit is a lane, the least significant of the first word lane 0
(S:44171–44180), and the vector has four words, eight with `.cta_group::2` (S:44181–44189). PTX does not say which CTA's
lanes the eight words name; the model reads them as the pair's 256 lanes in its CTAs' order, as a paired M = 256 D's
row `128·c + L` lies at CTA `c`'s lane `L` (Layout A, `dAt`). On the B300, with the even CTA issuing, bit `128·c + L`
disabled CTA `c`'s lane `L`, at M = 256 and at M = 128 alike, for each of the 21 bits probed singly (T1547), and with
the odd CTA issuing, each of the 256 bits did so (T1573). No mask disables no lane. -/
def on (x : Mma) (h l : Nat) : Bool := !(x.masks.getD (4 * h + l / 32) 0).testBit (l % 32)

/-- The elements of D that the unit of the `h`-th of the `k` CTAs an MMA spans writes, as row and column of the CTA's
`M/k` rows (Layouts A and B, `dAt`), row by row: those whose lane the disable-output-lane mask leaves enabled ("If a
bit in the mask is 1, then the corresponding lane in the Tensor Memory for the resultant matrix D will not be updated",
S:44171–44180; `on`). A paired M = 128 D holds each row in two lanes, so the mask can leave half a row unwritten. -/
def cells (x : Mma) (k : Nat := 1) (h : Nat := 0) : List (Nat × Nat) :=
  (List.range (x.m / k)).flatMap fun r =>
    ((List.range x.n).filter fun n => x.on h (tmemLane x.d + (x.dAt r n k).1)).map (r, ·)

/-- The measured arithmetic of the path on architecture `arch` (D15), of the codes of the row's and the column's scale
factors (one per block; none and unused without block scaling), A's row, B's column and C's element:
`Numerics.Key.check`'s. A's and B's types come from the instruction descriptor's bits 7–9 and 10–12 (`MmaKind.elt`), C's
and D's from bits 4–5 (1 is `.f32` and 2 `.s32`, Table 51, S:40075–40084; no path has an `.f16` D; `IDesc.scaled`),
saturation from bit 3 (`IDesc.of`), K from the kind, and a block-scaled MMA's factors' format from their code
(`MmaKind.scale`) and its block from the kind (`MmaKind.block`). None on a path the records leave open, where the MMA
has no step. -/
def arith (x : Mma) (arch : Nat) :
    Option (List Nat → List Nat → (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat) := do
  let a ← x.kind.elt x.atype
  let b ← x.kind.elt x.btype
  let d ← (if x.dtype = 1 then some Float.f32 else if x.dtype = 2 then some Numerics.s32 else none : Option Numerics.Elt)
  let scale ← x.scales.mapM fun s => do pure (← x.kind.scale s.code, ← x.kind.block)
  ({ instr := .tc, a, b, c := d, d, k := x.kind.k, arch, scale, sat := x.sat } : Numerics.Key).check.toOption

/-- The elements of D that the `h`-th CTA's unit writes, in the order of `cells`, from the values of `Env.mmaReads`'
reads: A, then the `k` CTAs' B reads in order, then C when accumulating, then a block-scaled MMA's scale_A and scale_B.
Each value is packed little-endian, `MmaKind.bits` an element and 32 bits a cell. Each element of D is `f` (`arith`'s) of
the row's and the column's scale factors, A's row, B's column and C's element (+0 without accumulation). Column `n` of B is column
`n mod (N/k)` of CTA `n / (N/k)`'s read (`Mma.ok` makes N a positive multiple of k; S:42387, T1544). Row `r`'s scale
factors are its scale_A cell's bytes from the instruction descriptor's `idA` on, one per block of K (Table 68,
S:43229–43332), and column `n`'s those of its scale_B cell in the row's sub-partition `r / 32` from `idB` on (T1570).
An element is none (any 32-bit word) where a nonfinite value enters (D37) or a value used is no number (an object's
state or the checker's leftover contents). -/
def outs (x : Mma) (f : List Nat → List Nat → (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat)
    (vs : List Val) (k : Nat := 1) (h : Nat := 0) : List (Option Nat) :=
  let w := x.kind.bits
  let ks := List.range x.kind.k
  let cols := x.n / k
  let sf (j i : Nat) (id : Scales → Nat) : List Nat := match x.scales, vs[1 + k + x.accumulate.toNat + j]? with
    | some s, some v => ((v.part 32 i).map fun c =>
        (List.range (x.kind.k / x.kind.block.getD 1)).map fun q => bits c (8 * (id s + q)) 8).getD []
    | _, _ => []
  (x.cells k h).zipIdx.map fun ((r, n), i) => do
    let a ← (← vs[0]?).part (x.kind.k * w) r
    let b ← (← vs[1 + n / cols]?).part (x.kind.k * w) (n % cols)
    let c ← if x.accumulate then (← vs[1 + k]?).part 32 i else some 0
    f (sf 0 r (·.idA)) (sf 1 (r / 32 * x.n + n) (·.idB)) ⟨ks.map fun k => bits a (w * k) w, Numerics.operand_length⟩
      ⟨ks.map fun k => bits b (w * k) w, Numerics.operand_length⟩ c

end Mma

/-- The Tensor Memory cells of `m` lanes by `c` columns from address `a` (`tmemAt`), lane by lane; none where one is no
location (`Env.locate`). An allocation of `k` units grants, and a deallocation frees, every lane's `32·k` columns
("When a column is allocated, all 128 lanes of the column are allocated", S:38655–38656; 128 lanes, S:38618–38619). An
MMA's A in Tensor Memory covers its M lanes' 8 columns (`Env.mmaReads`). -/
def Env.span (env : Env R L) (a m c : Nat) : Option (List L) :=
  ((List.range m).flatMap fun r => (List.range c).map (tmemAt a r)).mapM (env.locate (.sp .tmem) 1)

/-- **A CTA that a `tcgen05` operation spans** (`Env.sides`), as the thread names its places. `sh` maps the thread's
shared address `a` to the window and address in that CTA (through `mapa` for another CTA, S:20536–20553). `tm` maps the
thread's Tensor Memory cell to the CTA's cell at the same lane and column (through `Pair.peer` for the peer). -/
structure Side (L : Type) where
  sh : Nat → Option (Win × Nat)
  tm : L → Option L

/-- The thread's own CTA. -/
abbrev Side.own : Side L := ⟨fun a => some (.sp .shared, a), some⟩

/-- **The CTAs the kernel's `tcgen05` operations span** (its one `.cta_group`, S:41557), in order: the thread's own CTA
alone, or its pair, the even CTA first (S:40984–40990, `Env.pair`), whichever CTA issues. On the B300 an odd issuer's
MMA placed every cell as an even issuer's did (T1544's mode 6). None where the thread has no rank. -/
def Env.sides (env : Env R L) : Option (List (Side L)) :=
  match env.pair with
  | none => some [.own]
  | some p => do
    let r ← env.rank env.window
    pure ([0, 1].map fun h => ⟨fun a => (env.mapa a (route true r h)).map (.cluster, ·), if h == r % 2 then some else p.peer⟩)

/-- The cells of D that the unit of the `h`-th of the `k` CTAs an MMA spans writes, in the CTA whose cells `tm` names:
one 32-bit Tensor Memory cell per element of `Mma.cells` (S:38627–38641), placed by `Mma.dAt`. None where one is no
cell. -/
def Env.mmaCells (env : Env R L) (x : Mma) (tm : L → Option L := some) (k : Nat := 1) (h : Nat := 0) :
    Option (List L) :=
  (x.cells k h).mapM fun (r, n) => do tm (← env.locate (.sp .tmem) 1 (tmemAt x.d (x.dAt r n k).1 (x.dAt r n k).2))

/-- An MMA's reads by the unit of the `h`-th CTA it spans (`Env.sides`), in order, each with its footprint and operand.

* A: that CTA's `M/k` rows, each K elements of `MmaKind.bits` (256 bits). In Tensor Memory, 8 32-bit cells a row
  (`Env.span`, S:38618–38641, `.tmem`); otherwise the row's bytes, through its descriptor (S:39864–39968), in that
  CTA's shared memory (`.src`).
* B: its N columns in consecutive groups of `N/k` (`Mma.outs`), one read per CTA in the CTAs' order, at B's descriptor
  (`.src`), so each read's bytes lie in one CTA (`Exec.ctaOf`). B lies "in the current CTA's shared memory and
  optionally in peer CTA" (S:42387), split as T1544 measured.
* D: when accumulating, the cells the unit writes (`mmaCells`, `.acc`).
* A block-scaled MMA's scale factors (`.tmem`, the scale matrices' metadata, `AsyncOperand`), in that CTA's Tensor
  Memory: scale_A's cell for each of its rows `r`, at lane `r` and column `r / 32` past scale_A's address; then for
  each sub-partition `p` and column `j` of B, scale_B's cell at lane `32·p + j mod 32` and column `j / 32` past scale_B's
  address, each sub-partition reading its own copy for its 32 rows ("Scale factor for B matrix needs to be duplicated
  to all 32 lane partitions", S:43219). The B300 read every factor so, each CTA of a pair from its own Tensor Memory,
  and no other byte of the region (T1570).

None where a descriptor is outside the forms read (`Desc.of`) or a read reaches nothing. -/
def Env.mmaReads (env : Env R L) (x : Mma) (ss : List (Side L) := [.own]) (h : Nat := 0) :
    Option (List (List L × AsyncOperand)) := do
  let e := x.kind.bytes
  let c ← ss[h]?
  let sh (c : Side L) (d : Nat) (tr : Bool) (m : Nat) := (Desc.of d).bind fun dc => ((List.range m).flatMap fun r =>
    (List.range (x.kind.k * x.kind.bits / 8 / e)).flatMap fun k => (List.range e).map fun j =>
      env.window + dc.address tr e r k + j).mapM fun a => do let (w, a) ← c.sh a; env.locate w 1 a
  let as ← if x.aTmem then (do (← env.span x.a (x.m / ss.length) (x.kind.k * x.kind.bits / 32)).mapM c.tm).map (·, .tmem)
    else (sh c x.a x.transA (x.m / ss.length)).map (·, .src)
  let bs ← ss.mapM fun c => (sh c x.b x.transB (x.n / ss.length)).map (·, .src)
  let cs ← if x.accumulate then (env.mmaCells x c.tm ss.length h).map fun ds => if ds.isEmpty then [] else [(ds, .acc)]
    else pure []
  let tm (ts : List Nat) := do (← ts.mapM (env.locate (.sp .tmem) 1)).mapM c.tm
  let fs ← match x.scales with
    | none => pure []
    | some s => pure [(← tm ((List.range (x.m / ss.length)).map fun r => tmemAt s.a r (r / 32)), .tmem),
        (← tm ((List.range 4).flatMap fun p => (List.range x.n).map fun j => tmemAt s.b (32 * p + j % 32) (j / 32)), .tmem)]
  pure (as :: bs ++ cs ++ fs)

/-- The MMA that a `tcgen05.mma` issues from state `s`, from its operands' values (`Instr.mma`); none where the
instruction descriptor is outside the forms read (`IDesc.of`, or with scale factors `sc` `IDesc.scaled`). A Tensor
Memory address, D's, an A's there or a scale factor's, is 32 bits ("the 32-bit address", S:38627–38641,
S:44150–44152), so its offset is added modulo `2^32`. -/
def Env.mmaOf (env : Env R L) (s : TState R) (k : MmaKind) (d : Src R) (o : Nat) (a : Src R) (aT : Option Nat)
    (b i : Src R) (ms : List (Src R)) (sc : Option ((Src R × Nat) × (Src R × Nat))) (en : Src R) : Option Mma := do
  let a ← s.val env a
  let addr (p : Src R × Nat) := do pure (tmemAt (← s.val env p.1) 0 p.2)
  let i ← s.val env i
  let (q, scales) ← match sc with
    | none => do pure ((← IDesc.of i), none)
    | some (sa, sb) => do
      let (q, code, idA, idB) ← IDesc.scaled i
      pure (q, some ⟨← addr sa, ← addr sb, code, idA, idB⟩)
  pure
    { kind := k, aTmem := aT.isSome, d := ← addr (d, o),
      a := match aT with | some o' => tmemAt a 0 o' | none => a,
      b := (← s.val env b), toIDesc := q, accumulate := (← s.val env en) != 0,
      masks := (← ms.mapM (s.val env)), scales }

/-- A `tcgen05.cp` shape's rows, one Tensor Memory lane each in each copy (S:39350–39371). -/
def CpShape.rows : CpShape → Nat
  | .s128x256b | .s128x128b => 128 | .s4x256b => 4 | .s64x128b0213 | .s64x128b0123 => 64 | .s32x128b => 32

/-- A `tcgen05.cp` shape's 32-bit words in each row, one Tensor Memory column each (S:39350–39371). -/
def CpShape.cols : CpShape → Nat | .s128x256b | .s4x256b => 8 | _ => 4

/-- A `tcgen05.cp` shape's copies: one, or under `.warpx2` one for each warp of a pair and under `.warpx4` one for each
warp (S:42281–42292). On the B300, row `r` of `.32x128b.warpx4` landed at lanes `r`, `r + 32`, `r + 64` and `r + 96` of
each CTA a paired copy spans, from that CTA's own shared memory, whichever CTA issued (T1572). -/
def CpShape.copies (sh : CpShape) : List Nat :=
  List.range (match sh with | .s32x128b => 4 | .s64x128b0213 | .s64x128b0123 => 2 | _ => 1)

/-- The lane past the copy's address at which copy `c` of a `tcgen05.cp` shape puts row `r` (`CpShape.copies`). The
text says only that `.64x128b`'s pairs are warps 0 and 2 and warps 1 and 3 (`.warpx2::02_13`) or warps 0 and 1 and
warps 2 and 3 (`.warpx2::01_23`), each warp receiving half of the data (S:42283–42289), and gives no lanes for
`.4x256b` (S:39350–39371); on the B300 (T1661) each pair received one half, both of its warps the same 32 rows, the
first pair rows 0–31, and `.4x256b`'s row `r` landed at warp `r`'s first lane:
* `.128x256b`, `.128x128b`: lane `r`;
* `.4x256b`: lane `32·r`;
* `.64x128b.warpx2::02_13`: lane `r + 64·c`, rows 0–31 in warps 0 and 2;
* `.64x128b.warpx2::01_23`: lane `64·⌊r / 32⌋ + 32·c + r mod 32`, rows 0–31 in warps 0 and 1;
* `.32x128b.warpx4`: lane `32·c + r`. -/
def CpShape.lane : CpShape → Nat → Nat → Nat
  | .s128x256b, _, r | .s128x128b, _, r => r
  | .s4x256b, _, r => 32 * r
  | .s64x128b0213, c, r => r + 64 * c
  | .s64x128b0123, c, r => 64 * (r / 32) + 32 * c + r % 32
  | .s32x128b, c, r => 32 * c + r

/-- A `tcgen05.cp` shape's words (`Instr.tcCp`, S:42254–42256): row `r` (a lane) by word `j` of the row (a column), row
by row. The copy reads and writes them in this order. -/
def CpShape.words (sh : CpShape) : List (Nat × Nat) := (List.range sh.rows).flatMap fun r => (List.range sh.cols).map (r, ·)

/-- What a rendezvous step takes: the instance it meets, and what its arrival at the instance's word and its wait there
read. -/
abbrev Meet := Offers × Val × Val

/-- The values a step of instruction `i` takes from outside the thread, by the instruction's constructor alone (no
operand plays a part): the value each read returns, a meeting's instance, and the register values no read fixes
(`Loaded`). -/
@[reducible] def Choice {R : Type} : Instr R → Type
  | .st .. | .unpack .. | .clcQuery .. | .bra _ | .brx .. | .fence _ | .mbInit .. | .mapa .. | .groupCommit _ | .asyncWait _
    | .prefetchMap _ | .tmapAcquire _ | .policy _ | .exit | .trap => Unit
  | .test .. | .mbInval _ | .mbTx .. | .cpAsync .. | .stAsync .. => Val
  | .red .. | .commit .. | .tcCp .. => List Val
  | .ld .. | .ldNc .. => List (Val × Nat)
  | .atom .. | .arrive .. | .tmapReplace .. => Val × Nat
  | .mma .. => List (List Val × List Nat)
  | .waitLoop .. | .cpArrive .. | .redAsync .. => Val × Val
  | .cpBulk .. => Option Val × List (Val × Val)
  | .tryCancel .. => Nat × List Val
  | .cpReduce .. => Val × List Val
  | .spin .. | .casSpin .. => Val × Val × Nat
  | .bar .. => Meet × Val × Val
  | .cpFenceProxy .. => Meet × Val × Nat
  | .cluArrive _ | .cluWait | .setmaxnreg => Meet × Val
  | .dealloc .. => Meet × Val × Val × Val × Bool
  | .relinquish => Meet × Val × Val × Bool
  | .barWarp _ | .shfl .. | .vote .. | .redux .. | .tcSt .. | .tcWait _ | .stmatrix .. => Meet
  | .elect .. => Meet × Nat
  | .activemask _ | .havoc .. | .alu .. | .createPolicy .. => Nat
  | .approx g ftz _ _ => Float.ApproxChoice g ftz
  | .alloc .. => Meet × Val × Nat × Val × Val × Val × Val × Bool
  | .tcLd .. | .ldmatrix .. => Meet × List (Val × Nat)
  | .mmaSync .. => Meet × List Nat

variable {R L : Type} [DecidableEq R]

/-- Some bits of a map's size, 1024 (S:23378–23379), that the launch reads as map `m` (`Env.mapOf`). -/
def Env.Reads (env : Env R L) (m : Tmap) : Prop := ∃ y < 2 ^ 1024, env.mapOf y = some m

instance (env : Env R L) (m : Tmap) : Decidable (env.Reads m) := by unfold Env.Reads; infer_instance

/-! ## The step

**Records.** An instruction with no access (`alu`, `havoc`, `unpack`, `clcQuery`, `bra`, `brx`, `createPolicy`, `policy`)
emits the empty record.
Work that lands at several CTAs is one unit per destination, each with its own issue (`Env.dests`).

**Choices.** A step's choice holds the value each read reads; the register values no read fixes (a load's where the
word read is an object's state, `Loaded`; the state an `mbarrier.arrive` returns; `activemask`'s mask; a `havoc`'s
result; the policy `createpolicy` creates, its 64 bits; a register computation's value, any of its width where PTX leaves it open, `AluOp.gives`); the value
`tcgen05.mma` writes; a meeting's instance; and `elect.sync`'s leader. A location is never a choice (`Env.locate`,
`Env.bytes`). Reading a register never written faults (D82, `TState.val`): no choice gives a step. Nor does any choice
give a step to a meeting whose membermask is not full (`meetStep`), and a meeting whose checks fail (`MeetOk`, `ArgOk`,
`Env.matrixOk`) leaves its thread no step after it. A program whose admitted execution reaches any of these is
undefined (`Prog.Undefined`).

**Strength.** An access carries the strength of its instruction (`Strength`, decoded once by the front end); a fence
carries its order (`FOrd`).

**Codes.** An atomic update is `Upd.atom` with its typed operands (`AtomUpd.of`; no step on a wrong arity), each cut to
the instruction type's `k` bytes, as in a compare-and-swap loop. A constant is converted at its use (S:2410–2412); a
wider register is ill-formed there (ptxas 13.3 reports "Arguments mismatch"). A recognized polling loop's exit is its
test (`Cond.cmp`) on the read's `8 * k` bits.

**Footprints.** A vector load is one read per element, all at one stage (`Env.elems`). A copy's unit (`cp.async`,
`cp.async.bulk{.tensor}`) reads its source bytes and copies them to its destination bytes, one footprint each
(`Env.bytes`; a bulk copy's pairs, `Env.copies`). A `cp.async` whose `src-size` `m` is below `k` reads and copies `m`
bytes and writes zeros to the other `k − m` (S:20880–20884), as a tile load writes zeros to its elements out of bounds
(S:4522–4524).

**Asynchronous copies and completions.** A copy's record is its issues alone, one per destination (`Env.dests`: a
multicast's CTAs; `AsyncOp.cpAsync`, `bulkMb`, `bulkGroup`). Each unit's work is the read, the copy and, on an
mbarrier, the complete-tx signal. `try_cancel`'s unit writes the response and signals (`AsyncOp.tryCancel`; the
response is on the issue). `cp.async.mbarrier.arrive`'s unit is its signal (`AsyncOp.cpArrive`): an arrive-on, or
without `.noinc` a complete-tx of 1, the record's second stage then being the thread's weak transaction (`Upd.mbInc`;
no `.sem`, S:6943–6947; D-CPTX at `Instr.cpArrive`). A commit, a completion wait and `cp.async.wait_all` (a commit, then
a wait for group 0) emit `Ev.commitGroup` and `Ev.asyncWait`, which `Exec.TrackedByArm` reads. `mbarrier.expect_tx` and
`mbarrier.complete_tx` are the thread's relaxed read-modify-writes of the object (`Instr.mbTx`: `Upd.mb 0 tx` and
`Upd.mb 0 (-tx)`). `red.async`'s unit is its reduction and, with an mbarrier, the complete-tx of its bytes, and
`st.async`'s its weak stores and the complete-tx of theirs (`AsyncOp.elem`).

**Rendezvous.** A warp-synchronous instruction (`shfl`, `vote`, `elect`, `redux`, `bar.warp.sync`, `mma.sync`,
`ldmatrix`, `stmatrix`, the CTA and cluster barriers, and `tcgen05`'s `.sync.aligned` instructions) is a rendezvous
(`syncEvs`, `meetStep`). The lane meets (`meetEv`) at its warp's instance of the lane's next meeting (`Env.meet`),
carrying its offer; the lanes must be at one line (`MeetOk`) with the full membermask (`Instr.mask`; D-WARP). It then
arrives at the instance's word and waits until the word counts every participant the launch gives (`Env.peers`). A
cluster barrier then arrives at its round's word and waits until that counts the cluster's threads (`Env.cluSize`). A
CTA barrier arrives at the barrier's one word, whose state counts the phase's arrivals, and waits until the phase it
joined completes (`barEvs`); the `.arrive` forms do not wait there, and `barrier.cluster.wait` waits without arriving.
A rendezvous's choice holds the instance it meets, that is each lane's offer, which the program's executions read off
the warp-mates' records (`Prog.Met`), and what its arrivals and waits read. Each step computes its answer and its
checks from the instance (`MeetOk`, `ArgOk`, `Env.matrixOk`). Completion is the memory model's own
(`Exec.WaitsSatisfied`, `Exec.ScPerLoc`, `Exec.HangAt`), so the model has no rendezvous relation. An instance is
numbered by the lane's own count of its meetings (`TState.meets`), and a cluster barrier's round by the thread's own
arrives and waits (`TState.clu`), so a collective or barrier in a loop meets at a fresh instance or round each time it
runs. A CTA barrier's phase is its word's, which counts every participant's arrivals (S:26702–26710).

**The exit** ends the thread and performs no access (S:6910–6917). It meets no instance and arrives at no barrier, yet
a rendezvous still waits for it, since it counts every participant the launch gives; so a rendezvous that needs an
exited thread hangs (D-EX, `syncEvs`). -/

/-- A lane's meeting at its warp's instance of its next meeting (`Env.meet`), offering its line and `x` and reading
instance `i`. -/
def meetEv (env : Env R L) (s : TState R) (x : Nat) (i : Offers) : Ev L :=
  .meet (env.meet s.meets) { site := s.pc, arg := x } i

/-- **A rendezvous**, its first two stages. First the lane meets at its warp's instance of its `n`-th meeting
(`Env.meet`; `n` is its count, `TState.meets`; all lanes at one line, `MeetOk`, D-WARP), exchanging offers, and
arrives at the instance's word. Then it waits until the word counts every participant the launch gives (`Env.peers`:
S:17324–17330, S:26852–26854, S:28382–28384, S:28691–28692, S:41560–41561; a barrier's lanes first wait for their
warp, S:26702–26703, S:26913–26914). The arrival releases and the wait acquires (`ord`) for `bar.warp.sync`, which
alone among these instructions orders memory (S:26861–26863). Otherwise both are weak: a warp collective orders no
memory, and a barrier orders by its own steps (`barEvs`, and the cluster barrier's arrive and wait). The word's
arrivals and wait are object accesses, so they are atomic with each other whatever their strength (`Exec.AtomicWith`),
and the wait returns after the arrivals it counts (`Exec.WaitRf`).

Departure from PTX (looser): D-BW. `bar.warp.sync`'s arrival and wait are a release and an acquire at CTA scope, so its
order composes with what follows: a lane's later release carries the other lanes' earlier accesses to a thread outside
the warp. PTX guarantees ordering only "among threads participating in barrier". PTX: S:26861–26864. Basis: an order
from hardware, provisional. On the B300, the H200 and the A100, after a full-mask `bar.warp.sync` that lane 0 reached at
one site and the other lanes at another, lane 0's `st.release.gpu` never let another CTA read a lane's earlier store
stale, while a relaxed flag did (T1097, T1103). On the A100 the release's clean result may reflect its delay alone.
These runs used only a full mask, a GPU-scope release and a consumer in another CTA. A `.release.cta` arrive read by
another warp of the CTA, the common case in kernels, never left a lane's store unseen either (T979, on all three
machines; T981, for Tensor Memory, and T1543, with lanes meeting at two sites, on the B300: 0 of 352,358,400 other-lane
reads per configuration and build). These runs do not separate the release from a relaxed arrive, which compiles alike
and was as clean wherever it ran, on the B300 and the H200; so they refute nothing. Their controls fired in T979 on the
H200 and the A100, not the B300, and in T1543 on the B300 (lane 0 publishing before the meet: 97–100% of reads stale).
For a `.release.cluster` arrive read in a peer CTA, the record is T1132. Tests:
`litmus/collectives/bar-warp-sync-full-mask-then-lane-0-release-flag-payload-stale` (a whole warp at one site; unseen,
its relaxed twin allowed) and `litmus/collectives/bar-warp-sync-full-mask-then-lane-0-release-cta-global-flag-*`
(T1543's case with a whole warp at one site; unseen, its relaxed twin bad). The two-lane reduction of T1097,
`litmus/collectives/bar-warp-sync-cross-site-then-lane-0-release-flag-payload-stale` (unseen, its relaxed twin allowed),
names the mask 3, a partial membermask, and is refused.

Departure from PTX (choice, stricter): D-EX. An exit arrives nowhere. A rendezvous waits for every participant the
launch gives, exited or not, so one that needs an exited thread never completes: it hangs, at a warp collective or at
a CTA or cluster barrier, counted or not. PTX instead says that "Barriers exclusively waiting on arrivals from exited
threads are always released" (S:26586–26588), and its barriers and collectives wait for "non-exited threads"
(S:28559–28561). The launch's participants are the program's threads (`Prog.Launch`): a place a litmus test does not
list runs no thread, so it is neither waited for nor exited. PTX: S:26586–26588, S:26702–26706, S:26910–26917,
S:17324–17326, S:28382–28384, S:28559–28561. Basis: simplicity: an exit releases nothing at any barrier or shuffle. A
hang is a bad verdict, which still meets an `allowed` litmus expectation, though the hanging program's outcome is not
admitted. The machines do release where PTX says: `bar.sync 0` and `barrier.cluster` after a whole warp exited, on the
H200 (T1051); `shfl.sync` after lanes exited (T1163, T1166); and `bar.warp.sync` after a named member exited (T1409).
They hold a counted barrier that needs an exited warp (T054, T095, T1051) and, on the B300, an uncounted one after warp
0's exit in a kernel with `tcgen05` allocation code. One production kernel studied exits before a rendezvous in its
original text: in CUTLASS example 77's backward sum-OdO kernel, rows past the query length branch to the final `ret`
past three full-mask shuffles, which the model judges a possible hang; the copy studied joins the shuffles instead. -/
def syncEvs (env : Env R L) (s : TState R) (x : Nat) (ord : Bool) (mt : Meet) : List (List (Ev L)) :=
  let l := env.meet s.meets
  [[meetEv env s x mt.1, .acc ⟨[l], .rmw (if ord then .strong (.relaxed, .release) .cta else .weak) .rendezvousArrive none mt.2.1⟩],
   [.acc ⟨[l], .read (if ord then .strong .acquire .cta else .weak) (.wait (.reached env.peers)) mt.2.2⟩]]

/-- A rendezvous step of instruction `i`, which has a step only where its membermask is the full one (`Instr.mask`;
D-WARP at `MeetOk`). Where the meeting's checks hold (`MeetOk`, and `ok`, the instruction's own: `ArgOk`,
`Env.matrixOk`), it emits `syncEvs` and then the instruction's own stages `rest`, and leaves `s'` one meeting on; `s'`
is none for a fault after the rendezvous (D-SH). Where the checks fail, it emits the meeting alone and faults. -/
def meetStep (env : Env R L) (s : TState R) (i : Instr R) (x : Nat) (ord : Bool) (mt : Meet)
    (rest : List (List (Ev L))) (s' : Option (TState R)) (ok : Bool := true) : Option (StepOut L × TState R) := do
  let m ← i.mask
  guard ((← s.val env m) % 2 ^ 32 = full)
  pure (if MeetOk s mt.1 && ok then
      (⟨syncEvs env s x ord mt ++ rest, []⟩, (s'.map fun s' => { s' with meets := s'.meets + 1 }.adv).getD { s with fault := true })
    else (⟨[[meetEv env s x mt.1]], []⟩, { s with fault := true }))

/-- `nCols` in allocation units (`unitCols`), where it is a power of 2 in [32, 512] ("If .exclusive is not specified,
the operand nCols must be a power of 2, in the range [32, 512]", S:41472–41473); none otherwise. -/
def nUnits (n : Nat) : Option Nat := if n ∈ [32, 64, 128, 256, 512] then some (n / unitCols) else none

/-- A step of an allocator instruction (`tcgen05.alloc`, `dealloc` or `relinquish_alloc_permit`, all `.sync.aligned`,
S:41560–41566). The lane meets at its warp's instance, offering `x` (`meetStep`). The meeting is checked by `MeetOk`
(one line), by `ArgOk` (one `nCols`; a deallocation's lanes offer the pair `Nat.pair nCols taddr`, so they also agree
on one `taddr`), and by the instruction's own operands (an allocation's destination, S:41515–41516). The warp performs
the one operation: "one warp from the CTA must perform the allocation and de-allocation" (S:41549–41551). Its lowest
launched lane (`Env.leads`) performs it on the CTA's allocator (`Env.alloc`) and on the cells, at the stages `rest`,
while the other lanes only meet; where `rest` is none, the operation has no step. (`rest` is a function, so the other
lanes build no span.) Then every lane takes the stages `after`. The launch fixes the performing lane without reading
the instance. Open: that text, with S:38650–38652 and S:40997–40998, reads both as one warp doing both operations and
as one warp for each; the model takes the second, so any warp of the CTA may free what another allocated.

An allocation "blocks" until its columns are there (S:41445–41451), and the warp executes it once, each lane waiting
"until all threads in the warp execute the same" instruction (S:41560–41561). So after its allocation the performing
lane arrives once more at the instance's word, and every lane waits for that arrival (the performing lane's wait is
answered by its own). No lane runs on past an allocation still waiting for room
(`litmus/tcgen05/alloc-blocked-warp-mate-waits-hangs`). These accesses are weak, like the rendezvous's (D-TL).

With `.cta_group::2` (`Env.pair`), two warps, one in each CTA of the pair, "collectively perform the operation"
(S:40995–41007), "one warp from each of the peer CTAs" (S:41551–41553), which hold its ownership jointly
(S:41547). The even CTA's lane takes the columns: a reading, since PTX names no lane that does; on hardware the leader
goes first (T696, T710, T753). Its performing lane takes one base free in both CTAs' allocators (T765) and grants both
CTAs' cells (`Side.tm`). It then hands the base to the odd CTA through the pair's hand-over byte in the even CTA's shared
memory (`Pair.hand`): a reading too, since PTX names no channel; ptxas uses a hidden mbarrier there (T294), and a
blocked call chose its base before returning (T872). The even CTA's lane waits until the byte is empty, puts `b + 1`
(at most 16), writes `32·b` at its destination and, as a choice, waits until the byte is empty again. The odd CTA's
performing lane waits until the byte is full, writes `32·b` at its own destination and empties the byte. Each lane
writes the address after its wait for the hand-over, a reading: PTX says only that the instruction writes it
(S:41445–41448), and ptxas stores it after the wait on the hidden mbarrier (T1448's SASS, `cta2-pair-d_hsh`, ptxas 12.9
and 13.3). So no run of whole steps has the address without the hand-over, and a stall need not have it. The byte's
accesses are relaxed at cluster scope. The odd CTA's lane performs the allocation too, so the grant is carried to the
lane that picks the base up, ordered before its later instructions as its own allocator instruction would be
(`Exec.Joins`); the hand-over orders nothing else, PTX giving no order there, though the B300 kept an earlier load
before a later store beyond a matched delay (T1710; an earlier store, T1545, only within the allocation's latency).

At a stop the two allocator updates wait together (`Exec.HangAt`). The requested amount becomes available
(S:41445–41451) for the pair (S:41000–41007) when a single base fits both allocators, as in the grant's guard
below. Crossed frees can leave complementary holes (T761, D-PB). The B300 withheld the grant until a rescue
opened a common range (T648, T658).

A paired `dealloc` or `relinquish_alloc_permit` is each CTA's own, on its allocator and its cells. The peer's accesses
of those cells, a paired MMA's included, are ordered before the free or race it: the two warps "must synchronize Tensor
Memory accesses before attempting to collectively deallocate" (S:41456–41462). Each lane may then, as a choice, wait
until the peer CTA's allocator shows the operation performed there too (`Env.peerWait`; `dealloc` "may block to
collectively perform the deallocation with the other peer CTA's warp", S:41456–41462). So a program whose peer
performs the operation only after a release this CTA makes later may hang
(`litmus/tcgen05/paired-relinquish-flag-before-peer-deadlock`, `paired-dealloc-flag-before-peer-deadlock`).

Departure from PTX (choice, stricter): D-DT. A deallocation's lanes name one allocation. Each lane offers its `taddr`
with `nCols`, so lanes giving two addresses fault as lanes giving two `nCols` do (S:41568–41569), and the performing
lane's check (`Upd.eval`) covers every lane's address. PTX asks of each lane's `taddr` that it "must point to a previous
Tensor Memory allocation" (S:41454–41455) and states no rule on its uniformity; the warp performs one deallocation
(S:41549–41551). PTX: S:41452–41455, S:41568–41569. Basis: simplicity: one comparison of offers, rather than each lane's
address checked against the allocator. At each of the 11 `tcgen05.dealloc` sites in the production kernels studied,
every lane loads `taddr` from one shared word at a warp-uniform address. No record runs lanes with two addresses.
Tests: `litmus/tcgen05/dealloc-lanes-two-taddr` (unseen).

Departure from PTX (choice, looser): D-DA. An allocation writes its address at the performing lane's `dst` alone,
though every lane's `dst` must still lie in `.shared::cta`. PTX writes it "at the location specified by address operand
dst" without saying whose. PTX: S:41445–41448. Basis: one warp performs one allocation. At each of the 10
`tcgen05.alloc` sites in the production kernels studied, `dst` is a shared variable's address plus a constant offset,
or a lane-0 broadcast.

Departure from PTX (choice, stricter): D-TL. A warp's rendezvous orders no memory, except `bar.warp.sync`'s: its
instance word's accesses are weak (`syncEvs`), and a CTA or cluster barrier orders by its own steps. So another lane's
Tensor Memory access comes after the performing lane's grant or before its free, and another lane's read of the
address after the performing lane's store, only through synchronization (`bar.warp.sync`, a barrier or an mbarrier),
not through the instruction's `.sync` alone. That `.sync` "causes the executing thread to wait until all threads in the
warp execute the same instruction" (S:41560–41561). PTX: S:41560–41561. Basis: simplicity: no meeting orders memory.
In the kernels studied and the production kernels, the allocating warp's other lanes read the address only after
`bar.warp.sync` or a barrier, and the freeing warp's other lanes reach its free through barriers or mbarrier waits.

The allocator's read-modify-writes are synchronous `tcgen05` events and its address store an ordinary weak store
(`Exec.tcgen05`, S:41118–41124, S:41571–41572). So a thread's own `tcgen05.ld` or `tcgen05.st`, reported by its wait,
reaches its `tcgen05.dealloc` with no fence (`litmus/tcgen05/dealloc-after-wait-st-clean`), and its grant reaches its
later Tensor Memory accesses with none (`litmus/tcgen05/alloc-then-own-st-no-after-fence-races`, `allowed`). Its steps
are ordered with the thread's instructions of both kinds at a path's ends (`Exec.syncTc`), so another thread meets
the grant, and reaches the free, through a synchronization alone. A barrier after the allocation orders the address
store before a peer's read
of the slot (`litmus/tcgen05/alloc-address-before-barrier-read-after-two-lanes`, the outcome forbidden), as on the B300
(T631: 0 of 8.88 million trials, its control firing). Tests: `litmus/tcgen05/alloc-address-before-barrier-read-after`,
`alloc-after-barrier-address-race-calibration`. -/
def tcStep (env : Env R L) (s : TState R) (i : Instr R) (x : Nat) (mt : Meet) (rest : Unit → Option (List (List (Ev L))))
    (after : List (List (Ev L)) := []) : Option (StepOut L × TState R) := do
  meetStep env s i x false mt ((← if env.leads then rest () else some []) ++ after) (some s) (ArgOk x mt.1)

/-- A paired allocator instruction's wait, which a lane may take as a choice (`blk`): "the first warp to perform the
operation could block until the second warp in the Peer CTA also performs the operation" (S:40995–41007). It is a weak
read of the peer CTA's allocator (`Pair.peer` of its own, `la`), returning `w` once `c` holds of it; unpaired, there is
none. As a weak blocking read, it lies in time after the write it reads (`Exec.WaitRf`) but adds no causality edge.

Departure from PTX (choice, both): D-PB. The wait ends on the peer allocator's state, not on a pairing of the two CTAs'
operations. PTX pairs each operation of one warp with one of the peer CTA's warp, the first blocking until the second
"also performs the operation" (S:40995–41007; `dealloc` "may block to collectively perform the deallocation with the
other peer CTA's warp", S:41456–41462). Looser, an open corner: a CTA's second `relinquish_alloc_permit` finds the
peer's allocator relinquished by its first (`Cond.relinquished`) and never waits, where it has no peer operation to pair
with and PTX lets it block for good. Stricter: a free waits for the same allocation's free at the peer (`Cond.freed`),
not for the peer warp's next paired free, where PTX's warp blocks only until the peer's warp performs the deallocation.
So frees of two allocations in crossed order (CTA 0 freeing A then B, CTA 1 B then A) may each wait for the peer's later
one and hang, where PTX, pairing each CTA's n-th paired free with the peer's n-th, blocks neither (pairing the frees of
one allocation, it blocks too); and a later allocation of the same columns at the peer holds the wait again. PTX:
S:40995–41007, S:41456–41462. Basis: each half changes only whether a program hangs. The looser half needs a CTA to
relinquish twice; the stricter half needs a CTA to free two paired allocations, or to allocate its pair's columns again
while one of its warps still waits in their free. No proved kernel is paired. In each paired production kernel studied
and in FlashAttention 4's two-CTA causal kernel with cluster launch control, every CTA
allocates once, relinquishes at most once and frees once, outside every loop. -/
def Env.peerWait (env : Env R L) (la : L) (blk : Bool) (c : Cond) (w : Val) : List (List (Ev L)) :=
  if blk then (env.pair.bind (·.peer la)).toList.map fun p => [.acc ⟨[p], .read .weak (.wait c) w⟩] else []

/-- A step of `tcgen05.ld` or `tcgen05.st`. The lane issues its part of the warp's access (`c`, with its unit's accesses
`u`), then meets at its warp's instance (`meetStep`, offering the address `x`), waiting for the warp's lanes to execute
the instruction ("causes the executing thread to wait until all threads in the warp execute the same tcgen05.ld
instruction before resuming execution", S:41891–41893, S:42083–42085). The issue is the record's first event, as a
unit's issuer must be (`Prog.evAt`). -/
def tcIssue (env : Env R L) (s : TState R) (i : Instr R) (x : Nat) (mt : Meet) (c : AsyncOp) (u : List (Access L Nat .unit))
    (s' : TState R) : Option (StepOut L × TState R) := do
  let (r, s'') ← meetStep env s i x false mt [] (some s') (ArgOk x mt.1)
  pure (⟨[.issue c] :: r.own, [u]⟩, s'')

/-- The cells that a lane's `tcgen05.ld` or `tcgen05.st` of `n` registers reaches from address `a`, register by
register: register `j`'s lies `sh.off`'s lanes and columns past `a` (`tmemAt`). With `.pack::16b` or `.unpack::16b`
(`pk`), half `k` of the register lies in the column `2·c + k` instead of `c` ("two 16-bit elements from adjacent
columns", S:41887–41889, S:42077–42079), as on the B300 (T1661). Under `.16x32bx2` the upper half-warp's cells lie the
half-split offset `h` further on, after the doubling (its second access, S:41754–41757; T1661). None where a cell lies
outside its warp's chunk, or where no cell is there (`Env.locate`). Warp `w` of a warpgroup reaches lanes
`32·w … 32·w + 31` alone ("A lane of the Tensor Memory can be accessed by a single warp in the warpgroup",
S:41652–41675; the warpgroup's four warps, `wgThreads`). -/
def Env.tcCells (env : Env R L) (sh : TcShape) (pk : Bool) (n a h : Nat) : Option (List L) :=
  let p := if pk then 2 else 1
  ((List.range n).flatMap fun j => (List.range p).map fun k =>
    let (r, c) := sh.off env.lane j
    tmemAt a r (p * c + k + if sh = .s16x32bx2 ∧ 16 ≤ env.lane then h else 0)).mapM fun b =>
      if tmemLane b / 32 = env.tid % wgThreads / 32 then env.locate (.sp .tmem) 1 b else none

/-- The registers that a `tcgen05.ld` gives from its cells' values `vs` (`Env.tcCells`): one cell's each, or with
`.pack::16b` (`pk`) the low halves of two, the first low ("pack two 16-bit elements from adjacent columns into a single
32-bit element", S:41887–41889), as on the B300 (T1661). -/
def tcPack : Bool → List Nat → List Nat
  | true, v :: w :: vs => (v % 2 ^ 16 + 2 ^ 16 * (w % 2 ^ 16)) :: tcPack true vs
  | true, _ => []
  | false, vs => vs

/-- The cell values that a `tcgen05.st` writes from source value `x` (`Env.tcCells`): `x` in one cell, or with
`.unpack::16b` (`pk`) each 16-bit half in its own cell, the low half first ("unpack a 32-bit element in the register
into two 16-bit elements and store them in adjacent columns", S:42077–42079). The text leaves the cells' other 16 bits
open; on the B300 they became zero, in every shape and repeat (T1661). -/
def tcUnpack (pk : Bool) (x : Nat) : List Nat := if pk then [x % 2 ^ 16, x / 2 ^ 16 % 2 ^ 16] else [x % 2 ^ 32]

/-- A matrix instruction's own check of its instance, besides its one line (`.aligned`: all threads in the warp execute
the same instruction, S:34857–34860, S:35114–35117; `MeetOk`). Every supplier lane `0 … 8·n − 1` present must offer a
16-byte-aligned `.shared::cta` row of 16 bytes (S:34919–34924, S:35174–35175). Higher lanes' addresses are unused above
sm_75 (S:34871–34915, S:34919–34921), and the front end refuses sm_75 and below (`Front.targetsOf`). The case "Or if
any thread in the warp has exited" (S:34862, S:35119–35120) needs no check: an exited lane never arrives, so its mates
hang at `syncEvs` (D-EX). A lane whose supplier lane is absent from the launch (`Env.matrixCells` gives none) faults
after the rendezvous, as under D-SH. -/
def Env.matrixOk (env : Env R L) (n : Nat) (i : Offers) : Bool :=
  (List.finRange 32).all fun q => decide (8 * n ≤ q.val) || (i q).all fun o =>
    (env.bytes (.sp .shared) 16 16 o.arg).isSome

/-- The 2-byte shared cells that a lane's `ldmatrix` or `stmatrix` of `n` `.m8n8.b16` matrices reaches from the
instance's row addresses (`matrixCoord`, S:34886–34935, S:35130–35185); none where a supplier lane it accesses is absent
from `i`. -/
def Env.matrixCells (env : Env R L) (trans : Bool) (n : Nat) (i : Offers) : Option (List (List L)) :=
  (List.range n).flatMapM fun m =>
    (List.finRange 2).mapM fun h =>
      let (q, off) := matrixCoord env.lane trans m h
      if hq : q < 32 then (i ⟨q, hq⟩).bind fun o => env.bytes (.sp .shared) 2 2 (o.arg + off) else none

/-- A lane's D elements for an `mma.sync` of M rows (16, or 8 for the `.m8n8` shapes) on path `x`, each the measured `f`
(`Numerics.Key.check`) of its row of `A`, its column of `B` and its element of `C`, from the lane's own registers `cs`
(S:33078–33460, S:34188–34189). A register holds 32 bits, or one element of a wider type (`.f64`, S:32493–32580).
`D`'s elements, and `C`'s, lie as a tile's halves do (`matrixCoord`, 16-bit columns): four a lane at M = 16, the first
two at M = 8. `A`'s row and `B`'s column are read by 16-bit half from the registers offered and joined low half first
into their K elements of `x.a.bits` each (two halves a `.tf32` element, two `.e4m3` elements a half, four halves an
`.f64` element). The registers lie in tiles of 8 by 4: lane `4g + t` holds row `g` of `A`, or column `g` of `B`, at
register `t` along K (PTX's `groupID` and `threadID_in_group`). `A`'s registers come first, then `B`'s: `A`'s `m`-th is
the tile at rows `8·(m mod (M/8))` and registers `4·(m / (M/8))` along K; `B`'s `m`-th the one at registers `4·m`. None
where a lane that supplies an element offers nothing at the instance (the step faults, D-SH). An element is none, any
word, where a nonfinite value enters it (D37). -/
def mmaSyncOuts (env : Env R L) (m : Nat) (x : Numerics.Key)
    (f : (a b : { xs : List Nat // xs.length = x.k }) → Nat → Option Nat) (cs : List Nat) (i : Offers) :
    Option (List (Option Nat)) :=
  let n := max 32 x.a.bits / 16
  let half := fun (reg g t : Nat) => do
    if hq : 4 * g + t / n < 32 then pure (bits (← i ⟨_, hq⟩).arg (16 * n * reg + 16 * (t % n)) 16) else none
  let line := fun (get : Nat → Option Nat) => do
    let hs ← (List.range (x.k * x.a.bits / 16)).mapM get
    pure fun k => bits (hs.foldr (fun h a => h + 2 ^ 16 * a) 0) (x.a.bits * k) x.a.bits
  let w := x.c.bits
  let c := cs.flatMap fun y => (List.range (max 32 w / w)).map fun j => bits y (w * j) w
  (([(0, 0), (0, 1), (1, 0), (1, 1)] : List (Nat × Fin 2)).take (m / 4)).zipIdx.mapM fun ((t, h), j) => do
    let (row, col) := matrixCoord env.lane false t h
    let a ← line fun k => half (m / 8 * (k / (4 * n)) + row / 8) (row % 8) (k % (4 * n))
    let b ← line fun k => half (m * x.k * x.a.bits / (512 * n) + k / (4 * n)) (col / 2) (k % (4 * n))
    pure (f ⟨(List.range x.k).map a, Numerics.operand_length⟩ ⟨(List.range x.k).map b, Numerics.operand_length⟩
      (c.getD j 0))

/-- A CTA barrier step, after its warp's rendezvous, at the barrier's word `l`. The lane arrives with its weight `w`,
naming form `k` and contributing predicate `x` at a phase of `n` threads (`Upd.bar`, `weight`) and reading the
barrier's state `u`; the arrival is a release. For `.sync` and `.red` (`wait`), the lane then waits until the phase the
arrival joined completes (`Cond.past`: "wait for non-exited threads of all other warps participating in the barrier to
arrive", S:26702–26706); the wait is an acquire.
Both are at CTA scope, since each CTA has its own barriers (S:26685–26686); PTX gives them no `.sem`. So an arrival
synchronizes with a wait on the same barrier (S:7273–7274) through the release and acquire patterns and the word's
history (`Exec.Obs`): "prior memory accesses requested by this thread are performed relative to all threads
participating in the barrier". And the wait holds back the thread's later events: "no new memory access is requested
by this thread before the barrier completes" (S:26712–26716, `Exec.Enables`).

Departure from PTX (choice, looser): D-BAR. The word's history runs across the barrier's phases, so an arrival
synchronizes with every wait that reads the word after it, a later phase's included. PTX performs a thread's prior
accesses for "all threads participating in the barrier" when the phase it joined completes, and the barrier is then
"reinitialized" (S:26709–26716). PTX: S:26709–26716. Basis: simplicity: one synchronization rule for every object's
word (the mbarrier's, D-OBJ, and the cluster barrier's). S:7273–7274 names "the same barrier" and no phase. On the
B300, a store before round A's `barrier.arrive` was never read stale after round B's `barrier.sync` (0 of 19.4 million
trials per configuration, T1468), though the record cannot tell the arrive's order from the relay's; no record tests a
load before the earlier phase, or a fault. Open: `litmus/collectives/counted-barrier-later-phase-does-not-publish`
(unseen; judged clean), and in `Tests/Ends.lean`, `war_phase_publishes` (a load before the earlier phase, a store
after the later) and `lifetime_phase_hidden` (a peer-lifetime fault hidden, S:1666–1669, T734). Tests:
`litmus/collectives/barrier-arrive-round-a-relayed-flag-to-round-b-load` (unseen). -/
def barEvs (l : L) (k : Nat × Option AluOp) (x n w : Nat) (wait : Bool) (u v : Val) : List (List (Ev L)) :=
  [[.acc ⟨[l], .rmw (.strong (.relaxed, .release) .cta) (.bar k x n w) none u⟩]] ++
    if wait then [[.acc ⟨[l], .read (.strong .acquire .cta) (.wait (.past u.phase)) v⟩]] else []

/-- A load of `ds.length` elements of `k` bytes at the address that `a` holds, in window `sp` (`Env.elems`): each
element is one read `ev` of the value chosen, and its register gets the number read (`Loaded`). -/
def loadStep (env : Env R L) (s : TState R) (sp : Win) (k : Nat) (ds : List R) (a : Src R) (cs : List (Val × Nat))
    (ev : List L → Val → Ev L) : Option (StepOut L × TState R) := do
  let ls ← env.elems sp k ds.length (← s.val env a)
  guard (cs.length = ds.length ∧ ∀ c ∈ cs, Loaded k c.1 c.2)
  pure (⟨[(ls.zip cs).map fun (l, v, _) => ev l v], []⟩, ((ds.zip cs).foldl (fun t (d, _, n) => t.set d n) s).adv)

/-- Instruction `i`'s step from `s` on choice `c`: the record it emits and the state it leaves. An access reaches the
bytes that `Env.bytes` gives for its address operand's value (`Env.elems` for a load's or store's elements, `Env.mbar`
for an mbarrier object). There is no step where:

* an address reaches nothing, a misaligned one for example (the program is undefined there, `Prog.Undefined`);
* an arity is wrong, a register computation's value is not one PTX gives (`AluOp.gives`), or a register value is not
  the number read (`Loaded`);
* a recognized loop's premise fails, or the instruction is `trap`, which aborts the kernel;
* a meeting's membermask is not full (`meetStep`, D-WARP), or, as a fault after the meeting, its checks fail
  (`MeetOk`, `ArgOk`, `Env.matrixOk`) or a `shfl`'s source lane offers nothing (D-SH, `Instr.shfl`);
* a CTA barrier's name is not one of the 16 (`TState.barId`) or its count is not one PTX gives (`Env.barCount`), or
  the cluster barrier's arrive and wait do not alternate (D-CW, `Instr.cluArrive`);
* `get_first_ctaid`'s response has its success bit clear (S:30511–30512);
* `mapa`'s address is not in the cluster's shared window (S:20546–20547), or its rank is outside the cluster
  (S:20551–20553);
* `activemask`'s choice is not a 32-bit mask with the lane's own bit (S:28512–28524);
* an mbarrier count is outside [1, 2^20 − 1] (S:29127–29130, S:29474–29475);
* a bulk copy's or reduction's size is not a multiple of 16 (S:21219–21220, S:21485–21486); a bulk copy from
  `.shared::cta` to `.shared::cluster` names the executing CTA's shared memory as its destination (S:21241–21242); or a
  tile load's mbarrier lies outside its destination's CTA, or with `.cta_group::2` outside its pair (`route`,
  S:22387–22393);
* a paired `mma`, `tcgen05.cp` or `alloc` has no peer (`Env.sides`, `Pair.peer`; a paired `dealloc` or
  `relinquish_alloc_permit` is its own CTA's, D-PB);
* `havoc`'s value is wider than its destination;
* `createpolicy`'s fraction is outside (0.0, 1.0] (S:19425–19426), or a hinted access's policy is neither one of
  `cachePolicies` nor one the thread created (D-POL, `Instr.policy`);
* an allocator instruction's `nCols` is no power of 2 in [32, 512] (`nUnits`); its launch has no allocator (or, for a
  `setmaxnreg`, no warpgroup word, `Env.wg`); an allocation's base does not fit what it read (`Val.fits`); or the cells
  an allocation grants, or a deallocation's address frees, are no locations (`Env.span`);
* an MMA is outside the forms read (`Mma.ok`), is on a path the records leave open (`Mma.arith`), reads or writes no
  location, or writes values `Mma.outs` does not give; an MMA's or a `tcgen05.cp`'s descriptor is outside the forms
  read (`IDesc.of`, `Desc.of`); or a `tcgen05.cp`'s word or cell is no location;
* a `tcgen05.ld`'s or `st`'s cell is outside the Tensor Memory, or in a lane its warp may not access (`Env.tcCells`:
  "A lane of the Tensor Memory can be accessed by a single warp in the warpgroup", S:41651–41675; the program is
  undefined there), or a `tcgen05.ld`'s values are not one per register;
* an `ldmatrix` or `stmatrix` register list has a count other than 1, 2 or 4 (S:34864, S:35121), or `ldmatrix`'s
  loaded `.b16` pairs are not two per register (S:34886–34893, S:35130–35137);
* an `mma.sync`'s register lists or the values chosen have another count or width than its shape and types give
  (S:33078–33460), the values are not `mmaSyncOuts`', or its path is unmeasured (D15);
* an operand reads an absent register (D82, `TState.val`).

A deallocation at an address of the Tensor Memory that holds no allocation does step; its update is undefined
(`Upd.eval`, `Invalid`). -/
def Instr.step (env : Env R L) (s : TState R) : (i : Instr R) → Choice i → Option (StepOut L × TState R)
  | .ld sem sp k ds a, cs => loadStep env s sp k ds a cs fun l v => .acc ⟨l, .read sem .ret v⟩
  | .ldNc k ds a, cs => loadStep env s (.sp .global) k ds a cs fun l v => .acc ⟨l, .nc v⟩
  | .st sem sp k a xs, () => do
    let ls ← env.elems sp k xs.length (← s.val env a)
    let xs ← xs.mapM (s.val env)
    pure (⟨[(ls.zip xs).map fun (l, x) => .acc ⟨l, .write sem (x % 2 ^ (8 * k))⟩], []⟩, s.adv)
  | .alu o d srcs, n => do
    guard (srcs.length = o.arity ∧ o.gives (← srcs.mapM (s.val env)) n)
    pure (⟨[], []⟩, (s.set d n).adv)
  | .havoc w d srcs, n => do
    let _ ← srcs.mapM (s.val env)
    guard (n < 2 ^ w)
    pure (⟨[], []⟩, (s.set d n).adv)
  | .approx g _ d srcs, c => do
    let vals ← srcs.mapM (s.val env)
    guard (srcs.length = g.arity)
    let n ← Float.stepApprox vals c
    pure (⟨[], []⟩, (s.set d n).adv)
  | .unpack w ds a, () => do
    let x ← s.val env a
    pure (⟨[], []⟩, (ds.zipIdx.foldl (fun t (d, i) => t.set d (bits x (i * w) w)) s).adv)
  | .createPolicy d fr, n => do
    let x := Float.f32.ex false (← s.val env fr)
    guard (x.cmp (.num false 0 1 0) = some .gt ∧ x.cmp (.num false 1 1 0) ≠ some .gt)
    pure (⟨[], []⟩, { s.set d (n % 2 ^ 64) with policies := s.policies.insert (n % 2 ^ 64) }.adv)
  | .policy p, () => do
    guard ((← s.val env p) % 2 ^ 64 ∈ s.policies)
    pure (⟨[], []⟩, s.adv)
  | .clcQuery d h ok fld, () => do
    let x ← s.val env h
    let b := x.testBit ok
    let v ← match fld with | none => pure b.toNat | some (pos, len) => guard b; pure (bits x pos len)
    pure (⟨[], []⟩, (s.set d v).adv)
  | .bra t, () => pure (⟨[], []⟩, { s with pc := t })
  | .brx idx ts, () => do
    let t ← ts[(← s.val env (.reg idx)) % 2 ^ 32]?
    pure (⟨[], []⟩, { s with pc := t })
  | .fence f, () => pure (⟨[[.fence f]], []⟩, s.adv)
  | .atom sem sp k o d a srcs, (u, n) => do
    let l ← env.bytes sp k k (← s.val env a)
    let x ← AtomUpd.of o ((← srcs.mapM (s.val env)).map (· % 2 ^ (8 * k)))
    guard (Loaded k u n)
    pure (⟨[[.acc ⟨l, .rmw sem (.atom x k) (some .ret) u⟩]], []⟩, (s.set d n).adv)
  | .red sem sp k m o a srcs, us => do
    let ls ← env.elems sp k m (← s.val env a)
    let ys ← srcs.mapM (s.val env)
    let xs ← (List.range m).mapM fun i => AtomUpd.of o (ys.map (bits · (8 * k * i) (8 * k)))
    guard (us.length = m)
    pure (⟨[((ls.zip xs).zip us).map fun ((l, x), u) => .acc ⟨l, .rmw sem (.atom x k) none u⟩], []⟩, s.adv)
  | .redAsync sem k o a b mb, (u, v) => do
    let n ← s.val env a
    let l ← env.bytes (if mb.isSome then .cluster else .sp .global) k k n
    let x ← AtomUpd.of o [(← s.val env b) % 2 ^ (8 * k)]
    let lm ← mb.mapM fun m => do
      let q ← s.val env m
      guard (env.rank n = env.rank q ∧ (env.locate (.sp .shared) 1 n).isNone)
      env.mbar .cluster q
    let sig := lm.toList.map fun l' => Access.signal l' (.mb 0 (-(k : Int))) v
    pure (⟨[[.issue .elem]], [⟨l, .rmw sem (.atom x k) none u⟩ :: sig]⟩, s.adv)
  | .stAsync k a xs mb, v => do
    let n ← s.val env a
    let q ← s.val env mb
    guard (env.rank n = env.rank q ∧ 1 < env.everyCta)
    let ls ← env.elems .cluster k xs.length n
    let ys ← xs.mapM (s.val env)
    let sig := Access.signal (← env.mbar .cluster q) (.mb 0 (-((k * xs.length : Nat) : Int))) v
    pure (⟨[[.issue .elem]], [(ls.zip ys).map (fun (l, y) => ⟨l, .write .weak (y % 2 ^ (8 * k))⟩) ++ [sig]]⟩, s.adv)
  | .mbInit a n, () => do
    let l ← env.mbar (.sp .shared) (← s.val env a)
    let c ← mbCount ((← s.val env n) % 2 ^ 32)
    pure (⟨[[.acc ⟨l, .fresh c⟩]], []⟩, s.adv)
  | .mbInval a, v => do
    let l ← env.mbar (.sp .shared) (← s.val env a)
    pure (⟨[[.acc ⟨l, .rmw .weak .inval none v⟩]], []⟩, s.adv)
  | .arrive sem sp d a k tx, (v, n) => do
    let l ← env.mbar sp (← s.val env a)
    let c ← mbCount ((← s.val env k) % 2 ^ 32)
    pure (⟨[[.acc ⟨l, .rmw sem (.mb c.1 (((← s.val env tx) % 2 ^ 32 : Nat) : Int)) (some .ret) v⟩]], []⟩,
      (s.set d (Phase.state v n)).adv)
  | .mbTx e sc sp a tx, v => do
    let l ← env.mbar sp (← s.val env a)
    let x : Int := ((← s.val env tx) % 2 ^ 32 : Nat)
    pure (⟨[[.acc ⟨l, .rmw (.strong (.relaxed, .relaxed) sc) (.mb 0 (if e then x else -x)) none v⟩]], []⟩, s.adv)
  | .test sc d a ph p hint, v => do
    let l ← env.mbar (.sp .shared) (← s.val env a)
    let _ ← hint.mapM (s.val env)
    let c := Cond.parity (ph.odd (← s.val env p))
    pure (⟨[[.acc ⟨l, .read (.strong .relaxed sc) (.test c) v⟩]], []⟩, (s.set d (if c.eval v = some true then 1 else 0)).adv)
  | .waitLoop o sc d a ph q body p pos hint, (v, w) => do
    let l ← env.mbar (.sp .shared) (← s.val env a)
    let _ ← hint.mapM (s.val env)
    let s1 ← iter env s d body 1
    guard (Exits env p pos s1 && (iter env s d body 0).any (!Exits env p pos ·))
    let c := Cond.parity (ph.odd (← s.val env q))
    pure (⟨[[.acc ⟨l, .read (.strong .relaxed sc) (.test c) v⟩], [.acc ⟨l, .read (.strong o sc) (.wait c) w⟩]], []⟩,
      s1.adv)
  | .spin sem sp k d a t sg n p pos, (u, w, x) => do
    let l ← env.bytes sp k k (← s.val env a)
    let n ← s.val env n
    guard (Loaded k w x)
    pure (⟨[[.acc ⟨l, .read sem .ret u⟩],
            [.acc ⟨l, .read sem (.wait (.cmp t (8 * k) sg n pos)) w⟩]], []⟩,
      ((s.set d x).set p (AluOp.apply (.setp t (8 * k) sg) [x, n])).adv)
  | .casSpin sem sp k d a srcs t sg n p pos, (u, w, x) => do
    let l ← env.bytes sp k k (← s.val env a)
    let ops := (← srcs.mapM (s.val env)).map (· % 2 ^ (8 * k))
    let (b, c) ← (match ops with | [b, c] => some (b, c) | _ => none)
    let n ← s.val env n
    guard (Loaded k w x)
    let e := Cond.cmp t (8 * k) sg n pos
    pure (⟨[[.acc ⟨l, .rmw sem (.cas b c k e) (some .ret) u⟩],
            [.acc ⟨l, .rmw sem (.atom (.cas b c) k) (some (.wait e)) w⟩]], []⟩,
      ((s.set d x).set p (AluOp.apply (.setp t (8 * k) sg) [x, n])).adv)
  | i@(.bar b n f), (mt, u, v) => do
    let id ← s.barId env b
    let k := (← s.val env n) % 2 ^ 32
    let c ← env.barCount k (f != .arrive)
    let (o, x, s') ← match f with
      | .red o d p neg => do pure (some o, if ((← s.val env p) != 0) != neg then 1 else 0, s.set d (v.result u.phase))
      | _ => pure (none, 0, s)
    meetStep env s i id.val false mt (barEvs (env.bar id) (k, o) x c (weight env) (f != .arrive) u v) (some s')
      (ArgOk id.val mt.1)
  | i@(.cluArrive o), (mt, u) => do
    guard (s.clu % 2 = 0)
    meetStep env s i 0 false mt
      [[.acc ⟨[env.round (s.clu / 2)], .rmw (.strong (.relaxed, o) .cluster) .rendezvousArrive none u⟩]]
      (some { s with clu := s.clu + 1 })
  | i@.cluWait, (mt, w) => do
    guard (s.clu % 2 = 1)
    meetStep env s i 0 false mt
      [[.acc ⟨[env.round (s.clu / 2)], .read (.strong .acquire .cluster) (.wait (.reached env.cluSize)) w⟩]]
      (some { s with clu := s.clu + 1 })
  | i@(.barWarp _), mt => meetStep env s i 0 true mt [] (some s)
  | i@(.shfl md d p a b c _), mt => do
    let x := (← s.val env a) % 2 ^ 32
    let (j, ok) := shflSrc md env.lane (← s.val env b) (← s.val env c)
    meetStep env s i x false mt [] ((mt.1 ⟨j % 32, Nat.mod_lt _ (by decide)⟩).map fun o =>
      (s.set d o.arg).set p (if ok then 1 else 0))
  | i@(.vote md d a neg _), mt => do
    let x := if ((← s.val env a) != 0) != neg then 1 else 0
    meetStep env s i x false mt [] (some (s.set d (voteOf md mt.1)))
  | i@(.redux o e d a _), mt => do meetStep env s i ((← s.val env a) % 2 ^ 32) false mt [] (some (s.set d (reduxOf o e mt.1)))
  | i@(.elect d p _), (mt, x) => do
    guard (env.lanes.testBit x)
    let l := ((List.finRange 32).findSome? fun j => (mt.1 j).map (·.arg)).getD x
    guard (s.elected = none ∨ s.elected = some x)
    meetStep env s i x false mt [] (some { (s.set d l).set p (if l = env.lane.val then 1 else 0) with elected := some l })
  | .activemask d, n => do
    guard (n.testBit env.lane && decide (n < 2 ^ 32))
    pure (⟨[], []⟩, (s.set d n).adv)
  | .mapa d a b, () => do
    let v ← env.mapa (← s.val env a) (← s.val env b)
    pure (⟨[], []⟩, (s.set d v).adv)
  | .cpBulk dw sw dst src sz mb cm g, (vm, vs) => do
    let dst ← s.val env dst
    let src ← s.val env src
    let mb ← mb.mapM (s.val env)
    let _ ← (match sz with | .bytes k => [k] | .tile cs => cs | .gather x ys => x :: ys | .im2col cs os => cs ++ os).mapM (s.val env)
    guard (sw = .sp .shared ∧ dw = .cluster → (env.locate (.sp .shared) 1 dst).isNone)
    guard (!(sz matches .bytes _) → ∀ m ∈ mb, (do pure (route g (← env.rank dst) (← env.rank m))) = env.rank m)
    let a := if sw = .sp .global then src else dst
    let lm ← (if !(sz matches .bytes _) && (env.tmap a).isNone then some <$> env.bytes (.sp .global) 128 128 a
      else pure none)
    guard (lm.isSome = vm.isSome)
    let ps? := env.copies s dw sw dst src (env.tmap a <|> vm.bind fun | .num n => env.mapOf n | _ => none) sz
    let ok := ps?.isSome
    let ps ← ps? <|> vm.map fun _ => []
    let (cp, fl) := ps.partition (·.1.isSome)
    let ls ← (cp.filterMap (·.1)).mapM (env.locate sw 1)
    let ds := env.dests dw (← cm.mapM (s.val env))
    guard (vs.length = ds.length)
    let us ← (ds.zip vs).mapM fun ((dw, ad), v, w) => do
      let ld ← cp.mapM fun p => do env.locate dw 1 (← ad p.2)
      let lf ← fl.mapM fun p => do env.locate dw 1 (← ad p.2)
      let sg ← mb.mapM fun m => do
        let a ← ad m
        let a ← if g then env.mapa a (route g (← env.rank a) (← env.rank m)) else pure a
        pure (Access.signal (← env.mbar dw a) (.mb 0 (-ps.length)) w)
      let rm := (lm.bind fun l => vm.map fun v => ⟨l, .read .weak (.feed (.map a ok)) v⟩).toList
      pure (rm ++ if ok then [⟨ls, .read .weak (.feed .src) v⟩, ⟨ld, .copy rm.length⟩] ++ sg.toList ++
        (if lf.isEmpty then [] else [⟨lf, .write .weak 0⟩]) else [])
    pure (⟨[us.map fun _ => .issue (if mb.isSome then .bulkMb else .bulkGroup)], us⟩, s.adv)
  | .tryCancel a mb all, (r, ws) => do
    let a ← s.val env a
    let mb ← s.val env mb
    let ds := env.dests (.sp .shared) (if all then some env.everyCta else none)
    guard (ws.length = ds.length)
    let us ← (ds.zip ws).mapM fun ((dw, ad), w) => do
      let la ← env.bytes dw 16 16 (← ad a)
      let lm ← env.mbar dw (← ad mb)
      pure [⟨la, .write .weak r⟩, .signal lm (.mb 0 (-16)) w]
    pure (⟨[us.map fun _ => .issue (.tryCancel r)], us⟩, s.adv)
  | .cpReduce dst src k o n, (v, us) => do
    let k := (← s.val env k) % 2 ^ 32
    guard (k % 16 = 0 ∧ 0 < n ∧ us.length = k / n)
    let ld ← env.bytes (.sp .global) 16 k (← s.val env dst)
    let ls ← env.bytes (.sp .shared) 16 k (← s.val env src)
    let es ← us.zipIdx.mapM fun (u, j) => do
      let a ← AtomUpd.of o [(v.part (8 * n) j).getD 0]
      pure ⟨(ld.drop (n * j)).take n, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom a n) none u⟩
    pure (⟨[[.issue .bulkGroup]], [⟨ls, .read .weak (.feed .src) v⟩ :: es]⟩, s.adv)
  | .cpAsync dst src k n, v => do
    let m := (← s.val env n) % 2 ^ 32
    guard (m ≤ k)
    let ld ← env.bytes (.sp .shared) k k (← s.val env dst)
    let src ← s.val env src
    let rd ← if m = 0 then pure [] else do
      let ls ← env.bytes (.sp .global) k m src
      pure [⟨ls, .read .weak (.feed .src) v⟩, ⟨ld.take m, .copy 0⟩]
    pure (⟨[[.issue .cpAsync]], [rd ++ (if m < k then [⟨ld.drop m, .write .weak 0⟩] else [])]⟩, s.adv)
  | .cpArrive inc mb, (v, w) => do
    let lm ← env.mbar (.sp .shared) (← s.val env mb)
    let own := if inc then [[.acc ⟨lm, .rmw .weak .mbInc none v⟩]] else []
    pure (⟨[.issue .cpArrive] :: own, [[.signal lm (if inc then .mb 0 (-1) else .mb 1 0) w]]⟩, s.adv)
  | .groupCommit b, () => pure (⟨[[.commitGroup b]], []⟩, s.adv)
  | .asyncWait d, () => pure (⟨[[.asyncWait d]], []⟩, s.adv)
  | .mma k d o a aT b i ms sc en, cs => do
    let x ← env.mmaOf s k d o a aT b i ms sc en
    let ss ← env.sides
    guard (x.ok ss.length ∧ cs.length = ss.length)
    let f ← x.arith env.arch
    let us ← ((List.range ss.length).zip cs).mapM fun (h, vs, ws) => do
      let rs ← env.mmaReads x ss h
      let ds ← env.mmaCells x (← ss[h]?).tm ss.length h
      let es := x.outs f vs ss.length h
      guard (vs.length = rs.length ∧ ws.length = es.length ∧ ∀ p ∈ es.zip ws, p.2 < 2 ^ 32 ∧ p.1.all (· == p.2))
      pure ((rs.zip vs).map (fun ((fp, op), v) => (⟨fp, .read .weak (.feed op) v⟩ : Access L Nat .unit)) ++
        if ds.isEmpty then [] else [⟨ds, .write .weak (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩])
    pure (⟨[us.map fun _ => .issue (.mma x.d (x.m, x.n) x.feeds)], us⟩, s.adv)
  | .tcCp sh d o sd, vs => do
    let a := tmemAt (← s.val env d) 0 o
    let dc ← Desc.of (← s.val env sd)
    let ss ← env.sides
    let ds := ss.flatMap fun c => sh.copies.map (c, ·)
    guard (vs.length = ds.length)
    let us ← (ds.zip vs).mapM fun ((c, q), v) => do
      let ls ← (sh.words.mapM fun (r, j) => do
        let (w, a) ← c.sh (env.window + dc.address false 4 r j); env.bytes w 4 4 a).map List.flatten
      let cs ← (← (sh.words.map fun (r, j) => tmemAt a (sh.lane q r) j).mapM (env.locate (.sp .tmem) 1)).mapM c.tm
      pure [(⟨ls, .read .weak (.feed .src) v⟩ : Access L Nat .unit), ⟨cs, .copy 0⟩]
    pure (⟨[us.map fun _ => .issue (.tcCp (if sh = .s4x256b then none else some a))], us⟩, s.adv)
  | .commit mb cm, ws => do
    let mb ← s.val env mb
    let ds := env.dests .cluster (← cm.mapM (s.val env))
    guard (ws.length = ds.length)
    let us ← (ds.zip ws).mapM fun ((dw, ad), w) => do
      pure [(.signal (← env.mbar dw (← ad mb)) (.mb 1 0) w : Access L Nat .unit)]
    pure (⟨[us.map fun _ => .issue .commit], us⟩, s.adv)
  | i@(.alloc a n), (mt, v, b, u, w, w', pv, blk) => do
    let n ← s.val env n
    let k ← nUnits n
    let la ← env.alloc
    let l := env.meet s.meets
    let ld ← env.bytes (.sp .shared) 4 4 (← s.val env a)
    let ss ← env.sides
    let hand (c : Cmp) (x : Nat) : List (List (Ev L)) := env.pair.toList.map fun p =>
      [.acc ⟨[p.hand], .read (.strong .relaxed .cluster) (.wait (.cmp c 8 false 0 false)) (.num x)⟩]
    let put (x : Nat) : List (List (Ev L)) := env.pair.toList.map fun p => [.acc ⟨[p.hand], .write (.strong .relaxed .cluster) x⟩]
    let mine : List (Ev L) := [.acc ⟨ld, .write .weak (unitCols * b)⟩]
    tcStep env s i n mt (fun _ => do
      if (env.pair.isSome && (env.rank env.window).any (· % 2 == 1)) then
        pure (hand .ne (b + 1) ++ [mine] ++ put 0 ++ [[.acc ⟨[l], .rmw .weak .rendezvousArrive none w⟩]])
      else
        let vs := [v, pv].take ss.length
        guard (vs.all (·.fits b k))
        let ls ← ss.mapM (·.tm la)
        let cs ← ss.mapM fun c => do (← env.span (unitCols * b) tmemLanes (unitCols * k)).mapM c.tm
        pure ((ls.zip vs).map (fun (l, x) => [.acc ⟨[l], .rmw .weak (.alloc b k) (some (.wait (.room k))) x⟩]) ++
          [[.acc ⟨cs.flatten, .rmw .weak (.alloc b k) none u⟩]] ++ hand .eq 0 ++ put (b + 1) ++ [mine] ++
          (if blk then hand .eq 0 else []) ++ [[.acc ⟨[l], .rmw .weak .rendezvousArrive none w⟩]]))
      [[.acc ⟨[l], .read .weak (.wait (.reached (env.peers + 1))) w'⟩]]
  | i@(.dealloc t n), (mt, v, u, w, blk) => do
    let t ← s.val env t
    let n ← s.val env n
    let k ← nUnits n
    let la ← env.alloc
    tcStep env s i (Nat.pair n t) mt (fun _ => do
      let cs ← env.span t tmemLanes (unitCols * k)
      pure [[.acc ⟨[la], .rmw .weak (.dealloc t k) none v⟩, .acc ⟨cs, .rmw .weak (.dealloc t k) none u⟩]])
      (env.peerWait la blk (.freed t k) w)
  | i@(.relinquish), (mt, v, w, blk) => do
    let la ← env.alloc
    tcStep env s i 0 mt (fun _ => some [[.acc ⟨[la], .rmw .weak .relinquish none v⟩]])
      (env.peerWait la blk .relinquished w)
  | i@(.tcLd sh pk ds t o h), (mt, cs) => do
    let a := tmemAt (← s.val env t) 0 o
    let ls ← env.tcCells sh pk ds.length a h
    guard (cs.length = ls.length ∧ ∀ c ∈ cs, Loaded 4 c.1 c.2)
    tcIssue env s i a mt .tcLd ((ls.zip cs).map fun (l, v, _) => ⟨[l], .read .weak (.feed .tmem) v⟩)
      ((ds.zip (tcPack pk (cs.map (·.2)))).foldl (fun t (d, n) => t.set d n) s)
  | i@(.tcSt sh pk t o h xs), mt => do
    let a := tmemAt (← s.val env t) 0 o
    let ls ← env.tcCells sh pk xs.length a h
    let xs ← xs.mapM (s.val env)
    tcIssue env s i a mt .tcSt ((ls.zip (xs.flatMap (tcUnpack pk))).map fun (l, x) => ⟨[l], .write .weak x⟩) s
  | i@(.tcWait b), mt => meetStep env s i 0 false mt [[.asyncWait (if b then .tcSt else .tcLd)]] (some s)
  | i@(.ldmatrix tr ds a), (mt, cs) => do
    guard (ds.length ∈ [1, 2, 4] ∧ cs.length = 2 * ds.length ∧ ∀ c ∈ cs, Loaded 2 c.1 c.2)
    let (rest, s') := match env.matrixCells tr ds.length mt.1 with
      | some ls =>
        ([(ls.zip cs).map fun (fp, v, _) => .acc ⟨fp, .read .weak .ret v⟩],
         some ((ds.zip (cs.toChunks 2)).foldl (fun t (d, vs) =>
           t.set d (vs.foldr (fun c hi => cat 16 hi c.2) 0)) s))
      | none => ([], none)
    meetStep env s i (← s.val env a) false mt rest s' (env.matrixOk ds.length mt.1)
  | i@(.stmatrix tr a xs), mt => do
    guard (xs.length ∈ [1, 2, 4])
    let ws := (← xs.mapM (s.val env)).flatMap fun w => [bits w 0 16, bits w 16 16]
    let (rest, s') := match env.matrixCells tr xs.length mt.1 with
      | some ls => ([(ls.zip ws).map fun (fp, v) => .acc ⟨fp, .write .weak v⟩], some s)
      | none => ([], none)
    meetStep env s i (← s.val env a) false mt rest s' (env.matrixOk xs.length mt.1)
  | .prefetchMap a, () => do
    let n ← s.val env a
    guard ((env.tmap n).isSome ∨ (env.bytes (.sp .global) 128 128 n).isSome)
    pure (⟨[], []⟩, s.adv)
  | .tmapReplace w a f v, (x, y) => do
    let l ← env.bytes w 128 128 (← s.val env a)
    let v ← s.val env v
    let old : Option Tmap := match x with | .num n => env.mapOf n | _ => none
    guard (y < 2 ^ (8 * l.length) ∧
      ∀ m ∈ old, env.mapOf y = some (m.set f v) ∨ ¬env.Reads (m.set f v))
    pure (⟨[[.acc ⟨l, .rmw .weak (.atom (.exch y) 128) none x⟩]], []⟩, s.adv)
  | i@(.cpFenceProxy dst src), (mt, v, n) => do
    let d ← s.val env dst
    let a ← s.val env src
    let (r, s') ← meetStep env s i (cat 64 d a) true mt [] (some s) (ArgOk (cat 64 d a) mt.1)
    let rd := [.acc ⟨← env.bytes (.sp .shared) 128 128 a, .read .weak .ret v⟩]
    let cp ← if env.leads then do
        guard (Loaded 128 v n)
        pure [[.acc ⟨← env.bytes (.sp .global) 128 128 d, .write .weak n⟩], [.fence (.tmapRelease (some d))]]
      else pure []
    pure (⟨rd :: cp ++ r.own, []⟩, s')
  | .tmapAcquire a, () => do
    let n ← s.val env a
    guard (env.bytes (.sp .global) 1 128 n).isSome
    pure (⟨[[.fence (.tmapAcquire n)]], []⟩, s.adv)
  | i@(.mmaSync m k a b acc sat ds as_ bs cs), (mt, ws) => do
    let x := Numerics.Key.sync a b acc m k sat env.arch
    let f ← x.check.toOption
    let w := acc.bits
    let r := max 32 a.bits
    guard (ds.length = m * w / (4 * max 32 w) ∧ as_.length = m * k * a.bits / (32 * r) ∧
      bs.length = k * a.bits / (4 * r) ∧ cs.length = m * w / (4 * max 32 w) ∧ ws.length = m / 4 ∧ ∀ v ∈ ws, v < 2 ^ w)
    let es := mmaSyncOuts env m x (f [] []) (← cs.mapM (s.val env)) mt.1
    guard (es.all fun es => (es.zip ws).all fun (e, v) => e.all (· == v))
    -- One or two results to a register on every measured path (S:34102–34310).
    let outs := (ws.toChunks (max 32 w / w)).map fun vs => vs.foldr (fun v hi => cat w hi v) 0
    meetStep env s i ((← (as_ ++ bs).mapM (s.val env)).foldr (fun x a => bits x 0 r + 2 ^ r * a) 0) false mt []
      (es.map fun _ => (ds.zip outs).foldl (fun t (d, v) => t.set d v) s)
  | i@.setmaxnreg, (mt, u) => do
    let l ← env.wg
    meetStep env s i 0 false mt [[.acc ⟨[l], .rmw .weak (.wg s.pc (env.tid % wgThreads) env.wgLanes) none u⟩]] (some s)
  | .exit, () => pure (⟨[[.exit]], []⟩, { s with pc := env.code.length })
  | .trap, () => none

/-- **The step** of line `(g, i)`: its instruction's step when its guard holds, and an empty step when the guard fails.
None after a meeting's checks failed, or where a register it reads has no value (D82). A lane whose guard fails joins
no rendezvous, so mates that disagree with it about the guard wait for it and hang, unless it reaches the line again
later at the same count and meets them there. PTX calls the behavior undefined at an `.aligned` instruction
(S:26734–26737, S:26939–26942, S:41563–41566); this is an open corner (D-WARP at `MeetOk`). A guard false for every
lane is fine. -/
def step (env : Env R L) (s : TState R) (g : Guard R) (i : Instr R) (c : Choice i) : Option (StepOut L × TState R) := do
  guard (s.fault = false)
  if ← g.eval env s then Instr.step env s i c else pure (⟨[], []⟩, s.adv)

/-- **The thread relation**: some choice for the instruction at the thread's pc gives record `r` and state `s'`. -/
def Valid (env : Env R L) (s : TState R) (r : StepOut L) (s' : TState R) : Prop :=
  match env.code[s.pc]? with
  | some (g, i) => ∃ c : Choice i, step env s g i c = some (r, s')
  | none => False

/-- Clear the fault for later effects (`Prog.Past`, D-UB). The bit records a meeting that `meetStep`
emitted without advancing the count. Count it so the next offer has its own instance (`Prog.Met`). -/
def TState.clearFault (s : TState R) : TState R := { s with meets := s.meets + s.fault.toNat, fault := false }

/-! ## Executions of a program

An execution of records has their events, each once (`Prog.Executes`). The records are the threads' runs,
with any effects issued past a failure included when judging whether the failure can be reached (`Prog.Undefined`).

Three things are judged of a program: whether an admitted execution reaches a state where no step is valid
(`Prog.Undefined`); whether runs stopped anywhere stall (`Prog.Hangs`); and whether it is safe (`Prog.Safe`): not
undefined, every run bounded, nothing going wrong in runs stopped anywhere (`Exec.Wrong`), no complete run faulty
(`Exec.Faulty`), and no hang. -/

/-- Consecutive steps in sequential instruction order (S:7219–7222), emitting the given records. -/
def RunBy (next : TState R → StepOut L → TState R → Prop) : TState R → List (StepOut L) → TState R → Prop
  | s, [], s' => s' = s
  | s, r :: rs, s'' => ∃ s', next s r s' ∧ RunBy next s' rs s''

/-- A run of the thread relation in program order (S:7219–7222), from its first state to its last. -/
def Run (env : Env R L) := RunBy (Valid env)

/-- An event of a program's execution, named by its position: a location's initial value (each byte's, S:6873–6876);
event `j` of stage `k` of record `i` of thread `t`; or event `j` of unit `u` of record `i` of thread `t`. -/
inductive Name (Th L : Type)
  | init (l : L)
  | own (t : Th) (i k j : Nat)
  | unit (t : Th) (i u j : Nat)
  deriving DecidableEq

/-- A program: each thread's environment and CTA, each CTA's cluster, each location's initial value, the layout (each
location's space and home CTA), and what a `try_cancel`'s response says. -/
structure Prog (Th Cta Clu L R : Type) where
  env : Th → Env R L
  cta : Th → Cta
  clu : Cta → Clu
  init : L → Val
  space : L → Space
  home : L → Cta
  /-- What a `try_cancel`'s response says: PTX's "16-byte opaque value" (S:30373–30376) as the front end lays it out
  (D75, `Front.clcAnswer`). `none` means no response of this launch; `some none`, the request failed; `some (some c)`,
  it cancelled cluster `c` (S:30342–30343). There is no default: a run past a request answered `none` is not scheduled
  (`Scheduled`), so every program states its launch's responses; a decoded program's are the front end's
  (`Front.clcAnswer`, `KLaunch.prog`). -/
  answer : Nat → Option (Option Clu)

variable {Th Cta Clu : Type} [Inhabited Cta]

/-- The identities of a program's executions: a record is a thread's and its position in the thread's run. -/
abbrev ids (Th Cta Clu L : Type) [Inhabited Cta] : Ids :=
  { Th, Rec := Th × Nat, Cta, Clu, Loc := L }


/-- Event `j` of stage `k` of record `i` of thread `t`, if the runs have it. -/
def ownAt (runs : Th → List (StepOut L)) (t : Th) (i k j : Nat) : Option (Ev L) :=
  ((runs t)[i]?).bind fun r => (r.own[k]?).bind (·[j]?)

namespace Prog

variable (P : Prog Th Cta Clu L R) (runs : Th → List (StepOut L))

/-- The event at a position of the runs, naming events by position; none past the runs. Unit `u`'s issuer is its
record's `u`th event of stage 0, since a step's record with unit work begins with one issue per unit
(`Proofs/Kit/StepFacts.lean`'s `Prog.Executes.issuer`). A copy's source is its unit's event at the position it names. -/
def evAt : Name Th L → Option (Event (ids Th Cta Clu L) (Name Th L))
  | .init l => some (.init l (P.init l))
  | .own t i k j => (ownAt runs t i k j).map (.own t (t, i) k)
  | .unit t i u j => ((runs t)[i]?).bind fun r => ((r.unit[u]?).bind (·[j]?)).map fun b =>
    .unit (.own t i 0 u) ⟨b.fp, b.op.mapR (.unit t i u)⟩

/-- An execution of the given records has their events, each once (`name`), the records in each thread's
order and the program's layout. Its reads-from and coherence are its own (S:7210–7222). -/
def Executes {E : Type} (G : Exec (ids Th Cta Clu L) E) : Prop :=
  ∃ name : E → Name Th L, Function.Injective name ∧ (∀ n, (P.evAt runs n).isSome → ∃ e, name e = n) ∧
    (∀ e, P.evAt runs (name e) = some ((G.ev e).mapE name)) ∧ (G.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2) ∧
    G.cta = P.cta ∧ G.clu = P.clu ∧ G.space = P.space ∧ G.home = P.home ∧ G.answer = P.answer

/-- Record `i` of thread `t` cancelled the launch of cluster `c` (S:30336–30344): one of its issues is a `try_cancel`'s
whose response says so (`AsyncOp.tryCancel`, `answer`). -/
def Cancels (t : Th) (i : Nat) (c : Clu) : Prop :=
  ∃ r j, ownAt runs t i 0 j = some (.issue (.tryCancel r)) ∧ P.answer r = some (some c)

/-- **The scheduler**, read off the runs. Each response is one the launch can give (`answer`). A cancelled cluster "has
not started running yet" (S:30336–30337), so its threads have no record. And "no other successful response from other
clusterlaunchcontrol.try_cancel operations from the same grid will contain that id" (S:30342–30344), so no other record
cancels it. Which cluster a request cancels, and whether it fails, PTX leaves open, and so does this definition. -/
def Scheduled : Prop :=
  (∀ t i j r, ownAt runs t i 0 j = some (.issue (.tryCancel r)) → (P.answer r).isSome) ∧
  ∀ t i c, P.Cancels runs t i c →
    (∀ t' i', P.Cancels runs t' i' c → t' = t ∧ i' = i) ∧ ∀ t', P.clu (P.cta t') = c → runs t' = []

/-- **The grid ran** (S:1707–1710: a kernel "is executed as a batch of threads organized as a grid of clusters"):
each thread's run is a run of its thread relation from the initial state that has exited, unless a request cancelled
its cluster's launch (S:30336–30337), the one way a cluster of the grid does not run. -/
def Complete : Prop :=
  ∀ t, ∃ s, Run (P.env t) (P.env t).start (runs t) s ∧ (Exited (P.env t) s ∨ ∃ t' i, P.Cancels runs t' i (P.clu (P.cta t)))

/-- **The warp instances**, read off the runs: every meeting reads the instance its location names. Lane `q` offers `o`
there exactly when a thread of lane `q` has a meeting there offering `o`. In a prefix of the runs, a lane not there yet
offers nothing, but a wait that returned has counted every participant's arrival (`Step.syncEvs`). -/
def Met : Prop :=
  ∀ t i k j l x ins, ownAt runs t i k j = some (.meet l x ins) → ∀ (q : Fin 32) o, ins q = some o ↔
    ∃ t' i' k' j' y, ownAt runs t' i' k' j' = some (.meet l o y) ∧ (P.env t').lane = q

/-- **Runs of the threads** from their initial states, stopped anywhere. The meetings read the instances
of these runs (`Met`) and no thread of a cancelled cluster runs (`Scheduled`, S:30336–30337). `Hangs` and the bounds and
faults in `Safe` use these runs. `Undefined` checks `Met` and `Scheduled` on all issued records. -/
def Runs : Prop := (∀ t, ∃ s, Run (P.env t) (P.env t).start (runs t) s) ∧ P.Met runs ∧ P.Scheduled runs

/-- No valid step before exit, for example at a misaligned access (S:5611–5614) or an unset register (D82). -/
def NoStep (env : Env R L) (s : TState R) : Prop :=
  ¬Exited env s ∧ ∀ r y, ¬Valid env s r y

/-- A run leaves a thread where no step is valid, as at a `trap` (S:46393–46405). -/
def Stuck : Prop :=
  ∃ t s, Run (P.env t) (P.env t).start (runs t) s ∧ NoStep (P.env t) s

/-- **Effects past an undefined instruction**, solely for determining whether execution can reach it.
Nothing follows a `trap` the thread executes, its guard holding: PTX aborts execution there (S:46393–46405). A trap
whose guard register was never written is a failure like any other (D82). Past any other failure, count any recorded
meeting when clearing its fault (`TState.clearFault`), fall through or take a successor of the same line, and let a
register a valid step of the line can change hold any value. All other state is preserved.

Departure from PTX (choice, both): D-UB. When judging whether a thread reaches a failure, include
effects issued past it, though none past a trap it executes. Crossing a state with no valid step (`NoStep`)
adds no event; a meeting recorded before its checks fail keeps its record, and another line of the same PTX
instruction its own. This can count dependent effects (D-NTA), such as a store guarded by a value a cycle of failures
supplies. A fault requiring the failed line's own access can still be missed. PTX: S:5611–5614, S:7474–7477,
S:7506–7533, S:46393–46405. Basis: the B300 issued the independent store before the load's first use and
faulted in all 50 runs of mlc-ai/tx-verify#9 arm 2
(`litmus/memory/lb-relaxed-gpu-load-feeds-misaligned-shared-store-two-ctas`); a thread that failed an assert never ran
its next instruction on the B300, H200 or A100 (T1135, `hardware/index/collectives-exit.md`). -/
def Past (env : Env R L) (s u : TState R) : Prop :=
  let possible (p : TState R → TState R → Prop) := ∃ a : TState R, ∃ r b, a.pc = s.pc ∧ Valid env a r b ∧ p a b
  u = { s.clearFault with pc := u.pc, regs := u.regs } ∧
    (u.pc = s.adv.pc ∨ possible fun _ b => u.pc = b.pc) ∧
    (∀ d, u.regs d = s.regs d ∨ possible fun a b => a.regs d ≠ b.regs d) ∧
    ∀ g, env.code[s.pc]? = some (g, .trap) → g.eval env s ≠ some true

/-- Later effects (D-UB, S:7506–7533) stop anywhere. A no-step adds no event. A meeting that reached it remains. -/
def Later (env : Env R L) (s : TState R) (rs : List (StepOut L)) : Prop :=
  ∃ z, RunBy (fun a r b => Valid env a r b ∨ NoStep env a ∧ r = ⟨[], []⟩ ∧ Past env a b) s rs z

/-- **The launch's participants**, the front end's premise (`Env.ctaSize`, `Env.cluSize`, `Env.wgLanes`). Each thread's
`ctaSize` is 32 for each warp of its CTA that holds a program thread; its `cluSize` is the number of program threads in
its cluster; and its `wgLanes` holds the program threads of its warpgroup by index modulo `wgThreads`. Its warpgroup is
its CTA's `⌊tid / wgThreads⌋`th, `tid` being its index in its CTA (`Env.tid`). So its `lanes` are the lanes of the
program's threads in its warp, a warp's threads being numbered in sequence (S:1656–1658). A litmus program's threads
are the ones it lists. A pair consists of two different CTAs (S:41076–41095), each with its own allocator
(S:38618–38619). A judgment of a program built by hand assumes this premise where it reads the widths or
takes the two allocator updates together (`Exec.HangAt`). -/
def Launch [Fintype Th] [DecidableEq Cta] [DecidableEq Clu] : Prop :=
  ∀ t, (P.env t).ctaSize = 32 * ((Finset.univ.filter fun t' => P.cta t' = P.cta t).image fun t' => (P.env t').tid / 32).card ∧
    (P.env t).cluSize = (Finset.univ.filter fun t' => P.clu (P.cta t') = P.clu (P.cta t)).card ∧
    ((P.env t).pair.elim True fun p => (P.env t).alloc.elim True fun a => p.peer a ≠ some a) ∧
    ∀ k : Fin wgThreads, (P.env t).wgLanes.testBit k.val ↔
      ∃ t', P.cta t' = P.cta t ∧ (P.env t').tid / wgThreads = (P.env t).tid / wgThreads ∧ (P.env t').tid % wgThreads = k.val

/-- **The program is undefined** when an admitted execution reaches a thread with no valid step.
Each thread runs up to its first failure or stops earlier. Only at a failure may it have issued
later effects (`Later`, D-UB, S:7506–7533). Meetings, scheduling and memory see all issued records. -/
def Undefined : Prop :=
  ∃ runs, P.Stuck runs ∧ ∃ issued,
    (∀ t, ∃ s tail, Run (P.env t) (P.env t).start (runs t) s ∧ issued t = runs t ++ tail ∧
      (tail = [] ∨ NoStep (P.env t) s ∧ Later (P.env t) s tail)) ∧
    P.Met issued ∧ P.Scheduled issued ∧
      ∃ (E : Type) (G : Exec (ids Th Cta Clu L) E), P.Executes issued G ∧ G.Admitted

/-- **The program hangs**: runs of its threads (`Runs`) have an execution that stops for good at the done events `D`
(`Exec.HangAt`, which admits the done events; the execution itself need not be admitted), and every thread whose events
are all done has exited or had its cluster cancelled by a done request. So a thread that merely stopped early, or never
started, is not where a run stops for good; nor is a thread of a cluster that a request not yet made would cancel,
since a cluster not cancelled starts (D-FAIR; S:30336–30337 cancels only "a cluster that has not started running
yet"). A thread waiting forever is where a run stops, whatever follows its wait (a `trap`, or a step never valid). A
thread looping forever without waiting is not (`Exec.HangAt`, D-FAIR): `Hangs` states no livelock, which `Safe`'s
bound excludes. -/
def Hangs : Prop :=
  ∃ runs, (P.Met runs ∧ P.Scheduled runs) ∧ ∃ (E : Type) (G : Exec (ids Th Cta Clu L) E) (D : E → Prop),
    P.Executes runs G ∧ G.HangAt D ∧
    ∀ t, ∃ s, Run (P.env t) (P.env t).start (runs t) s ∧ ((∀ e, G.thOf e = some t → D e) → Exited (P.env t) s ∨
      ∃ e t' q r, D e ∧ G.ev e = .own t' q 0 (.issue (.tryCancel r)) ∧ P.answer r = some (some (P.clu (P.cta t))))

/-- **A safe program**, under D-FAIR (`Exec.HangAt`). Nothing is undefined (`Undefined`). Some `n` bounds every admitted
execution of runs of the threads (`Runs`): each thread has made at most `n` steps, nothing has gone wrong
(`Exec.Wrong`), and, where the runs are complete, nothing is faulty (`Exec.Faulty`). The faults judged only on complete
runs are a remote access outside its CTA's lifetime and an object held at the end, since a run stopped early would show
them even where its later steps would avoid them. And the program does not hang (`Hangs`). Everything else reads runs
stopped anywhere, so a fault or hang that no complete run reaches is seen, such as one past a wait that never answers,
at a line no run passes. The bound makes a fair run end or wait. A loop that never waits and never ends, including a
loop polling another thread that the front end does not recognize as a wait (`Front/Loop.lean`), has admitted runs of
every length (a prefix of a run is one), so its program is never safe, though `Hangs` states no livelock. That a
complete run exists (`Realizable`), what it outputs, and that the program's widths are its threads' (`Launch`, which
every kernel launch meets: `Proofs/Kit/Launch.lean`) are stated beside this definition, not in it. -/
def Safe : Prop :=
  ¬P.Undefined ∧
    (∃ n, ∀ runs, P.Runs runs →
      ∀ (E : Type) (G : Exec (ids Th Cta Clu L) E), P.Executes runs G → G.Admitted →
        (∀ t, (runs t).length ≤ n) ∧ ¬G.Wrong ∧ (P.Complete runs → ¬G.Faulty)) ∧
    ¬P.Hangs

end Prog

/-- **A complete run exists**: complete runs of the threads (`Prog.Complete`, `Prog.Runs`) with an admitted execution.
Beside `Prog.Safe`, which every execution meets, it keeps a claim about executions from holding of none. -/
def Realizable (P : Prog Th Cta Clu L R) : Prop :=
  ∃ runs, P.Complete runs ∧ P.Runs runs ∧
    ∃ (E : Type) (G : Exec (ids Th Cta Clu L) E), P.Executes runs G ∧ G.Admitted

end Lachesis
