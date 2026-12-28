import Model.Model
import Model.Numerics
import Model.Approx

/-!
# The thread step

This module defines one thread's step at one instruction.

`step env s told pick g i` executes the line `(g, i)` at the thread's pc in state `s`, on what it is told (`Told`) and
what it picks (`Pick`), and gives the record it emits and the state it leaves, or none. `Instr.step` has one arm per
instruction (`Syntax.lean`'s `Instr`). A record (`StepOut`) holds the thread's own events, stage by stage, and the
work of each unit its issues start. Each read carries the value it read, so a record is all the thread exchanges with
the rest of the execution. `Valid env s r s'` holds when something told and picked gives `(r, s')`, and `Next env s r
s'`, over which what a thread issues is stated (`Prog.Issued`), also when the line fails (`Fails`). Neither holds of a
thread that has exited, since no instruction is at its pc.

Warp-synchronous instructions are rendezvous: each lane meets the other lanes of its warp at an instance, arrives at
the instance's word, and waits until the word counts every participant the launch gives (`syncEvs`, `meetStep`).
Completion is the memory model's own, so the model has no separate rendezvous relation. An exited thread never
arrives, so a rendezvous that needs it hangs (D-EX).
-/

namespace Lachesis

set_option linter.unusedSectionVars false

/-- An `mbarrier.init` count in its range (S:29127–29130). -/
def mbCount (n : Nat) : Option MbCount := if h : 0 < n ∧ n < 2 ^ 20 then some ⟨n, h⟩ else none

/-- The state that an `mbarrier.arrive` returns on reading `v`. Bit 63 is the parity of the phase it captured, the phase
before its arrive-on (S:29480–29484); the other bits are `n`, the step's pick.

A wait on a state tests the phase of that parity (`Phase.odd`), as a parity wait does (D-FP, at `Cond.eval`). PTX leaves
the contents to the implementation (S:29482–29483). Tests: `litmus/mbarrier/token-high-word-one-pending`. -/
def Phase.state (v : Val) (n : Nat) : Nat := n % 2 ^ 63 + 2 ^ 63 * (v.phase % 2)

/-! ## Values a step takes -/

/-- The register value that a read of `k` bytes gives: the low `k` bytes of the number read (a read of leftover contents
returns a number, `Exec.Returns`). It is `n`, the line's pick, for an object's state, whose load is undefined
(`Exec.Invalid`), and for the checker's `.leftover` (some number, `Check.onLeftover`). -/
def Val.loaded (k : Nat) : Val → Nat → Nat
  | .num m, _ => m % 2 ^ (8 * k)
  | _, n => n

/-! ## `tcgen05.mma`'s operands

This section states an MMA's descriptors and geometry; its arithmetic is in `Model/Numerics.lean` (D15, D37). -/

/-- The width in bits of the kind's widest element on the paths read (`Numerics.paths`, D15), the one that sets K
(`MmaKind.k`, S:38766–38788 for `.ws.kind::f16`); `MmaKind.width` is each operand's. -/
def MmaKind.bits : MmaKind → Nat | .f16 | .wsF16 => 16 | .tf32 => 32 | .mxf4 | .mxf4nvf4 => 4 | _ => 8

/-- K counts the elements of each 256-bit row of A and column of B
(S:38714–38720, S:38744–38752, S:38766–38788, S:38886–38927, S:38934–38948). -/
def MmaKind.k (m : MmaKind) : Nat := 256 / m.bits

/-- The bytes occupied by an element for `Desc.address` (S:39490–39644). The 4-bit elements of `.kind::mxf4` and
`.kind::mxf4nvf4` share a byte, the first in the low half. The order changes no element of D since both operands pair
alike and `Numerics.dot` sums each group of 16 exactly (T1570). -/
def MmaKind.bytes (m : MmaKind) : Nat := (m.bits + 7) / 8

/-- The element type that an instruction descriptor's code names under the kind: under `kind::f16`, 0 is f16 and 1 is
bf16 (only the latter read under `.ws`, S:38786–38788), under `kind::tf32` 2 is tf32, under `kind::f8f6f4` 0 is E4M3 and 1 is E5M2, under `kind::i8` 0 is `.u8` and 1 is
`.s8`, under `kind::mxf8f6f4` 0 is E4M3 and 5 is E2M1 (Table 51, S:40017, S:40106–40122; Table 52, S:40286–40312), and
under `kind::mxf4` and `kind::mxf4nvf4` 1 is E2M1 (Table 53, S:40460–40472). The other types of the two f8 kinds name no
format here, unmeasured but for `kind::f8f6f4`'s 6- and 4-bit ones, read packed (T1576). Which combinations have
arithmetic is `Numerics.paths` (D15). -/
def MmaKind.elt : MmaKind → Nat → Option Numerics.Elt
  | .f16, 0 => some Float.f16
  | .f16, 1 | .wsF16, 1 => some Float.bf16
  | .tf32, 2 => some Float.tf32
  | .f8f6f4, 0 | .mxf8f6f4, 0 => some Float.e4m3
  | .f8f6f4, 1 => some Float.e5m2
  | .mxf8f6f4, 5 => some Float.e2m1
  | .mxf4, 1 | .mxf4nvf4, 1 => some Float.e2m1
  | .i8, 0 => some (.int false 8)
  | .i8, 1 => some (.int true 8)
  | _, _ => none

/-- The width in bits of the elements a type code names under the kind, `MmaKind.bits` or the narrower E2M1's under
`kind::mxf8f6f4`. -/
def MmaKind.width (m : MmaKind) (code : Nat) : Nat := ((m.elt code).map (·.bits)).getD m.bits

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

Departure from PTX (stricter): D229. A `tcgen05` instruction has no step in a valid form the model does not read, so its
program is undefined there. Such are three forms of this descriptor, a `tcgen05.mma`'s or a `tcgen05.cp`'s: an absolute
leading address (bit 52), `lut::b`'s offset (bit 53), and 128-byte swizzling with 32-byte atoms (code 1). So are an
instruction descriptor that is sparse, negates, selects K = 64 or sets the maximum shift (`IDesc.of`, `IDesc.scaled`),
and layouts outside `Mma.ok`, including `.ws` outside the measured part of Layout E (S:38766–38788, S:42865–42877).
PTX: S:39932–39946, S:39960, S:40052–40056, S:40124–40144,
S:40191–40225, S:42385, S:42719–42830, S:42996–43008. Basis: simplicity; no production kernel studied uses one but
FlashInfer's NVFP4 GEMM, on a launch whose flags negate (`IDesc.of`). `Desc.address` places only the relative offset and
the other four swizzling modes. The absolute mode is `sm_103a`'s (S:40008), and `lut::b` belongs to `.decompress::lut::b`
(S:39972, S:44079–44095), which the front end does not decode. -/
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

An instruction descriptor that is sparse (bit 2), negates A or B (bits 13, 14), selects `.kind::f8f6f4`'s K = 64 (bit
29, S:38917–38927, S:40210–40211) or sets the maximum shift that `.ws` reads (bits 30–31) gives none, so its
`tcgen05.mma` has no step (D229, at `Desc.of`); so does a block-scaled one that is sparse or negates (`IDesc.scaled`; S:40052–40056,
S:40124–40144, S:40191–40225, S:40252–40318, S:40425–40496). `Numerics.dot` has no negation, and the records measure no
K = 64 path. `.sp` is refused by name (`Front.tc`). No production kernel studied sets these bits in `idesc`
but FlashInfer's NVFP4 GEMM, which sets bits 13 and 14 from two flags of its first parameter
(`fi-mm-fp4-cutedsl.ptx:48–53`, `:689–691`); a launch with them clear has steps. -/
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
`.kind::mxf8f6f4` bit 24 is reserved too, and a set one gives a type code naming no format (`MmaKind.scale`). A sparse one
(bit 2) or one that negates (bits 13 and 14) has none either (`IDesc.of`). -/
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

/-- The accumulator whose accesses can pipeline (S:41177–41181, S:42865–42891). -/
def issue (x : Mma) : AsyncOp := .mma x.d (x.m, x.n) (x.kind == .wsF16)

/-- Layouts B and E split each row between the two halves of the lanes (S:42966–42973, S:43009–43019,
T1544 and `hardware/b300-2026-12-26/weight-stationary`, B300). -/
def splitD (x : Mma) (k : Nat) : Bool := k == 2 && x.m == 128 || x.kind == .wsF16

/-- The forms read beyond those of the descriptors (`Desc.of`, `IDesc.of`). Outside them the MMA has no step, so the
program is undefined there. `k` is the number of CTAs given by `Env.sides`, one or two. For `.ws` only dense BF16 into f32
(`MmaKind.elt`, `arith`) in one CTA, M = 64, N = 128 or 256, K-major A, no lane mask, A and D at lane zero
(S:38766–38788, S:42865–42877, S:44723–44731, D229). Layout E uses all lanes, N/2 columns (`splitD`).

Otherwise only an unscaled A in shared memory can be MN-major. On one CTA:

* A in Tensor Memory K-major, at D's lane alignment, for `.kind::f16` at M = 128 or `.kind::tf32` at either M.
* M of 64 or 128.
* N up to 256 in steps of 8, or of 16 for an MN-major 8-bit B or a `.kind::i8` N above 32 (Table 48, S:38700–39092;
  Table 63, S:42596–42609).
* A `.kind::tf32` A and B K-major: PTX transposes them "only with 128B swizzling mode with 32B swizzle-atomicity"
  (Table 62, S:42588–42590), a descriptor `Desc.of` does not read.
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
A K-major or a shared MN-major A for unscaled `.kind::f16` at M = 128, an A in Tensor Memory only at M = 256, and D at lane 0
with its columns there (`dAt`). Each placement is a reading: PTX gives the paired layouts by figure only, choosing among
them by M, the CTA group and A's sparsity, not by kind (S:42833–42990). The B300 settled them for `.kind::f16`: in 12
modes, an odd issuer and an N-major B included, every cell lay where `dAt` and `Env.mmaReads` place it (T1544). It
placed `.kind::f8f6f4`'s so too, its elements one byte where `.kind::f16`'s are two, and computed the one-CTA path's
function in every cell (T1571), and the block-scaled kinds' at M = 256 (T1570). A shared MN-major A
(S:38734–38752, S:42516–42534, S:42588–42592, S:43050–43056) lies so too: every cell agreed for both B orientations, all N,
both issuers, FP16 and BF16, at M = 128 and 256 (`hardware/b300-2026-12-27/paired-transposed-a/`). It is read here only for
`.kind::f16` at M = 128, the form FlashAttention's backward pass issues. A paired block-scaled MMA of M = 128 still has no step.

Outside `.ws`, `Env.mmaReads` reads A in Tensor Memory at the lanes of D's rows (S:42385, S:42879–42903,
S:42949–42952). The B300 read a `.kind::tf32` A there, one element a cell, at M = 128 and at M = 64, N = 32,
lane 0 (T1620). At M = 64 it used Layout F at N = 24 and 32, lanes 0 and 16
(`hardware/b300-2026-12-27/tf32-64-rows/`). The remaining widths of S:38818–38836 are a reading. -/
def ok (x : Mma) (k : Nat := 1) : Bool :=
  let step := 8 * k * (if x.kind.bits == 8 && x.transB || x.kind == .i8 && (k == 2 || 32 < x.n) then 2 else 1)
  let unscaledShared := !x.aTmem && x.scales.isNone
  (!x.aTmem || tmemLane x.a == tmemLane x.d && tmemCol x.a + 8 ≤ tmemCols) &&
  (if x.kind == .wsF16 then
    k == 1 && x.m == 64 && (x.n == 128 || x.n == 256) && !x.transA && tmemLane x.d == 0 && x.masks.isEmpty
   else
    (!x.aTmem || x.kind == .f16 || x.kind == .tf32) &&
    (x.m == 64 * k && (unscaledShared || k == 1 && x.kind == .tf32) || x.m == 128 * k) &&
    (!x.transA || unscaledShared && (k == 1 || x.kind == .f16 && x.m == 128)) &&
    (x.kind != .tf32 || !x.transA && !x.transB) &&
    step ≤ x.n && x.n ≤ 256 && x.n % step == 0 &&
    (tmemLane x.d == 0 || x.m == 64 && tmemLane x.d == 16)) &&
  tmemCol x.d + (if x.splitD k then x.n / 2 else x.n) ≤ tmemCols &&
  (match x.kind.block, x.scales with
    | none, none => x.masks.isEmpty || x.masks.length == 4 * k
    | some b, some s => !x.transB && x.masks.isEmpty && tmemLane s.a == 0 &&
        tmemLane s.b == 0 && tmemCol s.a + 4 ≤ tmemCols && tmemCol s.b + (x.n + 31) / 32 ≤ tmemCols &&
        s.idA % (x.kind.k / b) == 0 && s.idB % (x.kind.k / b) == 0
    | _, _ => false)

/-- How many lanes past D's address an unsplit row `r` lies (S:42996–43008, S:43022–43032): `32·(r/16) + r mod 16` for an M = 64 D, and `r`
for an M = 128 D. -/
def dRow (x : Mma) (r : Nat) : Nat := if x.m == 64 then 32 * (r / 16) + r % 16 else r

/-- The lane and column, past D's address, of a CTA's local row `r` and column `n`, for an MMA spanning `k` CTAs. On one
CTA outside `.ws` it is `(dRow r, n)`, and likewise for each CTA's half of a paired M = 256 D (Layout A, S:42958–42965: CTA `c`'s
lane `L` holds D's row `128·c + L`). A paired M = 128 D (Layout B, S:42966–42973) holds its CTA's 64 rows of N columns
at lane `r + 64·h` and column `n mod N/2`, where `h = n / (N/2)`; the B300 placed every cell so (T1544's modes 3, 9
and 10). Layout E (`.ws`, S:43009–43019) has the same placement on one CTA. On the B300, `layout.cu` (record at `splitD`)
placed all 8,192 QK and 16,384 PV cells so in three runs. For QK the two halves had distinct A rows. Each used
the row at its D lane in Tensor Memory. PV used the same shared row for both halves (S:44779–44784). -/
def dAt (x : Mma) (r n : Nat) (k : Nat := 1) : Nat × Nat :=
  if x.splitD k then (r + 64 * (n / (x.n / 2)), n % (x.n / 2)) else (x.dRow r, n)

/-- A's row in the packed read (`Env.mmaReads`). Only a split D with A in Tensor Memory
has a separate row for each half (S:44779–44784, S:43009–43019, `dAt`). -/
def aRow (x : Mma) (r n k : Nat) : Nat := if x.aTmem && x.splitD k then (x.dAt r n k).1 else r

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
  ({ instr := .tc, a, b, d, k := x.kind.k, arch, scale, sat := x.sat } : Numerics.Key).check.toOption

/-- The elements of D that the `h`-th CTA's unit writes, in the order of `cells`, from the values of `Env.mmaReads`'
reads: A, then the `k` CTAs' B reads in order, then C when accumulating, then a block-scaled MMA's scale_A and scale_B.
Each value is packed little-endian, `MmaKind.width` bits an element and 32 a cell. Each element of D is `f` (`arith`'s)
of the row's and the column's scale factors, A's row (the D lane for Layout E in Tensor Memory, `dAt`),
B's column and C's element (+0 without accumulation, S:44750–44757). Column `n` of
B is column `n mod (N/k)` of CTA `n / (N/k)`'s read (`Mma.ok` makes N a positive multiple of k; S:42387, T1544). Row
`r`'s scale factors are its scale_A cell's bytes from the instruction descriptor's `idA` on, one per block of K (Table
68, S:43229–43332), and column `n`'s those of its scale_B cell in the row's sub-partition `r / 32` from `idB` on
(T1570). An element is none (any 32-bit word) where a nonfinite value enters (D37) or a value used is no number (an object's
state or the checker's leftover contents). -/
def outs (x : Mma) (f : List Nat → List Nat → (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat)
    (vs : List Val) (k : Nat := 1) (h : Nat := 0) : List (Option Nat) :=
  let u := x.kind.width x.atype
  let w := x.kind.width x.btype
  let ks := List.range x.kind.k
  let cols := x.n / k
  let sf (j i : Nat) (id : Scales → Nat) : List Nat := match x.scales, vs[1 + k + x.accumulate.toNat + j]? with
    | some s, some v => ((v.part 32 i).map fun c =>
        (List.range (x.kind.k / x.kind.block.getD 1)).map fun q => bits c (8 * (id s + q)) 8).getD []
    | _, _ => []
  (x.cells k h).zipIdx.map fun ((r, n), i) => do
    let a ← (← vs[0]?).part (x.kind.k * u) (x.aRow r n k)
    let b ← (← vs[1 + n / cols]?).part (x.kind.k * w) (n % cols)
    let c ← if x.accumulate then (← vs[1 + k]?).part 32 i else some 0
    f (sf 0 r (·.idA)) (sf 1 (r / 32 * x.n + n) (·.idB)) ⟨ks.map fun k => bits a (u * k) u, Numerics.operand_length⟩
      ⟨ks.map fun k => bits b (w * k) w, Numerics.operand_length⟩ c

end Mma

/-- The Tensor Memory cells of `m` lanes by `c` columns from address `a` (`tmemAt`), lane by lane; none where one is no
location (`Env.locate`). An allocation of `k` units grants, and a deallocation frees, every lane's `32·k` columns
("When a column is allocated, all 128 lanes of the column are allocated", S:38655–38656; 128 lanes, S:38618–38619). -/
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

/-- The CTA's place among those its operations span (`Env.sides`): 1 for a pair's odd CTA (S:40984–40990), else 0. -/
def Env.side (env : Env R L) : Nat := if env.pair.isSome then (env.rank env.window).getD 0 % 2 else 0

/-- **The CTAs the kernel's `tcgen05` operations span** (its one `.cta_group`, S:41557), in order: the thread's own CTA
alone, or its pair, the even CTA first (S:40984–40990, `Env.pair`), whichever CTA issues. On the B300 an odd issuer's
MMA placed every cell as an even issuer's did (T1544's mode 6). None where the thread has no rank. -/
def Env.sides (env : Env R L) : Option (List (Side L)) :=
  match env.pair with
  | none => some [.own]
  | some p => do
    let r ← env.rank env.window
    pure ([0, 1].map fun h => ⟨fun a => (env.mapa a (route true r h)).map (.cluster, ·), if h == env.side then some else p.peer⟩)

/-- The cells of D that the unit of the `h`-th of the `k` CTAs an MMA spans writes, in the CTA whose cells `tm` names:
one 32-bit Tensor Memory cell per element of `Mma.cells` (S:38627–38641), placed by `Mma.dAt`. None where one is no
cell. -/
def Env.mmaCells (env : Env R L) (x : Mma) (tm : L → Option L := some) (k : Nat := 1) (h : Nat := 0) :
    Option (List L) :=
  (x.cells k h).mapM fun (r, n) => do tm (← env.locate (.sp .tmem) 1 (tmemAt x.d (x.dAt r n k).1 (x.dAt r n k).2))

/-- An MMA's reads by the unit of the `h`-th CTA it spans (`Env.sides`), in order, each with its footprint and operand.

* A: that CTA's `M/k` rows, each K elements in 256 bits. In Tensor Memory, 8 cells at each row's D lane
  (`Mma.dRow`, only 16 lanes per warp in Layout F, T1620), or all 128 lanes for split rows (both halves
  of Layout E, S:42865–42891, S:38618–38641, `.tmem`); otherwise the row's bytes, through its descriptor (S:39864–39968), in that CTA's shared
  memory (`.src`). Elements narrower than `MmaKind.bits` lie packed from the start of each 16 bytes, and the rest is
  padding (S:42783–42807), which the unit does not read: E2M1 under `kind::mxf8f6f4` in the first 8, as the B300 read
  them, random padding changing no cell (T1760).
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
  let sh (c : Side L) (d : Nat) (tr : Bool) (m code : Nat) := (Desc.of d).bind fun dc => ((List.range m).flatMap fun r =>
    ((List.range (x.kind.k * x.kind.bits / 8 / e)).filter fun k =>
        k * e % 16 * x.kind.bits < 16 * x.kind.width code).flatMap fun k => (List.range e).map fun j =>
      env.window + dc.address tr e r k + j).mapM fun a => do let (w, a) ← c.sh a; env.locate w 1 a
  let tm (ts : List Nat) := do (← ts.mapM (env.locate (.sp .tmem) 1)).mapM c.tm
  let as ← if x.aTmem then
      let lanes := if x.splitD ss.length then List.range tmemLanes else (List.range (x.m / ss.length)).map x.dRow
      (tm (lanes.flatMap fun r => (List.range 8).map (tmemAt x.a r))).map (·, .tmem)
    else (sh c x.a x.transA (x.m / ss.length) x.atype).map (·, .src)
  let bs ← ss.mapM fun c => (sh c x.b x.transB (x.n / ss.length) x.btype).map (·, .src)
  let cs ← if x.accumulate then (env.mmaCells x c.tm ss.length h).map fun ds => if ds.isEmpty then [] else [(ds, .acc)]
    else pure []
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

/-- The record of a line that fails: what it issued, then `Ev.fail`. -/
def StepOut.fail {L : Type} (r : StepOut L) : StepOut L := { r with own := r.own ++ [[.fail]] }

/-- **What a line is told**: the value each of its own reads and each read of its units returns (each read has its own
number, but a map's, which every unit of a copy reads as one value), and its warp's instance. A line cannot refuse what it is told: where it can do nothing with it, it
fails (`Fails`). Whether a read may return the value is the memory model's to say (`Exec.Admitted`). -/
structure Told where
  own : Nat → Val
  unit : Nat → Nat → Val
  ins : Offers

/-- **What a line picks**: the numbers the text leaves open, and an approximate result with PTX's bound proved of it. A
pick may be impossible, and the line has then no step on it. A spin's first pick is no open
number but a witness: a value on which its loop goes round again (`Cond.loop`). -/
structure Pick where
  num : Nat → Nat
  approx : (g : Float.Fn) → (ftz : Bool) → (xs : List Nat) → Option { n // Float.Holds g ftz xs n }

variable {R L : Type} [DecidableEq R]

/-- Some bits of a map's size, 1024 (S:23378–23379), that the launch reads as map `m` (`Env.mapOf`). -/
def Env.Reads (env : Env R L) (m : Tmap) : Prop := ∃ y < 2 ^ 1024, env.mapOf y = some m

instance (env : Env R L) (m : Tmap) : Decidable (env.Reads m) := by unfold Env.Reads; infer_instance

/-! ## The step

`Syntax.lean`'s `Instr` states each instruction and cites its text; an arm of `Instr.step` is its record and its next
state. An atomic update's operands are cut to the instruction type's `k` bytes: a constant is converted at its use
(S:2410–2412), and a wider register is ill-formed there (ptxas 13.3 reports "Arguments mismatch"). -/

/-- A lane's meeting at its warp's instance, under membermask `m`, of its next meeting (`Env.meet`), offering its line and
`x` and reading instance `i`. -/
def meetEv (env : Env R L) (s : TState R) (m x : Nat) (i : Offers) : Ev L :=
  .meet (env.meet m s.meets) { site := s.pc, arg := x } i

/-- **A rendezvous**, its first two stages. First the lane meets at its warp's instance, under membermask `m`, of its `n`-th
meeting (`Env.meet`; `n` is its count, `TState.meets`; all lanes at one line, `MeetOk`, D-WARP), exchanging offers, and
arrives at the instance's word. Then it waits until the word counts every participant the launch gives (`Env.peers`:
S:17324–17330, S:26852–26854, S:28382–28384, S:28691–28692, S:41560–41561; a barrier's lanes first wait for their
warp, S:26702–26703, S:26913–26914). The arrival releases and the wait acquires (`ord`) for `bar.warp.sync`, which
orders memory (S:26861–26863), and for `tensormap.cp_fenceproxy` (D-CFP). Otherwise both are weak: a warp collective
orders no memory, and a barrier orders by its own steps (`barEvs`, and the cluster barrier's arrive and wait). The
word's arrivals and wait are object accesses, so they are atomic with each other whatever their strength
(`Exec.AtomicWith`), and the wait returns after the arrivals it counts (`Exec.Dep`).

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

Departure from PTX (stricter): D-EX. An exit arrives nowhere. A rendezvous waits for every participant the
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
def syncEvs (env : Env R L) (s : TState R) (m x : Nat) (ord : Bool) (told : Told) : List (List (Ev L)) :=
  let l := env.meet m s.meets
  [[meetEv env s m x told.ins, .acc ⟨[l], .rmw (if ord then .strong (.relaxed, .release) .cta else .weak) .rendezvousArrive none (told.own 0)⟩],
   [.acc ⟨[l], .read (if ord then .strong .acquire .cta else .weak) (.wait (.reached (env.peers m))) (told.own 1)⟩]]

/-- Whether PTX lets nothing after the instruction begin before it completes: a `trap`, which aborts execution
(S:46393–46405), and a CTA barrier's `.sync` or `.red`, which "guarantees that no new memory access is requested by this
thread before the barrier completes" (S:26714–26716). PTX says so of no other instruction that waits for other threads:
`barrier.cluster.wait` guarantees that earlier accesses of the cluster are visible once it completes (S:26921–26924), and
after a warp collective or `bar.warp.sync` the thread is "resuming execution" (S:17324–17326, S:26852–26854); neither
holds back an access independent of what came before (S:7528–7533). -/
def Instr.holds : Instr R → Bool
  | .trap => true
  | .bar _ _ f => f != .arrive
  | _ => false

/-- **The state past a line that fails**: the thread is at the next line, or, where the line holds what follows until it
completes (`Instr.holds`), which it has not, at its end. Each register the line writes (`Instr.dsts`) holds some number,
as a machine that runs the line leaves one there. -/
def TState.past (env : Env R L) (s : TState R) (i : Instr R) (pick : Pick) : TState R :=
  { s with
    pc := if i.holds then env.code.length else s.pc + 1
    regs := fun d => if d ∈ i.dsts then some (pick.num (i.dsts.idxOf d)) else s.regs d }

/-- A rendezvous step of instruction `i`, which has a step only for a lane its membermask names (`Instr.mask`; S:17351,
S:28419, S:28586, S:28686). Where the meeting's checks hold (`MeetOk`, and `ok`, the instruction's own: `ArgOk`,
`Env.matrixOk`), it emits `syncEvs` and then the instruction's own stages `rest`, and leaves `s'` one meeting on; `s'`
is none for a failure after the rendezvous (D-SH). Where the checks fail, it fails after the meeting alone. A
failure leaves the thread past the line (`TState.past`). -/
def meetStep (env : Env R L) (s : TState R) (i : Instr R) (x : Nat) (ord : Bool) (told : Told) (pick : Pick)
    (rest : List (List (Ev L))) (s' : Option (TState R)) (ok : Bool := true) : Option (StepOut L × TState R) := do
  let m := (← s.val env (← i.mask)) % 2 ^ 32
  guard (m.testBit env.lane)
  let r : StepOut L := if MeetOk s told.ins && ok then ⟨syncEvs env s m x ord told ++ rest, []⟩ else ⟨[[meetEv env s m x told.ins]], []⟩
  let s' := if MeetOk s told.ins && ok then s' else none
  pure (if s'.isSome then r else r.fail, { s'.elim (s.past env i pick) TState.adv with meets := s.meets + 1 })

/-- `nCols` in allocation units (`unitCols`), where it is a power of 2 in [32, 512] ("If .exclusive is not specified,
the operand nCols must be a power of 2, in the range [32, 512]", S:41472–41473); none otherwise. -/
def nUnits (n : Nat) : Option Nat := if n ∈ [32, 64, 128, 256, 512] then some (n / unitCols) else none

/-- A step of an allocator instruction (`tcgen05.alloc`, `dealloc` or `relinquish_alloc_permit`, all `.sync.aligned`,
S:41560–41566). The lane meets at its warp's instance, offering `x` (`meetStep`). The meeting is checked by `MeetOk`
(one line) and by `ArgOk` (the lanes offer the instruction's operands, `Nat.pair nCols a` for an allocation's `dst` or a
deallocation's `taddr`, and must agree: D-DT); an allocation's destination is checked before it (S:41515–41516). The
warp performs the one operation: "one warp from the CTA must perform the allocation and de-allocation" (S:41549–41551).
Its lowest launched lane (`Env.leads`) performs it on the CTA's allocator (`Env.alloc`) and on the cells, at the stages
`rest`, while the other lanes only meet; where `rest` is none, the operation has no step. (`rest` is a function, so the
other lanes build no span.) Then every lane takes the stages `after`. The launch fixes the performing lane without
reading the instance. Open: that text, with S:38650–38652 and S:40997–40998, reads both as one warp doing both
operations and as one warp for each; the model takes the second, so any warp of the CTA may free what another allocated.

An allocation "blocks" until its columns are there (S:41445–41451), and the warp executes it once, each lane waiting
"until all threads in the warp execute the same" instruction (S:41560–41561). So after its allocation the performing
lane arrives once more at the instance's word, and every lane waits for that arrival (the performing lane's wait is
answered by its own). No lane runs on past an allocation still waiting for room
(`litmus/tcgen05/alloc-blocked-warp-mate-waits-hangs`). These accesses are weak, like the rendezvous's (D-TL).

With `.cta_group::2` (`Env.pair`), two warps, one in each CTA of the pair, "collectively perform the operation"
(S:40995–41007), "one warp from each of the peer CTAs" (S:41551–41553). Their allocators are one
word (`Env.alloc`), so the pair's allocation is one operation. The even CTA's lane makes it: a
reading, since PTX names no lane that does; on hardware the leader goes first (T696, T710, T753). It
takes one base free in both CTAs (T765) and grants both CTAs' cells (`Side.tm`). It then hands the base to
the odd CTA through the pair's hand-over byte in the even CTA's shared memory (`Pair.hand`): a reading too, since PTX
names no channel; ptxas uses a hidden mbarrier there (T294), and a blocked call chose its base before returning (T872).
The even CTA's lane waits until the byte is empty, puts `b + 1` (at most 16), writes `32·b` at its destination and, if
it picks so, waits until the byte is empty again. The odd CTA's performing lane waits until the byte is full, writes
`32·b` at its own destination and empties the byte. Each lane writes the address after its wait for the hand-over, a
reading: PTX says only that the instruction writes it (S:41445–41448), and ptxas stores it after the wait on the hidden
mbarrier (T1448's SASS, `cta2-pair-d_hsh`, ptxas 12.9 and 13.3). So no run of whole steps has the address without the
hand-over, and a stall need not have it. The byte's accesses are relaxed at cluster scope. The odd CTA's lane performs
the allocation too, so the grant is carried to the lane that picks the base up, ordered before its later instructions as
its own allocator instruction would be (`Exec.Joins`); the hand-over orders nothing else, PTX giving no order there,
though the B300 kept an earlier load before a later store beyond a matched delay (T1710; an earlier store, T1545, only
within the allocation's latency).

A paired `dealloc` or `relinquish_alloc_permit` is each CTA's own (`Env.side`), on its allocator and its cells. The peer's accesses
of those cells, a paired MMA's included, are ordered before the free or race it: the two warps "must synchronize Tensor
Memory accesses before attempting to collectively deallocate" (S:41456–41462). Each lane may then, if it picks so, wait
until the word shows the operation performed in the peer CTA too (`Env.peerWait`; `dealloc` "may block to
collectively perform the deallocation with the other peer CTA's warp", S:41456–41462). So a program whose peer
performs the operation only after a release this CTA makes later may hang
(`litmus/tcgen05/paired-relinquish-flag-before-peer-deadlock`, `paired-dealloc-flag-before-peer-deadlock`).

Departure from PTX (choice, stricter): D-DT. The lanes of an allocator instruction name the same operands: lanes giving
two `dst`s, or two `taddr`s, fault as lanes giving two `nCols` do (S:41568–41569). So the performing lane's write of the
address and its check of `taddr` (`Upd.eval`) are every lane's. The warp performs one operation (S:41549–41551), which
writes the address "at the location specified by address operand dst" (S:41445–41448) and frees what `taddr` "must
point to" (S:41454–41455); PTX states no rule for lanes that differ. PTX: S:41445–41455, S:41568–41569. Basis:
simplicity: one comparison of offers, where otherwise the model would choose whose `dst` is written. At every
`tcgen05.alloc` and `tcgen05.dealloc` of the production kernels the operand is one address in every lane. No record runs
lanes with two. Tests: `litmus/tcgen05/alloc-lanes-two-dst`, `litmus/tcgen05/dealloc-lanes-two-taddr` (unseen).

Departure from PTX (choice, looser): D-LEAD. The lane that performs the warp's operation is its lowest launched one
(`Env.leads`), where PTX gives the operation to a warp and names no lane. So that lane alone may read the address right
after its allocation, or free right after its own accesses, with nothing else to order them; the same code in another
lane races. PTX: S:41549–41551, S:41560–41561. Basis: simplicity: the launch fixes the lane, so no run picks one. On the
machines an elected lane performs the operation (T1452), and `elect.sync` elects the lowest not exited (T071, T218).
Tests: `litmus/tcgen05/alloc-warp-without-lane-0`.

Departure from PTX (choice, stricter): D-TL. No waiting of these instructions orders memory. First, their warp's
rendezvous orders none: its instance word's accesses are weak (`syncEvs`). So another lane's Tensor Memory access comes
after the performing lane's grant or before its free, and another lane's read of the address after the performing lane's
store, only through synchronization (`bar.warp.sync`, a barrier or an mbarrier), not through the instruction's `.sync`
alone. That `.sync` "causes the executing thread to wait until all threads in the warp execute the same instruction"
(S:41560–41561). Second, an allocation that blocks until columns are "available for allocation" is not ordered after the
free that made them so: a grant and a free are weak accesses of their cells, so a warp granted columns that another warp
freed must synchronize with that free; otherwise the two race, or the grant meets the old contents. PTX: S:41560–41561,
S:41445–41455. Basis: simplicity: one rule gives a cell's contents, its use after a free, and a leak. On a B300 (ptxas
13.3), such an unsynchronized hand-off between warps trapped in the allocation check that ptxas inserts (T1470), while
two warps allocating in turn ran clean (T053); in every production kernel each CTA allocates once. In the kernels
studied and the production kernels, the allocating warp's other lanes read the address only after `bar.warp.sync` or a
barrier, and the freeing warp's other lanes reach its free through barriers or mbarrier waits.

The allocator's read-modify-writes are synchronous `tcgen05` events and its address store an ordinary weak store
(`Exec.tcgen05`, S:41118–41124, S:41571–41572). So a thread's own `tcgen05.ld` or `tcgen05.st`, reported by its wait,
reaches its `tcgen05.dealloc` with no fence (`litmus/tcgen05/dealloc-after-wait-st-clean`), and its grant reaches its
later Tensor Memory accesses with none (`litmus/tcgen05/alloc-then-own-st-no-after-fence-races`, `allowed`). Its steps
are ordered with the thread's instructions of both kinds and pass nothing on (`Exec.allocator`), so another thread meets
the grant, and reaches the free, through a synchronization alone. A barrier after the allocation orders the address
store before a peer's read
of the slot (`litmus/tcgen05/alloc-address-before-barrier-read-after-two-lanes`, the outcome forbidden), as on the B300
(T631: 0 of 8.88 million trials, its control firing). Tests: `litmus/tcgen05/alloc-address-before-barrier-read-after`,
`alloc-after-barrier-address-race-calibration`. -/
def tcStep (env : Env R L) (s : TState R) (i : Instr R) (x : Nat) (told : Told) (pick : Pick)
    (rest : Unit → Option (List (List (Ev L)))) (after : List (List (Ev L)) := []) : Option (StepOut L × TState R) := do
  meetStep env s i x false told pick ((← if env.leads then rest () else some []) ++ after) (some s) (ArgOk x told.ins)

/-- A paired allocator instruction's wait, which a lane takes if it picks so (`blk`): "the first warp to perform the
operation could block until the second warp in the Peer CTA also performs the operation" (S:40995–41007). It is a weak
read of the pair's allocators `la`, returning `w` once `c` holds of the peer's; unpaired, there is
none. As a weak blocking read, it lies in time after the write it reads (`Exec.Dep`) but adds no causality edge.

Departure from PTX (both): D-PB. The wait ends on the peer allocator's state, not on a pairing of the two CTAs'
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
  if blk && env.pair.isSome then [[.acc ⟨[la], .read .weak (.wait c) w⟩]] else []

/-- A step of `tcgen05.ld` or `tcgen05.st`. The lane issues its part of the warp's access (`c`, with its unit's accesses
`u`), then meets at its warp's instance (`meetStep`, offering the address `x`), waiting for the warp's lanes to execute
the instruction ("causes the executing thread to wait until all threads in the warp execute the same tcgen05.ld
instruction before resuming execution", S:41891–41893, S:42083–42085). The issue is the record's first event, as a
unit's issuer must be (`Prog.evAt`). -/
def tcIssue (env : Env R L) (s : TState R) (i : Instr R) (x : Nat) (told : Told) (pick : Pick) (c : AsyncOp)
    (u : List (Access L Nat .unit)) (s' : TState R) : Option (StepOut L × TState R) := do
  let (r, s'') ← meetStep env s i x false told pick [] (some s') (ArgOk x told.ins)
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
into two 16-bit elements and store them in adjacent columns", S:42077–42079).

Departure from PTX (premise, looser): D-UNPK. The other 16 bits of each cell become zero, where PTX does not say what
they hold. PTX: S:42077–42079. Basis: hardware: on the B300 they became zero in every shape and repeat (T1661). Tests:
`Tests/Tmem.lean`, `ld_pack`. -/
def tcUnpack (pk : Bool) (x : Nat) : List Nat := if pk then [x % 2 ^ 16, x / 2 ^ 16 % 2 ^ 16] else [x % 2 ^ 32]

/-- A matrix instruction's own check of its instance, besides its one line (`.aligned`: all threads in the warp execute
the same instruction, S:34857–34860, S:35114–35117; `MeetOk`). Every supplier lane `0 … 8·n − 1` present must offer a
16-byte-aligned `.shared::cta` row of 16 bytes (S:34919–34924, S:35174–35175). Higher lanes' addresses are unused above
sm_75 (S:34871–34915, S:34919–34921), and the front end refuses sm_75 and below (`Front.targetOf`). The case "Or if
any thread in the warp has exited" (S:34862, S:35119–35120) needs no check: an exited lane never arrives, so its mates
hang at `syncEvs` (D-EX). A lane whose supplier lane is absent from the launch (`Env.matrixCells` gives none) faults
after the rendezvous, as under D-SH. -/
def Env.matrixOk (env : Env R L) (n : Nat) (i : Offers) : Bool :=
  (List.finRange 32).all fun q => decide (8 * n ≤ q.val) || (i q).all fun o =>
    (env.bytes (.sp .shared) 16 16 o.arg).isSome

/-- The shared cells that a lane's `ldmatrix` or `stmatrix` of `n` matrices of `k`-byte elements reaches from the
instance's row addresses (`matrixCoord`, S:34886–34935, S:35130–35192), `4 / k` elements a register; none where a supplier lane it accesses is absent
from `i`. -/
def Env.matrixCells (env : Env R L) (k : Nat) (trans : Bool) (n : Nat) (i : Offers) : Option (List (List L)) :=
  (List.range n).flatMapM fun m =>
    (List.range (4 / k)).mapM fun h =>
      let (q, off) := matrixCoord env.lane k trans m h
      if hq : q < 32 then (i ⟨q, hq⟩).bind fun o => env.bytes (.sp .shared) k k (o.arg + off) else none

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
  let w := x.d.bits
  let c := cs.flatMap fun y => (List.range (max 32 w / w)).map fun j => bits y (w * j) w
  (([(0, 0), (0, 1), (1, 0), (1, 1)] : List (Nat × Nat)).take (m / 4)).zipIdx.mapM fun ((t, h), j) => do
    let (row, col) := matrixCoord env.lane 2 false t h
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

The word's history runs across the barrier's phases, so an arrival synchronizes with every wait that reads the word
after it, a later phase's included (D-OBJ, at `Exec.Obs`). Tests:
`litmus/collectives/barrier-arrive-round-a-relayed-flag-to-round-b-load` (unseen). -/
def barEvs (l : L) (k : Nat × Option AluOp) (x n w : Nat) (wait : Bool) (u v : Val) : List (List (Ev L)) :=
  [[.acc ⟨[l], .rmw (.strong (.relaxed, .release) .cta) (.bar k x n w) none u⟩]] ++
    if wait then [[.acc ⟨[l], .read (.strong .acquire .cta) (.wait (.past u.phase)) v⟩]] else []

/-- A load of `ds.length` elements of `k` bytes at the address that `a` holds, in window `sp` (`Env.elems`): each
element is one read `ev`, and its register gets the number read (`Val.loaded`). -/
def loadStep (env : Env R L) (s : TState R) (told : Told) (pick : Pick) (sp : Win) (k : Nat) (ds : List R) (a : Src R)
    (ev : List L → Val → Ev L) : Option (StepOut L × TState R) := do
  let ls ← env.elems sp k ds.length (← s.val env a)
  pure (⟨[ls.zipIdx.map fun (l, j) => ev l (told.own j)], []⟩,
    (ds.zipIdx.foldl (fun t (d, j) => t.set d ((told.own j).loaded k (pick.num j))) s).adv)

/-- Instruction `i`'s step from `s`: the record it emits and the state it leaves. There is none where the instruction
cannot do what it says: an operand's register has no value (D82, `TState.val`), an address reaches nothing, another
guard of the arm fails, or a number it picks is not one the text leaves open. Whether that is a failure of the line is
`Fails`' to say. An arm that did something before it failed says so itself, by `Ev.fail` at the end of its record: a
meeting whose checks fail (`meetStep`), a copy that read a map it cannot use, and a `brx.idx` past its table. -/
def Instr.step (env : Env R L) (s : TState R) (told : Told) (pick : Pick) : Instr R → Option (StepOut L × TState R)
  | .ld sem sp k ds a => loadStep env s told pick sp k ds a fun l v => .acc ⟨l, .read sem .ret v⟩
  | .ldNc k ds a => loadStep env s told pick (.sp .global) k ds a fun l v => .acc ⟨l, .nc v⟩
  | .st sem sp k a xs => do
    let ls ← env.elems sp k xs.length (← s.val env a)
    let xs ← xs.mapM (s.val env)
    pure (⟨[(ls.zip xs).map fun (l, x) => .acc ⟨l, .write sem (x % 2 ^ (8 * k))⟩], []⟩, s.adv)
  | .alu o d srcs => do
    guard (srcs.length = o.arity ∧ o.gives (← srcs.mapM (s.val env)) (pick.num 0))
    pure (⟨[], []⟩, (s.set d (pick.num 0)).adv)
  | .approx g ftz d srcs => do
    guard (srcs.length = g.arity)
    pure (⟨[], []⟩, (s.set d (← pick.approx g ftz (← srcs.mapM (s.val env))).1).adv)
  | .unpack w ds a => do
    let x ← s.val env a
    pure (⟨[], []⟩, (ds.zipIdx.foldl (fun t (d, i) => t.set d (bits x (i * w) w)) s).adv)
  | .createPolicy d fr => do
    let x := Float.f32.ex false (← s.val env fr)
    guard (x.cmp (.num false 0 1 0) = some .gt ∧ x.cmp (.num false 1 1 0) ≠ some .gt)
    let n := pick.num 0 % 2 ^ 64
    guard (env.policy n)
    pure (⟨[], []⟩, (s.set d n).adv)
  | .policy p => do
    guard (env.policy ((← s.val env p) % 2 ^ 64))
    pure (⟨[], []⟩, s.adv)
  | .clcQuery d h ok fld => do
    let x ← s.val env h
    let b := x.testBit ok
    let v ← match fld with | none => pure b.toNat | some (pos, len) => guard b; pure (bits x pos len)
    pure (⟨[], []⟩, (s.set d v).adv)
  | .bra t => pure (⟨[], []⟩, { s with pc := t })
  | .brx idx ts => do
    let n := (← s.val env (.reg idx)) % 2 ^ 32
    -- past the table the line fails, and any target may be next ("pc = undefined", S:26404)
    pure (if n < ts.length then ⟨[], []⟩ else .fail ⟨[], []⟩,
      { s with pc := ts.getD (if n < ts.length then n else pick.num 0) (s.pc + 1) })
  | .fence f => pure (⟨[[.fence f]], []⟩, s.adv)
  | .atom sem sp k o d a srcs => do
    let l ← env.bytes sp k k (← s.val env a)
    let xs := (← srcs.mapM (s.val env)).map (· % 2 ^ (8 * k))
    guard (xs.length = o.arity)
    pure (⟨[[.acc ⟨l, .rmw sem (.atom o xs k) (some .ret) (told.own 0)⟩]], []⟩,
      (s.set d ((told.own 0).loaded k (pick.num 0))).adv)
  | .red sem sp k m o a srcs => do
    let ls ← env.elems sp k m (← s.val env a)
    let ys ← srcs.mapM (s.val env)
    guard (ys.length = o.arity)
    pure (⟨[ls.zipIdx.map fun (l, i) =>
      .acc ⟨l, .rmw sem (.atom o (ys.map (bits · (8 * k * i) (8 * k))) k) none (told.own i)⟩], []⟩, s.adv)
  | .multimem k m a op => do
    let n ← s.val env a
    -- each element's footprint in each memory, with the element's number
    let ls := (env.multi.filterMap fun f => ({ env with locate := fun _ => f } : Env R L).elems (.sp .global) k m n).flatMap (·.zipIdx)
    guard (ls ≠ [])
    -- the register of all elements, a source's or the one a load leaves
    let x ← match op with | .st _ x | .red _ _ x => s.val env x | .ldReduce .. => pure (pick.num ls.length % 2 ^ (8 * k * m))
    let part := fun i => bits x (8 * k * i) (8 * k)
    let (act, s') : (Nat → Val → Op Empty .thread) × TState R ← match op with
      | .st sem _ => pure (fun i _ => .write sem (part i), s)
      | .red sem o _ => pure (fun i v => .rmw sem (.atom (.alu o) [part i] k) none v, s)
      | .ldReduce sem o d => do
        guard ((List.range m).all fun i => o.gives ((ls.zipIdx.filter (·.1.2 = i)).map fun (_, j) => (told.own j).loaded k (pick.num j)) (part i))
        pure (fun _ v => .read sem .ret v, s.set d x)
    pure (⟨[ls.zipIdx.map fun ((l, i), j) => .acc ⟨l, act i (told.own j)⟩], []⟩, s'.adv)
  | .redAsync sem k o a b mb => do
    let n ← s.val env a
    let l ← env.bytes (if mb.isSome then .cluster else .sp .global) k k n
    let y ← s.val env b
    guard (o.arity = 1)
    let lm ← mb.mapM fun m => do
      let q ← s.val env m
      guard (env.rank n = env.rank q ∧ (env.locate (.sp .shared) 1 n).isNone)
      env.mbar .cluster q
    let sig := lm.toList.map fun l' => Access.signal l' (.mb 0 (-(k : Int))) (told.unit 0 1)
    pure (⟨[[.issue .elem]], [⟨l, .rmw sem (.atom o [y % 2 ^ (8 * k)] k) none (told.unit 0 0)⟩ :: sig]⟩, s.adv)
  | .stAsync k a xs mb => do
    let n ← s.val env a
    let q ← s.val env mb
    guard (env.rank n = env.rank q ∧ 1 < env.everyCta)
    let ls ← env.elems .cluster k xs.length n
    let ys ← xs.mapM (s.val env)
    let sig := Access.signal (← env.mbar .cluster q) (.mb 0 (-((k * xs.length : Nat) : Int))) (told.unit 0 0)
    pure (⟨[[.issue .elem]], [(ls.zip ys).map (fun (l, y) => ⟨l, .write .weak (y % 2 ^ (8 * k))⟩) ++ [sig]]⟩, s.adv)
  | .mbInit a n => do
    let l ← env.mbar (.sp .shared) (← s.val env a)
    let c ← mbCount ((← s.val env n) % 2 ^ 32)
    pure (⟨[[.acc ⟨l, .fresh c⟩]], []⟩, s.adv)
  | .mbInval a => do
    let l ← env.mbar (.sp .shared) (← s.val env a)
    pure (⟨[[.acc ⟨l, .rmw .weak .inval none (told.own 0)⟩]], []⟩, s.adv)
  | .arrive sem sp d a k tx => do
    let l ← env.mbar sp (← s.val env a)
    let c ← mbCount ((← s.val env k) % 2 ^ 32)
    let v := told.own 0
    pure (⟨[[.acc ⟨l, .rmw sem (.mb c.1 (((← s.val env tx) % 2 ^ 32 : Nat) : Int)) (some .ret) v⟩]], []⟩,
      (s.set d (Phase.state v (pick.num 0))).adv)
  | .mbTx e sc sp a tx => do
    let l ← env.mbar sp (← s.val env a)
    let x : Int := ((← s.val env tx) % 2 ^ 32 : Nat)
    pure (⟨[[.acc ⟨l, .rmw (.strong (.relaxed, .relaxed) sc) (.mb 0 (if e then x else -x)) none (told.own 0)⟩]], []⟩, s.adv)
  | .test sc d a ph p hint => do
    let l ← env.mbar (.sp .shared) (← s.val env a)
    let _ ← hint.mapM (s.val env)
    let c := Cond.parity (ph.odd (← s.val env p))
    let v := told.own 0
    pure (⟨[[.acc ⟨l, .read (.strong .relaxed sc) (.test c) v⟩]], []⟩, (s.set d (if c.eval v = some true then 1 else 0)).adv)
  | .waitLoop o sc d a ph q body p pos hint => do
    let l ← env.mbar (.sp .shared) (← s.val env a)
    let _ ← hint.mapM (s.val env)
    let s1 ← iter env s d body 1
    guard (Exits env p pos s1 && (iter env s d body 0).any (!Exits env p pos ·))
    let c := Cond.parity (ph.odd (← s.val env q))
    pure (⟨[[.acc ⟨l, .read (.strong .relaxed sc) (.test c) (told.own 0)⟩],
            [.acc ⟨l, .read (.strong o sc) (.wait c) (told.own 1)⟩]], []⟩, s1.adv)
  | .spin sem sp k d a body p pos => do
    let l ← env.bytes sp k k (← s.val env a)
    let e ← Cond.loop env s d body p pos
    guard (pick.num 0 < 2 ^ (8 * k) ∧ e.eval (.num (pick.num 0)) = some false)
    let w := told.own 1
    -- a value the body is undefined on ends no wait (`Cond.eval`)
    pure (⟨[[.acc ⟨l, .read sem (.test e) (told.own 0)⟩], [.acc ⟨l, .read sem (.wait e) w⟩]], []⟩,
      ((iter env s d body (w.loaded k (pick.num 1))).getD s).adv)
  | .casSpin sem sp k d a srcs body p pos => do
    let l ← env.bytes sp k k (← s.val env a)
    let ops := (← srcs.mapM (s.val env)).map (· % 2 ^ (8 * k))
    let e ← Cond.loop env s d body p pos
    guard (ops.length = 2 ∧ (pick.num 0 < 2 ^ (8 * k) ∧ e.eval (.num (pick.num 0)) = some false) ∧
      (ops.head? = ops.getLast? ∨ ops.head?.any fun b => e.eval (.num b) == some true))
    let w := told.own 1
    pure (⟨[[.acc ⟨l, .rmw sem (.cas ops k e) (some .ret) (told.own 0)⟩],
            [.acc ⟨l, .rmw sem (.atom .cas ops k) (some (.wait e)) w⟩]], []⟩,
      ((iter env s d body (w.loaded k (pick.num 1))).getD s).adv)
  | i@(.bar b n f) => do
    let id ← s.barId env b
    let k := (← s.val env n) % 2 ^ 32
    let c ← env.barCount k (f != .arrive)
    let (u, v) := (told.own 2, told.own 3)
    let (o, x, s') ← match f with
      | .red o d p neg => do pure (some o, if ((← s.val env p) != 0) != neg then 1 else 0, s.set d (v.result u.phase))
      | _ => pure (none, 0, s)
    meetStep env s i id.val false told pick (barEvs (env.bar id) (k, o) x c (weight env) (f != .arrive) u v) (some s')
      (ArgOk id.val told.ins)
  | i@(.cluArrive o) => do
    guard (s.clu % 2 = 0)
    meetStep env s i 0 false told pick
      [[.acc ⟨[env.round (s.clu / 2)], .rmw (.strong (.relaxed, o) .cluster) .rendezvousArrive none (told.own 2)⟩]]
      (some { s with clu := s.clu + 1 })
  | i@.cluWait => do
    guard (s.clu % 2 = 1)
    meetStep env s i 0 false told pick
      [[.acc ⟨[env.round (s.clu / 2)], .read (.strong .acquire .cluster) (.wait (.reached env.cluSize)) (told.own 2)⟩]]
      (some { s with clu := s.clu + 1 })
  | i@(.barWarp m) => do
    guard ((← s.val env m) % 2 ^ 32 = full)
    meetStep env s i 0 true told pick [] (some s)
  | i@(.shfl md d p a b c _) => do
    let x := (← s.val env a) % 2 ^ 32
    let (j, ok) := shflSrc md env.lane (← s.val env b) (← s.val env c)
    meetStep env s i x false told pick [] ((told.ins ⟨j % 32, Nat.mod_lt _ (by decide)⟩).map fun o =>
      (s.set d o.arg).set p (if ok then 1 else 0))
  | i@(.vote md d a neg _) => do
    let x := if ((← s.val env a) != 0) != neg then 1 else 0
    meetStep env s i x false told pick [] (some (s.set d (voteOf md told.ins)))
  | i@(.redux o e d a _) => do
    meetStep env s i ((← s.val env a) % 2 ^ 32) false told pick [] (some (s.set d (reduxOf o e told.ins)))
  | i@(.elect d p m) => do
    let l ← env.elected ((← s.val env m) % 2 ^ 32)
    meetStep env s i 0 false told pick [] (some ((s.set d l).set p (if l = env.lane then 1 else 0)))
  | .activemask d => do
    let n := pick.num 0
    guard (n.testBit env.lane && (n &&& env.lanes) == n)
    pure (⟨[], []⟩, (s.set d n).adv)
  | .mapa d a b => do
    let v ← env.mapa (← s.val env a) (← s.val env b)
    pure (⟨[], []⟩, (s.set d v).adv)
  | .cpBulk dw sw dst src sz mb cm g => do
    let dst ← s.val env dst
    let src ← s.val env src
    let mb ← mb.mapM (s.val env)
    let _ ← (match sz with | .bytes k => [k] | .tile bs => bs.flatten | .im2col cs os => cs ++ os).mapM (s.val env)
    guard (sw = .sp .shared ∧ dw = .cluster → (env.locate (.sp .shared) 1 dst).isNone)
    guard (!(sz matches .bytes _) → ∀ m ∈ mb, (do pure (route g (← env.rank dst) (← env.rank m))) = env.rank m)
    let a := if sw = .sp .global then src else dst
    let lm ← (if !(sz matches .bytes _) && (env.tmap a).isNone then some <$> env.bytes (.sp .global) 128 128 a
      else pure none)
    let ds := env.dests dw (← cm.mapM (s.val env))
    -- a map in memory is read first, one value for every unit
    let v := told.unit 0 0
    let rm : List (Access L Nat .unit) := lm.toList.map fun l => ⟨l, .read .weak (.feed (.map a)) v⟩
    let copy : Option (List (List (Access L Nat .unit))) := do
      let ps ← env.copies s dw sw dst src (if lm.isSome then (match v with | .num n => env.mapOf n | _ => none) else env.tmap a) sz
      let (cp, fl) := ps.partition (·.1.isSome)
      let ls ← (cp.filterMap (·.1)).mapM (env.locate sw 1)
      ds.zipIdx.mapM fun ((dw, ad), u) => do
        let ld ← cp.mapM fun p => do env.locate dw 1 (← ad p.2)
        let lf ← fl.mapM fun p => do env.locate dw 1 (← ad p.2)
        let sg ← mb.mapM fun m => do
          let a ← ad m
          let a ← if g then env.mapa a (route g (← env.rank a) (← env.rank m)) else pure a
          pure (Access.signal (← env.mbar dw a) (.mb 0 (-ps.length)) (told.unit u 2))
        pure (rm ++ [⟨ls, .read .weak (.feed .src) (told.unit u 1)⟩, ⟨ld, .copy rm.length⟩] ++ sg.toList ++
          (if lf.isEmpty then [] else [⟨lf, .write .weak 0⟩]))
    -- with a map read, a copy that cannot be made fails after the read; else the line does nothing
    guard ((copy.isSome ∨ lm.isSome) ∧ ds ≠ [])
    let us := copy.getD (ds.map fun _ => rm)
    let r : StepOut L := ⟨[us.map fun _ => .issue (if mb.isSome then .bulkMb else .bulkGroup)], us⟩
    pure (if copy.isSome then r else r.fail, s.adv)
  | .tryCancel a mb all => do
    let a ← s.val env a
    let mb ← s.val env mb
    let r := pick.num 0
    let us ← (env.dests (.sp .shared) (if all then some env.everyCta else none)).zipIdx.mapM fun ((dw, ad), u) => do
      let la ← env.bytes dw 16 16 (← ad a)
      let lm ← env.mbar dw (← ad mb)
      pure [⟨la, .write .weak r⟩, .signal lm (.mb 0 (-16)) (told.unit u 0)]
    pure (⟨[us.map fun _ => .issue (.tryCancel r)], us⟩, s.adv)
  | .cpReduce dst src k o n => do
    let k := (← s.val env k) % 2 ^ 32
    guard (k % 16 = 0 ∧ 0 < n ∧ o.arity = 1)
    let ld ← env.bytes (.sp .global) 16 k (← s.val env dst)
    let ls ← env.bytes (.sp .shared) 16 k (← s.val env src)
    let v := told.unit 0 0
    let es := (List.range (k / n)).map fun j => ⟨(ld.drop (n * j)).take n,
      .rmw (.strong (.relaxed, .relaxed) .sys) (.atom o [(v.part (8 * n) j).getD 0] n) none (told.unit 0 (j + 1))⟩
    pure (⟨[[.issue .bulkGroup]], [⟨ls, .read .weak (.feed .src) v⟩ :: es]⟩, s.adv)
  | .cpAsync dst src k n => do
    let m := (← s.val env n) % 2 ^ 32
    guard (m ≤ k)
    let ld ← env.bytes (.sp .shared) k k (← s.val env dst)
    let src ← s.val env src
    let rd ← if m = 0 then pure [] else do
      let ls ← env.bytes (.sp .global) k m src
      pure [⟨ls, .read .weak (.feed .src) (told.unit 0 0)⟩, ⟨ld.take m, .copy 0⟩]
    pure (⟨[[.issue .cpAsync]], [rd ++ (if m < k then [⟨ld.drop m, .write .weak 0⟩] else [])]⟩, s.adv)
  | .cpArrive inc mb => do
    let lm ← env.mbar (.sp .shared) (← s.val env mb)
    let own := if inc then [[.acc ⟨lm, .rmw .weak .mbInc none (told.own 0)⟩]] else []
    pure (⟨[.issue .cpArrive] :: own, [[.signal lm (if inc then .mb 0 (-1) else .mb 1 0) (told.unit 0 0)]]⟩, s.adv)
  | .groupCommit b => pure (⟨[[.commitGroup b]], []⟩, s.adv)
  | .launchDependents => pure (⟨[[.launchDependents (pick.num 0 != 0)]], []⟩, s.adv)
  | .asyncWait d => pure (⟨[[.asyncWait d]], []⟩, s.adv)
  | .mma k d o a aT b i ms sc en => do
    let x ← env.mmaOf s k d o a aT b i ms sc en
    let ss ← env.sides
    guard (x.ok ss.length)
    let f ← x.arith env.arch
    let us ← (List.range ss.length).mapM fun h => do
      let rs ← env.mmaReads x ss h
      let ds ← env.mmaCells x (← ss[h]?).tm ss.length h
      let ws := (x.outs f ((List.range rs.length).map (told.unit h)) ss.length h).zipIdx.map fun (e, i) =>
        e.getD (pick.num (Nat.pair h i)) % 2 ^ 32
      pure (rs.zipIdx.map (fun ((fp, op), j) => (⟨fp, .read .weak (.feed op) (told.unit h j)⟩ : Access L Nat .unit)) ++
        if ds.isEmpty then [] else [⟨ds, .write .weak (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩])
    pure (⟨[us.map fun _ => .issue x.issue], us⟩, s.adv)
  | .tcCp sh d o sd => do
    let a := tmemAt (← s.val env d) 0 o
    let dc ← Desc.of (← s.val env sd)
    guard (tmemCol a % 4 = 0)
    let us ← ((← env.sides).flatMap fun c => sh.copies.map (c, ·)).zipIdx.mapM fun ((c, q), u) => do
      let ls ← (sh.words.mapM fun (r, j) => do
        let (w, a) ← c.sh (env.window + dc.address false 4 r j); env.bytes w 4 4 a).map List.flatten
      let cs ← (← (sh.words.map fun (r, j) => tmemAt a (sh.lane q r) j).mapM (env.locate (.sp .tmem) 1)).mapM c.tm
      pure [(⟨ls, .read .weak (.feed .src) (told.unit u 0)⟩ : Access L Nat .unit), ⟨cs, .copy 0⟩]
    pure (⟨[us.map fun _ => .issue (.tcCp (sh != .s4x256b))], us⟩, s.adv)
  | .commit mb cm => do
    let mb ← s.val env mb
    let ds := env.dests .cluster (← cm.mapM (s.val env))
    guard (ds ≠ [])
    let us ← ds.zipIdx.mapM fun ((dw, ad), u) => do
      pure [(.signal (← env.mbar dw (← ad mb)) (.mb 1 0) (told.unit u 0) : Access L Nat .unit)]
    pure (⟨[us.map fun _ => .issue .commit], us⟩, s.adv)
  | i@(.alloc a n) => do
    let n ← s.val env n
    let k ← nUnits n
    let la ← env.alloc
    let l := env.meet full s.meets
    let x ← s.val env a
    let ld ← env.bytes (.sp .shared) 4 4 x
    let ss ← env.sides
    let odd := env.side == 1
    -- a pair's odd CTA is told the base, in the hand-over byte
    let b := if odd then (told.own 7).loaded 1 0 - 1 else pick.num 0
    let hand (c : Cmp) (j : Nat) : List (List (Ev L)) := env.pair.toList.map fun p =>
      [.acc ⟨[p.hand], .read (.strong .relaxed .cluster) (.wait (.cmp c 8 false 0 false)) (told.own j)⟩]
    let put (x : Nat) : List (List (Ev L)) := env.pair.toList.map fun p => [.acc ⟨[p.hand], .write (.strong .relaxed .cluster) x⟩]
    let mine : List (Ev L) := [.acc ⟨ld, .write .weak (unitCols * b)⟩]
    let last : List (Ev L) := [.acc ⟨[l], .rmw .weak .rendezvousArrive none (told.own 5)⟩]
    tcStep env s i (Nat.pair n x) told pick (fun _ => do
      if odd then
        pure (hand .ne 7 ++ [mine] ++ put 0 ++ [last])
      else
        -- a base that fits what it read, where one does; else the allocation waits
        guard ((Cond.room k).eval (told.own 2) = some true → (told.own 2).fits b k)
        let cs ← ss.mapM fun c => do (← env.span (unitCols * b) tmemLanes (unitCols * k)).mapM c.tm
        pure ([[.acc ⟨[la], .rmw .weak (.alloc b k) (some (.wait (.room k))) (told.own 2)⟩],
          [.acc ⟨cs.flatten, .rmw .weak (.alloc b k) none (told.own 4)⟩]] ++ hand .eq 7 ++ put (b + 1) ++ [mine] ++
          (if pick.num 1 = 0 then [] else hand .eq 8) ++ [last]))
      [[.acc ⟨[l], .read .weak (.wait (.reached (env.peers full + 1))) (told.own 6)⟩]]
  | i@(.dealloc t n) => do
    let t ← s.val env t
    let n ← s.val env n
    let k ← nUnits n
    let la ← env.alloc
    tcStep env s i (Nat.pair n t) told pick (fun _ => do
      let cs ← env.span t tmemLanes (unitCols * k)
      pure [[.acc ⟨[la], .rmw .weak (.dealloc env.side t k) none (told.own 2)⟩,
        .acc ⟨cs, .rmw .weak (.dealloc env.side t k) none (told.own 3)⟩]])
      (env.peerWait la (pick.num 0 != 0) (.freed (1 - env.side) t k) (told.own 4))
  | i@(.relinquish) => do
    let la ← env.alloc
    tcStep env s i 0 told pick (fun _ => some [[.acc ⟨[la], .rmw .weak (.relinquish env.side) none (told.own 2)⟩]])
      (env.peerWait la (pick.num 0 != 0) (.relinquished (1 - env.side)) (told.own 3))
  | i@(.tcLd sh pk ds t o h) => do
    let a := tmemAt (← s.val env t) 0 o
    let ls ← env.tcCells sh pk ds.length a h
    let ns := (List.range ls.length).map fun j => (told.unit 0 j).loaded 4 (pick.num j)
    tcIssue env s i a told pick .tcLd (ls.zipIdx.map fun (l, j) => ⟨[l], .read .weak (.feed .tmem) (told.unit 0 j)⟩)
      ((ds.zip (tcPack pk ns)).foldl (fun t (d, n) => t.set d n) s)
  | i@(.tcSt sh pk t o h xs) => do
    let a := tmemAt (← s.val env t) 0 o
    let ls ← env.tcCells sh pk xs.length a h
    let xs ← xs.mapM (s.val env)
    tcIssue env s i a told pick .tcSt ((ls.zip (xs.flatMap (tcUnpack pk))).map fun (l, x) => ⟨[l], .write .weak x⟩) s
  | i@(.tcWait b) => meetStep env s i 0 false told pick [[.asyncWait (.tc b)]] (some s)
  | i@(.ldmatrix tr ds a) => do
    guard (ds.length ∈ [1, 2, 4])
    let half (j : Nat) := (told.own (2 + j)).loaded 2 (pick.num j)
    let (rest, s') := match env.matrixCells 2 tr ds.length told.ins with
      | some ls => ([ls.zipIdx.map fun (fp, j) => .acc ⟨fp, .read .weak .ret (told.own (2 + j))⟩],
          some (ds.zipIdx.foldl (fun t (d, m) => t.set d (cat 16 (half (2 * m + 1)) (half (2 * m)))) s))
      | none => ([], none)
    meetStep env s i (← s.val env a) false told pick rest s' (env.matrixOk ds.length told.ins)
  | i@(.stmatrix k tr a xs) => do
    guard (xs.length ∈ [1, 2, 4])
    let ws := (← xs.mapM (s.val env)).flatMap fun w => (List.range (4 / k)).map fun h => bits w (8 * k * h) (8 * k)
    let (rest, s') := match env.matrixCells k tr xs.length told.ins with
      | some ls => ([(ls.zip ws).map fun (fp, v) => .acc ⟨fp, .write .weak v⟩], some s)
      | none => ([], none)
    meetStep env s i (← s.val env a) false told pick rest s' (env.matrixOk xs.length told.ins)
  | .prefetchMap a => do
    let n ← s.val env a
    guard ((env.tmap n).isSome ∨ (env.bytes (.sp .global) 128 128 n).isSome ∨
      (List.range 128).all fun j => env.param (n + j))
    pure (⟨[], []⟩, s.adv)
  | .tmapReplace w a f v => do
    let l ← env.bytes w 128 128 (← s.val env a)
    let v ← s.val env v
    let (x, y) := (told.own 0, pick.num 0)
    let new : Option Tmap := match x with | .num n => (env.mapOf n).bind (·.set f v) | _ => none
    guard (y < 2 ^ (8 * l.length) ∧ ∀ m ∈ new, env.mapOf y = some m ∨ ¬env.Reads m)
    pure (⟨[[.acc ⟨l, .rmw .weak (.atom .exch [y] 128) none x⟩]], []⟩, s.adv)
  | i@(.cpFenceProxy dst src) => do
    let d ← s.val env dst
    let a ← s.val env src
    let v := told.own 2
    let (r, s') ← meetStep env s i (cat 64 d a) true told pick [] (some s) (ArgOk (cat 64 d a) told.ins)
    let rd := [.acc ⟨← env.bytes (.sp .shared) 128 128 a, .read .weak .ret v⟩]
    let cp ← if env.leads then do
        pure [[.acc ⟨← env.bytes (.sp .global) 128 128 d, .write .weak (v.loaded 128 (pick.num 0))⟩],
          [.fence (.tmapRelease (some d))]]
      else pure []
    pure (⟨rd :: cp ++ r.own, []⟩, s')
  | .tmapAcquire a => do
    let n ← s.val env a
    guard (env.bytes (.sp .global) 1 128 n).isSome
    pure (⟨[[.fence (.tmapAcquire n)]], []⟩, s.adv)
  | i@(.mmaSync m k a b acc sat ds as_ bs cs) => do
    let x := Numerics.Key.sync a b acc m k sat env.arch
    let f ← x.check.toOption
    let w := acc.bits
    let r := max 32 a.bits
    guard (ds.length = m * w / (4 * max 32 w) ∧ as_.length = m * k * a.bits / (32 * r) ∧
      bs.length = k * a.bits / (4 * r) ∧ cs.length = m * w / (4 * max 32 w))
    let ws := (mmaSyncOuts env m x (f [] []) (← cs.mapM (s.val env)) told.ins).map fun es =>
      es.zipIdx.map fun (e, j) => e.getD (pick.num j) % 2 ^ w
    -- One or two results to a register on every measured path (S:34102–34310).
    let outs := fun (ws : List Nat) => (ws.toChunks (max 32 w / w)).map fun vs => vs.foldr (fun v hi => cat w hi v) 0
    meetStep env s i ((← (as_ ++ bs).mapM (s.val env)).foldr (fun x a => bits x 0 r + 2 ^ r * a) 0) false told pick []
      (ws.map fun ws => (ds.zip (outs ws)).foldl (fun t (d, v) => t.set d v) s)
  | i@.setmaxnreg => do
    let l ← env.wg
    meetStep env s i 0 false told pick [[.acc ⟨[l], .rmw .weak (.wg s.pc (env.tid % wgThreads) env.wgLanes) none (told.own 2)⟩]] (some s)
  | .exit => pure (⟨[[.exit]], []⟩, { s with pc := env.code.length })
  | .trap => none

/-- **The step** of line `(g, i)` on what it is told and what it picks: its instruction's step when its guard holds, and an
empty step when the guard fails. None where a register it reads has no value (D82). A lane whose guard fails joins
no rendezvous, so mates that disagree with it about the guard wait for it and hang, unless it reaches the line again
later at the same count and meets them there. PTX calls the behavior undefined at an `.aligned` instruction
(S:26734–26737, S:26939–26942, S:41563–41566; D-PASS, at `MeetOk`). A guard false for every
lane is fine. -/
def step (env : Env R L) (s : TState R) (told : Told) (pick : Pick) (g : Guard R) (i : Instr R) :
    Option (StepOut L × TState R) := do
  if ← g.eval env s then Instr.step env s told pick i else pure (⟨[], []⟩, s.adv)

/-- **A step**: something told and picked gives the instruction at the thread's pc record `r` and state `s'`. The record
may say that the line failed (`Ev.fail`). -/
def Valid (env : Env R L) (s : TState R) (r : StepOut L) (s' : TState R) : Prop :=
  match env.code[s.pc]? with
  | some (g, i) => ∃ told pick, step env s told pick g i = some (r, s')
  | none => False

/-! ## A line that fails -/

/-- **A line fails** at `s` where it has no step (`Valid`), whatever it is told and picks, as at a misaligned
access (S:5611–5614), a register never written (D82) or a `trap` (S:46393–46405). A step may also say itself that its
line failed, after what it did before, as at a meeting whose checks fail (`Ev.fail`). Either is an event of its
thread, and an execution that has it is wrong (`Exec.Failed`). The thread goes on, since a machine may issue a later
independent effect before the line fails (S:7506–7533), and the failure may need that effect.
* `error`, whatever stops the line: it does nothing else, and the thread is past it (`TState.past`).
* `unset`, where only registers never written stop it: the line does what it does with one number in each such register,
  though ptxas may give each operand its own (open corner in `SURFACE.md`), and the thread goes on where that leads: a
  branch either way, a line under such a guard done or skipped, a barrier waited for. Each register it writes holds any
  number, or none, as one never written: ptxas gives such a register no value of its own, and each use of a copy of it
  another (T1000, T1001).

Departure from PTX (choice, both): D-UB. What a thread issues past a line that fails counts, though none past a `trap` or
a waiting CTA barrier that fails on numbers. This can count dependent effects (D-NTA), such as a store guarded by a value
a cycle of failures supplies, or one whose own number, in a register never written, supplies its guard. The access of a
line that fails otherwise is not counted, so a failure that needs it can be missed; a meeting recorded before its checks
fail is, and so is another line of the same PTX instruction. PTX: S:5611–5614, S:7474–7477, S:7506–7533, S:26714–26716,
S:46393–46405. Basis: the B300 issued the independent store before the load's first use and faulted in all 50 runs of
mlc-ai/tx-verify#9 arm 2 (`litmus/memory/lb-relaxed-gpu-load-feeds-misaligned-shared-store-two-ctas`); ptxas issues such a
store before a `shfl`, `vote`, `redux`, `ldmatrix` or `stmatrix` that uses the load, never before a waiting CTA barrier
that does; a thread that failed an assert never ran its next instruction on the B300, H200 or A100 (T1135,
`hardware/index/collectives-exit.md`), and lanes of a warp at two aligned barriers hang or fault
(`hardware/index/collectives-aligned.md`). -/
inductive Fails (env : Env R L) (s : TState R) : StepOut L → TState R → Prop
  | error {g i} (left : Pick) (line : env.code[s.pc]? = some (g, i)) (stuck : ∀ r b, ¬Valid env s r b) :
      Fails env s (.fail ⟨[], []⟩) (s.past env i left)
  | unset {g i r b full regs} (line : env.code[s.pc]? = some (g, i)) (stuck : ∀ r b, ¬Valid env s r b)
      (fill : ∀ d n, s.regs d = some n → full d = some n) (does : Valid env { s with regs := full } r b)
      (left : ∀ d ∉ i.dsts, regs d = s.regs d) : Fails env s r.fail { b with regs }

/-- **The thread relation**: the line at `s` has a step, or it fails. -/
def Next (env : Env R L) (s : TState R) (r : StepOut L) (s' : TState R) : Prop := Valid env s r s' ∨ Fails env s r s'

end Lachesis
