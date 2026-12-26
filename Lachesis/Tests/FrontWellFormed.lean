import Front.Prog

/-!
# Decisions on ill-formed instructions and their controls

A refusal makes a program unloadable. Verdicts assume ptxas accepts the program (`SURFACE.md`). For instance
`exit.L2::cache_hint 0;` passes the reader but ptxas rejects it (S:26582).
Each rule a check added or generalized is decided here on both sides, and an unsized one-dimensional array with
an initializer is laid out with the initializer's length (`Vars.of`, S:4147–4149). The witnesses are the litmus
files a check kept from (`litmus/memory/st-shared-v4-u64-ill-formed-refused`,
`litmus/mbarrier/arrive-shared-cluster-register-destination-ill-formed-refused`,
`litmus/memory/ld-v2-duplicate-destination-register-undefined`,
`litmus/memory/decl-unsized-initialized-array-sized-by-initializer`). rule, a special register read by
`mov` or `cvt` alone, is decided here too.
-/

open Lachesis.PTX Lachesis.Front

namespace Lachesis.PTX.WellFormedProbes

/-- How the front end takes a kernel text: `read`, `refused` (by name) or `fail`. -/
def verdict (src : String) : String :=
  match decodeKernelText src with
  | .ok _ => "read"
  | .error m => if m.startsWith "refused" then "refused" else "fail"

/-- A kernel's code as the front end decodes it, or its message. -/
def kcode (src : String) : String := match decodeKernelText src with
  | .ok d => reprStr d.body
  | .error e => e

/-- An entry with a shared tile and mbarrier and 64-bit, 32-bit registers, running `body`. -/
def kern (body : String) : String :=
  ".version 9.0\n.target sm_100a\n.address_size 64\n.visible .entry k(.param .u64 p)\n{\n" ++
  "  .reg .b64 %rd<8>;\n  .reg .b32 %r<8>;\n  .reg .pred %p<4>;\n  .reg .b128 %h;\n" ++
  "  .shared .align 32 .u64 tile[4];\n  .shared .align 8 .b64 bar;\n" ++
  "  ld.param.u64 %rd1, [p];\n" ++ body ++ "  ret;\n}\n"

-- the base is read
#guard verdict (kern "") == "read"

-- S:3441–3444, S:3539–3544. The bf16 forms use bit-size registers, as required by both assemblers.
#guard verdict (kern "  .reg .bf16 v;\n  mov.b16 v, 0;\n") == "fail"
#guard verdict (kern "  .reg .bf16x2 v;\n  mov.b32 v, 0;\n") == "fail"
#guard verdict (kern "  .reg .b16 v;\n  mov.b16 v, 0;\n  add.rn.bf16 v, v, v;\n") == "read"
#guard verdict (kern "  .reg .b32 v;\n  mov.b32 v, 0;\n  add.rn.bf16x2 v, v, v;\n") == "read"

-- The former ReadProbes statements now fail for the corresponding reason.
#guard kcode (kern "  .reg .b16 %h11;\n  cvt.tf32.f16 %r1, %h11;\n") ==
  "cvt to .tf32 is from .f32 by .rn or .rz (S:19634-19635): `cvt.tf32.f16`"
#guard kcode (kern ("  .reg .b64 %rd11;\n" ++
  "  cp.async.bulk.tensor.2d.global.shared::cta.bulk_group.cta_group::1 [%rd1, {%r1, %r2}], [%rd11];\n")) ==
  "refused: ill-formed: .cta_group without an mbarrier (S:22387): `cp.async.bulk.tensor.2d.global.shared::cta.bulk_group.cta_group::1`"

-- Neither CTA group on a bulk tensor store. The group qualifies an mbarrier completion (S:22387–22393).
#guard verdict (kern "  cp.async.bulk.tensor.1d.global.shared::cta.bulk_group [%rd1, {0}], [tile];\n") == "read"
#guard verdict (kern "  cp.async.bulk.tensor.1d.global.shared::cta.bulk_group.cta_group::1 [%rd1, {0}], [tile];\n") == "refused"
#guard verdict (kern "  cp.async.bulk.tensor.1d.global.shared::cta.bulk_group.cta_group::2 [%rd1, {0}], [tile];\n") == "refused"
#guard verdict (kern "  cp.async.bulk.tensor.1d.shared::cta.global.mbarrier::complete_tx::bytes.cta_group::1 [tile], [%rd1, {0}], [bar];\n") == "read"

/-- An entry whose parameter carries the `.ptr` hint `attr`. -/
def ptrKern (attr : String) : String :=
  s!".version 9.0\n.target sm_100a\n.address_size 64\n.visible .entry k(.param .u64 {attr} p)\n\{\n  ret;\n}\n"

-- A kernel parameter's `.ptr` hint is read and dropped (S:3157–3184; `headDecl`), its space and alignment the words
-- after it; `.ptr .const` is refused, a pointer into `.const`, which no window holds (`headDecl`), and a word the hint
-- does not take fails the parameter
#guard verdict (ptrKern ".ptr .global .align 16") == "read" && verdict (ptrKern ".ptr .shared") == "read"
#guard verdict (ptrKern ".ptr .align 8") == "read"
#guard verdict (ptrKern ".ptr .const .align 8") == "refused"
#guard verdict (ptrKern ".ptr .param") == "fail" && verdict (ptrKern ".ptr .align 8 .align 16") == "fail"

-- A 256-bit access, .v4 of a 64-bit type, only on .global or a generic address (S:17886–17889, S:18387–18389;
-- ptxas 13.3: "global state space expected for feature '256 bit wide load/store'")
#guard verdict (kern "  st.shared.v4.u64 [tile], {%rd2, %rd3, %rd4, %rd5};\n") != "read"
#guard verdict (kern "  ld.shared.v4.u64 {%rd2, %rd3, %rd4, %rd5}, [tile];\n") != "read"
#guard verdict (kern "  ld.shared::cta.v4.f64 {%rd2, %rd3, %rd4, %rd5}, [tile];\n") != "read"
-- every space but .global and generic, not only .shared{::cta} (ptxas 13.3 rejects each)
#guard verdict (kern "  ld.shared::cluster.v4.u64 {%rd2, %rd3, %rd4, %rd5}, [%rd1];\n") != "read"
#guard verdict (kern "  ld.local.v4.u64 {%rd2, %rd3, %rd4, %rd5}, [%rd1];\n") != "read"
#guard verdict (kern "  st.local.v4.u64 [%rd1], {%rd2, %rd3, %rd4, %rd5};\n") != "read"
#guard verdict (kern "  ld.param.v4.u64 {%rd2, %rd3, %rd4, %rd5}, [%rd1];\n") != "read"
#guard verdict (kern "  st.global.v4.u64 [%rd1], {%rd2, %rd3, %rd4, %rd5};\n") == "read"
#guard verdict (kern "  ld.global.v4.b64 {%rd2, %rd3, %rd4, %rd5}, [%rd1];\n") == "read"
-- `.v8`, a 256-bit access of eight 32-bit elements, on .global or a generic address, by `ld`, `ld.global.nc` and `st`
-- (S:17880–17884, S:18120–18124, S:18381–18385); in another space, of another type, or of another count, not read
#guard verdict (kern "  ld.global.v8.b32 {%r0, %r1, %r2, %r3, %r4, %r5, %r6, %r7}, [%rd1];\n") == "read"
#guard verdict (kern "  ld.global.nc.v8.f32 {%r0, %r1, %r2, %r3, %r4, %r5, %r6, %r7}, [%rd1];\n") == "read"
#guard verdict (kern "  ld.v8.u32 {%r0, %r1, %r2, %r3, %r4, %r5, %r6, %r7}, [%rd1];\n") == "read"
#guard verdict (kern "  st.global.v8.s32 [%rd1], {%r0, %r1, %r2, %r3, %r4, %r5, %r6, %r7};\n") == "read"
#guard verdict (kern "  ld.relaxed.gpu.global.v8.b32 {%r0, %r1, %r2, %r3, %r4, %r5, %r6, %r7}, [%rd1];\n") == "read"
#guard verdict (kern "  ld.shared.v8.b32 {%r0, %r1, %r2, %r3, %r4, %r5, %r6, %r7}, [tile];\n") == "refused"
#guard verdict (kern "  st.local.v8.b32 [%rd1], {%r0, %r1, %r2, %r3, %r4, %r5, %r6, %r7};\n") == "refused"
#guard verdict (kern "  ld.param.v8.b32 {%r0, %r1, %r2, %r3, %r4, %r5, %r6, %r7}, [p];\n") == "refused"
#guard verdict (kern "  ld.global.v8.b64 {%rd0, %rd1, %rd2, %rd3, %rd4, %rd5, %rd6, %rd7}, [%rd1];\n") == "refused"
#guard verdict (kern "  ld.global.v8.b32 {%r0, %r1, %r2, %r3}, [%rd1];\n") == "fail"
-- a generic `.v8` address is a global one, as a generic `.v4.b64`'s is (S:17880–17889)
#guard kcode (kern "  ld.v8.b32 {%r0, %r1, %r2, %r3, %r4, %r5, %r6, %r7}, [%rd1];\n") ==
  kcode (kern "  ld.global.v8.b32 {%r0, %r1, %r2, %r3, %r4, %r5, %r6, %r7}, [%rd1];\n")
#guard kcode (kern "  st.v8.b32 [%rd1], {%r0, %r1, %r2, %r3, %r4, %r5, %r6, %r7};\n") ==
  kcode (kern "  st.global.v8.b32 [%rd1], {%r0, %r1, %r2, %r3, %r4, %r5, %r6, %r7};\n")
-- the decode counts the floating-point operations it reads without a rounding modifier (D-UNF), a marked one not
#guard (decodeKernelText (kern "  add.f32 %r2, %r3, %r4;\n  mul.rn.f32 %r2, %r2, %r4;\n  sub.f32 %r2, %r2, %r4;\n")).toOption.map (·.warned.unfused) == some 2
#guard verdict (kern "  ld.v4.u64 {%rd2, %rd3, %rd4, %rd5}, [%rd1];\n") == "read"
-- 128 bits on .shared are read: .v4 of a 32-bit type, .v2 of a 64-bit one
#guard verdict (kern "  ld.shared.v4.u32 {%r2, %r3, %r4, %r5}, [tile];\n") == "read"
#guard verdict (kern "  st.shared.v2.u64 [tile], {%rd2, %rd3};\n") == "read"

-- A special register is read by `mov` (each form) or `cvt` alone (S:46520–46521; ptxas 13.3: "Special register
-- argument not allowed for instruction 'setp'"): any other instruction reading one is refused, whatever the register
-- (launched or not) and whatever the operand (an ALU source, a stored value)
#guard verdict (kern "  setp.ne.u32 %p1, %tid.x, 0;\n") != "read"
#guard verdict (kern "  add.u32 %r1, %clock, 1;\n") != "read"
#guard verdict (kern "  st.global.u32 [%rd1], %laneid;\n") != "read"
#guard verdict (kern "  mov.u32 %r1, %tid.x;\n") == "read"
-- a special register in a vector operand is not read
#guard verdict (kern "  mov.b64 %rd2, {%tid.x, %tid.y};\n") != "read"
#guard verdict (kern "  mov.b64 {%r1, %r2}, %clock64;\n") != "read"
#guard verdict (kern "  cvt.u64.u32 %rd2, %tid.x;\n") == "read"
-- `cvt` in each form, the packed one too: the text names `cvt` (S:46520–46521), though ptxas 13.3 refuses a special
-- register converted to a floating-point type ("Special register argument not allowed for instruction 'cvt'"; it
-- builds `cvt.u64.u32 %rd2, %clock` and `cvt.u16.u32`); the model follows the text, the simpler
#guard verdict (kern "  .reg .f32 %f<4>;\n  cvt.rn.f16x2.f32 %r1, %tid.x, %f1;\n") == "read"

-- An arrive on .shared::cluster returns no state: its destination is the sink (S:29441, S:29443, S:29485–29487;
-- ptxas 13.3: "Sink '_' is expected as a destination operand for instruction 'mbarrier.arrive' with '.shared::cluster'")
#guard verdict (kern "  mbarrier.arrive.release.cta.shared::cluster.b64 %rd2, [bar];\n") != "read"
#guard verdict (kern "  mbarrier.arrive.expect_tx.release.cta.shared::cluster.b64 %rd2, [bar], 16;\n") != "read"
#guard verdict (kern "  mbarrier.arrive.release.cta.shared::cluster.b64 _, [bar];\n") == "read"
#guard verdict (kern "  mbarrier.arrive.release.cta.shared::cta.b64 %rd2, [bar];\n") == "read"
#guard verdict (kern "  mbarrier.arrive.release.cta.shared::cta.b64 _, [bar];\n") == "read"

-- The registers an instruction writes are distinct (`writesDistinct`): a destination vector naming a register twice is
-- undefined (S:5683–5685), so not read; one rule for
-- every instruction (`clusterlaunchcontrol.query_cancel`'s vector, which no per-instruction rule covered, included)
#guard verdict (kern "  ld.global.v2.u32 {%r2, %r2}, [%rd1];\n") != "read"
#guard verdict (kern "  ld.global.v2.u32 {%r2, %r3}, [%rd1];\n") == "read"
#guard verdict (kern "  clusterlaunchcontrol.query_cancel.get_first_ctaid.v4.b32.b128 {%r1, %r1, %r2, %r3}, %h;\n") != "read"
#guard verdict (kern "  clusterlaunchcontrol.query_cancel.get_first_ctaid.v4.b32.b128 {%r1, %r4, %r2, %r3}, %h;\n") == "read"
#guard verdict (kern "  mov.b64 {%r2, %r2}, %rd2;\n") != "read"
#guard verdict (kern "  mov.b64 {%r2, %r3}, %rd2;\n") == "read"
-- `setp`'s second destination `p|q`, the negated comparison (S:15706–15707): read (`Tests/Alu.lean`), under a guard
-- naming `p` too (`setp_guard`); a guard naming `q`, which `p`'s line precedes, is refused (`readStmt`)
#guard verdict (kern "  setp.eq.u32 %p1|%p2, %r2, %r3;\n") == "read"
#guard verdict (kern "  @%p1 setp.eq.u32 %p1|%p2, %r2, %r3;\n") == "read"
#guard verdict (kern "  @%p2 setp.eq.u32 %p1|%p2, %r2, %r3;\n") == "refused"
#guard verdict (kern "  @%p2 setp.eq.u32 %p1|%p3, %r2, %r3;\n") == "read"

-- `.noftz` on `atom` and `red` as the operation and type give it (`AtomOp.noftz`): required at `.add` of a 16-bit
-- floating-point type (S:27367–27391, S:27506–27510; ptxas 13.3: "'.noftz' modifier required for instruction 'atom'
-- with type '.f16'"), and `.add.noftz.f32` (S:27503–27505, PTX 9.4), which no kernel, litmus or outside file writes
-- and ptxas 13.3 rejects ("Illegal modifier '.noftz' for instruction 'red'"), not in the typed syntax
-- `bar.cta.sync` = `bar.sync` = `barrier.cta.sync.aligned` (S:26755–26757; ptxas 13.3 assembles both), `bar.cta.arrive`
-- likewise; `bar.warp.sync` is another instruction
#guard verdict (kern "  bar.cta.sync 0;\n") == "read"
#guard verdict (kern "  bar.cta.arrive 1, 64;\n") == "read"
#guard verdict (kern "  bar.sync 0;\n") == "read"

def kernH (body : String) : String := kern ("  .reg .b16 %rs<4>;\n" ++ body)
#guard verdict (kernH "  atom.global.add.noftz.f16 %rs1, [%rd1], %rs2;\n") == "read"
#guard verdict (kernH "  atom.global.add.f16 %rs1, [%rd1], %rs2;\n") != "read"
#guard verdict (kern "  red.global.add.noftz.f16x2 [%rd1], %r1;\n") == "read"
#guard verdict (kern "  red.global.add.f16x2 [%rd1], %r1;\n") != "read"
#guard verdict (kern "  red.global.add.f32 [%rd1], %r1;\n") == "read"
#guard verdict (kern "  red.global.add.noftz.f32 [%rd1], %r1;\n") != "read"

-- `ld`'s sink `_` element only in a `.v4` of a 64-bit type (S:17902–17908): a scalar sink (ptxas 13.3 rejects it too:
-- "Result discard mode is not allowed for instruction 'ld'") and a `.v2` one (ptxas takes it) refused
-- refused by name in a `.v4` too (`Instr.ld` reads each element)
#guard verdict (kern "  ld.global.v4.u64 {_, %rd2, _, _}, [%rd1];\n") == "refused"
#guard verdict (kern "  ld.global.v4.f64 {%rd2, _, _, %rd3}, [%rd1];\n") == "refused"
#guard verdict (kern "  ld.v4.u64 {_, %rd2, _, _}, [%rd1];\n") == "refused"
#guard verdict (kern "  ld.global.u64 _, [%rd1];\n") != "read"
#guard verdict (kern "  ld.global.v2.u64 {_, %rd2}, [%rd1];\n") != "read"
#guard verdict (kern "  ld.global.v4.u32 {_, %r2, %r3, %r4}, [%rd1];\n") != "read"

-- Every well-formedness rule refuses through the parser: a literal of the wrong type (Table 26, S:7952–8015)
#guard verdict (kern "  add.f32 %r2, %r3, 1;\n") != "read"

-- A `.pred` type fits no bit-size register (`DataTy.fitsReg` reads the register's kind; `cvt`, `ld` and `st` take no
-- `.pred` type, S:19677–19679, S:17802–17816), where its stated 8-bit width had fitted an 8-bit one; an
-- integer type fits its own width's register and a wider one (S:8053–8067)
#guard verdict (kern "  .reg .b8 %rb;\n  cvt.rn.pred.f32 %rb, %r2;\n") != "read"
#guard verdict (kern "  .reg .b8 %rb;\n  cvt.u32.u8 %r2, %rb;\n") == "read"
#guard verdict (kern "  .reg .b8 %rb;\n  cvt.u8.u32 %rb, %r2;\n") == "read"
#guard verdict (kern "  cvt.u32.u8 %r2, %r3;\n") == "read"

-- `.u128` and `.s128` are not PTX's (Table 8, S:3376–3402: integers to 64 bits, bits to 128): no type is spelled so
-- (`types`; a check: the type had held both), so neither parses; `.b128` does
theorem no_u128_s128 : types.lookup "u128" = none ∧ types.lookup "s128" = none := by decide
#guard verdict (kern "  ld.global.u128 %h, [%rd1];\n") != "read"
#guard verdict (kern "  ld.global.s128 %h, [%rd1];\n") != "read"
#guard verdict (kern "  ld.global.b128 %h, [%rd1];\n") == "read"
-- `shl`, `shr`, `bfi`, `bfe` take no type wider than 64 bits: their types are within `i16to64`, so no `.b128` one parses and
-- the decode guards none; of the narrower ones, only those PTX's tables give are well formed: `shl.b16`–`.b64` (S:16699),
-- `shr` also `.u` and `.s` (S:16739–16741), `bfi.b32`, `.b64` (S:10563; the parser takes `bfi`'s `.b` types only),
-- `bfe.{u,s}{32,64}` (S:10496–10497)
#guard verdict (kern "  shl.b128 %h, %h, 1;\n") != "read"
#guard verdict (kern "  bfi.b128 %h, %h, %h, 1, 2;\n") != "read"
#guard verdict (kern "  shl.u32 %r1, %r2, 1;\n") != "read"
#guard verdict (kern "  .reg .b8 %rb<4>;\n  shr.u8 %rb1, %rb2, 1;\n") != "read"
#guard verdict (kern "  .reg .b16 %rs<4>;\n  bfe.u16 %rs1, %rs2, 1, 2;\n") != "read"
#guard verdict (kern "  bfe.b32 %r1, %r2, 1, 2;\n") != "read"
#guard verdict (kern "  .reg .b16 %rs<4>;\n  bfi.b16 %rs1, %rs2, %rs3, 1, 2;\n") != "read"
#guard verdict (kern "  bfi.u32 %r1, %r2, %r3, 1, 2;\n") != "read"
#guard verdict (kern "  shr.u32 %r1, %r2, 1;\n") == "read"
#guard verdict (kern "  shl.b32 %r1, %r2, 1;\n") == "read"
#guard verdict (kern "  .reg .b16 %rs<4>;\n  shl.b16 %rs1, %rs2, 1;\n") == "read"
#guard verdict (kern "  shl.b64 %rd1, %rd2, 1;\n") == "read"
#guard verdict (kern "  .reg .b16 %rs<4>;\n  shr.s16 %rs1, %rs2, 1;\n") == "read"
#guard verdict (kern "  bfe.u64 %rd1, %rd2, 1, 2;\n") == "read"
#guard verdict (kern "  bfi.b32 %r1, %r2, %r3, 1, 2;\n") == "read"

/-- The byte size `Vars.of` gives the first variable of `d`. -/
def sizeOf (d : Decl) : Option Nat :=
  match Vars.of [d] (d.items.map (·.id)) with
  | .ok V => V.vars[0]?.map (·.size)
  | .error _ => none

-- An omitted first extent with an initializer is the initializer's length (S:4147–4149): `x[] = {1, 2}` is two
-- `.u32`; `z[2] = {1}` two elements as written (an incomplete list, S:4165–4167)
#guard sizeOf { space := "global", ty := .u 32, items := [{ name := "x", dims := [none], init := some [1, 2] }] } == some 8
#guard sizeOf { space := "global", ty := .u 32, items := [{ name := "x", dims := [some 2], init := some [1] }] } == some 8
-- A list nests as its declaration (S:4162–4163) and nested lists are not parsed: a flat list for a multi-dimensional
-- or vector array is not laid out (ptxas 13.3 rejects `x[][2] = {1, 2, 3}` and `.v2 .u32 x[] = {1, 2, 3, 4}`: "Initial
-- value type mismatch"; `.v2 .u32 a[2] = {1, 2, 3, 4}`: "Greater number of elements in array initializer")
#guard sizeOf { space := "global", ty := .u 32, items := [{ name := "x", dims := [none, some 2], init := some [1, 2, 3] }] } == none
#guard sizeOf { space := "global", vec := 2, ty := .u 32, items := [{ name := "x", dims := [none], init := some [1, 2, 3, 4] }] } == none
#guard sizeOf { space := "global", vec := 2, ty := .u 32, items := [{ name := "x", dims := [some 2], init := some [1, 2, 3, 4] }] } == none
#guard sizeOf { space := "global", ty := .u 32, items := [{ name := "x", dims := [some 2, some 2], init := some [1, 2, 3, 4] }] } == none
-- a vector variable's list stays laid out: `.v4 .u32 v = {1, 2, 3, 4}` is 16 bytes
#guard sizeOf { space := "global", vec := 4, ty := .u 32, items := [{ name := "x", init := some [1, 2, 3, 4] }] } == some 16

/-! ## `tcgen05` forms

A `tcgen05.ld`/`st` vector has the size Tables 59 and 61 give, `.pack::16b` and `.unpack::16b` included, and none past
128 registers (`store-16x256b-x64`, kept as `litmus/tcgen05/store-16x256b-x64-not-permitted`); a form
the front end does not hold is refused by its name. -/

/-- `n` copies of `r`, comma-separated, in braces. -/
def vecOf (r : String) (n : Nat) : String := "{" ++ ", ".intercalate (List.replicate n r) ++ "}"

/-- `%q0`, …, `%q(n−1)` in braces: distinct destinations. -/
def qsOf (n : Nat) : String := "{" ++ ", ".intercalate ((List.range n).map (s!"%q{·}")) ++ "}"

/-- `kern` with 256 more 32-bit registers `%q`. -/
def kernQ (body : String) : String := kern ("  .reg .b32 %q<256>;\n" ++ body)

-- Table 61 (S:42001–42067): `.16x256b.x32` is 128 registers, `.x64` NA (ptxas 13.3: "Modifier .x64 not allowed for
-- instruction tcgen05.st with shape '.16x256b'"); a vector of another size than the table's is ill-formed too
#guard verdict (kern s!"  tcgen05.st.sync.aligned.16x256b.x32.b32 [%r1], {vecOf "%r2" 128};\n") == "read"
#guard verdict (kern s!"  tcgen05.st.sync.aligned.16x256b.x64.b32 [%r1], {vecOf "%r2" 256};\n") != "read"
#guard verdict (kern s!"  tcgen05.st.sync.aligned.16x256b.x32.b32 [%r1], {vecOf "%r2" 127};\n") != "read"
-- Table 59 (S:41764–41826): `.16x128b.x64` is 128 registers, `.x128` NA; `.16x64b.x128` is 128
#guard verdict (kernQ s!"  tcgen05.ld.sync.aligned.16x128b.x64.b32 {qsOf 128}, [%r1];\n") == "read"
#guard verdict (kernQ s!"  tcgen05.ld.sync.aligned.16x128b.x128.b32 {qsOf 256}, [%r1];\n") != "read"
#guard verdict (kernQ s!"  tcgen05.ld.sync.aligned.16x64b.x128.b32 {qsOf 128}, [%r1];\n") == "read"
-- `.unpack::16b` keeps the table's size: PTX's example (S:42120) names two registers for `.16x128b.x1` (ptxas 13.3 takes
-- it), one is ill-formed; `.pack::16b` belongs to `ld` and `.unpack::16b` to `st` (S:41686–41689)
#guard verdict (kern "  tcgen05.st.sync.aligned.16x128b.x1.unpack::16b.b32 [%r1], {%r2, %r3};\n") == "read"
#guard verdict (kern "  tcgen05.st.sync.aligned.16x128b.x1.unpack::16b.b32 [%r1], {%r2};\n") != "read"
#guard verdict (kern "  tcgen05.ld.sync.aligned.32x32b.x2.pack::16b.b32 {%r2, %r3}, [%r1];\n") == "read"
#guard verdict (kern "  tcgen05.ld.sync.aligned.32x32b.x2.unpack::16b.b32 {%r2, %r3}, [%r1];\n") != "read"
#guard verdict (kern "  tcgen05.st.sync.aligned.32x32b.x2.pack::16b.b32 [%r1], {%r2, %r3};\n") != "read"
-- `tcgen05.ld.red.….f32` (S:41711–41724): of `.32x32b` or `.16x32bx2`, of `.x2` or more (S:41843–41844), without
-- `.pack::16b`, `.min` or `.max` of `.f32`; ptxas 13.3 rejects each form not read here. An integer type and
-- `.spcompress` are refused by name
#guard verdict (kern "  tcgen05.ld.red.sync.aligned.32x32b.x2.max.abs.NaN.f32 {%r2, %r3}, %r4, [%r1];\n") == "read"
#guard verdict (kern "  tcgen05.ld.red.sync.aligned.16x32bx2.x2.min.f32 {%r2, %r3}, %r4, [%r1], 2;\n") == "read"
#guard verdict (kern "  tcgen05.ld.red.sync.aligned.32x32b.x1.max.f32 {%r2}, %r4, [%r1];\n") != "read"
#guard verdict (kern "  tcgen05.ld.red.sync.aligned.16x64b.x2.max.f32 {%r2, %r3}, %r4, [%r1];\n") != "read"
#guard verdict (kern "  tcgen05.ld.red.sync.aligned.32x32b.x2.pack::16b.max.f32 {%r2, %r3}, %r4, [%r1];\n") != "read"
#guard verdict (kern "  tcgen05.ld.red.sync.aligned.32x32b.x2.max.ftz.f32 {%r2, %r3}, %r4, [%r1];\n") != "read"
#guard verdict (kern "  tcgen05.ld.red.sync.aligned.32x32b.x2.max.b32 {%r2, %r3}, %r4, [%r1];\n") != "read"
#guard verdict (kern "  tcgen05.ld.sync.aligned.32x32b.x2.max.b32 {%r2, %r3}, [%r1];\n") != "read"
#guard verdict (kern "  tcgen05.ld.red.sync.aligned.32x32b.x2.max.u32 {%r2, %r3}, %r4, [%r1];\n") == "refused"
#guard verdict (kern "  tcgen05.ld.red.spcompress.sync.aligned.32x32b.x4.max.sp::2:4.f32.b2 {%r2}, {%r3, %r4}, %r1, [%r1];\n") == "refused"
-- `tcgen05.commit`'s `.sync_restrict::shared::read::mma::a`: refused by name; its multicast mask's width
-- `::32b` (S:45150–45156): read
#guard verdict (kern "  tcgen05.commit.cta_group::1.mbarrier::arrive::one.sync_restrict::shared::read::mma::a.shared::cluster.b64 [bar];\n") == "refused"
#guard verdict (kern "  tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.multicast::cluster::32b.b64 [bar], %r2;\n") == "read"
#guard verdict (kern "  tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [bar];\n") == "read"
#guard verdict (kern "  tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [%r1+8];\n") == "read"
-- generic addressing of a barrier, which PTX permits (S:45158–45160, S:29145): read (`mbMem`); a `.shared` variable
-- named in a generic address fails, as in any access (an access of `bar` in another state space)
#guard verdict (kern "  tcgen05.commit.cta_group::1.mbarrier::arrive::one.b64 [%rd1];\n") == "read"
#guard verdict (kern "  mbarrier.init.b64 [%rd1], 1;\n") == "read"
#guard verdict (kern "  tcgen05.commit.cta_group::1.mbarrier::arrive::one.b64 [bar];\n") == "fail"
#guard verdict (kern "  mbarrier.init.b64 [bar], 1;\n") == "fail"
#guard verdict (kern "  mbarrier.init.shared::cta.b64 [bar], 1;\n") == "read"

-- Forms ptxas 13.3 rejects, refused as PTX's text gives them: `cvta`'s and `mapa`'s sizes `.u32`, `.u64`
-- (S:19549, S:20536); at `.f64` no `.sat`, `.NaN`, `.full`, `.approx` or `.ftz` but in `rcp`, `setp` and `set` included
-- (`ArithMod.f64Ok`, S:15673, S:15769); a third `min` or `max` source only at `.f32`
-- (S:12399, S:12531); `rcp`, `ex2` and `lg2` in their syntax's forms: `.approx` or (`rcp`) a rounding modifier, at `.f32`,
-- `rcp` also `.rnd.f64` and `.approx.ftz.f64`, `ex2` also `.f16` without `.ftz` and `.bf16` with it (S:12663–12667,
-- S:12748, S:12778, S:13335, S:13398, S:13419, S:13477, S:14516–14520); no scalar `.e4m3` or `.e5m2`, which no instruction
-- read takes alone (S:19677–19680): the parser rejects it; no floating-point
-- literal as a shift count (S:16703, S:16627)
#guard verdict (kern "  .reg .b16 %rs<4>;\n  cvta.global.u16 %rs1, %rs2;\n") != "read"
#guard verdict (kern "  cvta.global.u32 %r1, %r2;\n") == "read"
#guard verdict (kern "  cvta.global.u64 %rd1, %rd2;\n") == "read"
#guard verdict (kern "  .reg .b16 %rs<4>;\n  mapa.shared::cluster.u16 %rs1, %rs2, 1;\n") != "read"
#guard verdict (kern "  mapa.shared::cluster.u32 %r1, %r2, 1;\n") == "read"
#guard verdict (kern "  mapa.shared::cluster.u64 %rd1, %rd2, 1;\n") == "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  abs.ftz.f64 %fd1, %fd2;\n") != "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  neg.ftz.f64 %fd1, %fd2;\n") != "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  rcp.rn.ftz.f64 %fd1, %fd2;\n") != "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  abs.f64 %fd1, %fd2;\n") == "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  abs.ftz.f32 %f1, %f2;\n") == "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  add.ftz.f64 %fd1, %fd2, %fd3;\n") != "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  mul.rn.sat.f64 %fd1, %fd2, %fd3;\n") != "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  fma.rn.ftz.f64 %fd1, %fd2, %fd3, %fd1;\n") != "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  min.NaN.f64 %fd1, %fd2, %fd3;\n") != "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  add.rn.f64 %fd1, %fd2, %fd3;\n") == "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  add.rn.ftz.sat.f32 %f1, %f2, %f3;\n") == "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  rcp.approx.ftz.f64 %fd1, %fd2;\n") == "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  rcp.approx.f64 %fd1, %fd2;\n") != "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  div.approx.ftz.f64 %fd1, %fd2, %fd3;\n") != "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  div.full.f64 %fd1, %fd2, %fd3;\n") != "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  div.rn.f64 %fd1, %fd2, %fd3;\n") == "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  div.approx.ftz.f32 %f1, %f2, %f3;\n") == "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  setp.eq.ftz.f64 %p1, %fd1, %fd2;\n") != "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  set.eq.ftz.u32.f64 %r1, %fd1, %fd2;\n") != "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  setp.eq.f64 %p1, %fd1, %fd2;\n") == "read"
-- `set`'s destination: an integer type from every source, `.f32` from `.f32` or `.f64` alone, a packed type from itself
#guard ["u32.f16", "s32.bf16"].all fun t => verdict (kern s!"  .reg .b16 %rs<4>;\n  set.eq.{t} %r1, %rs1, %rs2;\n") == "read"
#guard ["f32.f16", "f32.bf16"].all fun t => verdict (kern s!"  .reg .b16 %rs<4>;\n  set.eq.{t} %r1, %rs1, %rs2;\n") == "refused"
#guard ["u32.f32", "f32.f32", "s32.f16x2", "f16x2.f16x2", "bf16x2.bf16x2"].all fun t =>
  verdict (kern s!"  set.eq.{t} %r1, %r2, %r3;\n") == "read"
#guard ["f32.f16x2", "f16x2.bf16x2", "bf16x2.f32"].all fun t => verdict (kern s!"  set.eq.{t} %r1, %r2, %r3;\n") == "refused"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  set.eq.f32.f64 %r1, %fd1, %fd2;\n") == "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  setp.eq.ftz.f32 %p1, %f1, %f2;\n") == "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  min.f64 %fd1, %fd2, %fd3, %fd1;\n") != "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  min.f64 %fd1, %fd2, %fd3;\n") == "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  min.f32 %f1, %f2, %f3, %f1;\n") == "read"
#guard verdict (kern "  .reg .b16 %rs<4>;\n  min.f16 %rs1, %rs2, %rs3, %rs1;\n") != "read"
#guard verdict (kern "  .reg .b16 %rs<4>;\n  min.f16 %rs1, %rs2, %rs3;\n") == "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  neg.approx.ftz.f64 %fd1, %fd2;\n") != "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  ex2.approx.ftz.f64 %fd1, %fd2;\n") != "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  ex2.f64 %fd1, %fd2;\n") != "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  lg2.approx.f64 %fd1, %fd2;\n") != "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  lg2.f64 %fd1, %fd2;\n") != "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  ex2.f32 %f1, %f2;\n") != "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  lg2.ftz.f32 %f1, %f2;\n") != "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  ex2.approx.sat.f32 %f1, %f2;\n") != "read"
#guard verdict (kern "  .reg .b16 %rs<4>;\n  lg2.approx.f16 %rs1, %rs2;\n") != "read"
#guard verdict (kern "  .reg .b16 %rs<4>;\n  ex2.approx.ftz.f16 %rs1, %rs2;\n") != "read"
#guard verdict (kern "  .reg .b16 %rs<4>;\n  ex2.approx.bf16 %rs1, %rs2;\n") != "read"
#guard verdict (kern "  ex2.approx.tf32 %r1, %r2;\n") != "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  ex2.approx.ftz.f32 %f1, %f2;\n") == "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  ex2.approx.f32 %f1, %f2;\n") == "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  lg2.approx.f32 %f1, %f2;\n") == "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  lg2.approx.ftz.f32 %f1, %f2;\n") == "read"
#guard verdict (kern "  .reg .b16 %rs<4>;\n  ex2.approx.f16 %rs1, %rs2;\n") == "read"
#guard verdict (kern "  .reg .b16 %rs<4>;\n  ex2.approx.ftz.bf16 %rs1, %rs2;\n") == "read"
#guard verdict (kern "  .reg .b16 %rs<4>;\n  lg2.approx.ftz.bf16 %rs1, %rs2;\n") != "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  ex2.rn.f32 %f1, %f2;\n") != "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  lg2.rz.f32 %f1, %f2;\n") != "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  rcp.f32 %f1, %f2;\n") != "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  rcp.approx.sat.f32 %f1, %f2;\n") != "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  rcp.full.f32 %f1, %f2;\n") != "read"
#guard verdict (kern "  .reg .b16 %rs<4>;\n  rcp.approx.f16 %rs1, %rs2;\n") != "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  rcp.approx.f32 %f1, %f2;\n") == "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  rcp.rz.ftz.f32 %f1, %f2;\n") == "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  rcp.rn.f64 %fd1, %fd2;\n") == "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  sqrt.f32 %f1, %f2;\n") != "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  sqrt.f64 %fd1, %fd2;\n") != "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  sqrt.approx.f64 %fd1, %fd2;\n") != "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  sqrt.approx.ftz.f64 %fd1, %fd2;\n") != "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  sqrt.rn.ftz.f64 %fd1, %fd2;\n") != "read"
#guard verdict (kern "  .reg .b16 %rs<4>;\n  sqrt.rn.f16 %rs1, %rs2;\n") != "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  sqrt.approx.ftz.f32 %f1, %f2;\n") == "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  sqrt.rp.ftz.f32 %f1, %f2;\n") == "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  sqrt.rn.f64 %fd1, %fd2;\n") == "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  rsqrt.f32 %f1, %f2;\n") != "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  rsqrt.f64 %fd1, %fd2;\n") != "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  rsqrt.rn.f32 %f1, %f2;\n") != "read"
#guard verdict (kern "  .reg .b16 %rs<4>;\n  rsqrt.approx.f16 %rs1, %rs2;\n") != "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  rsqrt.approx.ftz.f32 %f1, %f2;\n") == "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  rsqrt.approx.f64 %fd1, %fd2;\n") == "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  rsqrt.approx.ftz.f64 %fd1, %fd2;\n") == "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  .reg .b8 %rb<4>;\n  cvt.rn.satfinite.e4m3.f32 %rb1, %f1;\n") != "read"
#guard verdict (kern "  .reg .b8 %rb<4>;\n  add.rn.e4m3 %rb1, %rb2, %rb3;\n") != "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  .reg .b16 %rs<4>;\n  cvt.rn.satfinite.e4m3x2.f32 %rs1, %f1, %f2;\n") == "read"
-- `cvt` with `.ftz` and `.sat` (S:19623–19638, S:19677–19679, S:20009–20012, S:20086–20090, S:20106–20107)
#guard verdict (kern "  .reg .f32 %f<4>;\n  .reg .b16 %rs<4>;\n  cvt.rn.ftz.f16.f32 %rs1, %f1;\n") == "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  .reg .b16 %rs<4>;\n  cvt.ftz.f32.f16 %f1, %rs1;\n") == "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  .reg .f64 %fd<4>;\n  cvt.rn.ftz.f32.f64 %f1, %fd1;\n") == "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  cvt.rzi.ftz.s32.f32 %r1, %f1;\n") == "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  cvt.rzi.ftz.s32.f64 %r1, %fd1;\n") != "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  .reg .b16 %rs<4>;\n  cvt.rn.ftz.f16.f64 %rs1, %fd1;\n") != "read"
#guard verdict (kern "  .reg .b16 %rs<4>;\n  cvt.ftz.u32.u16 %r1, %rs1;\n") != "read"
-- S:19635,19674. Even exact 1.0 must survive conversion for the high-bit reader of an MMA (S:3458–3464): read since
-- `Fmt.round` places the code above the 13 low bits (T1660; `Tests/Cvt.lean`'s `tf32_round`), where a former lowering
-- returned 0x1fc00. The .ftz spelling, which ptxas 13.3 rejects, is not read.
#guard verdict (kern "  cvt.rn.tf32.f32 %r1, 0f3f800000;\n") == "read"
#guard verdict (kern "  cvt.f32.tf32 %r1, %r2;\n") == "refused"
#guard verdict (kern "  cvt.f32.f32 %r1, %r2;\n") == "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  cvt.rn.ftz.tf32.f32 %r1, %f1;\n") != "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  cvt.rn.ftz.f16x2.f32 %r1, %f1, %f2;\n") != "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  .reg .b16 %rs<4>;\n  cvt.rn.satfinite.ftz.f16.f32 %rs1, %f1;\n") != "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  .reg .b16 %rs<4>;\n  cvt.rn.sat.f16.f32 %rs1, %f1;\n") == "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  cvt.sat.f64.f64 %fd1, %fd2;\n") == "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  .reg .b16 %rs<4>;\n  cvt.rn.sat.bf16.f32 %rs1, %f1;\n") != "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  cvt.rn.sat.tf32.f32 %r1, %f1;\n") != "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  cvt.rn.sat.f16x2.f32 %r1, %f1, %f2;\n") != "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  .reg .b16 %rs<4>;\n  cvt.rn.satfinite.sat.f16.f32 %rs1, %f1;\n") != "read"
#guard verdict (kern "  shf.l.wrap.b32 %r1, %r2, %r3, 0f3F800000;\n") != "read"
#guard verdict (kern "  shl.b32 %r1, %r2, 0f3F800000;\n") != "read"
#guard verdict (kern "  shf.l.wrap.b32 %r1, %r2, %r3, 1;\n") == "read"
-- "Predicate variables may only be declared in the register state space" (S:4101): refused where it is laid out
#guard (match Vars.of [{ space := "global", ty := .pred, items := [{ name := "x" }] }] ["x"] with
  | .error e => e.startsWith "refused" | .ok _ => false)
#guard sizeOf { space := "global", ty := .b 8, items := [{ name := "x" }] } == some 1

/-! ## `brx.idx` and `.branchtargets` (#879): `.u32` register index, named refusals, block scope -/

-- Honest forward/backward `.branchtargets` and guarded/unguarded `brx.idx` (S:26371–26406, S:48777–48784)
#guard verdict (kern "  L0:\n  TB: .branchtargets L0, L1;\n  brx.idx %r1, TB;\n  @%p1 brx.idx %r2, TB;\n  L1:\n") == "read"
-- Outer `.branchtargets` visible in an inner block (S:26277–26280, S:26395) and sibling reuse of a table name
#guard verdict (kern "  TB: .branchtargets L0;\n  {\n    brx.idx %r1, TB;\n  }\n  L0:\n") == "read"
#guard verdict (kern "  {\n    TB: .branchtargets L0;\n    brx.idx %r1, TB;\n  }\n  {\n    TB: .branchtargets L0;\n    brx.idx %r2, TB;\n  }\n  L0:\n") == "read"

-- Named refusal: `brx.idx.uni` (S:26387, T1286); the `.branchtargets` range shorthand `N<k>` (S:48786–48788) is read
#guard verdict (kern "  TB: .branchtargets L0;\n  brx.idx.uni %r1, TB;\n  L0:\n") == "refused"
#guard verdict (kern "  TB: .branchtargets L0;\n  @%p1 brx.idx.uni %r1, TB;\n  L0:\n") == "refused"
#guard verdict (kern "  L0:\n  L1:\n  TB: .branchtargets L<2>;\n  brx.idx %r1, TB;\n") == "read"

-- Index operand must be a 32-bit register (`.bits 32`, S:26391): immediate, 64-bit, predicate, special reg rejected
#guard verdict (kern "  TB: .branchtargets L0;\n  brx.idx 0, TB;\n  L0:\n") != "read"
#guard verdict (kern "  TB: .branchtargets L0;\n  brx.idx %rd2, TB;\n  L0:\n") != "read"
#guard verdict (kern "  TB: .branchtargets L0;\n  brx.idx %p1, TB;\n  L0:\n") != "read"
#guard verdict (kern "  TB: .branchtargets L0;\n  brx.idx %laneid, TB;\n  L0:\n") != "read"

-- Closed sibling block's `.branchtargets` is out of scope (`T1438` `resq/q3a_bt_sibling`), and an inner `.branchtargets`
-- named as an enclosing block's label hides it inside its block only: `bra $L5` outside reaches the label, `brx.idx`
-- inside goes through the table, as with the table renamed (ptxas 13.3 accepts the text)
#guard verdict (kern "  {\n    TB: .branchtargets L0;\n  }\n  brx.idx %r1, TB;\n  L0:\n") != "read"
def hidden : String :=
  kern "  bra $L5;\n  {\n    $L5: .branchtargets L0;\n    brx.idx %r1, $L5;\n  }\n  $L5:\n  st.global.u32 [%rd1], 1;\n  L0:\n"
#guard verdict hidden == "read" && kcode hidden == kcode (hidden.replace "$L5: .branchtargets" "TB: .branchtargets"
  |>.replace "%r1, $L5;" "%r1, TB;")
#guard kcode hidden != kcode (hidden.replace "bra $L5;" "bra L0;")

-- (`bra` to a table and `brx.idx` through a plain label are not read: `Tests/Ins.lean`'s `brx_sort_decode`)
-- a sibling block's closed `.branchtargets` (T1438 `resq/q3a_bt_sibling`) and an empty one (S:48777) are not read
#guard verdict (kern "  {\n  TB: .branchtargets L0;\n  }\n  brx.idx %r1, TB;\n  L0:\n") != "read"
#guard verdict (kern "  TB: .branchtargets ;\n  L0:\n") != "read"
#guard verdict (kern "  TB: .branchtargets L0;\n  brx.idx %r1, TB;\n  L0:\n") == "read"

-- `copysign` permits only plain `.f32` and `.f64` (S:11575–11603)
#guard verdict (kern "  .reg .f32 %f<4>;\n  copysign.f32 %f1, %f2, %f3;\n") == "read"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  copysign.f64 %fd1, %fd2, %fd3;\n") == "read"
#guard verdict (kern "  .reg .f16 %hf<4>;\n  copysign.f16 %hf1, %hf2, %hf3;\n") != "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  copysign.ftz.f32 %f1, %f2, %f3;\n") != "read"
#guard verdict (kern "  .reg .f32 %f<4>;\n  copysign.rn.f32 %f1, %f2, %f3;\n") != "read"
#guard verdict (kern "  copysign.b32 %r1, %r2, %r3;\n") != "read"

-- Function prototypes and calls other than the CUDA runtime's (`Front.runtime`, D-RT) are refused (S:48558, S:26441–26467).
#guard verdict (".version 9.4\n.target sm_100a\n.address_size 64\n.extern .func f () .noreturn;\n.visible .entry k() { ret; }\n") == "refused"
#guard verdict (kern "  call f;\n") == "refused"
#guard verdict (kern "  call.uni f;\n") == "refused"
#guard verdict (kern "  call %rd1;\n") == "refused"

-- Each supported collective requires an integer membermask (S:17328, S:26856, S:28386, S:28563, S:28685), a literal
-- converted to 32 bits (S:2409–2412).
#guard ["bar.warp.sync ", "shfl.sync.idx.b32 %r1, %r2, %r3, %r4, ", "vote.sync.all.pred %p1, %p2, ",
        "elect.sync %r1|%p1, ", "redux.sync.add.u32 %r1, %r2, "].all fun op =>
  let test := fun m => verdict (kern (".reg .f32 %f1;\n.reg .s32 %i;\n" ++ op ++ m ++ ";\n"))
  (["%r5", "%i", "-1", "0x1ffffffff"].all fun m => test m == "read") &&
  (["%f1", "0fFFFFFFFF", "tile", "tile+4"].all fun m => test m == "refused")

-- A predicate source may be a literal, as ptxas 13.0 takes one (`Front.predSrcOf`).
#guard ["vote.sync.all.pred %p1, 1, -1", "barrier.cta.red.and.pred %p1, 0, 1"].all fun l => verdict (kern (l ++ ";\n")) == "read"

#guard verdict (kern "ret.uni;\n") == "refused"
#guard verdict (kern "L: .callprototype _ .noreturn;\n") == "refused"
#guard verdict (kern "L: .calltargets k;\n") == "refused"
#guard verdict (kern "lop3.b32 %r1, %r2, %r3, %r4, 1;\n") == "read"
#guard verdict (kern "lop3.or.b32 %r1|%p1, %r2, %r3, %r4, 1, %p2;\n") == "read"
#guard verdict (kern "lop3.and.b32 _|%p1, %r2, %r3, %r4, 1, %p2;\n") == "read"
#guard verdict (kern "atom.global.add.noftz.f32 %r1, [%rd1], %r2;\n") == "refused"
#guard verdict (kern "red.global.add.noftz.f32 [%rd1], %r2;\n") == "refused"
#guard verdict (kern "cp.reduce.async.bulk.global.shared::cta.bulk_group.add.noftz.f32 [%rd1], [tile], 16;\n") == "refused"

-- `atom`, `red` and `cp.reduce` read their type and operation alike (`atomOp`): `exch` and `cas` are `atom`'s alone, and
-- `cp.reduce` refuses `.min` and `.max` on `.f16` by name.
#guard verdict (kern "atom.global.exch.b32 %r1, [%rd1], %r2;\n") == "read"
#guard verdict (kern "red.global.exch.b32 [%rd1], %r2;\n") == "fail"
#guard verdict (kern "cp.reduce.async.bulk.global.shared::cta.bulk_group.exch.b32 [%rd1], [tile], 16;\n") == "fail"
#guard verdict (kern "cp.reduce.async.bulk.global.shared::cta.bulk_group.and.b32 [%rd1], [tile], 16;\n") == "read"
#guard verdict (kern "cp.reduce.async.bulk.global.shared::cta.bulk_group.add.noftz.f16 [%rd1], [tile], 16;\n") == "read"
#guard verdict (kern "cp.reduce.async.bulk.global.shared::cta.bulk_group.add.f16 [%rd1], [tile], 16;\n") == "fail"
#guard verdict (kern "cp.reduce.async.bulk.global.shared::cta.bulk_group.min.f16 [%rd1], [tile], 16;\n") == "refused"
#guard verdict (kern "cp.reduce.async.bulk.global.shared::cta.bulk_group.min.f32 [%rd1], [tile], 16;\n") == "fail"

#guard ["atom", "red"].all fun op =>
  let dst := if op == "atom" then "%r1, " else ""
  let test := fun sp => verdict (kern (op ++ sp ++ ".add.f32 " ++ dst ++ "[%rd1], %r2;\n"))
  test "" == "refused" && test ".global" == "read" && test ".shared" == "read"

-- A count, a size or an offset read as a literal (`natLit?`): a negative one is refused at each reader, each keeping its
-- range.
#guard ["cp.async.wait_group ", "cp.async.bulk.wait_group "].all fun op =>
  verdict (kern (op ++ "1;\n")) == "read" && verdict (kern (op ++ "-1;\n")) == "refused"
#guard verdict (kern "mbarrier.init.shared::cta.b64 [bar], 1;\n") == "read"
#guard verdict (kern "mbarrier.init.shared::cta.b64 [bar], -1;\n") == "refused"
#guard verdict (kern "cp.async.ca.shared.global [tile], [%rd1], 4;\n") == "read"
#guard verdict (kern "cp.async.ca.shared.global [tile], [%rd1], 2;\n") == "fail"
#guard verdict (kern "cp.async.ca.shared.global [tile], [%rd1], -4;\n") == "refused"
#guard verdict (kern "setmaxnreg.inc.sync.aligned.u32 -8;\n") == "refused"

#print axioms no_u128_s128

end Lachesis.PTX.WellFormedProbes
