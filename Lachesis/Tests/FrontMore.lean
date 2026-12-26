import Tests.FrontForms
import Tools.Runner

/-!
# Front-end readings production kernels need

Each reading a check adds, decided on kernel texts and litmus programs on both sides: what it reads, compared with
the program it means, the values it gives (`Runner.summary`: the faults found and whether the outcome is admitted), and
the neighbours it still does not read.

* **`call` to a CUDA runtime function** (D-RT, `Front.runtime`): `vprintf` no line, `__assertfail` a `trap`; their
  `.extern .func` prototypes read and dropped; any other `.func`, one the module defines included, and any other callee
  refused by name.
* **`brkpt`** (S:46281–46299): a `trap`.
* **`%envreg<32>`** (S:47557–47585): any 32-bit value (`varying`).
* **`redux.sync.{min,max}{.abs}{.NaN}.f32`** (S:28554–28555, S:28575–28584): the `.f32` pick over the lanes, `.abs` of
  absolute values, the canonical NaN of an all-NaN reduction, a lone lane's included, or, under `.NaN`, of one meeting a
  NaN; every reduction folds its offers from the operation's identity (`reduxOf`).
* **`.weak .entry`** (S:49894–49899): the entry, as `.visible .entry` is; linkage decides only a link of several modules.
* **`isspacep`** (S:19469–19493): `.local`, `.shared{::cta}`, `.shared::cluster` the windows `genericWindow` gives,
  `.global` the generic space outside the shared and `.local` ones (`isspacep_global`), in a cluster of `x`, `y` and `z`
  too (`isspacep_blocks`);
  `.global`, `.param`, `.const` and a `.u32` address refused by name.
* **A generic mbarrier address** (S:29144–29146 and each form's like sentence; `Front.mbMem`): converted by
  `cvta.to`'s lines (`cvtaInto`) to the window PTX names, `.shared::cta` (`mbarrier_generic`, also in a `try_wait`
  loop), the cluster's for `expect_tx`, `complete_tx` and `tcgen05.commit`; an address outside it, a peer CTA's
  included (`mbarrier_generic_peer`), undefined. **Generic `mapa.u64`** (S:20543–20549): `cvta.to.shared::cluster`,
  `mapa`, `cvta.shared::cluster` (`mapa_generic`); `.u32` refused by name.
* **`min`/`max` `.xorsign.abs`** (S:12544–12551, S:14305–14353): the pick of absolute values, its sign the sources'
  sign bits' xor; under `.NaN` a NaN element the canonical NaN, unflipped (T1682).
* **`min`/`max` `.abs` of three sources** (S:12399, S:12531, S:12456–12466): the pick of the three absolute values (T1684).
* **Decimal floating-point literals** (S:2433–2442): read where the type holds the value exactly; refused where it would
  round.
* **`cvt.{rni,rzi,rmi,rpi}` between floating-point types of one size** (S:19974–19994): read, rounding to an integral
  value (`Float.Arith.rint`; its values in `Tests/Cvt.lean`); from another size or an integer, not read.
-/

open Lachesis Lachesis.PTX Lachesis.Front Lachesis.PTX.FormProbes Runner

namespace Lachesis.PTX.MoreProbes

/-! ## `call` to a CUDA runtime function, and its prototypes -/

/-- The runtime's prototypes as nvcc emits them (in PyTorch's TMA scatter-add kernel and, for `vprintf`, a CuTe kernel,
among the kernels studied). -/
def protos : String :=
  ".extern .func  (.param .b32 func_retval0) vprintf\n(\n  .param .b64 vprintf_param_0,\n  .param .b64 vprintf_param_1\n)\n;\n" ++
  ".extern .func __assertfail\n(\n  .param .b64 __assertfail_param_0,\n  .param .b64 __assertfail_param_1,\n" ++
  "  .param .b32 __assertfail_param_2,\n  .param .b64 __assertfail_param_3,\n  .param .b64 __assertfail_param_4\n)\n;\n"

/-- A module with the prototypes, running `body`. -/
def pkern (body : String) : String := head ++ protos ++ entry body

/-- A `vprintf` call block as nvcc emits it, the call line `call`. -/
def printBlock (call : String) : String :=
  "  {\n  .param .b64 param0;\n  .param .b64 param1;\n  .param .b32 retval0;\n  st.param.b64 [param1], %rd1;\n" ++
  "  st.param.b64 [param0], %rd1;\n" ++ call ++ "  }\n  add.u32 %r1, %r1, 1;\n"

/-- An `__assertfail` call block, the call line `call`. -/
def assertBlock (call : String) : String :=
  "  {\n  .param .b64 param0;\n  .param .b64 param1;\n  .param .b32 param2;\n  .param .b64 param3;\n  .param .b64 param4;\n" ++
  "  st.param.b64 [param0], %rd1;\n  st.param.b64 [param1], %rd1;\n  st.param.b32 [param2], 15;\n" ++
  "  st.param.b64 [param3], %rd1;\n  st.param.b64 [param4], 1;\n" ++ call ++ "  }\n"

-- the prototypes alone are read and dropped: the module's code is the one without them
#guard verdict (pkern "") == "read"
#guard kcode (pkern "") == kcode (kern "")
-- `vprintf` is no line: the block's code is the block's without the call
#guard verdict (pkern (printBlock "  call.uni (retval0), vprintf, (param0, param1);\n")) == "read"
#guard kcode (pkern (printBlock "  call.uni (retval0), vprintf, (param0, param1);\n")) == kcode (pkern (printBlock ""))
#guard kcode (pkern (printBlock "  call (retval0), vprintf, (param0, param1);\n")) == kcode (pkern (printBlock ""))
-- `__assertfail` is `trap`, unguarded and guarded
#guard verdict (pkern (assertBlock "  call.uni __assertfail, (param0, param1, param2, param3, param4);\n")) == "read"
#guard kcode (pkern (assertBlock "  call.uni __assertfail, (param0, param1, param2, param3, param4);\n")) ==
  kcode (pkern (assertBlock "  trap;\n"))
#guard kcode (pkern ("  setp.eq.u32 %p1, %r1, 0;\n" ++ assertBlock "  @%p1 call.uni __assertfail, (param0, param1, param2, param3, param4);\n")) ==
  kcode (pkern ("  setp.eq.u32 %p1, %r1, 0;\n" ++ assertBlock "  @%p1 trap;\n"))
-- a guarded `vprintf` lowers to no line, its guard read by none: refused (`readStmt`)
#guard verdict (pkern ("  setp.eq.u32 %p1, %r1, 0;\n" ++ printBlock "  @%p1 call.uni (retval0), vprintf, (param0, param1);\n")) == "refused"
-- any other callee, a direct one or an indirect call's register, refused by name; so is any other prototype
#guard verdict (pkern "  call.uni f, (%rd1);\n") == "refused"
#guard verdict (pkern (printBlock "  call.uni (retval0), %rd1, (param0, param1), proto;\n")) == "refused"
#guard verdict (head ++ ".extern .func  (.param .b64 r) malloc\n(\n  .param .b64 n\n)\n;\n" ++ entry "") == "refused"
#guard verdict (head ++ ".extern .func vprintf (.param .b64 a, .param .b64 b)\n" ++ entry "") == "fail"
-- a function of the module's own (S:48558), at any linkage: `f` writes `t` only where `a = 0`, so its second call returns
-- a register that this call never wrote (S:2989–2991), where one numbering of its registers would give the first call's 7
#guard ["", ".visible ", ".weak "].all fun l => verdict (head ++ l ++ ".func (.reg .b32 r) f(.reg .b32 a)\n{\n" ++
  "  .reg .b32 t;\n  .reg .pred p;\n  setp.eq.u32 p, a, 0;\n  @p mov.b32 t, 7;\n  mov.b32 r, t;\n  ret;\n}\n" ++
  entry "  mov.b32 %r1, 0;\nL:\n  call (%r2), f, (%r1);\n  add.u32 %r1, %r1, 1;\n  setp.lt.u32 %p1, %r1, 2;\n  @%p1 bra L;\n") ==
  "refused"
-- a call's `.param` variable (`Bind.frame`): its address taken, or a kernel parameter written, refused by name; so is
-- a guarded `st.param` (S:18340–18341)
#guard verdict (pkern "  {\n  .param .b64 param0;\n  mov.u64 %rd2, param0;\n  }\n") == "refused"
#guard verdict (pkern "  st.param.b64 [p], %rd1;\n") == "refused"
#guard verdict (pkern "  {\n  .param .b64 param0;\n  setp.eq.u32 %p1, %r1, 0;\n  @%p1 st.param.b64 [param0], %rd1;\n  }\n") == "refused"
-- a runtime callee with an operand after its argument list (an indirect call's table) is not read
#guard verdict (pkern (printBlock "  call.uni (retval0), vprintf, (param0, param1), proto;\n")) == "fail"
-- a register or another variable as the return or an argument (S:26466–26467) refused by name: a register's value
-- would be dropped; a literal or an undeclared name not covered
#guard verdict (pkern (printBlock "  call.uni (%r1), vprintf, (param0, param1);\n")) == "refused"
#guard verdict (pkern (printBlock "  call.uni (retval0), vprintf, (%rd1, param1);\n")) == "refused"
#guard verdict (pkern (assertBlock "  call.uni __assertfail, (param0, param1, 15, param3, param4);\n")) == "fail"
#guard verdict (pkern (assertBlock "  call.uni __assertfail, (param0, param1, param2, p, param4);\n")) == "refused"
#guard verdict (pkern (assertBlock "  call.uni __assertfail, (param0, param1, param2, tile, param4);\n")) == "refused"
#guard verdict (pkern (assertBlock "  call.uni __assertfail, (param0, param1, param2, nosuch, param4);\n")) == "fail"

/-- A failed `assert` in a litmus program: the run reaching `__assertfail` is undefined (`Instr.trap`), the one
branching around it clean (`litmus/operands/assertfail-*`). -/
def assertLitmus (flag : Nat) : String :=
  s!"name assert\nexpect bad\nblock 1\ndecl .global .u32 x = {flag};\ndecl .global .u32 y;\nthread 0 0\n" ++
  "  ld.global.u32 %r0, [x];\n  setp.ne.u32 %p0, %r0, 0;\n  @%p0 bra OK;\n" ++
  "  {\n  .param .b32 param0;\n  st.param.b32 [param0], %r0;\n  call.uni __assertfail, (param0);\n  }\n" ++
  "  OK:\n  st.global.u32 [y], 1;\nfinal y = 1\n"

/-- Reached, the trap makes the program undefined (which admits every outcome, `Runner.verdictOfFound`); branched
around, clean. Wrong readings separated: `__assertfail` as no line (no fault); as `exit` (no fault, the store not
admitted). -/
theorem assert_reached_bad : summary (assertLitmus 0) = some (["undefined"], true) ∧
    summary (assertLitmus 1) = some ([], true) := by native_decide

/-! ## `brkpt` -/

#guard verdict (kern "  brkpt;\n") == "read"
#guard kcode (kern "  brkpt;\n") == kcode (kern "  trap;\n")
#guard kcode (kern "  setp.eq.u32 %p1, %r1, 0;\n  @%p1 brkpt;\n") == kcode (kern "  setp.eq.u32 %p1, %r1, 0;\n  @%p1 trap;\n")
#guard verdict (kern "  brkpt %r1;\n") == "fail"
#guard verdict (kern "  brkpt.uni;\n") == "fail"

/-! ## `%envreg<32>` -/

-- any 32-bit value, as the counters `varying` lists (no source read)
#guard kins (kern "  mov.u32 %r1, %envreg0;\n") |>.any (· matches .alu (.any 32 0) _ [])
#guard kins (kern "  mov.b32 %r1, %envreg31;\n") |>.any (· matches .alu (.any 32 0) _ [])
#guard verdict (kern "  mov.u32 %r1, %envreg32;\n") == "fail"
#guard verdict (kern "  mov.u64 %rd1, %envreg1;\n") == "fail"
#guard verdict (kern "  add.u32 %r1, %envreg1, 1;\n") == "fail"
-- a declaration naming one is refused (`Decl.of`)
#guard verdict (kern "  .reg .b32 %envreg3;\n") == "refused"
-- S:4283–4298. Each expanded name counts. ptxas 12.9 and 13.3 read back the value written to %envreg0.
#guard verdict (kern "  .reg .b32 %envreg<1>;\n  mov.u32 %envreg0, 5;\n  mov.u32 %r1, %envreg0;\n") == "refused"
#guard verdict (kern "  .reg .b32 %other<1>;\n  mov.u32 %other0, 5;\n  mov.u32 %r1, %other0;\n") == "read"

/-! ## `redux.sync` on `.f32`, and every reduction's lone offer -/

/-- Lanes 0 and 1, one body (`JOIN`), reduce `a` and `b` by `redux.sync.op.f32` (`op` its qualifiers), lane 0 storing
the result to `s`; the outcome `s = v`. -/
def reduxF (op : String) (a b v : Nat) : String :=
  s!"name redux.sync.{op}.f32\nexpect allowed\nblock 2\ndecl .global .u32 s;\nthread 0 0\n  JOIN:\n" ++
  s!"  mov.u32 %r3, %tid.x;\n  setp.eq.u32 %p0, %r3, 0;\n  @%p0 mov.b32 %r1, {a};\n  @!%p0 mov.b32 %r1, {b};\n" ++
  s!"  redux.sync.{op}.f32 %r2, %r1, 0xffffffff;\n  @%p0 st.global.u32 [s], %r2;\nthread 0 1\n  bra JOIN;\nfinal s = {v}\n"

/-- The pick over the lanes (1.0 above -2.0; +0 above -0), a NaN giving way, an all-NaN reduction the canonical NaN
`0x7FFFFFFF`, under `.NaN` a NaN the canonical one, under `.abs` of absolute values. Wrong readings separated: the
integer `max` (`-2.0`'s bits are the larger), a NaN absorbing without `.NaN`, a NaN's payload kept, `.abs` dropped
(`-3.0` the lesser), `.abs` keeping the sign. -/
theorem redux_f32_values :
    ([((reduxF "max" 0x3F800000 0xC0000000 0x3F800000), ([], true)),
     ((reduxF "max" 0x3F800000 0xC0000000 0xC0000000), ([], false)),
     ((reduxF "min" 0x3F800000 0xC0000000 0xC0000000), ([], true)),
     ((reduxF "max" 0x00000000 0x80000000 0x00000000), ([], true)),
     ((reduxF "min" 0x00000000 0x80000000 0x80000000), ([], true)),
     ((reduxF "max" 0x7FC00001 0xC0000000 0xC0000000), ([], true)),
     ((reduxF "max" 0x7FC00001 0xFFC00002 0x7FFFFFFF), ([], true)),
     ((reduxF "max" 0x7FC00001 0xFFC00002 0x7FC00001), ([], false)),
     ((reduxF "max.NaN" 0x7FC00001 0x3F800000 0x7FFFFFFF), ([], true)),
     ((reduxF "min.abs" 0xC0400000 0x40000000 0x40000000), ([], true)),
     ((reduxF "max.abs" 0xC0400000 0x40000000 0x40400000), ([], true)),
     ((reduxF "max.abs.NaN" 0xC0400000 0x40000000 0x40400000), ([], true))] : List (String × List String × Bool)).all
      (fun (t, v) => summary t == some v) = true := by native_decide

/-- One lane alone (`block 1`) reduces `a` by `redux.sync.op.ty` and traps where the result is `v`. -/
def reduxLone (op ty : String) (a v : Nat) : String :=
  s!"name redux.sync.{op}.{ty}, one lane\nexpect allowed\nblock 1\nthread 0 0\n  mov.b32 %r1, {a};\n" ++
  s!"  redux.sync.{op}.{ty} %r2, %r1, 0xffffffff;\n  setp.eq.u32 %p1, %r2, {v};\n  @%p1 trap;\n"

/-- A lone offer passes through the operation from its identity (`reduxOf`). witness (item 7): a lone NaN
under `.max.f32` gives the canonical NaN (S:28583–28584), so the trap is reached; under `.NaN` too (S:28580–28581); a
lone number is itself, −0, −∞ and +∞ included, under `.abs` its magnitude; each integer operation's lone offer is
itself, its identity never showing. Wrong readings separated: a lone offer kept unchanged (the NaN's payload, no
trap), the identity's NaN or infinity showing through (−0 made +0, −∞ under `.max.NaN`), a fold from 0 (`min.u32` and
`and` give 0), from the wrong extreme (`max.s32` of −2^31 gives 0), and the offer combined with itself (`add` doubles,
`xor` gives 0). -/
theorem redux_lone_values :
    ([(reduxLone "max" "f32" 0x7FC00001 0x7FFFFFFF, (["undefined"], true)),
      (reduxLone "max" "f32" 0x7FC00001 0x7FC00001, ([], true)),
      (reduxLone "max.NaN" "f32" 0x7FC00001 0x7FFFFFFF, (["undefined"], true)),
      (reduxLone "min.abs" "f32" 0xC0400000 0x40400000, (["undefined"], true)),
      (reduxLone "max" "f32" 0x80000000 0x80000000, (["undefined"], true)),
      (reduxLone "max" "f32" 0x80000000 0x00000000, ([], true)),
      (reduxLone "max.NaN" "f32" 0xFF800000 0xFF800000, (["undefined"], true)),
      (reduxLone "min.NaN" "f32" 0x7F800000 0x7F800000, (["undefined"], true)),
      (reduxLone "min" "f32" 0x3F800000 0x3F800000, (["undefined"], true)),
      (reduxLone "add" "u32" 7 7, (["undefined"], true)),
      (reduxLone "add" "u32" 7 14, ([], true)),
      (reduxLone "min" "u32" 5 5, (["undefined"], true)),
      (reduxLone "min" "u32" 5 0, ([], true)),
      (reduxLone "min" "s32" 0x7FFFFFFF 0x7FFFFFFF, (["undefined"], true)),
      (reduxLone "max" "s32" 0x80000000 0x80000000, (["undefined"], true)),
      (reduxLone "max" "s32" 0x80000000 0, ([], true)),
      (reduxLone "max" "u32" 0 0, (["undefined"], true)),
      (reduxLone "and" "b32" 0x0F0F 0x0F0F, (["undefined"], true)),
      (reduxLone "and" "b32" 0x0F0F 0, ([], true)),
      (reduxLone "or" "b32" 6 6, (["undefined"], true)),
      (reduxLone "xor" "b32" 6 6, (["undefined"], true)),
      (reduxLone "xor" "b32" 6 0, ([], true))] : List (String × List String × Bool)).all
      (fun (t, v) => summary t == some v) = true := by native_decide

-- the forms PTX does not spell are not read: `.add.f32`, `.abs` on an integer type, `.f64`; `.f32` with a partial mask
-- is
#guard verdict (kern "  redux.sync.add.f32 %f1, %f2, -1;\n") == "fail"
#guard verdict (kern "  redux.sync.max.abs.u32 %r1, %r2, -1;\n") == "fail"
#guard verdict (kern "  redux.sync.max.NaN.s32 %r1, %r2, -1;\n") == "fail"
#guard verdict (kern "  .reg .f64 %fd<2>;\n  redux.sync.max.f64 %fd1, %fd0, -1;\n") == "fail"
#guard verdict (kern "  redux.sync.max.f32 %f1, %f2, 1;\n") == "read"
#guard verdict (kern "  redux.sync.max.abs.NaN.f32 %f1, %f2, -1;\n") == "read"

/-! ## `.weak .entry` -/

-- an entry's linkage names the same body (S:49866–49868, S:49894–49899): `.weak` decodes to `.visible`'s code, and so
-- does an entry with neither; `.extern .entry` with a body is not read
#guard verdict ((kern "  st.shared.u64 [tile], %rd1;\n").replace ".visible .entry" ".weak .entry") == "read" &&
  kcode ((kern "  st.shared.u64 [tile], %rd1;\n").replace ".visible .entry" ".weak .entry") ==
    kcode (kern "  st.shared.u64 [tile], %rd1;\n") &&
  kcode ((kern "  st.shared.u64 [tile], %rd1;\n").replace ".visible .entry" ".entry") ==
    kcode (kern "  st.shared.u64 [tile], %rd1;\n")
#guard verdict ((kern "").replace ".visible .entry" ".extern .entry") == "fail"

/-! ## `isspacep` -/

/-- Thread 0 asks `isspacep.space` of the generic address `a` (a line computing it into `%rd2`) and stores the answer to
`out`; the outcome `out = v`. -/
def spaceP (space a : String) (v : Nat) : String :=
  "name isspacep\nexpect allowed\nblock 1\ndecl .global .u32 out;\ndecl .shared .u32 tile;\nthread 0 0\n" ++ a ++
  s!"  isspacep.{space} %p1, %rd2;\n  selp.u32 %r1, 1, 0, %p1;\n  st.global.u32 [out], %r1;\nfinal out = {v}\n"

def localAddr (k : Nat) : String := s!"  mov.u64 %rd2, {localGeneric + k};\n"
def globalAddr : String := "  mov.u64 %rd2, out;\n"
def sharedAddr : String := "  mov.u64 %rd1, tile;\n  cvta.shared.u64 %rd2, %rd1;\n"

/-- `.local`: an address in `[localGeneric, localGeneric + slotSpace)` yes, its ends' neighbours and a
global's no; `.shared::cta` and `.shared::cluster`: the CTA's own `cvta.shared` address yes, a global or local one no.
Wrong readings separated: `.local` true of every generic address past the shared window (`localGeneric +
slotSpace`), or false of one inside it; a shared space true of a global address. -/
theorem isspacep_values :
    ([((spaceP "local" (localAddr 8) 1), ([], true)),
     ((spaceP "local" (localAddr (slotSpace - 1)) 1), ([], true)),
     ((spaceP "local" (localAddr slotSpace) 0), ([], true)),
     ((spaceP "local" "  mov.u64 %rd2, 17592186044415;\n" 0), ([], true)),
     ((spaceP "local" globalAddr 0), ([], true)),
     ((spaceP "local" globalAddr 1), ([], false)),
     ((spaceP "local" sharedAddr 0), ([], true)),
     ((spaceP "shared::cta" sharedAddr 1), ([], true)),
     ((spaceP "shared" sharedAddr 1), ([], true)),
     ((spaceP "shared::cluster" sharedAddr 1), ([], true)),
     ((spaceP "shared::cta" globalAddr 0), ([], true)),
     ((spaceP "shared::cluster" (localAddr 8) 0), ([], true))] : List (String × List String × Bool)).all
      (fun (t, v) => summary t == some v) = true := by native_decide

/-- In a cluster of two, CTA 1 asks `isspacep.space` of the generic address `a` computes into `%rd2`. -/
def clusterP (space a : String) (v : Nat) : String :=
  "name isspacep cluster\nexpect allowed\ngrid 2\ncluster 2\ndecl .global .u32 out;\nlocal .shared .u32 tile;\nthread 1 0\n" ++
  a ++ s!"  isspacep.{space} %p1, %rd2;\n  selp.u32 %r1, 1, 0, %p1;\n  st.global.u32 [out], %r1;\nfinal out = {v}\n"

/-- Rank 0's `tile` (`mapa`, generic by `cvta`). -/
def rank0 : String := "  mov.u64 %rd1, tile;\n  mapa.shared::cluster.u64 %rd3, %rd1, 0;\n  cvta.shared::cluster.u64 %rd2, %rd3;\n"

/-- The generic address `k` bytes past the cluster's shared window's start. -/
def clusterAddr (k : Nat) : String := s!"  mov.u64 %rd2, {sharedGeneric + k};\n"

/-- Rank 0's `tile`: `.shared::cluster` yes, `.shared::cta` and `.shared` (`::cta`, S:19487) no (S:19491–19493); the
cluster's window ends after its two CTAs' windows, D-LAY's: its last word yes, the next no. Wrong readings separated:
`.shared::cta` the cluster's whole window; `.shared::cluster` wider than D-LAY's window. -/
theorem isspacep_cluster :
    ([(clusterP "shared::cluster" rank0 1, ([], true)), (clusterP "shared::cta" rank0 0, ([], true)),
      (clusterP "shared::cta" rank0 1, ([], false)), (clusterP "shared" rank0 0, ([], true)),
      (clusterP "shared::cluster" (clusterAddr (2 * PTX.ctaSharedWindow - 4)) 1, ([], true)),
      (clusterP "shared::cluster" (clusterAddr (2 * PTX.ctaSharedWindow)) 0, ([], true))] :
      List (String × List String × Bool)).all (fun (t, v) => summary t == some v) = true := by native_decide

/-- In a 2×2 grid of one 2×2 cluster, CTA 3, at `(1, 1)` and of rank 3, asks `isspacep.space` of the generic address
`a` computes into `%rd2`. -/
def blockP (space a : String) (v : Nat) : String :=
  "name isspacep 2x2\nexpect allowed\ngrid 2 2 1\ncluster 2 2 1\ndecl .global .u32 out;\nlocal .shared .u32 tile;\n" ++
  "thread 3 0\n" ++ a ++
  s!"  isspacep.{space} %p1, %rd2;\n  selp.u32 %r1, 1, 0, %p1;\n  st.global.u32 [out], %r1;\nfinal out = {v}\n"

/-- Rank `r`'s `tile` (`mapa`, generic by `cvta`). -/
def rankAddr (r : Nat) : String :=
  s!"  mov.u64 %rd1, tile;\n  mapa.shared::cluster.u64 %rd3, %rd1, {r};\n  cvta.shared::cluster.u64 %rd2, %rd3;\n"

/-- **Where the branches meet: `isspacep` in a cluster of `x`, `y` and `z`** (`Clusters`, `isspacep`). For CTA 3 of a 2×2 cluster, rank 2's and rank 1's `tile` are `.shared::cluster`, not `.shared::cta`; its
own, by `mapa` or `cvta.shared`, is `.shared::cta`; the cluster's window is its four CTAs' windows: its last word yes,
the next no. Wrong readings separated: the CTA's window at its `x` index (1, where rank 1's `tile` would be its own);
the cluster's window its `x` extent's (2 CTAs, which would leave the last word out). -/
theorem isspacep_blocks :
    ([(blockP "shared::cluster" (rankAddr 2) 1, ([], true)), (blockP "shared::cta" (rankAddr 2) 0, ([], true)),
      (blockP "shared::cta" (rankAddr 1) 0, ([], true)), (blockP "shared::cta" (rankAddr 1) 1, ([], false)),
      (blockP "shared::cta" (rankAddr 3) 1, ([], true)), (blockP "shared::cta" sharedAddr 1, ([], true)),
      (blockP "shared::cluster" (clusterAddr (4 * PTX.ctaSharedWindow - 4)) 1, ([], true)),
      (blockP "shared::cluster" (clusterAddr (4 * PTX.ctaSharedWindow - 4)) 0, ([], false)),
      (blockP "shared::cluster" (clusterAddr (4 * PTX.ctaSharedWindow)) 0, ([], true))] :
      List (String × List String × Bool)).all (fun (t, v) => summary t == some v) = true := by native_decide

/-- **`isspacep.global`** (S:5655–5659, S:19487–19490): outside the cluster's shared window and the `.local` one (no
`.const` window is placed, D-LAY), the `.param` window included. In a cluster of two, CTA 1 asks of a global address, a
`.param` window address, the end of the `.local` window, the cluster's window's first word past its end (yes), and its
own `tile`, rank 0's `tile` and a `.local` address (no). Wrong readings separated: `.global` outside `.shared::cta`
only (rank 0's `tile` yes); `.global` less the `.param` window (`paramGeneric + 8` no); every address (its own `tile`
yes). -/
theorem isspacep_global :
    ([(clusterP "global" globalAddr 1, ([], true)),
      (clusterP "global" s!"  mov.u64 %rd2, {paramGeneric + 8};\n" 1, ([], true)),
      (clusterP "global" (localAddr slotSpace) 1, ([], true)),
      (clusterP "global" (clusterAddr (2 * PTX.ctaSharedWindow)) 1, ([], true)),
      (clusterP "global" sharedAddr 0, ([], true)), (clusterP "global" sharedAddr 1, ([], false)),
      (clusterP "global" rank0 0, ([], true)), (clusterP "global" rank0 1, ([], false)),
      (clusterP "global" (localAddr 8) 0, ([], true))] :
      List (String × List String × Bool)).all (fun (t, v) => summary t == some v) = true := by native_decide

-- `localGeneric - 1` is the address the fourth case names
#guard localGeneric - 1 = 17592186044415
-- `.const`, whose window the front end does not place, refused by name (`.param{::entry}` read:
-- `Tests/FrontForms.lean`); a space twice, or none, not read
#guard verdict (kern "  isspacep.global %p1, %rd1;\n") == "read"
#guard verdict (kern "  isspacep.const %p1, %rd1;\n") == "refused"
#guard verdict (kern "  isspacep.local.shared %p1, %rd1;\n") == "fail"
#guard verdict (kern "  isspacep %p1, %rd1;\n") == "fail"
-- a 32-bit address register, PTX's `.u32` source (S:19476–19477), in the 64-bit modules the front end reads (S:48416–48426),
-- refused by name; a 16-bit one refused as a register of another kind (`regNamed`), as at every operand but `ld`'s,
-- `st`'s and `cvt`'s
#guard (kcode (kern "  isspacep.local %p1, %r1;\n")).startsWith "refused: isspacep of a .u32 address"
#guard (kcode (kern "  isspacep.local %p1, %h1;\n")).startsWith "refused: %h1: a register of another kind"
-- a literal or a variable as the address, not covered
#guard verdict (kern "  isspacep.local %p1, 17592186044416;\n") == "fail"
#guard verdict (kern "  isspacep.shared %p1, tile;\n") == "fail"

/-! ## Generic mbarrier addresses and generic `mapa` -/

/-- `bar`'s generic address in `%rd2` (`cvta.shared`). -/
def barAddr : String := "  mov.u64 %rd1, bar;\n  cvta.shared.u64 %rd2, %rd1;\n"

/-- One CTA of 64 threads, 0 and 32 launched (the round of `bar.sync`), its `bar` named by the generic address `addr`'s
lines compute into `%rd2`: thread 0 initializes it, meets thread 32 at the CTA barrier, stores 7 to `x` and arrives on
it; thread 32 waits for the phase in a `try_wait` loop, loads `x` and stores it to `out`; the outcome `out = v`. The
program of `litmus/mbarrier/wait-loop-address-converted-before-query-acquires.litmus`, its addresses generic. -/
def mbGeneric (addr : String) (v : Nat) : String :=
  "name generic mbarrier\nexpect allowed\nblock 64\ndecl .global .u32 out;\nlocal .shared .u32 x;\n" ++
  "local .shared .align 8 .b64 bar;\nthread 0 0\n" ++ addr ++ "  mbarrier.init.b64 [%rd2], 1;\n  SYNC0:\n  bar.sync 0;\n" ++
  "  mov.u32 %r31, %tid.x;\n  setp.ge.u32 %p15, %r31, 32;\n  @%p15 bra AFTER1;\n  mov.u32 %r1, 7;\n" ++
  "  st.shared.u32 [x], %r1;\n  mbarrier.arrive.release.cta.b64 %rd5, [%rd2];\nthread 0 32\n  bra SYNC0;\n  AFTER1:\n" ++
  addr ++ "  L_WAIT:\n  mbarrier.try_wait.parity.acquire.cta.b64 %p1, [%rd2], 0;\n  @!%p1 bra L_WAIT;\n" ++
  s!"  ld.shared.u32 %r2, [x];\n  st.global.u32 [out], %r2;\nfinal out = {v}\n"

/-- **A generic mbarrier address** (S:29144–29146, S:29456–29458, S:29931–29933): `init`, `arrive` and a `try_wait`
loop through `bar`'s `cvta.shared` address complete, and the loop acquires (`out = 7` admitted, `0` not); `bar`'s
`.shared` offset (`mov`, no `cvta`, S:5625–5627) and a global's address lie outside the `.shared::cta` window:
undefined, and thread 32 then waits for good. Wrong readings separated: the generic address taken as a `.shared::cta`
one (the first undefined, the third clean); the loop's address lines read as a statement of their own, so the query is
a one-shot relaxed test (D-Q1) and `out = 0` admitted. -/
theorem mbarrier_generic :
    summary (mbGeneric barAddr 7) = some ([], true) ∧ summary (mbGeneric barAddr 0) = some ([], false) ∧
    ["  mov.u64 %rd2, bar;\n", globalAddr].map (fun a => (verdictOf (mbGeneric a 7)).toOption.map (·.1.faults)) =
      [some ["hang", "undefined"], some ["hang", "undefined"]] := by native_decide

/-- In a cluster of two, each CTA's thread 0 initializes its `bar` and the two meet at a cluster barrier; CTA 1's then
arrives on the generic address `addr`'s lines compute into `%rd2`, meets CTA 0 again and stores 1 to `out`. -/
def mbPeer (addr : String) : String :=
  "name generic mbarrier peer\nexpect allowed\ngrid 2\ncluster 2\ndecl .global .u32 out;\n" ++
  "local .shared .align 8 .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n" ++
  "  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\nthread 1 0\n" ++
  "  mbarrier.init.shared::cta.b64 [bar], 1;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n" ++ addr ++
  "  mbarrier.arrive.release.cta.b64 %rd5, [%rd2];\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n" ++
  "  mov.u32 %r1, 1;\n  st.global.u32 [out], %r1;\nfinal out = 1\n"

/-- Rank 0's `bar`, generic (`mapa`, then `cvta.shared::cluster`). -/
def peerBar : String := "  mov.u64 %rd1, bar;\n  mapa.shared::cluster.u64 %rd3, %rd1, 0;\n  cvta.shared::cluster.u64 %rd2, %rd3;\n"

/-- A generic `arrive` names the executing CTA's `.shared::cta` window (S:29456–29458): CTA 1's own `bar` completes,
rank 0's, in the cluster's window, is undefined, and rank 0 waits for good. Wrong reading separated: the generic
address in the cluster's window, as for `expect_tx` (S:29291–29293), which would reach rank 0's `bar`. And `expect_tx`
and `complete_tx` (S:29291–29293, S:29378–29380) through the same address reach it, where the `.shared::cta` window
would leave them undefined. -/
theorem mbarrier_generic_peer :
    summary (mbPeer barAddr) = some ([], true) ∧ (verdictOf (mbPeer peerBar)).toOption.map (·.1.faults) = some ["hang", "undefined"] ∧
    (["mbarrier.expect_tx.relaxed.cluster.b64 [%rd2], 16;", "mbarrier.complete_tx.relaxed.cluster.b64 [%rd2], 16;"].map
      fun i => summary ((mbPeer peerBar).replace "mbarrier.arrive.release.cta.b64 %rd5, [%rd2];" i)) =
      [some ([], true), some ([], true)] := by
  native_decide

-- each form that takes a generic mbarrier address reads it; `expect_tx` and `complete_tx` (S:29291–29293,
-- S:29378–29380) and `tcgen05.commit` (S:45157–45159) in the cluster's window, the others in the `.shared::cta` one
#guard ["mbarrier.init.b64 [%rd1], 1;", "mbarrier.inval.b64 [%rd1];", "mbarrier.expect_tx.b64 [%rd1], 16;",
  "mbarrier.complete_tx.b64 [%rd1], 16;", "mbarrier.arrive.b64 %rd2, [%rd1];",
  "mbarrier.arrive.expect_tx.b64 %rd2, [%rd1], 16;", "mbarrier.test_wait.parity.b64 %p1, [%rd1], %r1;",
  "mbarrier.try_wait.b64 %p1, [%rd1], %rd2;", "cp.async.mbarrier.arrive.noinc.b64 [%rd1];",
  "tcgen05.commit.cta_group::1.mbarrier::arrive::one.b64 [%rd1];"].all fun l => verdict (kern s!"  {l}\n") == "read"
#guard (kins (kern "  mbarrier.expect_tx.b64 [%rd1+8], 16;\n")).any (· matches .mbTx _ _ .cluster _ _)
#guard (kins (kern "  mbarrier.arrive.b64 %rd2, [%rd1+8];\n")).any (· matches .arrive _ (.sp .shared) _ _ _ _)
-- a generic `try_wait` loop is one wait, its address lines before it
#guard (kins (kern "  L:\n  mbarrier.try_wait.parity.b64 %p1, [%rd1], 0;\n  @!%p1 bra L;\n")).any (· matches .waitLoop ..)

/-- In a cluster of two, CTA 1 stores 0 to its `tile` and the CTAs meet at a cluster barrier; CTA 0 stores 5 through
`mapa.u64` of the generic address `addr`'s lines compute into `%rd2` and rank `r`; they meet again and CTA 1 loads its
`tile` into `out`; the outcome `out = v`. -/
def mapaGeneric (addr : String) (r v : Nat) : String :=
  "name generic mapa\nexpect allowed\ngrid 2\ncluster 2\ndecl .global .u32 out;\nlocal .shared .u32 tile;\n" ++
  "thread 0 0\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n" ++ addr ++ s!"  mapa.u64 %rd3, %rd2, {r};\n" ++
  "  mov.u32 %r1, 5;\n  st.u32 [%rd3], %r1;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\nthread 1 0\n" ++
  "  mov.u32 %r1, 0;\n  st.shared.u32 [tile], %r1;\n  barrier.cluster.arrive;\n  barrier.cluster.wait;\n" ++
  "  barrier.cluster.arrive;\n  barrier.cluster.wait;\n  ld.shared.u32 %r2, [tile];\n" ++
  s!"  st.global.u32 [out], %r2;\nfinal out = {v}\n"

/-- **Generic `mapa`** (S:20543–20549): of CTA 0's `tile` (`cvta.shared`) and rank 1, the generic address of rank 1's
`tile`, so the store lands there (`out = 5` admitted, `0` not); of rank 0, its own; of a global address, undefined,
and the peer waits for good. Wrong readings separated: `d` the executing CTA's address (`a` itself: `out = 0`, and the
global store clean); `d` the `.shared::cluster` address, not generic (the generic store would not reach rank 1's
`tile`). -/
theorem mapa_generic :
    summary (mapaGeneric sharedAddr 1 5) = some ([], true) ∧ summary (mapaGeneric sharedAddr 1 0) = some ([], false) ∧
    summary (mapaGeneric sharedAddr 0 0) = some ([], true) ∧
    (verdictOf (mapaGeneric globalAddr 1 5)).toOption.map (·.1.faults) = some ["hang", "undefined"] := by native_decide

-- a generic `.u32`, whose address would not hold a generic one (S:48416–48426), refused by name
#guard verdict (kern "  mapa.u64 %rd2, %rd1, 1;\n") == "read"
#guard verdict (kern "  mapa.u32 %r2, %r1, 1;\n") == "refused"

/-! ## `min`/`max` `.xorsign.abs` -/

/-- Thread 0 computes `op.type a, b` (two 32-bit patterns) into `out`; the outcome `out = v`. -/
def xs (op : String) (a b v : Nat) : String :=
  s!"name xorsign\nexpect allowed\nblock 1\ndecl .global .u32 out;\nthread 0 0\n  mov.b32 %r1, {a};\n  mov.b32 %r2, {b};\n" ++
  s!"  {op} %r3, %r1, %r2;\n  st.global.u32 [out], %r3;\nfinal out = {v}\n"

/-- `.f32`: `max.xorsign.abs(-5, 3)` is -5, `(-5, -3)` +5, `min.xorsign.abs(-5, 3)` -3. `.bf16x2`, each half: `(2,
-3)` gives -3 and `(-1, 1)` -1; `.f16x2` with `.ftz` alike. (A NaN source's `abs` is an open value, which the checker
tries over the written values only; the NaN cases are decided on the computations below.) Wrong readings separated: no
`.abs` (`(-5, 3)` gives -3), the first source's sign (`(-5, -3)` gives -5), the sign not set (+5 for `(-5, 3)`), the
halves' signs crossed. -/
theorem xorsign_values :
    ([((xs "max.xorsign.abs.f32" 0xC0A00000 0x40400000 0xC0A00000), ([], true)),
     ((xs "max.xorsign.abs.f32" 0xC0A00000 0x40400000 0xC0400000), ([], false)),
     ((xs "max.xorsign.abs.f32" 0xC0A00000 0xC0400000 0x40A00000), ([], true)),
     ((xs "max.xorsign.abs.f32" 0xC0A00000 0xC0400000 0xC0A00000), ([], false)),
     ((xs "min.xorsign.abs.f32" 0xC0A00000 0x40400000 0xC0400000), ([], true)),
     ((xs "max.xorsign.abs.bf16x2" 0xBF804000 0x3F80C040 0xBF80C040), ([], true)),
     ((xs "max.xorsign.abs.bf16x2" 0xBF804000 0x3F80C040 0x3F804040), ([], false)),
     ((xs "max.ftz.xorsign.abs.f16x2" 0xBC004000 0x3C00C200 0xBC00C200), ([], true))] : List (String × List String × Bool)).all
      (fun (t, v) => summary t == some v) = true := by native_decide

-- a NaN source gives way: the pick reads no NaN's payload, so whatever NaN the `abs` line leaves, the pick gives the
-- other's magnitude, then signed by the xor
#guard [0x7FC00000, 0x7F800001, 0xFFFFFFFF].all fun n =>
  AluOp.apply (.flt (.pick true false 2) Float.f32 1 .rn false false) [n, 0x40400000] == 0x40400000
-- two NaNs pick any NaN (`AluOp.unspec`), a set the sign flip maps to itself: a NaN word and its flipped twin both admitted
#guard ((AluOp.flt (.pick true false 2) Float.f32 1 .rn false false).unspec [0x7FC00000, 0xFFC00001]).any fun ok =>
  ok 0x7FC00000 && ok 0xFFC00000 && ok 0x7F800001 && ok 0xFF800001 && !ok 0x40400000
/-- Under `.NaN` (S:12538, S:12551; T1682) a number is as without it: `max.NaN.xorsign.abs.f32(-5, 3)` is -5, not +5,
and `.bf16x2`'s halves `(2, -3)` and `(-1, 1)` give -3 and -1. A NaN source's `abs` is open, so the NaN cases are
decided on the computation the reading ends with, the flipped pick picked with itself under `.NaN`: the canonical NaN
flipped (`0xffffffff`, the reading T1682 refuted) becomes `0x7fffffff`, `0xffff` at `.f16` `0x7fff`, a NaN half
`0x7fff` beside a kept -3 (`0xc040`), and a number, -0 included, is kept. -/
theorem xorsign_nan :
    summary (xs "max.NaN.xorsign.abs.f32" 0xC0A00000 0x40400000 0xC0A00000) = some ([], true) ∧
    summary (xs "max.NaN.xorsign.abs.f32" 0xC0A00000 0x40400000 0x40A00000) = some ([], false) ∧
    summary (xs "max.NaN.xorsign.abs.bf16x2" 0xBF804000 0x3F80C040 0xBF80C040) = some ([], true) ∧
    AluOp.apply (.flt (.pick true true 2) Float.f32 1 .rn false false) [0xFFFFFFFF, 0xFFFFFFFF] = 0x7FFFFFFF ∧
    AluOp.apply (.flt (.pick false true 2) Float.f16 1 .rn true false) [0xFFFF, 0xFFFF] = 0x7FFF ∧
    AluOp.apply (.flt (.pick true true 2) Float.bf16 2 .rn false false) [0xFFFFC040, 0xFFFFC040] = 0x7FFFC040 ∧
    AluOp.apply (.flt (.pick true true 2) Float.f32 1 .rn false false) [0x80000000, 0x80000000] = 0x80000000 := by
  native_decide

/-- Thread 0 computes `op` of three 32-bit patterns into `out`; the outcome `out = v`. -/
def xs3 (op : String) (a b c v : Nat) : String :=
  s!"name abs3\nexpect allowed\nblock 1\ndecl .global .u32 out;\nthread 0 0\n  mov.b32 %r1, {a};\n  mov.b32 %r2, {b};\n" ++
  s!"  mov.b32 %r4, {c};\n  {op} %r3, %r1, %r2, %r4;\n  st.global.u32 [out], %r3;\nfinal out = {v}\n"

/-- `.abs` of three `.f32` sources (S:12399, S:12531, S:12456–12466, S:12588–12598; T1684): `max.abs(-5, 3, -7)` is 7,
`min.abs` of them 3. Wrong readings separated: no `.abs` (3 and -7), the absolute value of the plain pick (`|max|` 3,
`|min|` 7), `.abs` of `a` and `b` only (`max(5, 3, -7)` 5). A NaN source's `abs` is open, so the NaN cases are decided
on the pick the reading ends with: of a NaN, 3 and 4, 4, and under `.NaN` the canonical NaN. Two sources with `.abs`
alone, which PTX's syntax does not give, fail. -/
theorem abs_three :
    ([((xs3 "max.abs.f32" 0xC0A00000 0x40400000 0xC0E00000 0x40E00000), ([], true)),
     ((xs3 "max.abs.f32" 0xC0A00000 0x40400000 0xC0E00000 0x40400000), ([], false)),
     ((xs3 "max.abs.f32" 0xC0A00000 0x40400000 0xC0E00000 0x40A00000), ([], false)),
     ((xs3 "min.abs.f32" 0xC0A00000 0x40400000 0xC0E00000 0x40400000), ([], true)),
     ((xs3 "min.abs.f32" 0xC0A00000 0x40400000 0xC0E00000 0x40E00000), ([], false)),
     ((xs3 "min.abs.f32" 0xC0A00000 0x40400000 0xC0E00000 0xC0E00000), ([], false))] :
      List (String × List String × Bool)).all (fun (t, v) => summary t == some v) = true ∧
    AluOp.apply (.flt (.pick true false 3) Float.f32 1 .rn false false) [0x7FC00000, 0x40400000, 0x40800000] = 0x40800000 ∧
    AluOp.apply (.flt (.pick true true 3) Float.f32 1 .rn false false) [0x7FC00000, 0x40400000, 0x40800000] = 0x7FFFFFFF := by
  native_decide

#guard verdict (kern "  max.abs.f32 %f3, %f1, %f2;\n") == "fail"

-- `.xorsign` needs `.abs` (S:12548); not on `.f64`, nor of three sources
#guard verdict (kern "  max.xorsign.f32 %f1, %f2, %f3;\n") == "fail"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  max.xorsign.abs.f64 %fd1, %fd2, %fd3;\n") == "fail"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  max.xorsign.f64 %fd1, %fd2, %fd3;\n") == "fail"
#guard verdict (kern "  max.xorsign.abs.f32 %f1, %f2, %f3, %f0;\n") == "fail"
#guard verdict (kern "  max.ftz.xorsign.abs.bf16x2 %r1, %r2, %r3;\n") == "fail"

/-! ## Decimal floating-point literals

A decimal literal at a floating-point type is its value's bits where the type holds it exactly (`Front.litAt`,
S:2433–2442): `1.5`, `-0.0`, `1e3`, `2.5E-1` as their `0f` spellings, `createpolicy`'s `1.0` as `0f3F800000`. One the
type would round (`0.1` at `.f32` and `.f64`, `1.0e39` past `.f32`'s range), or at an integer type, is refused. -/

#guard kcode (kern "  mov.f32 %f1, 1.5;\n") == kcode (kern "  mov.f32 %f1, 0f3FC00000;\n") &&
  kcode (kern "  mov.f32 %f1, -0.0;\n") == kcode (kern "  mov.f32 %f1, 0f80000000;\n") &&
  kcode (kern "  mov.f32 %f1, 1e3;\n") == kcode (kern "  mov.f32 %f1, 0f447A0000;\n") &&
  kcode (kern "  mov.f32 %f1, 2.5E-1;\n") == kcode (kern "  mov.f32 %f1, 0f3E800000;\n") &&
  kcode (kern "  createpolicy.fractional.L2::evict_last.b64 %rd1, 1.0;\n") ==
    kcode (kern "  createpolicy.fractional.L2::evict_last.b64 %rd1, 0f3F800000;\n") &&
  kcode (kern "  mov.f32 %f1, 1.5;\n") != "fail"
#guard verdict (kern "  mov.f32 %f1, 0.1;\n") == "refused"
#guard verdict (kern "  .reg .f64 %fd<2>;\n  mov.f64 %fd1, 0.1;\n") == "refused"
#guard verdict (kern "  mov.f32 %f1, 1.0e39;\n") == "refused"
#guard verdict (kern "  mov.u32 %r1, 1.0;\n") == "refused"
#guard kcode (kern "  .reg .f64 %fd<2>;\n  mov.f64 %fd1, 0.375;\n") ==
  kcode (kern "  .reg .f64 %fd<2>;\n  mov.f64 %fd1, 0d3FD8000000000000;\n")

/-! ## `cvt` rounding to an integral value -/

#guard verdict (kern "  cvt.rni.f32.f32 %f1, %f2;\n") == "read"
#guard verdict (kern "  cvt.rzi.f32.f32 %f1, %f2;\n") == "read"
#guard verdict (kern "  cvt.rmi.f32.f32 %f1, %f2;\n") == "read"
#guard verdict (kern "  cvt.rpi.ftz.f32.f32 %f1, %f2;\n") == "read"
#guard verdict (kern "  .reg .f64 %fd<2>;\n  cvt.rni.f64.f64 %fd1, %fd0;\n") == "read"
-- to an integer, read (its values in `Tests/Cvt.lean`); to a float from another size or from an integer, illegal
-- (S:19974–19976): not read
#guard verdict (kern "  cvt.rzi.s32.f32 %r1, %f2;\n") == "read"
#guard verdict (kern "  cvt.rni.f16.f32 %h1, %f2;\n") == "fail"
#guard verdict (kern "  cvt.rni.f32.s32 %f1, %r2;\n") == "fail"

end Lachesis.PTX.MoreProbes

#print axioms Lachesis.PTX.MoreProbes.assert_reached_bad
#print axioms Lachesis.PTX.MoreProbes.redux_f32_values
#print axioms Lachesis.PTX.MoreProbes.redux_lone_values
#print axioms Lachesis.PTX.MoreProbes.isspacep_values
#print axioms Lachesis.PTX.MoreProbes.isspacep_cluster
#print axioms Lachesis.PTX.MoreProbes.isspacep_blocks
#print axioms Lachesis.PTX.MoreProbes.isspacep_global
#print axioms Lachesis.PTX.MoreProbes.mbarrier_generic
#print axioms Lachesis.PTX.MoreProbes.mbarrier_generic_peer
#print axioms Lachesis.PTX.MoreProbes.mapa_generic
#print axioms Lachesis.PTX.MoreProbes.xorsign_values
#print axioms Lachesis.PTX.MoreProbes.xorsign_nan
#print axioms Lachesis.PTX.MoreProbes.abs_three
