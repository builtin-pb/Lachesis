import Front.Litmus
import Tools.Runner

/-!
# Front-end forms production kernels need

Each form a check reads, decided on kernel texts on both sides: what it reads, compared with the program it means,
and the ill-formed or unsupported neighbours it still does not read.

* **`bra.uni`** (S:26346–26347): the same code as `bra`, guarded or not (D-UNI for a guarded one, T1286), each
  counted for its warning (`Warned.uni`); `brx.idx.uni` and `ret.uni` still refused.
* **Debugging directives** (S:49396, S:49463–49484, S:49544, S:49559, S:49591–49592): valid module-scope
  `.file`, DWARF sections and `.loc` (both forms) leave the code unchanged. A nested `.file` or malformed DWARF line fails.
* **`sin`, `cos`** (S:13149, S:13242) and **`tanh`**'s half-precision forms (S:14423–14425): any value of the type's
  width (`AluOp.any`); `tanh.approx.f32` (S:13498) a result within PTX's 2^-11 relative error (`Instr.approx .tanh`,
  `Model/Approx.lean`; decided in `Tests/Approx.lean`).
* **`abs`, `neg` on `.f16x2`, `.bf16x2`** (S:14055–14066, S:14122–14133): each half; **`min`, `max` `.relu.s32`**
  (S:10074, S:10127, S:10166, S:10219): the signed result, a negative one 0.
* **Prefetch sizes** (S:17911–17920, S:18151–18156, S:20914–20922): no meaning with `.global`; refused under generic
  addressing and in another space.
* **`.const`** (S:3007–3025): a module's declaration read and laid out nowhere; `ld.const` refused; a word naming one
  not read.
* **Several `.entry`** (S:48474): the named one decoded; with no name, or two of the name given, refused.
* **`tcgen05.mma.cta_group::2`'s disable-output-lane** (S:44181–44190): its eight words read, the pair's lanes
  (`Mma.on`, T1547; decided on steps in `Tests/Pair.lean`'s `mma_mask_pair` and `mma_mask_lanes`); four words, or eight
  under `.cta_group::1`, ill-formed (`paired_mask_words`, and the guards after it).
* **`%nclusterid`, `%cluster_nctarank`** (S:47098–47099, S:47253–47254): the clusters in each grid dimension, the CTAs
  of a cluster (`ncluster_sregs`). **A dotted declaration head** (S:3184): `.reg.b64`, `.shared.align 32` the code
  and layout of the spaced head.
* **Read since a check** (S:2436–2438, S:20886–20889, S:19478–19480, S:27098–27103): a floating-point literal at
  a floating-point type of another width, where the type holds its value exactly, but a `0f` one (refused: ptxas 13.3 extends its bits at `.f64`); `tcgen05.mma`'s negated
  `enable-input-d`; `cp.async`'s `ignore-src` (`ignore_src`); `isspacep.param{::entry}`; the bidirectional
  `fence.proxy.alias`, no line; `cp.reduce.async.bulk.relaxed` at `.gpu` or `.sys`, the reduction as without it; an eviction priority on a `.global`
  `ld` or `st`, a hint.
* **Read since a check**: `mma.sync`'s literal sources (S:5683–5685) and sink destinations (S:7731–7733), in an
  `.f32` C a 64-bit literal only where its low 32 bits, which ptxas takes there, are its value (`0.`, not `1.5`, `-0.`
  or `0d3FF8…`); `cp.async.bulk.prefetch.tensor` (S:22804–22925), the map's prefetch after reading its coordinates; a
  vector `atom` or `red` (S:27258–27270, S:27690–27702) at `.global` (decided in `Tests/Ins.lean`'s `vector_red`,
  `vector_atom`), by generic address refused, of more than 16 bytes, of `.f64` or in shared memory ill-formed; a
  `.b16` pack of four elements ill-formed (S:17108–17125).
-/

open Lachesis Lachesis.PTX Lachesis.Front

namespace Lachesis.PTX.FormProbes

/-- How the front end takes a kernel text, the entry `name` decoded: `read`, `refused` (by name) or `fail`. -/
def verdict (src : String) (name : Option String := none) : String :=
  match decodeKernelText src name with
  | .ok _ => "read"
  | .error m => if m.startsWith "refused" then "refused" else "fail"

/-- A kernel's code as the front end decodes it, or its message. -/
def kcode (src : String) (name : Option String := none) : String := match decodeKernelText src name with
  | .ok d => reprStr d.body
  | .error e => e

/-- A kernel's instructions, none where it is not read (the code ends with the exit `codeOf` appends). -/
def kins (src : String) : List (Instr Reg) := match decodeKernelText src with
  | .ok d => d.body.map (·.2)
  | .error _ => []

/-- The module header. -/
def head : String := ".version 9.0\n.target sm_100a\n.address_size 64\n"

/-- An entry `k` with registers of each width and a shared tile, running `body`: its code is the parameter load, then
`body`'s, then the exit. -/
def entry (body : String) : String :=
  ".visible .entry k(.param .u64 p)\n{\n" ++
  "  .reg .b64 %rd<8>;\n  .reg .b32 %r<8>;\n  .reg .b16 %h<4>;\n  .reg .f32 %f<4>;\n  .reg .pred %p<4>;\n" ++
  "  .shared .align 32 .u64 tile[4];\n" ++
  "  ld.param.u64 %rd1, [p];\n" ++ body ++ "  ret;\n}\n"

def kern (body : String) : String := head ++ entry body

-- the base is read
#guard verdict (kern "") == "read"

/-! ## `bra.uni` -/

-- unguarded, `bra.uni` is `bra` (the promise of S:26346–26347 holds of every unguarded branch to a label)
#guard verdict (kern "  bra.uni L;\nL:\n") == "read"
#guard kcode (kern "  bra.uni L;\nL:\n") == kcode (kern "  bra L;\nL:\n")
#guard kcode (kern "L:\n  add.u32 %r1, %r1, 1;\n  bra.uni L;\n") == kcode (kern "L:\n  add.u32 %r1, %r1, 1;\n  bra L;\n")
-- guarded, either sense, the guarded `bra` (D-UNI: its guard taken to agree across the warp, as ptxas exploits, T1286)
#guard verdict (kern "  setp.eq.u32 %p1, %r1, 0;\n  @%p1 bra.uni L;\nL:\n") == "read"
#guard kcode (kern "  setp.eq.u32 %p1, %r1, 0;\n  @%p1 bra.uni L;\nL:\n") ==
  kcode (kern "  setp.eq.u32 %p1, %r1, 0;\n  @%p1 bra L;\nL:\n")
#guard kcode (kern "  setp.eq.u32 %p1, %r1, 0;\n  @!%p1 bra.uni L;\nL:\n") ==
  kcode (kern "  setp.eq.u32 %p1, %r1, 0;\n  @!%p1 bra L;\nL:\n")
-- a loop closed by a guarded `bra.uni`, T1286's shape: the loop closed by the guarded `bra`
#guard kcode (kern "L:\n  add.u32 %r1, %r1, 1;\n  setp.lt.u32 %p1, %r1, 4;\n  @%p1 bra.uni L;\n") ==
  kcode (kern "L:\n  add.u32 %r1, %r1, 1;\n  setp.lt.u32 %p1, %r1, 4;\n  @%p1 bra L;\n")
-- every `bra.uni` is counted for its warning, the unguarded (exact) and the guarded (D-UNI's premise) apart; `bra` is
-- not; nor is a refused `.uni` form read
#guard (decodeKernelText (kern "  bra.uni L;\nL:\n")).toOption.map (fun d => (d.warned.uni, d.warned.guardedUni)) ==
  some (1, 0)
#guard (decodeKernelText (kern "  setp.eq.u32 %p1, %r1, 0;\n  @%p1 bra.uni L;\nL:\n")).toOption.map
  (fun d => (d.warned.uni, d.warned.guardedUni)) == some (0, 1)
#guard (decodeKernelText (kern "  setp.eq.u32 %p1, %r1, 0;\n  @!%p1 bra.uni L;\n  @%p1 bra.uni L;\n  bra.uni L;\nL:\n")).toOption.map
  (fun d => (d.warned.uni, d.warned.guardedUni)) == some (1, 2)
#guard (decodeKernelText (kern "  setp.eq.u32 %p1, %r1, 0;\n  @%p1 bra L;\n  bra L;\nL:\n")).toOption.map
  (fun d => (d.warned.uni, d.warned.guardedUni)) == some (0, 0)
-- the guard is the statement's own: a guarded statement before an unguarded `bra.uni` leaves it unguarded
#guard (decodeKernelText (kern "  setp.eq.u32 %p1, %r1, 0;\n  @%p1 add.u32 %r1, %r1, 1;\n  bra.uni L;\nL:\n")).toOption.map
  (fun d => (d.warned.uni, d.warned.guardedUni)) == some (1, 0)
-- a litmus file's threads are counted together (`LitmusRead.warned`), each `bra.uni` once
#guard (readLitmus "block 2\nthread 0 0\n  bra.uni L;\n  L:\n  ret;\nthread 0 1\n  setp.eq.u32 %p1, %r1, 0;\n  @%p1 bra.uni M;\n  M:\n  ret;").toOption.map
  (fun R => (R.warned.uni, R.warned.guardedUni)) == some (1, 1)
-- the tools' warnings (`Runner.warnings`): one per kind read, after a tab, none where none is; only the guarded one's
-- names a premise
#guard Runner.warnings {} == ""
#guard (Runner.warnings { uni := 2 }).startsWith "\twarning: 2 unguarded bra.uni read as bra, exactly"
#guard ((Runner.warnings { uni := 2 }).splitOn "premise").length == 1
#guard (Runner.warnings { guardedUni := 3 }).startsWith "\twarning: 3 guarded bra.uni read as bra on a premise"
#guard ((Runner.warnings { unfused := 1, uni := 1 }).splitOn "\twarning: ").length == 3
#guard ((Runner.warnings { unfused := 1, uni := 1, guardedUni := 1 }).splitOn "\twarning: ").length == 4
-- the other `.uni` forms stay refused; `.uni` twice, or a qualifier `bra` does not spell, is not read
#guard verdict (kern "  ret.uni;\n") == "refused"
#guard verdict (kern "ts: .branchtargets L;\n  brx.idx.uni %r1, ts;\nL:\n") == "refused"
#guard verdict (kern "  bra.uni.uni L;\nL:\n") == "fail"
#guard verdict (kern "  bra.sync L;\nL:\n") == "fail"

/-! ## Debugging directives -/

/-- A module carrying `.file`, `.loc` and `.section` around `body`. -/
def debugged (body : String) : String :=
  head ++ ".file 1 \"a.cu\"\n.file 2 \"b.cu\", 1339013327, 64118\n" ++
  entry ("  .loc 1 4 0\n" ++ body ++ "  .loc 1 9 3, function_name info_string0, inlined_at 1 21 3\n" ++
    "  .loc 2 15 3, function_name .debug_str+16, inlined_at 1 10 5\n  add.u32 %r2, %r2, 1;\n") ++
  ".section .debug_str\n{\ninfo_string0:\n.b8 95\n.b8 0\n}\n.section .debug_macinfo { }\n" ++
  ".section .debug_info\n{\n.b32 L1-L0\nL0:\n.b8 2, -11, 0x2b\n.b16 -32768, 65535\n.b32 .debug_abbrev\n" ++
  ".b32 info_label1+12\n.b64 0xffffffffffffffff\nL1:\n}\n"

-- the same code as without them
#guard verdict (debugged "  add.u32 %r1, %r1, 1;\n") == "read"
#guard kcode (debugged "  add.u32 %r1, %r1, 1;\n") == kcode (kern "  add.u32 %r1, %r1, 1;\n  add.u32 %r2, %r2, 1;\n")
-- a malformed directive is not read, so it swallows no instruction: `.loc` with two numbers before an instruction, a
-- `function_name` without its `inlined_at`, an unclosed `.section`, `.file` without its name
#guard verdict (kern "  .loc 1 4\n  add.u32 %r1, %r1, 1;\n") == "fail"
#guard verdict (kern "  .loc 1 4 0, function_name f\n  add.u32 %r1, %r1, 1;\n") == "fail"
#guard verdict (kern "" ++ ".section .debug_info\n{\n.b8 1\n") == "fail"
-- a statement inside a `.section`'s braces, which hold dwarf-lines only, in a body or the module
#guard verdict (kern "  .section .debug_info { st.global.u32 [%rd1], %r1; }\n") == "fail"
#guard verdict (kern "" ++ ".section .debug_info\n{\n.b8 1\nret;\n}\n") == "fail"
#guard verdict (head ++ ".file 1\n" ++ entry "") == "fail"
#guard verdict (kern "  .file 1 \"k.cu\"\n") == "fail"
#guard verdict (kern "  .section .debug_info { .b8 1 }\n") == "fail"
#guard verdict (kern "" ++ ".section .debug_info { nonsense }\n") == "fail"
#guard verdict (kern "" ++ ".section .debug_info { .b8 255, 256 }\n") == "fail"
#guard verdict (kern "" ++ ".section .debug_info { .b8 0, }\n") == "fail"
#guard verdict (kern "" ++ ".section .debug_info { .b8 L L: }\n") == "fail"
#guard verdict (kern "" ++ ".section .debug_info { .b32 .b8 }\n") == "fail"
#guard verdict (kern "" ++ ".section .debug_info { .b32 .target }\n") == "fail"
#guard verdict (kern "" ++ ".section .target { .b8 1 }\n") == "fail"
#guard verdict (kern "" ++ ".section .debug_info { .b32 .debug_abbrev\n.b32 .debug_loc+4 }\n") == "read"
#guard verdict (head ++ ".file 1 \"k.cu\", 0, -1\n" ++ entry "") == "fail"
#guard verdict (head ++ ".file 1 \"k.cu\", 1700000000, 4096\n" ++ entry "") == "read"
#guard verdict (kern "  .loc 1 -4 0\n") == "fail"
#guard verdict (kern "" ++ ".section .debug_info { .b64 L1 - L0 L0: .b8 - 128, 255 L1: }\n") == "read"
#guard verdict (kern "" ++ ".section .debug_info { L : .b32 L }\n") == "read"
-- a directive PTX does not list among them is not read
#guard verdict (kern "  .loc_intermediate 1 4 0\n") == "fail"

/-! ## `sin`, `cos` and `tanh`'s half-precision forms: any value of the width; `tanh.approx.f32` bounded -/

/-- Whether `body` decodes to the parameter load, one `AluOp.any` of `w` bits reading one register, and the exits. -/
def havocs (body : String) (w : Nat) : Bool :=
  match kins (kern body) with
  | [_, .alu (.any w' 1) _ [.reg _], .exit, .exit] => w' == w
  | _ => false

#guard havocs "  sin.approx.f32 %f1, %f2;\n" 32 && havocs "  sin.approx.ftz.f32 %f1, %f2;\n" 32
#guard havocs "  cos.approx.f32 %f1, %f2;\n" 32 && havocs "  cos.approx.ftz.f32 %f1, %f2;\n" 32
#guard havocs "  tanh.approx.f16 %h1, %h2;\n" 16 && havocs "  tanh.approx.bf16 %h1, %h2;\n" 16
#guard havocs "  tanh.approx.f16x2 %r1, %r2;\n" 32 && havocs "  tanh.approx.bf16x2 %r1, %r2;\n" 32
-- `tanh.approx.f32` is the bounded `tanh`, read without `.ftz`, its one register read
#guard match kins (kern "  tanh.approx.f32 %f1, %f2;\n") with
  | [_, .approx .tanh false _ [.reg _], .exit, .exit] => true
  | _ => false
-- not read: without `.approx`, at a type the syntax does not spell, `tanh.approx.ftz.f32` (no `.ftz`, S:13498)
#guard verdict (kern "  sin.f32 %f1, %f2;\n") == "fail" && verdict (kern "  sin.approx.f64 %rd1, %rd2;\n") == "fail"
#guard verdict (kern "  cos.approx.f16 %h1, %h2;\n") == "fail" && verdict (kern "  tanh.approx.ftz.f32 %f1, %f2;\n") == "fail"
#guard verdict (kern "  tanh.f32 %f1, %f2;\n") == "fail" && verdict (kern "  tanh.rn.f32 %f1, %f2;\n") == "fail"
#guard verdict (kern "  tanh.approx.f64 %rd1, %rd2;\n") == "fail"
#guard verdict (kern "  tanh.approx.ftz.f16 %h1, %h2;\n") == "fail"

/-! ## Packed `abs`, `neg`; `min`, `max` with `.relu` -/

/-- The value `op d, a` decodes to on the word `x`: its one register computation applied (`AluOp.apply`). -/
def unVal (op : String) (x : Nat) : Option Nat :=
  match kins (kern s!"  {op} %r1, %r2;\n") with
  | [_, .alu o _ [.reg _], .exit, .exit] => some (o.apply [x])
  | _ => none

-- each half: `|−1.0|, |−0|` is `1.0, +0` in `.bf16x2`, `|−2.0|, |1.0|` in `.f16x2`; reading the low half alone would
-- leave the high one (0xBF80)
#guard unVal "abs.bf16x2" 0xBF808000 == some 0x3F800000
#guard unVal "neg.bf16x2" 0x3F800000 == some 0xBF808000
#guard unVal "abs.f16x2" 0xC0003C00 == some 0x40003C00 && unVal "abs.ftz.f16x2" 0xC0003C00 == some 0x40003C00
#guard unVal "neg.f16x2" 0xC0003C00 == some 0x4000BC00
-- `.bf16x2` spells no `.ftz` (S:14125)
#guard verdict (kern "  abs.ftz.bf16x2 %r1, %r2;\n") == "fail" && verdict (kern "  neg.ftz.bf16x2 %r1, %r2;\n") == "fail"

/-- The value `op d, a, b` decodes to on `x`, `y`: the parameter load, a register computation into a fresh register,
then one reading it and an immediate, and the exits. -/
def reluVal (op : String) (x y : Nat) : Option Nat :=
  match kins (kern s!"  {op} %r1, %r2, %r3;\n") with
  | [_, .alu o t [.reg _, .reg _], .alu o' _ [.reg t', .imm k], .exit, .exit] =>
    if t == t' then some (o'.apply [o.apply [x, y], k]) else none
  | _ => none

-- signed, then a negative result 0: `min(−5, 3)` is 0 (an unsigned `min` gives 3), `max(−5, 3)` 3, `max(−5, −3)` 0
#guard reluVal "min.relu.s32" (2 ^ 32 - 5) 3 == some 0 && reluVal "min.relu.s32" 7 3 == some 3
#guard reluVal "max.relu.s32" (2 ^ 32 - 5) 3 == some 3 && reluVal "max.relu.s32" (2 ^ 32 - 5) (2 ^ 32 - 3) == some 0
-- `.relu` only on `.s32` of the types read (S:10074–10078; the packed integer types are not read)
#guard verdict (kern "  min.relu.u32 %r1, %r2, %r3;\n") == "fail"
#guard verdict (kern "  max.relu.s64 %rd1, %rd2, %rd3;\n") == "fail"
#guard verdict (kern "  min.relu.s16x2 %r1, %r2, %r3;\n") == "fail"
#guard verdict (kern "  max.relu.f32 %f1, %f2, %f3;\n") == "fail"

/-! ## Prefetch sizes -/

-- a hint with `.global`: the code of the access without it, for `ld`, `ld.global.nc` and `cp.async`
#guard kcode (kern "  ld.global.L2::128B.u32 %r1, [%rd1];\n") == kcode (kern "  ld.global.u32 %r1, [%rd1];\n")
#guard kcode (kern "  ld.global.nc.L2::256B.v2.u32 {%r1, %r2}, [%rd1];\n") ==
  kcode (kern "  ld.global.nc.v2.u32 {%r1, %r2}, [%rd1];\n")
#guard kcode (kern "  ld.relaxed.gpu.global.L2::64B.u32 %r1, [%rd1];\n") == kcode (kern "  ld.relaxed.gpu.global.u32 %r1, [%rd1];\n")
#guard kcode (kern "  cp.async.ca.shared.global.L2::128B [tile], [%rd1], 4;\n") ==
  kcode (kern "  cp.async.ca.shared.global [tile], [%rd1], 4;\n")
-- refused under generic addressing (undefined off .global, S:17916–17918) and in another space
#guard verdict (kern "  ld.L2::128B.u32 %r1, [%rd1];\n") == "refused"
#guard verdict (kern "  ld.shared.L2::64B.u32 %r1, [tile];\n") == "refused"
-- not read: two sizes, a size `ld` does not spell, a size on `st`
#guard verdict (kern "  ld.global.L2::64B.L2::128B.u32 %r1, [%rd1];\n") == "fail"
#guard verdict (kern "  ld.global.L1::32B.u32 %r1, [%rd1];\n") == "fail"
#guard verdict (kern "  st.global.L2::128B.u32 [%rd1], %r1;\n") == "fail"

/-! ## `.const` -/

/-- A module declaring the `.const` table `tbl` before an entry running `body`. -/
def constKern (body : String) : String :=
  head ++ ".const .align 8 .b8 tbl[8] = {0, 0, 0, 0, 239, 57, 250, 254};\n" ++ entry body

-- the declaration read and laid out nowhere: the code and variables of the module without it
#guard verdict (constKern "") == "read"
#guard kcode (constKern "  add.u32 %r1, %r1, 1;\n") == kcode (kern "  add.u32 %r1, %r1, 1;\n")
#guard (match decodeKernelText (constKern ""), decodeKernelText (kern "") with
  | .ok a, .ok b => a.V.vars.map (·.name) == b.V.vars.map (·.name) | _, _ => false)
-- `ld.const` refused by name, by variable or register; a word naming the table not read; a `.const` in a body, and a
-- `.ptr .const` hint, still refused
#guard verdict (constKern "  ld.const.u32 %r1, [tbl];\n") == "refused"
#guard verdict (constKern "  ld.const.u32 %r1, [%rd1];\n") == "refused"
#guard verdict (constKern "  mov.u64 %rd2, tbl;\n") == "fail"
#guard verdict (kern "  .const .b32 c;\n") == "refused"
#guard verdict (head ++ ".visible .entry k(.param .u64 .ptr .const .align 8 p)\n{\n  ret;\n}\n") == "refused"
#guard verdict (head ++ ".global .u32 x;\n.const .u32 y;\n" ++ entry "") == "read"

/-! ## Module variable declarations -/

-- Both readers refuse a repeated name even when the declarations have different linkage, spellings or groups.
#guard
  let duplicate := "not covered: x declared more than once in the module"
  let cases := [
    ([".extern .global .u32 x;", ".visible .global .u32 x = 5;"], duplicate),
    ([".visible .global .u32 x = 5;", ".extern .global .u32 x;"], duplicate),
    ([".global .align 4 .u32 x;", ".global.u32 x;"], duplicate),
    ([".global.u32 x;", ".global .align 4 .u32 x;"], duplicate),
    ([".const .u32 x;", ".global .u32 x;"], duplicate),
    ([".global .u32 x;", ".const .u32 x;"], duplicate),
    ([".global .u32 x, y;", ".global .u32 x = 5;"], duplicate),
    ([".visible .global .u32 x = 5;", ".extern .global .u32 x, y;"], duplicate),
    ([".extern .global .u32 x;"], "not covered: .extern .global x, external linkage"),
    ([".extern .const .u32 x;"], "not covered: .extern .const x, external linkage")]
  cases.all fun (declarations, message) =>
    let kernel := head ++ "\n".intercalate declarations ++ "\n" ++ entry ""
    let litmus := "\n".intercalate (declarations.map ("decl " ++ ·)) ++ "\nthread 0 0\n  ret;\n"
    [(decodeKernelText kernel).map (fun _ => ()), (readLitmus litmus).map (fun _ => ())].all fun
      | .error e => e.startsWith message
      | .ok _ => false

-- Both readers refuse an extern register before its linkage could be discarded.
#guard (kcode (kern "  .extern .reg .b32 %x;\n")).startsWith "not covered: .extern .reg %x"
#guard match readLitmus "local .extern .reg .b32 %x;\nthread 0 0\n  ret;\n" with
  | .error e => e.startsWith "not covered: .extern .reg %x"
  | .ok _ => false

-- A named unsized shared array is laid out, and the kernel launch supplies its byte count.
#guard (decodeKernelText (head ++ ".extern .shared .b32 x[];\n" ++ entry "  mov.u32 %r1, x;\n")).toOption.map
  (fun d => (d.ext, ((d.vars 16).vars.find? (·.name == "x")).map (·.size))) == some (some "x", some 16)
#guard (readLitmus "decl .extern .shared .b32 x[];\nthread 0 0\n  mov.u32 %r1, x;\n  ret;\n").toOption.bind
  (fun d => (d.V.vars.find? (·.name == "x")).map (fun v => (v.space, v.size))) == some (.shared, 0)

/-! ## Several `.entry` -/

/-- CUB's empty kernel beside `k`. -/
def twoEntries (body : String) : String := head ++ ".visible .entry e0()\n{\n  ret;\n}\n" ++ entry body

-- the named entry decoded, its code that of the module holding it alone; with no name, refused; a name no entry has,
-- not read
#guard kcode (twoEntries "  add.u32 %r1, %r1, 1;\n") (some "k") == kcode (kern "  add.u32 %r1, %r1, 1;\n")
#guard verdict (twoEntries "") (some "e0") == "read"
#guard verdict (twoEntries "") == "refused"
#guard verdict (twoEntries "") (some "e1") == "fail"
-- two entries of the name given, refused
#guard verdict (head ++ entry "" ++ entry "") (some "k") == "refused"
-- one entry, named or not, the same code
#guard kcode (kern "  add.u32 %r1, %r1, 1;\n") (some "k") == kcode (kern "  add.u32 %r1, %r1, 1;\n")

/-! ## `tcgen05.mma.cta_group::2`'s disable-output-lane -/

/-- A paired `.kind::f16` M = 256, N = 16 MMA, its D at Tensor Memory address 0, with the mask `ms`. -/
def pairedMma (ms : List Nat) : Mma :=
  { dtype := 1, atype := 0, btype := 0, transA := false, transB := false, n := 16, m := 256, sat := false,
    kind := .f16, aTmem := false, d := 0, a := 0, b := 0, accumulate := false, masks := ms }

/-- The model takes a paired MMA with eight words or none (`Mma.ok`), one CTA's with four or none (S:44181–44190). Wrong
readings separated: four words a CTA whatever the group, and any length. -/
theorem paired_mask_words :
    (pairedMma (List.replicate 8 0)).ok 2 = true ∧ (pairedMma []).ok 2 = true ∧
    (pairedMma (List.replicate 4 0)).ok 2 = false ∧
    { pairedMma [0, 0, 0, 0] with m := 128 }.ok 1 = true ∧
    { pairedMma (List.replicate 8 0) with m := 128 }.ok 1 = false := by decide

-- the eight words read in a kernel, four under `.cta_group::1`; four under `.cta_group::2`, or eight under
-- `.cta_group::1`, ill-formed
#guard verdict (head ++ ".visible .entry k()\n{\n  .reg .b64 %rd<4>;\n  .reg .b32 %r<4>;\n  .reg .pred %p<2>;\n" ++
  "  tcgen05.mma.cta_group::2.kind::f16 [%r0], %rd1, %rd2, %r1, {%r2, %r2, %r2, %r2, %r2, %r2, %r2, %r2}, %p0;\n" ++
  "  ret;\n}\n") == "read"
#guard verdict (head ++ ".visible .entry k()\n{\n  .reg .b64 %rd<4>;\n  .reg .b32 %r<4>;\n  .reg .pred %p<2>;\n" ++
  "  tcgen05.mma.cta_group::1.kind::f16 [%r0], %rd1, %rd2, %r1, {%r2, %r2, %r2, %r2}, %p0;\n" ++
  "  ret;\n}\n") == "read"
#guard verdict (head ++ ".visible .entry k()\n{\n  .reg .b64 %rd<4>;\n  .reg .b32 %r<4>;\n  .reg .pred %p<2>;\n" ++
  "  tcgen05.mma.cta_group::2.kind::f16 [%r0], %rd1, %rd2, %r1, {%r2, %r2, %r2, %r2}, %p0;\n" ++
  "  ret;\n}\n") == "refused"
#guard verdict (head ++ ".visible .entry k()\n{\n  .reg .b64 %rd<4>;\n  .reg .b32 %r<4>;\n  .reg .pred %p<2>;\n" ++
  "  tcgen05.mma.cta_group::1.kind::f16 [%r0], %rd1, %rd2, %r1, {%r2, %r2, %r2, %r2, %r2, %r2, %r2, %r2}, %p0;\n" ++
  "  ret;\n}\n") == "refused"

/-! ## `%nclusterid`, `%cluster_nctarank`, a dotted declaration head -/

-- read, each its special register
#guard (decodeKernelText (kern "  mov.u32 %r1, %nclusterid.y;\n  mov.u32 %r2, %cluster_nctarank;\n")).toOption.map
  (·.sregs) == some [.nclusterid .y, .clusterNctarank]
-- `%nclusterid` has no `.w`; `%cluster_nctarank` no dimension
#guard verdict (kern "  mov.u32 %r1, %nclusterid.w;\n") == "fail"
#guard verdict (kern "  mov.u32 %r1, %cluster_nctarank.x;\n") == "fail"

/-- In an 8×9×8 grid of 2×3×4 clusters, `%nclusterid` is (4, 3, 2), "the number of clusters in each grid dimension"
(S:47098–47099), and `%cluster_nctarank` 24, "the number of CTAs within a cluster across all dimensions"
(S:47253–47254): the dimensions unequal, so exchanging any two, or reading `%nclusterid` as `%nctaid` or
`%cluster_nctaid`, fails here. -/
theorem ncluster_sregs :
    let env : Env Reg Loc :=
      { code := [], tid := 0, locate := fun _ _ _ => none, ctaSize := 32, cluSize := 24,
        bar := .bar 365, round := .cround 0, meet := .meet 365 0 }
    let vals := sregOf ⟨(8, 9, 8), (2, 3, 4)⟩ (1, 1, 1) 0 365 env
    [.nclusterid .x, .nclusterid .y, .nclusterid .z, .clusterNctarank].map vals = [4, 3, 2, 24] := by decide

/-- An entry `k` whose declarations have the heads `regs`, `pad` and `tile`, reading the shared variables' addresses. -/
def heads (regs tile : String) : String := head ++ ".visible .entry k(.param .u64 .ptr.global.align 16 p)\n{\n" ++
  s!"  {regs}.b64 %rd<8>;\n  {regs}.b32 %r<8>;\n  .shared .b8 pad[1];\n  {tile} .u64 tile[4];\n" ++
  "  ld.param.u64 %rd1, [p];\n  mov.u64 %rd2, pad;\n  mov.u64 %rd3, tile;\n  ret;\n}\n"

-- dotted heads (S:3184), the same code and layout as the spaced ones, `tile` after `pad` at 32, not 1, so a reading
-- dropping the alignment fails; a dotted word left over still fails
#guard verdict (heads ".reg" ".shared .align 32") == "read"
#guard kcode (heads ".reg" ".shared.align 32") == kcode (heads ".reg " ".shared .align 32")
#guard kcode (heads ".reg " ".shared .align 32") != kcode (heads ".reg " ".shared")
#guard verdict (kern "  .reg.b32.foo %q;\n") == "fail"
#guard verdict (kern "  .reg.b32 .b64 %q;\n") == "fail"

/-! ## Forms read -/

/-- Whether instruction `a` comes right before `b` somewhere in `is`. -/
def adjacent (is : List (Instr Reg)) (p : Instr Reg → Instr Reg → Bool) : Bool := (is.zip is.tail).any fun (a, b) => p a b

-- A floating-point literal at a floating-point type of another width is its value where the type holds it exactly
-- (S:2436–2438): `0d3FF0000000000000`, 1.0, at `.f32` is `0f3F800000`, as ptxas 13.3 converts it there (`FADD R, R, 1.5`
-- for `0d3FF8000000000000`). A `0f` one at `.f64` is refused: ptxas 13.3 extends its 32 bits rather than converting
-- (`add.rn.f64` with `0f40400000` adds the bits 0x0000000040400000). One the type would round, as PTX names
-- no rounding, and a NaN are refused, as is a decimal literal the type does not hold; at either sign (−0.1 rounds, −1.0
-- does not, and a value past `.f32`'s largest rounds to it or to −∞).
#guard verdict (kern "  .reg .f64 %fd<4>;\n  add.f64 %fd1, %fd2, 0f3F800000;\n") == "refused"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  add.f64 %fd1, %fd2, 0d3FF0000000000000;\n") == "read"
#guard kcode (kern "  add.f32 %f1, %f2, 0d3FF0000000000000;\n") == kcode (kern "  add.f32 %f1, %f2, 0f3F800000;\n")
#guard kcode (kern "  add.f32 %f1, %f2, 0d3FF0000000000000;\n") != kcode (kern "  add.f32 %f1, %f2, 0f40000000;\n")
#guard verdict (kern "  add.f32 %f1, %f2, 0d3FF0000000000001;\n") == "refused"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  add.f64 %fd1, %fd2, 0f7FC00000;\n") == "refused"
#guard verdict (kern "  add.f32 %f1, %f2, 0.1;\n") == "refused"
#guard verdict (kern "  add.f32 %f1, %f2, 0dBFB999999999999A;\n") == "refused"
#guard verdict (kern "  add.f32 %f1, %f2, -0.1;\n") == "refused"
#guard verdict (kern "  add.f32 %f1, %f2, 0dC7F0000000000001;\n") == "refused"
#guard kcode (kern "  add.f32 %f1, %f2, 0dBFF0000000000000;\n") == kcode (kern "  add.f32 %f1, %f2, 0fBF800000;\n")

-- `tcgen05.mma`'s negated `enable-input-d` (ptxas 13.3 takes it): its complement in a fresh predicate, the MMA reading
-- that; unnegated, the register itself, as before.
#guard adjacent (kins (kern "  tcgen05.mma.cta_group::1.kind::f16 [%r1], %rd1, %rd2, %r2, !%p1;\n")) fun
  | .alu (.xor 1) t [.reg _, .imm 1], .mma _ _ _ _ _ _ _ _ _ (.reg t') => t == t' | _, _ => false
#guard !adjacent (kins (kern "  tcgen05.mma.cta_group::1.kind::f16 [%r1], %rd1, %rd2, %r2, %p1;\n")) fun
  | .alu (.xor 1) _ _, .mma .. => true | _, _ => false

/-- One thread copying `g` (5 by default) into the shared `s` by `cp.async` with `ignore-src` `p` (where `%p1` holds when `c` is 1)
from the address `src`, then storing what `s` holds to `x`. -/
def ignoreSrc (p src : String) (c v : Nat) (init : Nat := 5) : String :=
  s!"name ignore-src\nexpect allowed\nblock 1\ndecl .global .u32 x;\ndecl .global .u32 g = {init};\n" ++
  "local .shared .align 4 .u32 s;\nthread 0 0\n  mov.u64 %rd3, 3;\n" ++
  s!"  mov.u32 %r1, {c};\n  setp.eq.u32 %p1, %r1, 1;\n  cp.async.ca.shared.global [s], [{src}], 4, {p};\n" ++
  s!"  cp.async.wait_all;\n  ld.shared.u32 %r9, [s];\n  st.global.u32 [x], %r9;\nfinal x = {v}\n"

/-- `cp.async`'s `ignore-src` (S:20886–20889): where it holds, the source is "ignored completely" and zeros copied, so
`x` is 0, never 5, and a source address naming nothing (3) is never read; where it does not, `g`'s 5 is copied, and the
address naming nothing has no step; `!%p1` its complement. -/
theorem ignore_src :
    Runner.summary (ignoreSrc "%p1" "g" 1 0) = some ([], true) ∧ Runner.summary (ignoreSrc "%p1" "g" 1 5) = some ([], false) ∧
    Runner.summary (ignoreSrc "%p1" "g" 0 5) = some ([], true) ∧ Runner.summary (ignoreSrc "%p1" "g" 0 0) = some ([], false) ∧
    Runner.summary (ignoreSrc "!%p1" "g" 1 5) = some ([], true) ∧
    Runner.summary (ignoreSrc "!%p1" "g" 1 0) = some ([], false) ∧
    Runner.summary (ignoreSrc "%p1" "%rd3" 1 0) = some ([], true) ∧
    ((Runner.summary (ignoreSrc "%p1" "%rd3" 0 0)).map (·.1.isEmpty)) = some false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

-- `!1` is the integer expression 0 (S:2591), a byte count (S:20881–20889). Reading it as a
-- complemented predicate would copy all four bytes. Only the literal spelling of the count is read here.
#guard ["!1", "!0"].all fun p => match readLitmus (ignoreSrc p "g" 1 5) with
  | .error e => e.contains "a source expected"
  | _ => false
#guard Runner.summary (ignoreSrc "0" "g" 1 0) == some ([], true)
-- One byte of 0x105 distinguishes this from copying the whole word or zeroing it.
#guard Runner.summary (ignoreSrc "1" "g" 1 5 0x105) == some ([], true)
#guard Runner.summary (ignoreSrc "!%p1" "g" 0 0) == some ([], true)

-- `isspacep.param{::entry}` (S:19478–19480): the `.param` window's test (D-LAY), not `.local`'s; `.const` still refused
-- (the front end places no `.const` window), `.global` read (`Tests/FrontMore.lean`, `isspacep_global`).
#guard verdict (kern "  isspacep.param %p1, %rd1;\n") == "read"
#guard kcode (kern "  isspacep.param %p1, %rd1;\n") == kcode (kern "  isspacep.param::entry %p1, %rd1;\n")
#guard kcode (kern "  isspacep.param %p1, %rd1;\n") != kcode (kern "  isspacep.local %p1, %rd1;\n")
#guard verdict (kern "  isspacep.const %p1, %rd1;\n") == "refused"
#guard verdict (kern "  isspacep.global %p1, %rd1;\n") == "read"

-- The bidirectional `fence.proxy.alias` (`membar.proxy.alias` reads alike, `Tests/Membar.lean`) orders accesses through virtual aliases only
-- (S:27098–27099), which never arise (D-LAY): no line. Guarded, a statement of no line is refused; with `.release` or
-- `.acquire`, which can form a release sequence (S:27104–27105), and the fabric forms, refused.
#guard kcode (kern "  fence.proxy.alias;\n") == kcode (kern "")
#guard verdict (kern "  setp.eq.u32 %p1, %r1, 0;\n  @%p1 fence.proxy.alias;\n") == "refused"
#guard verdict (kern "  fence.proxy.alias.release.sys;\n") == "refused"
#guard verdict (kern "  fence.proxy.generic::fabric.alias.release.sys;\n") == "refused"

-- `cp.reduce.async.bulk`'s `.relaxed.sys`, the default (S:21604), and `.relaxed.gpu`, the scope of the model's updates:
-- the same code as the form without them; at `.cta` or `.cluster`, a narrower scope, refused.
#guard kcode (kern "  cp.reduce.async.bulk.relaxed.gpu.global.shared::cta.bulk_group.add.u32 [%rd1], [tile], 16;\n") ==
  kcode (kern "  cp.reduce.async.bulk.global.shared::cta.bulk_group.add.u32 [%rd1], [tile], 16;\n")
#guard kcode (kern "  cp.reduce.async.bulk.relaxed.sys.global.shared::cta.bulk_group.add.u32 [%rd1], [tile], 16;\n") ==
  kcode (kern "  cp.reduce.async.bulk.global.shared::cta.bulk_group.add.u32 [%rd1], [tile], 16;\n")
#guard verdict (kern "  cp.reduce.async.bulk.global.shared::cta.bulk_group.add.u32 [%rd1], [tile], 16;\n") == "read"
#guard verdict (kern "  cp.reduce.async.bulk.relaxed.cta.global.shared::cta.bulk_group.add.u32 [%rd1], [tile], 16;\n") ==
  "refused"

-- An eviction priority on `ld`, `ld.global.nc` and `st` (S:16961–16963), a performance hint: on `.global` the code of
-- the access without it, `.level2`'s only on a 256-bit access (S:17893–17898); under generic addressing or in another
-- space, refused.
#guard kcode (kern "  ld.global.L1::evict_last.u32 %r1, [%rd1];\n") == kcode (kern "  ld.global.u32 %r1, [%rd1];\n")
#guard kcode (kern "  st.global.L1::evict_normal.u32 [%rd1], %r1;\n") == kcode (kern "  st.global.u32 [%rd1], %r1;\n")
#guard kcode (kern "  ld.global.nc.L1::no_allocate.L2::evict_normal.L2::256B.v4.u64 {%rd2, %rd3, %rd4, %rd5}, [%rd1];\n") ==
  kcode (kern "  ld.global.nc.v4.u64 {%rd2, %rd3, %rd4, %rd5}, [%rd1];\n")
#guard verdict (kern "  ld.global.L2::evict_last.u32 %r1, [%rd1];\n") == "fail"
#guard verdict (kern "  ld.L1::evict_last.u32 %r1, [%rd1];\n") == "refused"
#guard verdict (kern "  ld.shared.L1::evict_last.u32 %r1, [tile];\n") == "refused"

#print axioms ignore_src

/-- `mma.sync`'s C (and A, B) elements as the front end reads them, `none` where it does not. -/
def mmaSrcs (dt c : String) (a : String := "{%r0, %r1, %r2, %r3}") : Option (List (Src Reg) × List (Src Reg)) :=
  (kins (kern s!"  mma.sync.aligned.m16n8k16.row.col.{dt} {a}, \{%r4, %r5}, {c};\n")).findSome? fun
    | .mmaSync _ _ _ _ _ _ _ as_ _ cs => some (as_, cs)
    | _ => none

-- FlashInfer's row sum (`m16k16_rowsum_f16f16f32`): sinks in D and `0.` in C, read as +0; a `0f` literal its bits; a
-- 64-bit literal whose low 32 bits are not its `.f32` value (ptxas 12.8–13.3 take those bits there) refused; an
-- integer at `.f32` not read (ptxas: "different types"); at an `.f16` accumulator and in A, an integer the register's
-- bits.
#guard (mmaSrcs "f32.f16.f16.f32 {%f0, _, %f1, _}," "{%f2, 0., %f3, 0.}").map (·.2.drop 1 |>.head?) == some (some (.imm 0))
#guard (mmaSrcs "f32.f16.f16.f32 {%f0, %f1, %f2, %f3}," "{%f2, 0f3FC00000, %f3, 0d0000000000000000}").any
  (· matches (_, [.reg _, .imm 0x3FC00000, .reg _, .imm 0]))
#guard verdict (kern "  mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f0, _, %f1, _}, {%r0, %r1, %r2, %r3}, {%r4, %r5}, {%f2, 1.5, %f3, 0.};\n") == "refused"
#guard verdict (kern "  mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f0, _, %f1, _}, {%r0, %r1, %r2, %r3}, {%r4, %r5}, {%f2, -0., %f3, 0.};\n") == "refused"
#guard verdict (kern "  mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f0, _, %f1, _}, {%r0, %r1, %r2, %r3}, {%r4, %r5}, {%f2, 0d3FF8000000000000, %f3, 0.};\n") == "refused"
#guard verdict (kern "  mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%f0, _, %f1, _}, {%r0, %r1, %r2, %r3}, {%r4, %r5}, {%f2, 0, %f3, 0.};\n") == "fail"
#guard (mmaSrcs "f16.f16.f16.f16 {%r6, %r7}," "{%r6, 0x3c003c00}" "{%r0, 0x3c004000, %r2, %r3}").map (fun (a, c) => (a.drop 1 |>.head?, c.drop 1)) ==
  some (some (.imm 0x3c004000), [.imm 0x3c003c00])
-- At `.f64` and `.s32`, a literal is its value at the register's width, as ptxas 13.3 sets C's `1.1`,
-- `0d3FF8000000000001` and `-7` and A's and B's `0d3FF0000000000000` and `-2` for `sm_103a`; `1.1` itself is
-- refused, inexact (S:2433-2442), and a `0f` literal at `.f64`, which ptxas extends (here sign-extends), not converts;
-- a rounding modifier off `.f64` is not read (ptxas: "Illegal rounding modifier").
#guard (kins (kern "  mma.sync.aligned.m8n8k4.row.col.f64.f64.f64.f64 {%rd2, %rd3}, {0d3FF0000000000000}, {-2}, {1.5, 0d3FF8000000000001};\n")).findSome?
  (fun | .mmaSync _ _ _ _ _ _ _ as_ bs cs => some (as_, bs, cs) | _ => none) ==
  some ([.imm 0x3ff0000000000000], [.imm 0xfffffffffffffffe], [.imm 0x3ff8000000000000, .imm 0x3ff8000000000001])
#guard verdict (kern "  mma.sync.aligned.m8n8k4.row.col.f64.f64.f64.f64 {%rd2, %rd3}, {%rd4}, {%rd5}, {0f3F800000, 1.5};\n") == "refused"
#guard verdict (kern "  mma.sync.aligned.m16n8k16.row.col.rn.f32.f16.f16.f32 {%f0, %f1, %f2, %f3}, {%r0, %r1, %r2, %r3}, {%r4, %r5}, {%f0, %f1, %f2, %f3};\n") == "fail"
#guard (kins (kern "  mma.sync.aligned.m8n8k16.row.col.s32.s8.s8.s32 {%r2, %r3}, {%r4}, {%r5}, {-7, 0x12345678};\n")).findSome?
  (fun | .mmaSync _ _ _ _ _ _ _ _ _ cs => some cs | _ => none) == some [.imm 0xfffffff9, .imm 0x12345678]

-- `cp.async.bulk.prefetch.tensor`: the map's prefetch, then each coordinate read (`.tile` the default); a cache policy
-- checked first; coordinates of another dimension refused; another load mode not read.
#guard ((kins (kern "  cp.async.bulk.prefetch.tensor.2d.L2.global.tile [%rd1, {%r1, %r2}];\n")).drop 1 |>.take 3 |>.map
  (fun | .prefetchMap (.reg _) => "map" | .alu .mov _ [.reg _] => "read" | _ => "other")) == ["map", "read", "read"]
#guard kcode (kern "  cp.async.bulk.prefetch.tensor.2d.L2.global [%rd1, {%r1, %r2}];\n") ==
  kcode (kern "  cp.async.bulk.prefetch.tensor.2d.L2.global.tile [%rd1, {%r1, %r2}];\n")
#guard ((kins (kern "  cp.async.bulk.prefetch.tensor.1d.L2.global.L2::cache_hint [%rd1, {%r1}], %rd2;\n")).drop 1).head?.any
  (· matches .policy _)
#guard verdict (kern "  cp.async.bulk.prefetch.tensor.3d.L2.global [%rd1, {%r1, %r2}];\n") == "refused"
#guard verdict (kern "  cp.async.bulk.prefetch.tensor.2d.L2.global.im2col [%rd1, {%r1, %r2}], {%h1};\n") == "fail"

-- A vector `atom` or `red`: by generic address refused; past 16 bytes, at `.f64`, at an integer type or outside
-- `.global` not read.
#guard verdict (kern "  red.global.add.v4.f32 [%rd1], {%f0, %f1, %f2, %f3};\n") == "read"
#guard verdict (kern "  red.add.v4.f32 [%rd1], {%f0, %f1, %f2, %f3};\n") == "refused"
#guard verdict (kern "  atom.global.add.noftz.v8.f16x2 {%r0, %r1, %r2, %r3, %r4, %r5, %r6, %r7}, [%rd1], {%r0, %r1, %r2, %r3, %r4, %r5, %r6, %r7};\n") == "fail"
#guard verdict (kern "  red.global.add.v2.f64 [%rd1], {%rd2, %rd3};\n") == "fail"
#guard verdict (kern "  red.global.add.v2.u32 [%rd1], {%r1, %r2};\n") == "fail"
#guard verdict (kern "  red.shared.add.noftz.v2.f16x2 [tile], {%r1, %r2};\n") == "fail"

-- A `.b16` pack or unpack of two bytes is read, of four elements not.
#guard verdict (kern "  mov.b16 %h1, {0x12, 0x34};\n") == "read"
#guard verdict (kern "  mov.b16 %h1, {1, 2, 3, 4};\n") == "fail"

end Lachesis.PTX.FormProbes
