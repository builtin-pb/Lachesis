import Front.Prog

/-!
# The front end's refusals by name, decided

A construct PTX gives that the model does not take is refused by name, a message beginning `refused` (`evtchk` marks
such a program by its expectation, `Runner.judgeRefused`); a text the front end does not read for another reason is not
covered (`NOTCOV`). Each rule below is decided on both sides: `k` holds the read side of every rule, and each variant
below changes one line of it to a construct the front end refuses by name, or, for the forms read, reads. ptxas accepts `k` and every variant but the narrower register, which it rejects
(`/usr/local/cuda-13.3/bin/ptxas -arch=sm_103a f.ptx -o /dev/null`).

A floating-point type in a wider register, which PTX allows for a bit-size register ("Bit-size source registers may be
used with any appropriately-sized instruction type", S:8653-8679), is refused by name and not called ill-formed. A
register narrower than its type is ill-formed (S:8053-8067; ptxas: "Arguments mismatch"); a 16-bit address register and a
`.v8` of a 16-bit type, which ptxas 13.3 takes, are refused by name and not called ill-formed. A membermask literal is
converted to 32 bits, as any literal is. A loop polling a
load is read as one `Instr.spin`. A
`.branchtargets` range of labels (`L<2>`) is read as the labels it names. A register declared under the name of a special register
the front end reads is refused by name (`Front.Decl.of`): ptxas reads it as the special register until it is written.
A guarded statement that lowers to no instruction (`griddepcontrol.wait`) is refused by name (`Front.readStmt`); unguarded,
it is read.
-/

namespace Lachesis.Tests.FrontRefusals
open Lachesis Lachesis.Front

/-- Whether a reading refuses by name. -/
def byName {α : Type} : Except String α → Bool
  | .error m => m.startsWith "refused"
  | .ok _ => false

/-- The front end's message for a kernel, or `""` where it reads it. -/
def msg (t : String) : String := match decodeKernelText t with
  | .error m => m
  | .ok _ => ""

/-- The front end refuses a kernel by name. -/
def refused (t : String) : Bool := byName (decodeKernelText t)

/-- The read side of every rule below. -/
def k : String := ".version 9.0
.target sm_103a
.address_size 64
.visible .entry k(.param .u64 kp)
{
  .reg .b16 %h<4>;
  .reg .b32 %r<16>;
  .reg .b64 %rd<4>;
  .reg .pred %p<4>;
  .shared .align 16 .b8 s[256];
  ld.param.u64 %rd2, [kp];
  prmt.b32 %r1, %r2, %r3, %r4;
  mad.lo.s32 %r5, %r2, %r3, %r4;
  setp.lt.s32 %p1, %r2, %r3;
  griddepcontrol.wait;
  set.lt.u32.f32 %r6, %r2, %r3;
  ldmatrix.sync.aligned.m8n8.x1.shared.b16 {%r7}, [s];
  stmatrix.sync.aligned.m8n8.x1.shared.b16 [s], {%r7};
  mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%r8, %r9, %r10, %r11}, {%r2, %r3, %r4, %r5}, {%r6, %r7}, {%r8, %r9, %r10, %r11};
  ld.global.u32 %rd1, [%rd2];
LF:
  ld.relaxed.gpu.global.s32 %r13, [%rd2];
  setp.ne.s32 %p3, %r13, -1;
  @%p3 bra LF;
  mov.u32 %r14, 0;
TB: .branchtargets L0, L1;
  brx.idx %r14, TB;
L0:
L1:
  ret;
}
"
#guard msg k == ""
#guard match decodeKernelText k with | .ok d => d.body.any (·.2 matches .spin ..) | .error _ => false

/-- `k` with line `a` replaced by `b`. -/
def v (a b : String) : String := k.replace a b

-- Read, each lowered to the model's register computations (`Front/Compute.lean`; decided in
-- `Tests/Alu.lean`): `prmt`'s `.mode` (S:17462-17463), `mad.hi` and `mad.hi.sat.s32` (S:9640, S:9654-9658),
-- `setp.BoolOp`, `setp`'s second destination and `set.BoolOp` (S:15729-15731, S:15630-15635).
#guard msg (v "prmt.b32 %r1" "prmt.b32.f4e %r1") == ""
#guard msg (v "mad.lo.s32" "mad.hi.s32") == ""
#guard msg (v "mad.lo.s32" "mad.hi.sat.s32") == ""
#guard msg (v "setp.lt.s32 %p1, %r2, %r3;" "setp.lt.and.s32 %p1, %r2, %r3, %p2;") == ""
#guard msg (v "setp.lt.s32 %p1, %r2, %r3;" "setp.lt.s32 %p1|%p2, %r2, %r3;") == ""
#guard msg (v "setp.lt.s32 %p1, %r2, %r3;" "setp.lt.and.s32 %p1|_, %r2, %r3, !%p2;") == ""
#guard msg (v "set.lt.u32.f32 %r6, %r2, %r3;" "set.lt.and.u32.f32 %r6, %r2, %r3, %p1;") == ""
-- `.sat` is `mad.hi.s32`'s only (S:9658): elsewhere it is not read; a `.BoolOp` without its `c`, or a `p|q` on `set`,
-- is not read either, and none is a refusal.
#guard !refused (v "mad.lo.s32" "mad.lo.sat.s32") && msg (v "mad.lo.s32" "mad.lo.sat.s32") != ""
#guard !refused (v "mad.lo.s32" "mad.hi.sat.u32") && msg (v "mad.lo.s32" "mad.hi.sat.u32") != ""
#guard !refused (v "setp.lt.s32 %p1, %r2, %r3;" "setp.lt.and.s32 %p1, %r2, %r3;") &&
  msg (v "setp.lt.s32 %p1, %r2, %r3;" "setp.lt.and.s32 %p1, %r2, %r3;") != ""
#guard !refused (v "set.lt.u32.f32 %r6, %r2, %r3;" "set.lt.u32.f32 %r6|%r7, %r2, %r3;") &&
  msg (v "set.lt.u32.f32 %r6, %r2, %r3;" "set.lt.u32.f32 %r6|%r7, %r2, %r3;") != ""
-- `compare` reads the qualifiers before the operands, the destination's included, and forms the operation (`cmpOp`)
-- after them: a missing comparison is not covered before a `p|q` or a destination of another kind is refused; a
-- comparison its type lacks fails after a source of another kind.
#guard (msg (v "setp.lt.s32 %p1, %r2, %r3;" "setp.s32 %p1|%p2, %r2, %r3;")).startsWith "no comparison"
#guard (msg (v "set.lt.u32.f32 %r6, %r2, %r3;" "set.u32.f32 %p1, %r2, %r3;")).startsWith "no comparison"
#guard (msg (v "setp.lt.s32 %p1, %r2, %r3;" "setp.lo.f32 %p1, %rd1, %rd2;")).startsWith
  "refused: %rd1: a register of another kind"
-- The type is read first, by `setp` and `set`: a `.BoolOp` form of a packed type is read (`Front.compare`), and of
-- a type the front end does not read is not covered.
#guard msg (v "setp.lt.s32 %p1, %r2, %r3;" "setp.lt.and.f16x2 %p1|%p3, %r2, %r3, %p2;") == ""
#guard !refused (v "setp.lt.s32 %p1, %r2, %r3;" "setp.lt.and.f16x4 %p1|%p3, %r2, %r3, %p2;") &&
  msg (v "setp.lt.s32 %p1, %r2, %r3;" "setp.lt.and.f16x4 %p1|%p3, %r2, %r3, %p2;") != ""
-- `ldmatrix` and `stmatrix` by generic address and of another shape (S:34737-34758, S:35089-35101).
#guard refused (v "m8n8.x1.shared.b16 {%r7}, [s]" "m8n8.x1.b16 {%r7}, [%rd2]")
#guard refused (v "m8n8.x1.shared.b16 {%r7}, [s]" "m16n16.x1.trans.shared.b8 {%r7, %r8}, [s]")
#guard refused (v "m8n8.x1.shared.b16 [s], {%r7}" "m8n8.x1.b16 [%rd2], {%r7}")
#guard refused (v "m8n8.x1.shared.b16 [s], {%r7}" "m16n8.x1.trans.b8 [%rd2], {%r7}")
#guard msg (v "m8n8.x1.shared.b16 [s], {%r7}" "m16n8.x1.trans.shared.b8 [s], {%r7}") == ""
/-- `k`'s `mma.sync` line. -/
def mma : String := "mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%r8, %r9, %r10, %r11}, {%r2, %r3, %r4, %r5}, {%r6, %r7}, {%r8, %r9, %r10, %r11};"
-- `mma.sp` (S:36069-36482); `mma.sync` of another shape (`.b1`, S:34112-34184) and `.f64` off `.m8n8k4` (S:34159-34163).
#guard refused (v mma "mma.sp.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%r8, %r9, %r10, %r11}, {%r2, %r3}, {%r6, %r7}, {%r8, %r9, %r10, %r11}, %r12, 0x0;")
#guard refused (v mma "mma.sp::ordered_metadata.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%r8, %r9, %r10, %r11}, {%r2, %r3}, {%r6, %r7}, {%r8, %r9, %r10, %r11}, %r12, 0x0;")
#guard refused (v "m16n8k16.row.col.f32.f16.f16.f32" "m16n8k256.row.col.s32.b1.b1.s32.and.popc")
#guard refused (v "m16n8k16.row.col.f32.f16.f16.f32 {%r8, %r9, %r10, %r11}, {%r2, %r3, %r4, %r5}, {%r6, %r7}, {%r8, %r9, %r10, %r11}"
  "m16n8k8.row.col.f64.f64.f64.f64 {%rd0, %rd1, %rd2, %rd3}, {%rd0, %rd1, %rd2, %rd3}, {%rd0, %rd1}, {%rd0, %rd1, %rd2, %rd3}")
-- `.f64` rounding (S:34281-34290): `.rn`, its default, read; `.rz` refused.
#guard msg (v "m16n8k16.row.col.f32.f16.f16.f32 {%r8, %r9, %r10, %r11}, {%r2, %r3, %r4, %r5}, {%r6, %r7}, {%r8, %r9, %r10, %r11}"
  "m8n8k4.row.col.rn.f64.f64.f64.f64 {%rd0, %rd1}, {%rd2}, {%rd3}, {%rd0, %rd1}") == ""
#guard refused (v "m16n8k16.row.col.f32.f16.f16.f32 {%r8, %r9, %r10, %r11}, {%r2, %r3, %r4, %r5}, {%r6, %r7}, {%r8, %r9, %r10, %r11}"
  "m8n8k4.row.col.rz.f64.f64.f64.f64 {%rd0, %rd1}, {%rd2}, {%rd3}, {%rd0, %rd1}")
-- A floating-point type in a wider register: refused by name, not ill-formed; a narrower register: ill-formed.
#guard refused (v "ld.global.u32 %rd1" "ld.global.f32 %rd1") &&
  (msg (v "ld.global.u32 %rd1" "ld.global.f32 %rd1")).startsWith "refused: a 32-bit floating-point type in a 64-bit register"
#guard refused (v "ld.global.u32 %rd1" "ld.global.u32 %h1") &&
  (msg (v "ld.global.u32 %rd1" "ld.global.u32 %h1")).startsWith "refused: ill-formed"
-- An address register of 16 bits, which PTX allows without saying how it extends to the address size (S:5569-5606,
-- S:48415-48426; ptxas 13.3 warns), and a `.v8` of a 16-bit type, which PTX does not support (S:18120-18122; ptxas
-- 13.3 takes the store): refused by name, neither called ill-formed.
#guard (msg (v "ld.global.u32 %rd1, [%rd2]" "ld.global.u32 %rd1, [%h1]")).startsWith
  "refused: %h1, an address register of 16 bits"
#guard (msg (v "ld.global.u32 %rd1, [%rd2];" "st.global.v8.b16 [%rd2], {%h1, %h1, %h1, %h1, %h1, %h1, %h1, %h1};")).startsWith
  "refused: .v8 of a type other than a 32-bit one"
-- A membermask literal is converted to 32 bits (S:2409-2412), as ptxas 13.3 converts it: `0x1FFFFFFFF` is the full
-- warp's, read as `-1` is; `0x1FFFFFFFE` is read as `0xFFFFFFFE`. `bar.warp.sync` reads the full one only (D-WARP).
#guard (match decodeKernelText (v "mov.u32 %r14, 0;" "shfl.sync.idx.b32 %r14, %r1, 0, 31, 0x1FFFFFFFF;"),
    decodeKernelText (v "mov.u32 %r14, 0;" "shfl.sync.idx.b32 %r14, %r1, 0, 31, -1;") with
  | .ok a, .ok b => reprStr a.body == reprStr b.body | _, _ => false)
#guard (match decodeKernelText (v "mov.u32 %r14, 0;" "shfl.sync.idx.b32 %r14, %r1, 0, 31, 0x1FFFFFFFE;"),
    decodeKernelText (v "mov.u32 %r14, 0;" "shfl.sync.idx.b32 %r14, %r1, 0, 31, 0xFFFFFFFE;"),
    decodeKernelText (v "mov.u32 %r14, 0;" "shfl.sync.idx.b32 %r14, %r1, 0, 31, -1;") with
  | .ok a, .ok b, .ok c => reprStr a.body == reprStr b.body && reprStr a.body != reprStr c.body | _, _, _ => false)
#guard msg (v "mov.u32 %r14, 0;" "bar.warp.sync 0x1FFFFFFFF;") == "" &&
  (msg (v "mov.u32 %r14, 0;" "bar.warp.sync 0x1FFFFFFFE;")).startsWith "refused: bar.warp.sync on a partial membermask"
-- A range of labels in `.branchtargets` (S:48786-48787) names `L0` and `L1`: the same code as the list; a range
-- whose prefix ends in a digit is not read, as a register range's.
#guard (match decodeKernelText k, decodeKernelText (v "TB: .branchtargets L0, L1;" "TB: .branchtargets L<2>;") with
  | .ok a, .ok b => a.body.length == b.body.length && reprStr a.body == reprStr b.body | _, _ => false)
#guard !refused (v "TB: .branchtargets L0, L1;" "TB: .branchtargets L0<2>;") &&
  msg (v "TB: .branchtargets L0, L1;" "TB: .branchtargets L0<2>;") != ""
-- A register declared under a special register's name (S:2314-2393), which ptxas reads as the special register until
-- written: refused by name.
#guard (msg (v "  .reg .pred %p<4>;" "  .reg .pred %p<4>;\n  .reg .b32 %clock;")).startsWith "refused: %clock declared"
#guard (msg (v "  .reg .pred %p<4>;" "  .reg .pred %p<4>;\n  .reg .b32 %laneid;")).startsWith "refused: %laneid declared"
-- A function-scoped `.param` in a body declares a call's `.param` variable (S:3083-3088, `Bind.frame`): read; without its `;`,
-- not read ("a declaration ends with ;").
#guard msg (v "  ret;\n}" "  ret;\n  .param .b32 pp;\n}") == ""
#guard (msg (v "  ret;\n}" "  ret;\n  .param .b32 pp\n}")).startsWith "a declaration ends with ;"
/-- A statement that lowers to no instruction under a guard (S:7742-7745): `k` reads `griddepcontrol.wait;`, and the
same line under `@%p1` is refused by name. -/
theorem guarded_no_line :
    msg k = "" ∧
    msg (v "  griddepcontrol.wait;" "  @%p1 griddepcontrol.wait;") =
      "refused: a predicated statement that lowers to no instruction (its guard reads its predicate, S:7742-7745): `griddepcontrol.wait`" := by
  native_decide

-- The address of a `.global` variable, 64 bits wide, read at 32 (S:17075); at 64, or a `.shared` one's at 32, read.
def withGlobal (l : String) : String :=
  (k.replace ".visible .entry" ".global .u32 g;\n.visible .entry").replace "  griddepcontrol.wait;" ("  " ++ l ++ ";")
#guard [withGlobal "mov.u32 %r9, g", withGlobal "mov.u32 %r9, g+4"].all refused
#guard [withGlobal "mov.u64 %rd3, g", withGlobal "mov.u32 %r9, s"].all (msg · == "")
-- An entry's parameter outside `.param` (S:3112–3114), and a vector past 128 bits (S:4117–4118); one of 128, read.
#guard refused (k.replace "(.param .u64 kp)" "(.param .u64 kp, .global .u32 q)")
#guard refused (withGlobal ".shared .v4 .f64 v") && msg (withGlobal ".shared .v2 .f64 v") == ""

end Lachesis.Tests.FrontRefusals
