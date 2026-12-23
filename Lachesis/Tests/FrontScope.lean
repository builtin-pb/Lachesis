import Front.Litmus

/-!
# The front end's one scope rule, decided

"The curly braces also provide a mechanism for determining the scope of a variable: any variable declared within a
scope is not available outside the scope" (S:26277-26280), and registers and variables share one namespace (S:4093-4110).
The front end looks a name up in its blocks, innermost first, so the innermost declaration of a name wins, a
register's and a variable's alike (`Front.readBody`), but a `.shared` variable's name declared again is refused by name
(`Front.namedOf`, below). ptxas reads so too: each kernel below, with `.target sm_103a`, assembles
(`/usr/local/cuda-13.3/bin/ptxas -arch=sm_103a f.ptx -o f.cubin`), and for `sharedHidesReg` its code stores the
shared variable's address inside the block and 9 after it (`cuobjdump -sass`: `MOV R0, 0x400 ; IMAD.MOV.U32 R7, RZ, RZ,
0x9 ; STG.E desc[UR4][R2.64+0x4], R7 ; LEA R5, R5, R0, 0x18 ; STG.E desc[UR4][R2.64], R5`); a name declared twice in one
block it rejects ("Duplicate definition of variable 'y'").

Each program is decided against two twins: `inner` renames the inner declaration and its uses, so nothing is hidden,
and reads the same; `outer` renames the inner declaration alone, so its uses name the outer one (the reading "the
outer declaration wins", or a register looked up before a variable), and reads otherwise.
-/

namespace Lachesis.Tests.FrontScope
open Lachesis Lachesis.Front

/-- A kernel's code as the front end decodes it, or its message. -/
def kcode (t : String) : String := match decodeKernelText t with
  | .ok d => reprStr (d.body, d.V.vars.map fun v => (v.space, v.base, v.size))
  | .error e => e
/-- A litmus file's code and variables as the front end decodes them, or its message. -/
def lcode (t : String) : String := match readLitmus t with
  | .ok r => reprStr ((r.d.threads.head?.map (·.env.code)).getD [], r.V.vars.map fun v => (v.space, v.base, v.size))
  | .error e => e

/-- Refused by name: the `.shared` variable `x`, its name declared again (`Front.namedOf`). -/
def twice (x c : String) : Bool := c == s!"refused: the .shared variable {x}, its name declared again (S:26277-26280)"

/-- A program decided: it reads (its code printed, not a message), reads as `inner` and not as `outer`. -/
def decided (code : String → String) (p inner outer : String) : Bool :=
  let c := code p
  c.startsWith "(" && c == code inner && c != code outer

/-! ## Kernels: a variable hides a register (the check's `p/s05`, `s01`) -/

/-- A shared variable hides a register, read by `mov` (`p/s05`), in ptxas `%r5` the variable's address: refused by name. -/
def sharedHidesReg : String := ".version 9.0
.target sm_103a
.address_size 64
.visible .entry k(.param .u64 kp)
{
  .reg .b32 %r<8>;
  .reg .b64 %rd<4>;
  ld.param.u64 %rd1, [kp];
  .reg .b32 y;
  mov.u32 y, 9;
  { .shared .align 4 .u32 y; mov.u32 %r5, y; st.global.u32 [%rd1], %r5; }
  st.global.u32 [%rd1+4], y;
  ret;
}
"
#guard twice "y" (kcode sharedHidesReg)
#guard (kcode (sharedHidesReg.replace ".u32 y; mov.u32 %r5, y;" ".u32 z; mov.u32 %r5, z;")).startsWith "("

/-- A local array hides a register, as an address (`p/s01`); after the block the register again. -/
def localHidesReg : String := ".version 9.0
.target sm_103a
.address_size 64
.visible .entry k(.param .u64 kp)
{
  .reg .b32 %r<8>;
  .reg .b64 %rd<4>;
  ld.param.u64 %rd1, [kp];
  mov.u32 %r1, 1;
  .reg .b64 x;
  mov.u64 x, %rd1;
  st.global.u32 [x], 7;
  { .local .align 8 .b8 x[8]; st.local.u32 [x], %r1; ld.local.u32 %r4, [x]; }
  st.global.u32 [x+4], %r4;
  ret;
}
"
#guard decided kcode localHidesReg
  (localHidesReg.replace ".b8 x[8]; st.local.u32 [x], %r1; ld.local.u32 %r4, [x];"
    ".b8 z[8]; st.local.u32 [z], %r1; ld.local.u32 %r4, [z];")
  (localHidesReg.replace ".b8 x[8];" ".b8 z[8];")

/-! ## Kernels: a register hides a variable, and one block declares a name once -/

/-- The entry's register hides the module's variable (`Tests/FrontProbes.lean`'s `shadow`). -/
def regHidesModuleVar : String := ".version 9.0
.target sm_103a
.address_size 64
.global .u64 x;
.visible .entry k(.param .u64 kp)
{
  .reg .b32 %r<4>;
  .reg .b64 x;
  ld.param.u64 x, [kp];
  ld.global.u32 %r1, [x];
  st.global.u32 [x+4], %r1;
  ret;
}
"
#guard decided kcode regHidesModuleVar
  (regHidesModuleVar.replace ".b64 x;" ".b64 z;" |>.replace "u64 x, [kp]" "u64 z, [kp]" |>.replace "[x]" "[z]"
    |>.replace "[x+4]" "[z+4]")
  (regHidesModuleVar.replace ".b64 x;" ".b64 z;" |>.replace "u64 x, [kp]" "u64 z, [kp]")

-- one block declares a name once (ptxas: "Duplicate definition of variable 'y'"), a register's or a variable's
#guard (kcode (localHidesReg.replace "  { .local .align 8 .b8 x[8];" "  .local .align 8 .b8 x[8]; {")).endsWith
  "declared twice in one block (ptxas: \"Duplicate definition\")"

/-! ## Litmus files: the runner's kernel is one block holding every thread's body -/

/-- A shared variable in a thread's block hides the header's (the check's `pl/body-shared.litmus`): refused by name. -/
def bodyShared : String := "name body-level shared variable hiding the header's
expect unseen
local .shared .align 4 .u32 x;
decl .global .align 4 .u32 g;
thread 0 0
  st.shared.u32 [x], 1;
  { .shared .align 4 .u32 x;
  st.shared.u32 [x], 2; }
  ld.shared.u32 %r1, [x];
  st.global.u32 [g], %r1;
final g = 1
"
#guard twice "x" (lcode bodyShared)
#guard (lcode (bodyShared.replace ".u32 x;\n  st.shared.u32 [x], 2;" ".u32 z;\n  st.shared.u32 [z], 2;")).startsWith "("

/-- A register in thread 1's block hides the header's shared variable `u`, which no statement names. ptxas places `a`
and `b` side by side and `u` after them, so the two stores race on `b`; placing `u` between them, as its word `u` asks,
would keep them apart. Refused by name, as are a block's label and a call's argument of the name (`Front.namedOf`). -/
def regHidden : String := "name a header shared variable no statement names and a thread register of its name
expect bad
block 2
local .shared .align 4 .u32 a;
local .shared .align 4 .u32 u;
local .shared .align 4 .u32 b;
thread 0 0
  mov.u32 %r1, a;
  add.u32 %r1, %r1, 4;
  st.shared.u32 [%r1], 1;
thread 0 1
  { .reg .b32 u;
  mov.u32 u, 0; }
  st.shared.u32 [b], 2;
"
#guard twice "u" (lcode regHidden)
#guard twice "u" (lcode (regHidden.replace "{ .reg .b32 u;\n  mov.u32 u, 0; }" "{ bra u; u: }"))
#guard twice "u" (lcode (regHidden.replace "{ .reg .b32 u;\n  mov.u32 u, 0; }" "{ .param .b32 u; st.param.b32 [u], 0; }"))
-- ... and with the register named apart, `b` is at `a + 4`
#guard (readLitmus (regHidden.replace ".reg .b32 u;\n  mov.u32 u," ".reg .b32 z;\n  mov.u32 z,")).toOption.map
  (·.V.vars.map fun v => (v.name, v.base)) == some [("a", 1024), ("b", 1028)]

/-- Where a litmus text's variable `x` lies. -/
def baseIn (s x : String) : Option Nat :=
  (readLitmus s).toOption.bind fun r => (r.V.vars.find? (·.name == x)).map (·.base)

/-- `.shared` variables as ptxas 12.9 and 13.3 place them (`cuobjdump -sass`): the entry's before the module's, a
`.weak` or `.visible` one before both, and none below its type's natural alignment, whatever `.align` says. -/
def bothScopes : String := "name a shared variable of the module beside one of the entry
expect unseen
block 1
decl .shared .align 4 .u32 a;
local .shared .align 4 .u32 b;
thread 0 0
  st.shared.u32 [a], 1;
  st.shared.u32 [b], 2;
"
#guard baseIn bothScopes "b" == some 1024 && baseIn bothScopes "a" == some 1028
#guard baseIn (bothScopes.replace "local .shared" "decl .shared") "a" == some 1024
#guard baseIn (bothScopes.replace "decl .shared" "decl .weak .shared") "a" == some 1024 &&
  baseIn (bothScopes.replace "decl .shared" "decl .weak .shared") "b" == some 1028
#guard baseIn (bothScopes.replace "local .shared .align 4 .u32 b" "decl .visible .shared .align 4 .u32 b") "b" == some 1024
#guard baseIn ((bothScopes.replace "local .shared .align 4 .u32 b" "decl .shared .align 4 .u64 b").replace "u32 [b]" "u64 [b]")
  "b" == some 1032
/-- The `.extern` array starts at a multiple of 16 at least: after 12 bytes at 0x410 for `.align 4`, at 0x420 for
`.align 32` (ptxas 12.9 and 13.3, `cuobjdump -sass`). -/
def externAt (al : Nat) : Option (List (String × Nat)) := (decodeKernelText (s!".version 9.0
.target sm_103a
.address_size 64
.shared .align 4 .b8 a[12];
.extern .shared .align {al} .b8 x[];
.visible .entry k()
" ++ "{
  st.shared.b8 [a], 1;
  st.shared.b8 [x], 2;
  ret;
}
")).toOption.map (·.V.vars.map fun v => (v.name, v.base))
#guard externAt 4 == some [("a", 1024), ("x", 1040)] && externAt 32 == some [("a", 1024), ("x", 1056)]

/-- Thread 0's top-level register is declared in the kernel's block, so it hides the module's variable in thread 1
(`Tests/FrontProbes.lean`'s `crossThread`; ptxas loads through the register): thread 1 reads a register it never
wrote. -/
def crossThread : String := "name probe
expect allowed
grid 1
block 64
decl .global .u32 y;
thread 0 0
  .reg .b64 y;
  mov.b64 y, 0;
thread 0 32
  ld.relaxed.gpu.global.u32 %r1, [y];
final y = 0
"
#guard decided lcode crossThread
  (crossThread.replace ".b64 y;\n  mov.b64 y" ".b64 z;\n  mov.b64 z" |>.replace "[y]" "[z]")
  (crossThread.replace ".b64 y;\n  mov.b64 y" ".b64 z;\n  mov.b64 z")
-- ... so two threads declaring one name at top level declare it twice (ptxas: "Duplicate definition of variable")
#guard (lcode (crossThread.replace "  ld.relaxed.gpu.global.u32 %r1, [y];" "  .reg .b64 y;")).endsWith
  "declared twice in one block (ptxas: \"Duplicate definition\")"
-- ... and a thread's own block declares it apart
#guard (lcode (crossThread.replace "  ld.relaxed.gpu.global.u32 %r1, [y];" "  { .reg .b64 y; }")).startsWith "("

end Lachesis.Tests.FrontScope
