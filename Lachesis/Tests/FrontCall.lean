import Tests.FrontForms
import Tests.Params

/-!
# Device functions (S:26436–26467, S:48558–48620)

A call of a function the module defines is inlined (`readBody`): its `.param` arguments are the call's `.param`
variables, bytes as registers (`Bind.frame`), written by `st.param` and read by `ld.param` (`Front.frameAccess`), its
`.param` returns fresh bytes copied into them after the body (`callFrame`); a `.reg` formal is a fresh register, an
input copied in before the body and a return copied out after it; `ret` resumes after the call. Each rule decided on
kernel texts on both sides: the value the call gives, run (`Tests.Params.kernelSummary`: decided, admitted, faults,
undefined), against a neighbour expecting another value, and the forms still refused or not read.

The kernel `ck` loads its parameters `x = 5` and `y = 9` into `%r1` and `%r2`, runs the body and traps unless `%r9`
holds the expected value: a right reading admits the run, a wrong one makes it undefined.
-/

open Lachesis Lachesis.PTX Lachesis.Front Lachesis.PTX.FormProbes Lachesis.Tests.Params

namespace Lachesis.PTX.CallProbes

/-- The module defining `funcs`, its entry running `body` on `x` in `%r1` and `y` in `%r2`, trapping unless `%r9 = e`. -/
def ck (funcs body : String) (e : Nat) : String :=
  head ++ funcs ++ ".visible .entry k(.param .u32 x, .param .u32 y)\n{\n  .reg .b64 %rd<8>;\n  .reg .b32 %r<16>;\n" ++
  "  .reg .pred %p<4>;\n  ld.param.u32 %r1, [x];\n  ld.param.u32 %r2, [y];\n" ++ body ++
  s!"  setp.ne.u32 %p3, %r9, {e};\n  @%p3 trap;\n  ret;\n}\n"

/-- `ck` run at `x = 5`, `y = 9`. -/
def run (t : String) := kernelSummary t [5, 9] [some 5, some 9]

/-- A run that admits its outcome, and one that is undefined (the trap reached). -/
def pass : Option (Bool × Bool × List String × Bool) := some (true, true, [], false)
def trapped : Option (Bool × Bool × List String × Bool) := some (true, false, [], true)

/-! ## `.param` arguments and returns, as nvcc emits them -/

/-- `sub(a, b) = a - b` through `.param` formals, the arguments stored last first. -/
def subF : String :=
  ".func (.param .b32 func_retval0) sub(.param .b32 sub_param_0, .param .b32 sub_param_1)\n{\n  .reg .b32 %r<4>;\n" ++
  "  ld.param.b32 %r1, [sub_param_0];\n  ld.param.b32 %r2, [sub_param_1];\n  sub.s32 %r3, %r1, %r2;\n" ++
  "  st.param.b32 [func_retval0], %r3;\n  ret;\n}\n"
def subCall : String :=
  "  {\n  .param .b32 param0;\n  .param .b32 param1;\n  .param .b32 retval0;\n  st.param.b32 [param1], %r1;\n" ++
  "  st.param.b32 [param0], %r2;\n  call.uni (retval0), sub, (param0, param1);\n  ld.param.b32 %r9, [retval0];\n  }\n"

/-- `y - x = 4`; the arguments swapped would give `x - y`. -/
theorem param_args : run (ck subF subCall 4) = pass ∧ run (ck subF subCall (2 ^ 32 - 4)) = trapped := by native_decide

/-- A 12-byte structure returned (S:48597–48604 aside): `x + 1`, `x + 2` stored as a `.v2.b32` at offset 0, `x + 3` at
offset 8; the caller loads offset 0 as one `.b64` and splits it, its low half the first element (S:8053–8067). -/
def pairF : String :=
  ".func (.param .align 16 .b8 func_retval0[12]) pair(.param .b32 pair_param_0)\n{\n  .reg .b32 %r<5>;\n" ++
  "  ld.param.b32 %r1, [pair_param_0];\n  add.s32 %r2, %r1, 1;\n  add.s32 %r3, %r1, 2;\n  add.s32 %r4, %r1, 3;\n" ++
  "  st.param.v2.b32 [func_retval0], {%r2, %r3};\n  st.param.b32 [func_retval0+8], %r4;\n  ret;\n}\n"
def pairCall (sel : String) : String :=
  "  {\n  .param .b32 param0;\n  .param .align 16 .b8 retval0[12];\n  st.param.b32 [param0], %r1;\n" ++
  "  call.uni (retval0), pair, (param0);\n  ld.param.b64 %rd5, [retval0];\n  ld.param.b32 %r7, [retval0+8];\n  }\n" ++
  "  mov.b64 {%r5, %r6}, %rd5;\n" ++ sel

/-- The `.b64`'s high half is the second element (`7`), not the first (`6`, bytes paired the other way); offset 8 the
third (`8`). -/
theorem param_bytes : run (ck pairF (pairCall "  mov.b32 %r9, %r6;\n") 7) = pass ∧
    run (ck pairF (pairCall "  mov.b32 %r9, %r6;\n") 6) = trapped ∧
    run (ck pairF (pairCall "  mov.b32 %r9, %r7;\n") 8) = pass := by native_decide

/-- `ld.param.s8` of a byte `255` into a `.b32` sign-extends it (S:17946–17949). -/
def sxF : String := ".func (.reg .b32 rv) sx(.param .b8 a)\n{\n  ld.param.s8 rv, [a];\n  ret;\n}\n"
def sxCall : String := "  {\n  .param .b8 param0;\n  st.param.b8 [param0], 255;\n  call (%r9), sx, (param0);\n  }\n"
theorem param_signed : run (ck sxF sxCall (2 ^ 32 - 1)) = pass ∧ run (ck sxF sxCall 255) = trapped := by native_decide

/-- One variable passed in and out: the callee writes its return before it reads its input. -/
def inoutF : String :=
  ".func (.param .b32 r) f(.param .b32 a)\n{\n  .reg .b32 %r<4>;\n  st.param.b32 [r], 5;\n  ld.param.b32 %r1, [a];\n" ++
  "  st.param.b32 [r], %r1;\n  ret;\n}\n"
def inoutCall : String :=
  "  {\n  .param .b32 a0;\n  st.param.b32 [a0], 1;\n  call (a0), f, (a0);\n  ld.param.b32 %r9, [a0];\n  }\n"

/-- The input stays `1` until the call returns (ptxas 13.3 gives `1`, `-arch=sm_100a`), not the `5` written to the
return first, the formals sharing bytes. -/
theorem param_inout : run (ck inoutF inoutCall 1) = pass ∧ run (ck inoutF inoutCall 5) = trapped := by native_decide

/-! ## `.reg` formals, literal arguments, `ret` and guarded calls -/

/-- `pick(a, b)`, the smaller, returning early under a guard. -/
def pickF : String :=
  ".func (.reg .b32 rv) pick(.reg .b32 a, .reg .b32 b)\n{\n  .reg .pred %q;\n  setp.lt.u32 %q, a, b;\n" ++
  "  mov.b32 rv, a;\n  @%q ret;\n  mov.b32 rv, b;\n  ret;\n}\n"

/-- `pick(5, 7) = 5` (the guarded `ret`), `pick(9, 7) = 7` (the last). Separated: `ret` read as `exit` (the check never
runs, every value admitted), the guard ignored (`9`). -/
theorem reg_formals : run (ck pickF "  call (%r9), pick, (%r1, 7);\n" 5) = pass ∧
    run (ck pickF "  call (%r9), pick, (%r2, 7);\n" 7) = pass ∧
    run (ck pickF "  call (%r9), pick, (%r2, 7);\n" 9) = trapped := by native_decide

/-- A guarded call runs where its guard holds: `%r9` is `pick(5, 7)` under a true guard and keeps `3` under a false
one. -/
def guarded (g : String) (e : Nat) : String :=
  ck pickF s!"  mov.b32 %r9, 3;\n  setp.eq.u32 %p1, %r1, 5;\n  {g} call (%r9), pick, (%r1, 7);\n" e
theorem guarded_call : run (guarded "@%p1" 5) = pass ∧ run (guarded "@%p1" 3) = trapped := by native_decide
theorem guarded_call_not : run (guarded "@!%p1" 3) = pass ∧ run (guarded "@!%p1" 5) = trapped := by native_decide

/-- A guarded call returning into its own guard: the guard is read once, before the call, so both results are passed
(`7`), not the second dropped where the first falsified the guard (`3`). -/
def twoF : String :=
  ".func (.reg .pred rp, .reg .b32 rv) two()\n{\n  mov.b32 rv, 7;\n  setp.ne.u32 rp, rv, 7;\n  ret;\n}\n"
theorem guard_written :
    run (ck twoF "  mov.b32 %r9, 3;\n  setp.eq.u32 %p1, %r1, 5;\n  @%p1 call (%p1, %r9), two;\n" 7) = pass ∧
    run (ck twoF "  mov.b32 %r9, 3;\n  setp.eq.u32 %p1, %r1, 5;\n  @%p1 call (%p1, %r9), two;\n" 3) = trapped := by
  native_decide

/-! ## Nested calls, one function twice, its labels apart -/

/-- `tri(n) = n + … + 1` by a loop; `twice(n) = tri(tri(n))`, two calls of `tri`, whose labels each copy keeps. -/
def triF : String :=
  ".func (.reg .b32 rv) tri(.reg .b32 n)\n{\n  .reg .pred %q;\n  mov.b32 rv, 0;\nL:\n  setp.eq.u32 %q, n, 0;\n" ++
  "  @%q bra D;\n  add.u32 rv, rv, n;\n  sub.u32 n, n, 1;\n  bra L;\nD:\n  ret;\n}\n" ++
  ".func (.reg .b32 rv) twice(.reg .b32 n)\n{\n  .reg .b32 t;\n  call (t), tri, (n);\n  call (rv), tri, (t);\n" ++
  "  ret;\n}\n"

/-- `tri(tri(3)) = tri(6) = 21`; the formal `n`, counted down in the callee, is a copy: the caller's `%r1` stays `5`. -/
theorem nested : run (ck triF "  call (%r9), twice, (3);\n" 21) = pass ∧
    run (ck triF "  call (%r9), twice, (3);\n" 20) = trapped ∧
    run (ck triF "  call (%r8), tri, (%r1);\n  mov.b32 %r9, %r1;\n" 5) = pass := by native_decide

-- `twice` and `tri` both called from the entry: read
#guard verdict (ck triF "  call (%r9), twice, (%r1);\n  call (%r10), tri, (%r1);\n" 0) == "read"
-- a prototype (S:48589) before the definition: read, as the definition alone
#guard kcode (ck (".func (.reg .b32 rv) pick(.reg .b32 a, .reg .b32 b);\n" ++ pickF) "  call (%r9), pick, (%r1, 7);\n" 5) ==
  kcode (ck pickF "  call (%r9), pick, (%r1, 7);\n" 5)
-- a function the entry never calls adds no line
#guard kcode (ck pickF "" 0) == kcode (ck "" "" 0)

/-! ## Refused and not read -/

-- recursion (S:48618–48620), direct or mutual, refused by name: inlining would not end
#guard verdict (ck ".func (.reg .b32 rv) f(.reg .b32 n)\n{\n  call (rv), f, (n);\n  ret;\n}\n" "  call (%r9), f, (%r1);\n" 0) == "refused"
#guard verdict (ck (".func (.reg .b32 rv) g(.reg .b32 n);\n.func (.reg .b32 rv) f(.reg .b32 n)\n{\n  call (rv), g, (n);\n  ret;\n}\n" ++
  ".func (.reg .b32 rv) g(.reg .b32 n)\n{\n  call (rv), f, (n);\n  ret;\n}\n") "  call (%r9), f, (%r1);\n" 0) == "refused"
-- an indirect call (S:26446–26454) and a guarded `call.uni` (whose promise, S:26460–26462, D-UNI does not take)
#guard (kcode (ck pickF "  call (%r9), %rd2, (%r1, 7), Ft;\n" 0)).startsWith "refused: an indirect call through %rd2"
#guard (kcode (ck pickF "  setp.eq.u32 %p1, %r1, 5;\n  @%p1 call.uni (%r9), pick, (%r1, 7);\n" 0)).startsWith "refused: a guarded call.uni"
-- a callee does not see its caller's registers
#guard verdict (ck ".func (.reg .b32 rv) h()\n{\n  mov.b32 rv, %r1;\n  ret;\n}\n" "  call (%r9), h;\n" 5) == "fail"
-- a formal's address (moved to `.local`, S:3245–3251) and a predicated `st.param` or `ld.param` of a call's variable
-- (S:18341, S:17830–17831) refused by name
#guard verdict (ck ".func (.reg .b64 rv) h(.param .b32 a)\n{\n  mov.b64 rv, a;\n  ret;\n}\n"
  "  {\n  .param .b32 param0;\n  st.param.b32 [param0], %r1;\n  call (%rd5), h, (param0);\n  }\n" 0) == "refused"
#guard verdict (ck subF ("  setp.eq.u32 %p1, %r1, 5;\n" ++ subCall.replace "  st.param.b32 [param1]" "  @%p1 st.param.b32 [param1]") 4) == "refused"
#guard verdict (ck subF ("  setp.eq.u32 %p1, %r1, 5;\n" ++ subCall.replace "  ld.param.b32 %r9" "  @%p1 ld.param.b32 %r9") 4) == "refused"
-- a call with an argument too few, or of another size; a function defined twice; one with `.noreturn`: not read
#guard verdict (ck subF (subCall.replace "(param0, param1)" "(param0)") 4) == "fail"
#guard verdict (ck subF (subCall.replace ".param .b32 param1;" ".param .b64 param1;") 4) == "fail"
#guard verdict (ck (pickF ++ pickF) "" 0) == "fail"
#guard verdict (ck ".func h() .noreturn\n{\n  trap;\n}\n" "" 0) == "fail"

#print axioms param_args
#print axioms param_bytes
#print axioms param_signed
#print axioms param_inout
#print axioms reg_formals
#print axioms guarded_call
#print axioms guarded_call_not
#print axioms guard_written
#print axioms nested

end Lachesis.PTX.CallProbes
