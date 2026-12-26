import Tools.Runner
import Tools.Cert
import Front.Litmus

/-!
# Decided programs for uncapped registers and kernel `.param` addressing

Small programs on each side of every rule added for uncapped register counts (`Front.Reg := Nat`, no `[Fintype R]` on
`Tools.Search`) and for kernel parameters whose address a kernel takes (`Space.param`, `paramGeneric`, D-PWIN, `mov`,
`cvta.param{::entry}`, `ld.param{::entry}`):
* **Uncapped registers and loop-detection register scan** (`reg_300_no_alias`, `fresh_sink_past_256`,
  `decode_kernel_past_256`, `disp_reg_loop_undefined`, `waitloop_body_reg_undefined`): 300 local registers plus
  `%tid.x` decode and compute without a 256 cap or modulo-256 aliasing, sink `_` (`freshReg`)
  past 256 aliases nothing, `decodeKernelText` decodes `> 256` registers, and `Tools.Search.codeRegs` tracks registers
  read only through `Src.disp` or a `.waitLoop`'s body and predicate.
* **`mov` of a parameter's address and `ld.param{::entry}`** (`mov_u64_disp_and_entry`, `mov_u32_b32_reg32`,
  `vec_v2_v4_and_signed_widen`): `mov.{u64,b64,u32,b32}` of `p` and `p+k` (`S:3117–3118`), `ld.param` and
  `ld.param::entry` (`S:17822–17824`) on `[p]`, `[p+k]`, `[%rd]`, `[%rd+k]`, `[%r]`, `[%r+k]`, `.v2` and `.v4` vectors
  with relaxed destination width (`S:17802`, `S:8053–8067`), and signed widening `ld.param.s8` (`S:17947–17949`).
* **`cvta.param{::entry}` and the `.param` window** (`param_window_load_undefined`, `cvta_param_wrap_clamped_undefined`):
  `cvta.param.u64` on a symbol and `cvta.param::entry.u64` on a register give an address in the `.param` window, which
  names no byte (D-PWIN): a generic load there, or a `.global` one after `cvta.to.global.u64`, has no step; and
  `cvta.param.u64`'s clamp to `2^31` keeps an operand that is no parameter's address from wrapping modulo `2^64` onto a
  global (`S:19575–19577`).
* **`cvta.to.param{::entry}`** (`cvta_to_param_back`) gives a converted parameter's `.param` address back, which `ld.param`
  reads, and a global's no parameter's (`S:19564–19568`).
* **No store reaches a parameter** (`write_param_undefined`): a generic store, or a `.global` one, to a `cvta.param`
  address has no step (D-PWIN; read-only, `S:2921–2924`, `S:3112–3115`).
* **Decode boundaries and refusals** (`refuse_*`, `reject_*`): space mismatches (`ld.global [p]`, `ld [p]`,
  `ld.param [g]`, `cvta.param g`), `cvta.to.param` on a symbol (`S:19546`), 32-bit `cvta.param` (`S:48416–48426`),
  non-weak `ld.param` (`S:17855–17875`), `st.param` (`st.param::func`, `S:3094`), `atom.param` (`S:27252`), and a
  function-scoped `.param` declaration (`S:3084–3096`).
-/

namespace Lachesis.Tests.Params

open Lachesis Lachesis.Front Lachesis.Check

/-- Run a single-thread `(1, 1, 1)` launch of a decoded `.entry` kernel with `args` through `Search.grow`, returning
`(decided, admits, faults, undefined)` for thread 0's sequence of memory load answers `reads`. -/
def kernelSummary (text : String) (args : List Nat) (reads : List (Option Nat)) :
    Option (Bool × Bool × List String × Bool) := do
  let d ← (decodeKernelText text).toOption
  let ℓ : KLaunch := { grid := (1, 1, 1), block := (1, 1, 1), arch := Env.b300, dyn := 0, leader := fun _ _ _ => 0, policy := fun _ => false, args, allocs := [] }
  let ls : List Loc := d.V.vars.flatMap fun v => match v.space with
    | .shared => (List.range v.size).map (Loc.byte v.name (some (0, none)))
    | .local => (List.range v.size).map (Loc.byte v.name (some (0, some 0)))
    | _ => (List.range v.size).map (Loc.byte v.name none)
  let idx : Loc → Nat := ls.idxOf
  let e0 := ℓ.env d 0 0
  let env0 : Env Reg Nat :=
    { code := e0.code, entry := e0.entry, initial := e0.initial, tid := 0, window := 0,
      locate := fun sp k a => (e0.locate sp k a).bind fun l => if ls.contains l then some (idx l) else none,
      mapa := e0.mapa, ctaSize := e0.ctaSize, cluSize := e0.cluSize, leader := e0.leader, policy := e0.policy, wgLanes := e0.wgLanes,
      bar := fun _ => 0, round := fun _ => 0, meet := fun _ _ => 0, alloc := none }
  let La : Lachesis.Launch Reg :=
    { envs := [env0], ctas := [0],
      init := fun i => match ls[i]? with | some l => ℓ.init d l | none => .num 0,
      shared := (ls.filter fun l => d.V.spaceOf l == .shared).map idx,
      param := (ls.filter fun l => d.V.spaceOf l == .param).map idx,
      locals := (ls.filter fun l => d.V.spaceOf l == .local).map idx }
  let r := Id.run (Lachesis.grow La [0] [(0, reads)] [] 100 16 (fun P => P.wf && P.srcOk && P.unitOk && P.blkOk))
  pure (r.why.isNone, r.admits, r.faults, r.undefined)

/-! ## 1. Uncapped register counts (`Front.Reg := Nat`, `Tools.Search.codeRegs`) -/

/-- 300 local registers (`%q<300>`) plus `%tid.x`: thread 1 sums `%r0 = 10`, `%q0 = 20`, `%q160 = 3`, `%q256 = 4`,
`%q299 = %tid.x = 1` and `%q44 = 100` to `138`. Separates `Front.Reg := Nat` from a 256 cap and from a modulo-256 wrap of
register numbers (`regOf`, `Env.initial`). -/
def reg300Prog (v : Nat) : String :=
  "name reg-300-no-alias\nexpect allowed\nblock 2\nlocal .reg .u32 %q<300>;\ndecl .global .u32 out;\n" ++
  "thread 0 1\n" ++
  "  mov.u32 %r0, 10;\n  mov.u32 %q0, 20;\n  mov.u32 %q44, 100;\n  mov.u32 %q160, 3;\n  mov.u32 %q256, 4;\n" ++
  "  mov.u32 %q299, %tid.x;\n" ++
  "  add.u32 %r9, %r0, %q0;\n  add.u32 %r9, %r9, %q160;\n  add.u32 %r9, %r9, %q256;\n" ++
  "  add.u32 %r9, %r9, %q299;\n  add.u32 %r9, %r9, %q44;\n  st.global.u32 [out], %r9;\n" ++
  s!"final out = {v}\n"

theorem reg_300_no_alias :
    Runner.summary (reg300Prog 138) = some ([], true) ∧
    Runner.summary (reg300Prog 115) = some ([], false) ∧
    Runner.summary (reg300Prog 237) = some ([], false) := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

/-- Bit-bucket `_` (`Front.freshReg`) allocated past register 256 neither fails decode nor aliases `%r0` or `%q0`. -/
def freshSinkProg (v : Nat) : String :=
  "name fresh-sink-past-256\nexpect allowed\nblock 1\nlocal .reg .u32 %q<205>;\n" ++
  "decl .global .u32 out;\n" ++
  "thread 0 0\n" ++
  "  mov.u32 %r0, 10;\n  mov.u32 %q0, 20;\n  mov.u32 %q200, 5;\n" ++
  String.join (List.replicate 64 "  mov.u32 _, 99;\n") ++
  "  add.u32 %r9, %r0, %q0;\n  add.u32 %r9, %r9, %q200;\n  st.global.u32 [out], %r9;\n" ++
  s!"final out = {v}\n"

theorem fresh_sink_past_256 :
    Runner.summary (freshSinkProg 35) = some ([], true) ∧
    Runner.summary (freshSinkProg 124) = some ([], false) := by
  constructor <;> native_decide

/-- `decodeKernelText` succeeds on an `.entry` declaring 300 `.u32` registers and reading `%tid.x`. -/
def kernel300Text : String :=
  ".version 9.0\n.target sm_100a\n.address_size 64\n" ++
  ".visible .entry k(.param .u64 out)\n{\n" ++
  "  .reg .u32 %q<300>;\n  .reg .u64 %rd<2>;\n" ++
  "  ld.param.u64 %rd0, [out];\n  mov.u32 %q299, %tid.x;\n  st.global.u32 [%rd0], %q299;\n  ret;\n}\n"

theorem decode_kernel_past_256 : (decodeKernelText kernel300Text).isOk = true := by native_decide

/-- A loop reading `%rd1` only through `[%rd1+4]` (`Src.disp`) and clearing `%rd1 := 0` reaches iteration 2's unmapped
store (`undefined`), separating `Src.reg?` on `Src.disp` from tracking `Src.reg` alone. -/
def dispLoopBad : String :=
  "name disp-reg-only-loop\nexpect bad\nblock 1\ndecl .global .u32 y[2];\n" ++
  "thread 0 0\n  mov.u64 %rd1, y;\n  mov.u32 %r1, 1;\n  L:\n  st.global.u32 [%rd1+4], %r1;\n  mov.u64 %rd1, 0;\n  bra L;\nfinal y = 1\n"

theorem disp_reg_loop_undefined : Runner.summary dispLoopBad = some (["undefined"], true) := by native_decide

/-- Hand-built 6-line `Launch Nat` reading register `0` only inside a `.waitLoop`'s body (`p := r3 = r2 ^^^ r0`):
after initializing and completing phase 0 of an mbarrier, iteration 1 (`r0 = 0`) exits `.waitLoop`, sets `r0 := 1` and
branches back to `pc 3`, where iteration 2 (`p = 0`) has no exiting step (`undefined = true, gap = none`). The search must keep the invariant register in its loop detection (`Instr.srcs`, `codeRegs`). -/
def unclosedWaitLoopLaunch : Launch Nat :=
  let code : List (Guard Nat × Instr Nat) :=
    [ (none, .mbInit (.imm 0) (.imm 1)),
      (none, .arrive (.strong (.relaxed, .relaxed) .cta) (.sp .shared) 9 (.imm 0) (.imm 1) (.imm 0)),
      (none, .alu .mov 0 [.imm 0]),
      (none, .waitLoop .relaxed .cta 2 (.imm 0) .parity (.imm 0) [(.xor 1, 3, [.reg 2, .reg 0])] 3 false),
      (none, .alu .mov 0 [.imm 1]),
      (none, .bra 3) ]
  let env0 : Env Nat Nat :=
    { code, tid := 0, window := 0,
      locate := fun _ _ a => if a < 8 then some a else none,
      wgLanes := 1, ctaSize := 32, cluSize := 1, leader := fun _ => 0, policy := cachePolicies.contains,
      bar := fun _ => 0, round := fun _ => 0, meet := fun _ _ => 0, alloc := none }
  { envs := [env0], ctas := [0], init := fun _ => .leftover, shared := [0, 1, 2, 3, 4, 5, 6, 7] }

theorem waitloop_body_reg_undefined :
    let r := Id.run (Lachesis.grow unclosedWaitLoopLaunch [] [] [] 40 16 (fun _ => true))
    r.gap = none ∧ r.undefined = true := by
  native_decide

/-! ## 2. `mov` of a parameter's address and `ld.param{::entry}` -/

/-- `mov.u64` and `mov.b64` of `p` and `p+4` (`S:3117–3118`), read by `ld.param` and `ld.param::entry` (`S:17822–17824`)
through `[p+12]`, `[%rd1]`, `[%rd1+8]` and `[%rd2]`.
Wrong readings separated: `mov` returning a generic address instead of a `.param` address; `p+k` or `[%rd+k]` dropping
its offset; `ld.param::entry` not read. -/
def movU64Kernel : String :=
".version 9.0
.target sm_100a
.address_size 64
.visible .entry k(.param .align 16 .b8 p[16])
{
  .reg .u64 %rd<3>;
  .reg .u32 %r<5>;
  mov.u64 %rd1, p;
  mov.b64 %rd2, p+4;
  ld.param.u32 %r1, [%rd1];
  ld.param::entry.u32 %r2, [%rd1+8];
  ld.param.u32 %r3, [%rd2];
  ld.param::entry.u32 %r4, [p+12];
  ret;
}
"

theorem mov_u64_disp_and_entry :
    kernelSummary movU64Kernel [0x11223344_55667788_99aabbcc_ddeeff00]
      [some 0xddeeff00, some 0x55667788, some 0x99aabbcc, some 0x11223344] =
    some (true, true, [], false) := by native_decide

/-- `mov.u32` and `mov.b32` of `p` and `p+4` into 32-bit registers, read through `[%r1]` and `[%r2+4]` (`S:3117–3118`,
`Vars.of` placing `.param` bases below `2^31`). -/
def movU32Kernel : String :=
".version 9.0
.target sm_100a
.address_size 64
.visible .entry k(.param .align 8 .b8 p[12])
{
  .reg .u32 %r<6>;
  mov.u32 %r1, p;
  mov.b32 %r2, p+4;
  ld.param.u32 %r3, [%r1];
  ld.param.u32 %r4, [%r2];
  ld.param::entry.u32 %r5, [%r2+4];
  ret;
}
"

theorem mov_u32_b32_reg32 :
    kernelSummary movU32Kernel [0x03030303_02020202_01010101]
      [some 0x01010101, some 0x02020202, some 0x03030303] =
    some (true, true, [], false) := by native_decide

/-- Vector `ld.param.v2.u32` and `ld.param::entry.v4.u16` (relaxed width `.u16` into `.b32`, `S:8053–8067`; little-endian
vector answer in `Search.outcome`), and signed widening `ld.param.s8` into a 32-bit register (`S:17947–17949`: `0xfe`
sign-extends to `0xfffffffe`, whereas `ld.param.u8` zero-extends to `0xfe`).
Wrong readings separated: refusing vector or widening `ld.param`; zero-extending `ld.param.s8`. -/
def vecAndSignedKernel : String :=
".version 9.0
.target sm_100a
.address_size 64
.global .align 4 .u32 gs;
.global .align 4 .u32 gu;
.visible .entry k(.param .align 8 .b8 pv[8], .param .u8 ps)
{
  .reg .b32 %r<10>;
  ld.param.v2.u32 {%r1, %r2}, [pv];
  ld.param::entry.v4.u16 {%r3, %r4, %r5, %r6}, [pv];
  ld.param.s8 %r7, [ps];
  ld.param.u8 %r8, [ps];
  st.global.u32 [gs], %r7;
  st.global.u32 [gu], %r8;
  ld.global.u32 %r9, [gs];
  ld.global.u32 %r0, [gu];
  ret;
}
"

theorem vec_v2_v4_and_signed_widen :
    kernelSummary vecAndSignedKernel [0x8877_6655_4433_2211, 0xfe]
      [some 0x8877_6655_4433_2211, some 0x8877_6655_4433_2211,
       some 0xfe, some 0xfe, some 0xfffffffe, some 0xfe] =
    some (true, true, [], false) := by native_decide

/-! ## 3. `cvta.param{::entry}` and the `.param` window (D-PWIN) -/

/-- `cvta.param.u64` of `p` and `cvta.param::entry.u64` of a register holding `p` give generic addresses in the `.param`
window, which name no byte (D-PWIN, `Front.Vars.locateIn`): a generic `ld.u32` there has no step (`undefined = true`),
and so has a `.global` one after `cvta.to.global.u64`, where PTX reads the parameter (`S:3102–3104`, `S:5658–5661`).
Wrong reading separated: the window naming the parameter's bytes (each load would read `0xdeadbeef`). -/
def cvtaLoadKernel (generic : Bool) : String :=
s!".version 9.0
.target sm_100a
.address_size 64
.visible .entry k(.param .align 8 .b8 p[8])
\{
  .reg .u64 %rd<4>;
  .reg .u32 %r<2>;
  mov.u64 %rd0, p;
  cvta.param::entry.u64 %rd1, %rd0;
  cvta.param.u64 %rd2, p;
  cvta.to.global.u64 %rd3, %rd2;
  {if generic then "ld.u32 %r1, [%rd1];" else "ld.global.u32 %r1, [%rd3];"}
  ret;
}
"

theorem param_window_load_undefined :
    kernelSummary (cvtaLoadKernel true) [0xcafebabe_deadbeef] [some 0xdeadbeef] = some (true, false, [], true) ∧
    kernelSummary (cvtaLoadKernel false) [0xcafebabe_deadbeef] [some 0xdeadbeef] = some (true, false, [], true) := by
  native_decide

/-- `cvta.to.param{::entry}.u64` subtracts the window's base (`S:5658–5661`, `hardware/index/accesses.md:13`): of a
converted parameter's address it is the `.param` address `ld.param` reads, and of a global's address, outside the window,
any number (`S:19564–19568`), some naming nothing, so the load is undefined.
Wrong reading separated: `cvta.param` or `cvta.to.param` as the identity. -/
def cvtaBackKernel (of : String) : String :=
s!".version 9.0
.target sm_100a
.address_size 64
.global .align 8 .b8 g[8];
.visible .entry k(.param .align 8 .b8 p[8])
\{
  .reg .u64 %rd<5>;
  .reg .u32 %r<3>;
  {of}
  cvta.to.param.u64 %rd3, %rd1;
  cvta.to.param::entry.u64 %rd4, %rd1;
  ld.param.u32 %r1, [%rd3];
  ld.param.u32 %r2, [%rd4+4];
  ret;
}
"

theorem cvta_to_param_back :
    kernelSummary (cvtaBackKernel "cvta.param.u64 %rd1, p;") [0xcafebabe_deadbeef] [some 0xdeadbeef, some 0xcafebabe] =
      some (true, true, [], false) ∧
    kernelSummary (cvtaBackKernel "cvta.global.u64 %rd1, g;") [0xcafebabe_deadbeef] [some 0, some 0] =
      some (false, false, [], true) := by
  native_decide

/-- `cvta.param.u64` clamps its operand to `2^31`: `2^64 - paramGeneric + 2^32` (`0xffff_fc01_0000_0000`), which is no
kernel parameter's address (undefined behavior, `S:19575–19577`) and which unclamped 64-bit addition would wrap onto
the first `.global` variable `g` at `2^32`, clamps to `paramGeneric + 2^31` and names nothing (`undefined = true`).
Wrong reading separated: unclamped `.add 64` in `cvta.param.u64`. -/
def cvtaParamWrapKernel : String :=
".version 9.0
.target sm_100a
.address_size 64
.global .align 4 .u32 g = 99;
.visible .entry k(.param .u32 p)
{
  .reg .u64 %rd<3>;
  .reg .u32 %r<2>;
  mov.u64 %rd1, 0xfffffc0100000000;
  cvta.param.u64 %rd2, %rd1;
  ld.u32 %r1, [%rd2];
  ret;
}
"

theorem cvta_param_wrap_clamped_undefined :
    kernelSummary cvtaParamWrapKernel [7] [some 99] = some (true, false, [], true) := by native_decide

/-! ## 4. No store reaches a parameter (D-PWIN; read-only, `S:2921–2924`, `S:3112–3115`) -/

/-- A generic store to a `cvta.param` address, and a `.global` store after `cvta.to.global(cvta.param(p))`, have no step
(`undefined = true`, no fault; no run completes, so the search admits no outcome, and the verdict rests on the program's
being undefined, `Runner.verdictOfFound`): no event writes a parameter's byte.
Wrong reading separated: the window naming the parameter's bytes (each store would write one). -/
def writeParamKernel (generic : Bool) : String :=
s!".version 9.0
.target sm_100a
.address_size 64
.visible .entry k(.param .u32 p)
\{
  .reg .u64 %rd<3>;
  cvta.param.u64 %rd1, p;
  cvta.to.global.u64 %rd2, %rd1;
  {if generic then "st.u32 [%rd1], 9;" else "st.global.u32 [%rd2], 9;"}
  ret;
}
"

theorem write_param_undefined :
    kernelSummary (writeParamKernel true) [7] [] = some (true, false, [], true) ∧
    kernelSummary (writeParamKernel false) [7] [] = some (true, false, [], true) := by native_decide

/-! ## 5. Decode boundaries and refusals -/

def wrapKernel (extraTop : String) (body : String) : String :=
s!".version 9.0
.target sm_100a
.address_size 64
{extraTop}
.visible .entry k(.param .u32 p)
\{
  .reg .u64 %rd<3>;
  .reg .u32 %r<3>;
  {body}
  ret;
}
"

private def seedStore (source : String) : String :=
  wrapKernel ".global .u32 g;" s!"mov.u32 %r1, {source}; st.global.u32 [g], %r1;"

private def seedStoreLaunch : KLaunch :=
  { grid := (1, 1, 1), block := (2, 1, 1), arch := Env.b300, dyn := 0, leader := fun _ _ _ => 0, policy := fun _ => false, args := [0], allocs := [] }

private def seedStoreRun : Option (List (StepOut Loc) × Bool) := do
  let d ← (decodeKernelText (seedStore "%tid.x")).toOption
  let env := seedStoreLaunch.env d 0 1
  let (rs, s) ← Cert.runOf env env.start
    [(.all, .all 1), idle, idle]
  pure (rs, env.code[s.pc]?.isNone)

/-- The first real instruction reads thread 1's initial `%tid.x` and its store writes 1 (S:46601–46607). -/
theorem seeded_store :
    seedStoreRun = some ([⟨[], []⟩,
      ⟨[[.acc ⟨(List.range 4).map (Loc.byte "g" none), .write .weak 1⟩]], []⟩, ⟨[[.exit]], []⟩], true) := by
  native_decide

/-- Using an unwritten ordinary register in the same store kernel leaves the thread stuck at entry (D82). -/
theorem unwritten_store_stuck :
    (decodeKernelText (seedStore "%r0")).toOption.map (fun d =>
      let env := seedStoreLaunch.env d 0 1
      Cert.stuckAt env env.start) = some true := by
  native_decide

#print axioms seeded_store
#print axioms unwritten_store_stuck

/-- Space mismatches on symbols (`S:3117–3118`, `S:19560–19576`): `ld.global [p]`, generic `ld [p]`, `ld.param [g]`,
`cvta.param g`, and `cvta.to.param p` (`cvta.to` takes a register, `S:19546`). -/
theorem reject_ld_global_of_param : (decodeKernelText (wrapKernel "" "ld.global.u32 %r1, [p];")).isOk = false := by
  native_decide
theorem reject_ld_generic_of_param : (decodeKernelText (wrapKernel "" "ld.u32 %r1, [p];")).isOk = false := by
  native_decide
theorem reject_ld_param_of_global :
    (decodeKernelText (wrapKernel ".global .u32 g;" "ld.param.u32 %r1, [g];")).isOk = false := by
  native_decide
theorem reject_cvta_param_of_global :
    (decodeKernelText (wrapKernel ".global .u32 g;" "cvta.param.u64 %rd1, g;")).isOk = false := by
  native_decide
theorem reject_cvta_to_param_sym :
    (decodeKernelText (wrapKernel "" "cvta.to.param.u64 %rd1, p;")).isOk = false := by
  native_decide

/-- Refusals and non-covered `.param` instructions: 32-bit `cvta.param` (`S:48416–48426`), strong/volatile `ld.param`
(`S:17855–17875`), `st.param` (`st.param::func`, `S:3094`), `atom.param` (`S:27252`), module-level `.param` or litmus
`local .param` outside a thread body (`S:3084–3087`); a function-scoped `.param` declaration, a call's `.param`
variable (`Front.Bind.frame`), decodes. -/
theorem refuse_cvta_param_u32 : (decodeKernelText (wrapKernel "" "cvta.param.u32 %r1, %r2;")).isOk = false := by
  native_decide
theorem reject_ld_param_acquire :
    (decodeKernelText (wrapKernel "" "ld.param.acquire.gpu.u32 %r1, [p];")).isOk = false := by
  native_decide
theorem reject_ld_param_volatile :
    (decodeKernelText (wrapKernel "" "ld.param.volatile.u32 %r1, [p];")).isOk = false := by
  native_decide
theorem reject_st_param : (decodeKernelText (wrapKernel "" "st.param.u32 [p], %r1;")).isOk = false := by
  native_decide
theorem reject_atom_param : (decodeKernelText (wrapKernel "" "atom.param.add.u32 %r1, [p], 1;")).isOk = false := by
  native_decide
theorem func_scoped_param :
    (decodeKernelText (wrapKernel ".param .u32 fp;" "")).isOk = false ∧
    (Front.readLitmus "name p\nexpect allowed\nblock 1\nlocal .param .u32 fp;\nthread 0 0\n  exit;\n").isOk = false ∧
    (decodeKernelText (wrapKernel "" "{\n    .param .u32 fp;\n  }")).isOk = true := by
  native_decide

/-- A call's `.param` variable holds bytes (`Front.Bind.frame`): two `.b32` stored at offset 0 and one at 8 load as one
`.b64` whose high half is the second, and a byte `255` loads as `.s8` sign-extended (S:17946–17949). The kernel traps
unless `%r1` holds `e`. -/
def frameKernel (body : String) (e : Nat) := kernelSummary (wrapKernel "" (body ++
  s!"\n  .reg .pred %p;\n  setp.ne.u32 %p, %r1, {e};\n  @%p trap;")) [0] []
theorem frame_bytes :
    let b := "{\n  .param .align 16 .b8 v[12];\n  st.param.v2.b32 [v], {6, 7};\n  st.param.b32 [v+8], 8;\n  ld.param.b64 %rd1, [v];\n  ld.param.b32 %r1, [v+8];\n  }\n"
    let half := "mov.b64 {%r2, %r1}, %rd1;"
    frameKernel b 8 = some (true, true, [], false) ∧ frameKernel (b ++ half) 7 = some (true, true, [], false) ∧
      frameKernel (b ++ half) 6 = some (true, false, [], true) := by native_decide
theorem frame_signed :
    let b := "{\n  .param .b8 v;\n  st.param.b8 [v], 255;\n  ld.param.s8 %r1, [v];\n  }"
    frameKernel b (2 ^ 32 - 1) = some (true, true, [], false) ∧ frameKernel b 255 = some (true, false, [], true) := by
  native_decide

/-- An access of a call's `.param` variable is aligned to its whole size (S:5605–5614), whatever address the ABI gives the
variable, or refused: at offset 2 and not 1 of an array of alignment 4, its size and not its elements' for a vector, and
by the type's size where no `.align` is given (S:4266–4270). -/
theorem frame_aligned :
    let reads := fun (d s : String) => (decodeKernelText (wrapKernel "" ("{\n  .param " ++ d ++ ";\n  " ++ s ++ ";\n  }"))).isOk
    reads ".align 4 .b8 v[4]" "st.param.b16 [v+2], 0" = true ∧ reads ".align 4 .b8 v[4]" "st.param.b16 [v+1], 0" = false ∧
    reads ".align 16 .b8 v[16]" "ld.param.v2.b64 {%rd1, %rd2}, [v]" = true ∧
    reads ".align 8 .b8 v[16]" "ld.param.v2.b64 {%rd1, %rd2}, [v]" = false ∧
    reads ".b32 v" "st.param.b32 [v], 0" = true ∧ reads ".b8 v[4]" "st.param.b32 [v], 0" = false := by native_decide

/-- **`cvta` of an address outside its space is the last address** (`Front.cvtaInto`): a shared address one past the CTA's
window. `cvta.to` of a generic one in no window is any number, so the program that traps on every number but one is
undefined, whichever the one. Wrong readings separated: the offset added all the same, and an address `2^31` past the
window's start, which an allocation may hold. -/
theorem cvta_outside :
    let gives (conv : String) (n e : Nat) := kernelSummary (wrapKernel "" (s!"mov.u64 %rd1, {n};\n  {conv} %rd2, %rd1;\n  " ++
      s!".reg .pred %p;\n  setp.ne.u64 %p, %rd2, {e};\n  @%p trap;")) [0] []
    ["cvta.shared.u64", "cvta.param.u64"].map (fun c => gives c (2 ^ 24) (2 ^ 64 - 1)) =
      List.replicate 2 (some (true, true, [], false)) ∧
    ["cvta.to.shared.u64", "cvta.to.local.u64"].all (fun c => [0, 2 ^ 64 - 1].all fun e =>
      (gives c (2 ^ 24) e).any (·.2.2.2)) = true ∧
    gives "cvta.shared.u64" (2 ^ 24 - 1) (2 ^ 40 + 2 ^ 24 - 1) = some (true, true, [], false) := by native_decide

#print axioms reg_300_no_alias
#print axioms fresh_sink_past_256
#print axioms decode_kernel_past_256
#print axioms disp_reg_loop_undefined
#print axioms waitloop_body_reg_undefined
#print axioms mov_u64_disp_and_entry
#print axioms vec_v2_v4_and_signed_widen
#print axioms param_window_load_undefined
#print axioms cvta_param_wrap_clamped_undefined
#print axioms write_param_undefined
#print axioms cvta_to_param_back
#print axioms func_scoped_param
#print axioms frame_bytes
#print axioms frame_signed
#print axioms cvta_outside

end Lachesis.Tests.Params
