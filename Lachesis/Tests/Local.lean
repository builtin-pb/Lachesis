import Tools.Runner
import Front.Prog
import Tests.Params

/-!
# Decided programs for `.local` memory (`#974`)

Small programs on each side of every `.local` rule, decided in Lean through the checker (`Tools.Runner`, `Tools.Search`,
`decodeKernelText`, `Tests.Params.kernelSummary`):
1. **Spill and reload** (`Memory.lean`'s `ld`, `st`, `varAt`, `Vars.of`, `Vars.locate`, `S:2911–2919`, `S:3066–3077`):
   `mov.u64 %rd, __local_depot0` + displaced vector `.v2.u64` / `.v2.u32`, partial-byte reload, and weak cache-hinted
   `.ca`/`.wb` loads and stores reload the spilled bytes with no fault.
2. **Per-thread isolation** (`Loc.byte _ (some (cta, some tid)) _`, Table 7 `S:2911–2919`, `S:3066–3069`): two threads
   in one CTA and two threads of equal `%tid.x` in different CTAs write the same `.local` offset with no synchronization,
   race-free, each reading its own word.
3. **Thread-relative generic `.local` window and `cvta{.to}.local.u64`** (`localGeneric`, `Vars.locateIn`, `cvta`,
   `S:2842`, `S:5653–5661`, `S:19545–19576`, T966, T982): a `cvta.local.u64` pointer formed by lane 1 and shuffled to
   lane 0 names lane 0's own `.local` bytes under both generic `ld`/`st` and `cvta.to.local.u64` + `ld.local`;
   out-of-window `cvta.to.local.u64`, wrap-clamped `cvta.local.u64`, `cvta.to.global.u64` on a `.local` pointer and
   256-bit generic `ld.v4.u64` into `.local` are undefined.
4. **Disjoint `.param` and `.local` addresses, depot bounds, inter-variable gap and alignment** (`Vars.of`, `Vars.locate`,
   `Env.elems`, `S:5607–5614`, `S:5624–5627`, D-LAY): accessing a `.local` variable's state-space address in `.param`
   (`mov %rd, a; ld.param [%rd]`, or `cvta.param` on `a`) or a `.param` variable's address in `.local` (`mov %rd, p;
   st.local [%rd]; ld.local [%rd]`, or `cvta.local` on `p`) is undefined, as is an access past the depot, across the
   `2^18` gap between two `.local` variables, or misaligned to the scalar or vector access size.
5. **Uninitialized `.local` bytes** (`Decoded.bytes`, `Runner.launch`, `KLaunch.init`, `S:2915`, `S:4177–4179`,
   `S:6873–6876`, D-LO): reading before any write, or reading 4 bytes after writing only 2, faults with `"leftover"`.
6. **Scoped accesses (`strong`) on `.local`** (`Exec.Invalid`, `S:17859–17861`, `S:18363–18365`, `S:27282–27284`,
   `S:27710–27712`): generic `st.release`, `st.relaxed`, `ld.acquire`, `ld.relaxed`, `atom` and `red` at a
   `cvta.local.u64` pointer fault with `"invalid"` (and `.volatile` faults under the open corner at `Exec.Invalid`),
   while weak generic `st` and `ld` at it are clean.
7. **`Exec.ProxyCovers` on `Space.local`** (`S:27097–27102`): `fence.proxy.async` covers `Space.local`; `.global`,
   `.shared::cta` and `.shared::cluster` do not.
8. **Static PTX space, qualifier, refusal and slot checks** (`memOf`, `Memory.lean`'s forms, `cvta`, `Runner.finalOf`,
   `Vars.of`).
-/

namespace Lachesis.Tests.Local

open Lachesis Lachesis.Front Lachesis.Check
open Lachesis.Tests.Params (kernelSummary)

/-- Whether a litmus text is refused by name (`refused: …`). -/
def refusedLitmus (text : String) : Bool :=
  match Runner.verdictOf text with
  | .error e => e.startsWith "refused:"
  | .ok _ => false

/-- Whether a kernel text is refused by name (`refused: …`). -/
def refusedKernel (text : String) : Bool :=
  match decodeKernelText text with
  | .error e => e.startsWith "refused:"
  | .ok _ => false

/-! ## 1. Spill and reload (`S:2911–2919`, `S:3066–3077`) -/

/-- ptxas's frame-pointer spill pattern (in PyTorch's TMA scatter-add kernel and CUTLASS's Blackwell FMHA, among the
kernels studied): `mov.u64 %SPL, __local_depot0; add.u64 %rd, %SPL, 0`, a `.v2.u64` spill and reload at `+16`, a 64-bit
spill at `+0` reloaded as two `.u32` halves (`.ca` and `.cg`), and a `.wb` store and reload at `+8`. -/
def spillReloadKernel : String :=
".version 9.0
.target sm_100a
.address_size 64
.visible .entry k(.param .u32 p)
{
  .local .align 16 .b8 __local_depot0[32];
  .reg .u64 %SPL;
  .reg .u64 %rd<7>;
  .reg .u32 %r<5>;
  mov.u64 %SPL, __local_depot0;
  add.u64 %rd1, %SPL, 0;
  ld.param.u32 %r1, [p];
  cvt.u64.u32 %rd2, %r1;
  add.u64 %rd3, %rd2, 20;
  st.local.v2.u64 [%rd1+16], {%rd2, %rd3};
  ld.local.v2.u64 {%rd4, %rd5}, [%rd1+16];
  mov.u64 %rd6, 0x0000000900000004;
  st.local.u64 [__local_depot0], %rd6;
  ld.local.ca.u32 %r2, [%rd1];
  ld.local.cg.u32 %r3, [%rd1+4];
  st.local.wb.u32 [%rd1+8], 55;
  ld.local.u32 %r4, [__local_depot0+8];
  ret;
}
"

theorem spill_reload_depot :
    kernelSummary spillReloadKernel [13]
      [some 13, some (13 + 33 * 2 ^ 64), some 4, some 9, some 55] = some (true, true, [], false) ∧
    kernelSummary spillReloadKernel [13]
      [some 13, some (13 + 33 * 2 ^ 64), some 4, some 9, some 0] = some (true, false, [], false) := by
  constructor <;> native_decide

/-! ## 2. Two threads and two CTAs at the same `.local` offset without a race (`S:2911–2919`, `S:3066–3069`) -/

/-- Two threads of CTA 0 store `11` and `29` to `[a]` with no barrier or fence and reload `[a]`.
Wrong reading separated: placing `.local` bytes per-CTA (`some (cta, none)`) or grid-wide (`none`), which races and
admits `(29, 29)`. -/
def twoThreadsSameOffset (v0 v1 : Nat) : String :=
  "name two-threads-local-no-race\nexpect allowed\nblock 2\n" ++
  "decl .global .u32 y0;\ndecl .global .u32 y1;\nlocal .local .align 4 .u32 a;\n" ++
  "thread 0 0\n  st.local.u32 [a], 11;\n  ld.local.u32 %r1, [a];\n  st.global.u32 [y0], %r1;\n" ++
  "thread 0 1\n  st.local.u32 [a], 29;\n  ld.local.u32 %r1, [a];\n  st.global.u32 [y1], %r1;\n" ++
  s!"final y0 = {v0}\nfinal y1 = {v1}\n"

theorem two_threads_same_offset_no_race :
    Runner.summary (twoThreadsSameOffset 11 29) = some ([], true) ∧
    Runner.summary (twoThreadsSameOffset 29 29) = some ([], false) := by
  constructor <;> native_decide

/-- Two threads with the same `%tid.x = 0` in CTAs 0 and 1 store `13` and `31` to `[a]` with no synchronization and
reload `[a]`.
Wrong reading separated: keying `.local` locations by `tid` without `cta`, which races across CTAs and admits `(31, 31)`. -/
def twoCtasSameTid (v0 v1 : Nat) : String :=
  "name two-ctas-same-tid-local-no-race\nexpect allowed\ngrid 2\nblock 1\n" ++
  "decl .global .u32 y0;\ndecl .global .u32 y1;\nlocal .local .align 4 .u32 a;\n" ++
  "thread 0 0\n  st.local.u32 [a], 13;\n  ld.local.u32 %r1, [a];\n  st.global.u32 [y0], %r1;\n" ++
  "thread 1 0\n  st.local.u32 [a], 31;\n  ld.local.u32 %r1, [a];\n  st.global.u32 [y1], %r1;\n" ++
  s!"final y0 = {v0}\nfinal y1 = {v1}\n"

theorem two_ctas_same_tid_no_race :
    Runner.summary (twoCtasSameTid 13 31) = some ([], true) ∧
    Runner.summary (twoCtasSameTid 31 31) = some ([], false) := by
  constructor <;> native_decide

/-! ## 3. Thread-relative generic `.local` window and `cvta{.to}.local.u64` (T966, T982, `S:5653–5661`, `S:19545–19576`) -/

/-- Lane 1 forms a generic pointer to `[a+4]` with `cvta.local.u64` and shuffles both 32-bit halves to lane 0, the two
lanes sharing one body, so each shuffle is one line on the full mask (D-WARP).
- `mode = 0`: lane 0 loads generically through lane 1's pointer (`ld.u32 [%rd4]`) — reads lane 0's own `a[1] = 3`, not
  lane 1's `4` (`T966`).
- `mode = 1`: lane 0 converts lane 1's pointer back with `cvta.to.local.u64` and loads via `ld.local.u32` — reads lane
  0's own `a[1] = 3`, not lane 1's `4` (`T966`).
- `mode = 2`: lane 0 writes `7` through lane 1's pointer (`st.u32 [%rd4], 7`) and reloads its own `[a+4]` (`7`).
- `mode = 3`: lane 0 writes `7` through lane 1's pointer (`st.u32 [%rd4], 7`) while lane 1 reloads its own
  `[a+4]` — still `4`, never `7` (`T982`).
Only one thread loads in each mode (≤ 10 candidate programs, exhaustive under `Runner.summary`'s 64-program cap).
Wrong reading separated: tagging a `cvta.local` generic address with the forming thread's id rather than resolving the
`.local` window relative to the executing thread (`T966`, `T982`). -/
def laneExchangeGenericLocal (mode v : Nat) : String :=
  "name lane-exchange-generic-local\nexpect allowed\nblock 2\n" ++
  "decl .global .u32 y;\nlocal .local .align 4 .u32 a[2];\n" ++
  "thread 0 0\n  B:\n  mov.u32 %r9, %tid.x;\n  setp.eq.u32 %p0, %r9, 0;\n" ++
  "  @%p0 st.local.u32 [a], 1;\n  @%p0 st.local.u32 [a+4], 3;\n" ++
  "  @!%p0 st.local.u32 [a], 2;\n  @!%p0 st.local.u32 [a+4], 4;\n" ++
  "  mov.u64 %rd1, a;\n  add.u64 %rd1, %rd1, 4;\n  cvta.local.u64 %rd2, %rd1;\n" ++
  "  cvt.u32.u64 %r2, %rd2;\n  shr.b64 %rd3, %rd2, 32;\n  cvt.u32.u64 %r3, %rd3;\n" ++
  "  shfl.sync.idx.b32 %r4, %r2, 1, 0x1f, 0xffffffff;\n  shfl.sync.idx.b32 %r5, %r3, 1, 0x1f, 0xffffffff;\n" ++
  "  cvt.u64.u32 %rd4, %r4;\n  cvt.u64.u32 %rd5, %r5;\n  shl.b64 %rd5, %rd5, 32;\n  or.b64 %rd4, %rd4, %rd5;\n" ++
  (if mode == 0 then "  @%p0 ld.u32 %r6, [%rd4];\n  @%p0 st.global.u32 [y], %r6;\n"
   else if mode == 1 then "  @%p0 cvta.to.local.u64 %rd6, %rd4;\n  @%p0 ld.local.u32 %r6, [%rd6];\n  @%p0 st.global.u32 [y], %r6;\n"
   else if mode == 2 then "  @%p0 st.u32 [%rd4], 7;\n  @%p0 ld.local.u32 %r6, [a+4];\n  @%p0 st.global.u32 [y], %r6;\n"
   else "  @%p0 st.u32 [%rd4], 7;\n  @!%p0 ld.local.u32 %r6, [a+4];\n  @!%p0 st.global.u32 [y], %r6;\n") ++
  "thread 0 1\n  bra B;\n" ++
  s!"final y = {v}\n"

theorem generic_pointer_from_other_lane_load :
    Runner.summary (laneExchangeGenericLocal 0 3) = some ([], true) ∧
    Runner.summary (laneExchangeGenericLocal 0 4) = some ([], false) ∧
    Runner.summary (laneExchangeGenericLocal 1 3) = some ([], true) ∧
    Runner.summary (laneExchangeGenericLocal 1 4) = some ([], false) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

theorem generic_pointer_from_other_lane_store :
    Runner.summary (laneExchangeGenericLocal 2 7) = some ([], true) ∧
    Runner.summary (laneExchangeGenericLocal 3 4) = some ([], true) ∧
    Runner.summary (laneExchangeGenericLocal 3 7) = some ([], false) := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

/-- `cvta.to.local.u64` on an address outside the generic `.local` window leaves the result undefined (`S:19565–19569`):
both on a global generic address and on a raw `.local` offset `a`, whose difference `a - localGeneric` has the low 32 bits
`a`: the decode clamps it to `2^31`, which names nothing (`cvta`). -/
def cvtaToLocalFromGlobalKernel : String :=
".version 9.0
.target sm_100a
.address_size 64
.global .align 4 .u32 g = 9;
.visible .entry k(.param .u32 p)
{
  .local .align 4 .u32 a;
  .reg .u64 %rd<3>;
  .reg .u32 %r<2>;
  st.local.u32 [a], 5;
  cvta.global.u64 %rd1, g;
  cvta.to.local.u64 %rd2, %rd1;
  ld.local.u32 %r1, [%rd2];
  ret;
}
"

def cvtaToLocalFromRawLocalKernel : String :=
".version 9.0
.target sm_100a
.address_size 64
.visible .entry k(.param .u32 p)
{
  .local .align 4 .u32 a;
  .reg .u64 %rd<3>;
  .reg .u32 %r<2>;
  st.local.u32 [a], 5;
  mov.u64 %rd1, a;
  cvta.to.local.u64 %rd2, %rd1;
  ld.local.u32 %r1, [%rd2];
  ret;
}
"

theorem cvta_to_local_outside_window_undefined :
    kernelSummary cvtaToLocalFromGlobalKernel [0] [some 5] = some (true, false, [], true) ∧
    kernelSummary cvtaToLocalFromRawLocalKernel [0] [some 5] = some (true, false, [], true) := by
  constructor <;> native_decide

/-- `cvta.local.u64` clamps its operand to `2^31`: `2^64 - localGeneric + 2^32` (`0xffff_f001_0000_0000`), which
unclamped 64-bit addition would wrap onto the first `.global` variable `g` at `2^32`, clamps to `localGeneric + 2^31`
and names nothing (`undefined = true`; a window is as large as its space, `S:5655–5656`).
Wrong reading separated: unclamped `.add 64` in `cvta.local.u64`. -/
def cvtaLocalWrapKernel : String :=
".version 9.0
.target sm_100a
.address_size 64
.global .align 4 .u32 g = 99;
.visible .entry k(.param .u32 p)
{
  .local .align 4 .u32 a;
  .reg .u64 %rd<3>;
  .reg .u32 %r<2>;
  mov.u64 %rd1, 0xfffff00100000000;
  cvta.local.u64 %rd2, %rd1;
  ld.u32 %r1, [%rd2];
  ret;
}
"

theorem cvta_local_wrap_clamped_undefined :
    kernelSummary cvtaLocalWrapKernel [0] [some 99] = some (true, false, [], true) := by native_decide

/-- Unlike `.param` (`S:3101–3104`), `.local` does not lie within `.global` (`S:5655–5658`): `cvta.to.global.u64` on a
`cvta.local.u64` pointer names nothing in `.global` (`undefined = true`, `S:19565–19569`), and a 256-bit generic
`ld.v4.u64` into `.local` (`wideWin`, `S:17886–17889`) likewise names nothing (`undefined = true`). -/
def cvtaToGlobalOfLocalKernel : String :=
".version 9.0
.target sm_100a
.address_size 64
.visible .entry k(.param .u32 p)
{
  .local .align 4 .u32 a;
  .reg .u64 %rd<3>;
  .reg .u32 %r<2>;
  st.local.u32 [a], 7;
  cvta.local.u64 %rd1, a;
  cvta.to.global.u64 %rd2, %rd1;
  ld.global.u32 %r1, [%rd2];
  ret;
}
"

def wideGenericOnLocalKernel : String :=
".version 9.0
.target sm_100a
.address_size 64
.visible .entry k(.param .u32 p)
{
  .local .align 32 .b8 depot[32];
  .reg .u64 %rd<6>;
  mov.u64 %rd1, 0;
  st.local.v2.u64 [depot], {%rd1, %rd1};
  st.local.v2.u64 [depot+16], {%rd1, %rd1};
  cvta.local.u64 %rd5, depot;
  ld.v4.u64 {%rd1, %rd2, %rd3, %rd4}, [%rd5];
  ret;
}
"

theorem local_outside_global_window_undefined :
    kernelSummary cvtaToGlobalOfLocalKernel [0] [some 7] = some (true, false, [], true) ∧
    kernelSummary wideGenericOnLocalKernel [0] [some 0] = some (true, false, [], true) := by
  constructor <;> native_decide

/-! ## 4. Disjoint `.param`/`.local` addresses, depot bounds, gap and alignment (`S:5607–5614`, `S:5624–5627`, D-LAY) -/

/-- Accessing a `.local` variable's state-space address in `.param` or a `.param` variable's address in `.local`, or
converting one with the other space's `cvta`, is undefined (`S:5624–5627`, `S:19560–19576`).
Wrong reading separated: numbering `.local` and `.param` variables from the same `2^18·(j + 1)` base in `Vars.of`. -/
def wrongSpaceParamLocalKernel (body : String) : String :=
s!".version 9.0
.target sm_100a
.address_size 64
.visible .entry k(.param .u32 p)
\{
  .local .align 4 .u32 a;
  .reg .u64 %rd<3>;
  .reg .u32 %r<2>;
  {body}
  ret;
}
"

theorem wrong_space_param_local_undefined :
    kernelSummary (wrongSpaceParamLocalKernel "mov.u64 %rd1, a;\n  ld.param.u32 %r1, [%rd1];") [9] [some 9] =
      some (true, false, [], true) ∧
    kernelSummary (wrongSpaceParamLocalKernel "mov.u64 %rd1, p;\n  st.local.u32 [%rd1], 5;\n  ld.local.u32 %r1, [%rd1];")
      [9] [some 5] = some (true, false, [], true) ∧
    kernelSummary (wrongSpaceParamLocalKernel "st.local.u32 [a], 5;\n  mov.u64 %rd1, p;\n  cvta.local.u64 %rd2, %rd1;\n  ld.u32 %r1, [%rd2];")
      [9] [some 5] = some (true, false, [], true) ∧
    kernelSummary (wrongSpaceParamLocalKernel "mov.u64 %rd1, a;\n  cvta.param.u64 %rd2, %rd1;\n  ld.u32 %r1, [%rd2];")
      [9] [some 9] = some (true, false, [], true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

def depotOffsetKernel (off : Nat) (ty : String) : String :=
s!".version 9.0
.target sm_100a
.address_size 64
.visible .entry k(.param .u32 p)
\{
  .local .align 16 .b8 __local_depot0[16];
  .reg .u64 %rd<3>;
  mov.u64 %rd1, __local_depot0;
  mov.u64 %rd2, 1;
  st.local.{ty} [%rd1+{off}], %rd2;
  ret;
}
"

def depotVecMisalignedKernel : String :=
".version 9.0
.target sm_100a
.address_size 64
.visible .entry k(.param .u32 p)
{
  .local .align 16 .b8 __local_depot0[32];
  .reg .u64 %rd<3>;
  mov.u64 %rd1, __local_depot0;
  mov.u64 %rd2, 1;
  st.local.v2.u64 [%rd1+8], {%rd2, %rd2};
  ret;
}
"

/-- Two `.local` variables sit `2^18` apart (`Vars.of`): walking `+4` past 4-byte `a` names nothing (`undefined = true`)
rather than `b`'s bytes, while accessing `b` directly is clean.
Wrong reading separated: packing `.local` variables adjacently with no unmapped gap. -/
def twoLocalsGapKernel (pastA : Bool) : String :=
s!".version 9.0
.target sm_100a
.address_size 64
.visible .entry k(.param .u32 p)
\{
  .local .align 4 .u32 a;
  .local .align 4 .u32 b;
  .reg .u64 %rd<2>;
  .reg .u32 %r<2>;
  st.local.u32 [a], 1;
  st.local.u32 [b], 9;
  mov.u64 %rd1, {if pastA then "a" else "b"};
  ld.local.u32 %r1, [%rd1+{if pastA then "4" else "0"}];
  ret;
}
"

theorem depot_bounds_gap_and_alignment :
    kernelSummary (depotOffsetKernel 8 "u64") [0] [] = some (true, true, [], false) ∧
    kernelSummary (depotOffsetKernel 16 "u32") [0] [] = some (true, false, [], true) ∧
    kernelSummary (depotOffsetKernel 12 "u64") [0] [] = some (true, false, [], true) ∧
    kernelSummary (depotOffsetKernel 2 "u32") [0] [] = some (true, false, [], true) ∧
    kernelSummary depotVecMisalignedKernel [0] [] = some (true, false, [], true) ∧
    kernelSummary (twoLocalsGapKernel true) [0] [some 9] = some (true, false, [], true) ∧
    kernelSummary (twoLocalsGapKernel false) [0] [some 9] = some (true, true, [], false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-! ## 5. Read before any write and partial-word write (`Val.leftover`, `S:2915`, `S:4177–4179`, `S:6873–6876`, D-LO) -/

def readBeforeWriteKernel : String :=
".version 9.0
.target sm_100a
.address_size 64
.visible .entry k(.param .u32 p)
{
  .local .align 4 .u32 a;
  .reg .u32 %r<2>;
  ld.local.u32 %r1, [a];
  ret;
}
"

def partialWriteKernel (full : Bool) : String :=
s!".version 9.0
.target sm_100a
.address_size 64
.visible .entry k(.param .u32 p)
\{
  .local .align 4 .u32 a;
  .reg .u32 %r<2>;
  st.local.u16 [a], 5;
  {if full then "st.local.u16 [a+2], 0;" else ""}
  ld.local.u32 %r1, [a];
  ret;
}
"

/-- Reading an unwritten `.local` word, or reading 4 bytes after writing only 2, faults with `"leftover"`.
Wrong reading separated: zero-initializing `.local` bytes like `.global` (`S:2915`, `S:2926`). -/
theorem read_before_write_leftover :
    kernelSummary readBeforeWriteKernel [0] [some 0] = some (true, true, ["leftover"], false) ∧
    kernelSummary (partialWriteKernel false) [0] [some 5] = some (true, true, ["leftover"], false) ∧
    kernelSummary (partialWriteKernel true) [0] [some 5] = some (true, true, [], false) := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

/-! ## 6. Scoped accesses (`strong`) on `.local` (`Exec.Invalid`, `S:17859–17861`, `S:18363–18365`, `S:27282–27284`, `S:27710–27712`) -/

def genericAccessOnLocalKernel (op : String) : String :=
s!".version 9.0
.target sm_100a
.address_size 64
.visible .entry k(.param .u32 p)
\{
  .local .align 4 .u32 a;
  .reg .u64 %rd<2>;
  .reg .u32 %r<2>;
  st.local.u32 [a], 5;
  cvta.local.u64 %rd1, a;
  {op}
  ret;
}
"

/-- Every scoped access (`strong`: generic `st.release`, `st.relaxed`, `ld.acquire`, `ld.relaxed`, `atom`, `red`) on a
`.local` byte faults (`"invalid"`), as does `.volatile` under the open corner at `Exec.Invalid` (`Front.strengthOf`
decodes `.volatile` as `.relaxed.gpu`), while weak generic `st` and `ld` at a `cvta.local.u64` pointer are clean.
Wrong reading separated: faulting only read-modify-writes on `Space.local` (which wrongly certifies generic
`st.release.gpu` or `ld.acquire.gpu` through a `cvta.local` pointer), or faulting weak `.local` stores as on `Space.param`. -/
theorem scoped_and_volatile_on_local_invalid :
    kernelSummary (genericAccessOnLocalKernel "st.release.gpu.u32 [%rd1], 6;\n  ld.local.u32 %r1, [a];") [0] [some 6] =
      some (true, true, ["invalid"], false) ∧
    kernelSummary (genericAccessOnLocalKernel "st.relaxed.cta.u32 [%rd1], 6;\n  ld.local.u32 %r1, [a];") [0] [some 6] =
      some (true, true, ["invalid"], false) ∧
    kernelSummary (genericAccessOnLocalKernel "ld.acquire.gpu.u32 %r1, [%rd1];") [0] [some 5] =
      some (true, true, ["invalid"], false) ∧
    kernelSummary (genericAccessOnLocalKernel "ld.relaxed.cta.u32 %r1, [%rd1];") [0] [some 5] =
      some (true, true, ["invalid"], false) ∧
    kernelSummary (genericAccessOnLocalKernel "atom.add.u32 %r1, [%rd1], 1;") [0] [some 5] =
      some (true, true, ["invalid"], false) ∧
    kernelSummary (genericAccessOnLocalKernel "red.add.u32 [%rd1], 1;") [0] [some 5] =
      some (true, true, ["invalid"], false) ∧
    kernelSummary (genericAccessOnLocalKernel "st.volatile.u32 [%rd1], 6;\n  ld.local.u32 %r1, [a];") [0] [some 6] =
      some (true, true, ["invalid"], false) ∧
    kernelSummary (genericAccessOnLocalKernel "ld.volatile.local.u32 %r1, [a];") [0] [some 5] =
      some (true, true, ["invalid"], false) ∧
    kernelSummary (genericAccessOnLocalKernel "st.u32 [%rd1], 6;\n  ld.u32 %r1, [%rd1];") [0] [some 6] =
      some (true, true, [], false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-! ## 7. `Exec.ProxyCovers` on `Space.local` (`S:27097–27102`) -/

/-- One `.local` byte (location 0), a proxy fence naming `w` (event 1), and a read of location 0 (event 2). -/
def localFenceProg (w : Win) : Check.Prog :=
  ({ locs := 1, ctas := #[0], home := #[0], locals := [0], answer := fun _ => none,
     evs := #[.init 0 (.num 1),
              .own 0 0 0 (.fence (.proxy w)),
              .own 0 1 0 (.acc ⟨[0], .read .weak .ret (.num 1)⟩)] } : Layout).prog

/-- `fence.proxy.async` (`.generic`) covers `Space.local`, while `.global`, `.shared::cta` and `.shared::cluster` do not.
Wrong reading separated: placing `.local` bytes in `Space.global`, `Space.param` or `Space.shared`. -/
theorem proxy_generic_covers_local :
    (localFenceProg .generic).proxyCovers 1 2 = true ∧
    (localFenceProg .generic).G.ProxyCovers 1 2 := by
  refine ⟨by decide, .inl ⟨0, 0, 0, .generic, rfl, fun l hl => ?_⟩⟩
  simp [localFenceProg, Check.Layout.prog, Check.Layout.exec, Check.Layout.ev, Check.Layout.space, Exec.In, Exec.fp,
    Ev.fp] at hl ⊢
  subst hl; simp

theorem proxy_global_misses_local :
    (localFenceProg (.sp .global)).proxyCovers 1 2 = false ∧
    ¬(localFenceProg (.sp .global)).G.ProxyCovers 1 2 := by
  refine ⟨by decide, ?_⟩
  rintro (⟨_, _, _, _, hf, hcov⟩ | ⟨-, ⟨_, _, _, hf⟩, -⟩)
  · simp [localFenceProg, Check.Layout.prog, Check.Layout.exec, Check.Layout.ev] at hf
    obtain ⟨-, -, -, rfl⟩ := hf
    have := hcov 0 (by simp [localFenceProg, Check.Layout.prog, Check.Layout.exec, Check.Layout.ev, Exec.In, Exec.fp, Ev.fp])
    simp [localFenceProg, Check.Layout.prog, Check.Layout.exec, Check.Layout.space] at this
  · simp [localFenceProg, Check.Layout.prog, Check.Layout.exec, Check.Layout.ev] at hf

theorem proxy_shared_misses_local :
    (localFenceProg (.sp .shared)).proxyCovers 1 2 = false ∧
    ¬(localFenceProg (.sp .shared)).G.ProxyCovers 1 2 := by
  refine ⟨by decide, ?_⟩
  rintro (⟨_, _, _, _, hf, hcov⟩ | ⟨-, ⟨_, _, _, hf⟩, -⟩)
  · simp [localFenceProg, Check.Layout.prog, Check.Layout.exec, Check.Layout.ev] at hf
    obtain ⟨-, -, -, rfl⟩ := hf
    have := hcov 0 (by simp [localFenceProg, Check.Layout.prog, Check.Layout.exec, Check.Layout.ev, Exec.In, Exec.fp, Ev.fp])
    simp [localFenceProg, Check.Layout.prog, Check.Layout.exec, Check.Layout.space] at this
  · simp [localFenceProg, Check.Layout.prog, Check.Layout.exec, Check.Layout.ev] at hf

theorem proxy_cluster_misses_local :
    (localFenceProg .cluster).proxyCovers 1 2 = false ∧
    ¬(localFenceProg .cluster).G.ProxyCovers 1 2 := by
  refine ⟨by decide, ?_⟩
  rintro (⟨_, _, _, _, hf, hcov⟩ | ⟨-, ⟨_, _, _, hf⟩, -⟩)
  · simp [localFenceProg, Check.Layout.prog, Check.Layout.exec, Check.Layout.ev] at hf
    obtain ⟨-, -, -, rfl⟩ := hf
    have := hcov 0 (by simp [localFenceProg, Check.Layout.prog, Check.Layout.exec, Check.Layout.ev, Exec.In, Exec.fp, Ev.fp])
    simp [localFenceProg, Check.Layout.prog, Check.Layout.exec, Check.Layout.space] at this
  · simp [localFenceProg, Check.Layout.prog, Check.Layout.exec, Check.Layout.ev] at hf

/-! ## 8. Static PTX space, qualifier, refusal and slot checks -/

def wrapLocalKernel (top : String) (decl : String) (body : String) : String :=
s!".version 9.0
.target sm_100a
.address_size 64
{top}
.visible .entry k(.param .u32 p)
\{
  {decl}
  .reg .u64 %rd<3>;
  .reg .u32 %r<3>;
  {body}
  ret;
}
"

theorem static_local_checks :
    -- symbol space checks (`S:3066–3069`, `S:5652–5661`, `S:19546`, `S:19560–19576`)
    (decodeKernelText (wrapLocalKernel "" ".local .u32 a;" "ld.u32 %r1, [a];")).isOk = false ∧
    (decodeKernelText (wrapLocalKernel "" ".local .u32 a;" "ld.global.u32 %r1, [a];")).isOk = false ∧
    (decodeKernelText (wrapLocalKernel "" ".local .u32 a;" "ld.shared.u32 %r1, [a];")).isOk = false ∧
    (decodeKernelText (wrapLocalKernel "" ".local .u32 a;" "ld.param.u32 %r1, [a];")).isOk = false ∧
    (decodeKernelText (wrapLocalKernel ".global .u32 g;" "" "ld.local.u32 %r1, [g];")).isOk = false ∧
    (decodeKernelText (wrapLocalKernel ".global .u32 g;" "" "cvta.local.u64 %rd1, g;")).isOk = false ∧
    (decodeKernelText (wrapLocalKernel "" ".local .u32 a;" "cvta.to.local.u64 %rd1, a;")).isOk = false ∧
    -- 32-bit `cvta{.to}.local.u32` refused by name (the module's address size is 64, `S:48416–48426`)
    refusedKernel (wrapLocalKernel "" ".local .u32 a;" "cvta.local.u32 %r1, %r2;") = true ∧
    refusedKernel (wrapLocalKernel "" ".local .u32 a;" "cvta.to.local.u32 %r1, %r2;") = true ∧
    -- `.local` qualifiers (`S:17858–17870`, `S:18086`, `S:18362–18374`, `S:27245`, `S:27679`)
    (decodeKernelText (wrapLocalKernel "" ".local .u32 a;" "ld.local.acquire.gpu.u32 %r1, [a];")).isOk = false ∧
    (decodeKernelText (wrapLocalKernel "" ".local .u32 a;" "ld.local.relaxed.gpu.u32 %r1, [a];")).isOk = false ∧
    (decodeKernelText (wrapLocalKernel "" ".local .u32 a;" "ld.local.nc.u32 %r1, [a];")).isOk = false ∧
    (decodeKernelText (wrapLocalKernel "" ".local .u32 a;" "st.local.release.gpu.u32 [a], %r1;")).isOk = false ∧
    (decodeKernelText (wrapLocalKernel "" ".local .u32 a;" "st.local.relaxed.gpu.u32 [a], %r1;")).isOk = false ∧
    (decodeKernelText (wrapLocalKernel "" ".local .u32 a;" "atom.local.add.u32 %r1, [a], 1;")).isOk = false ∧
    (decodeKernelText (wrapLocalKernel "" ".local .u32 a;" "red.local.add.u32 [a], 1;")).isOk = false ∧
    -- `.local` initializer forbidden (`S:2915`, `S:4177–4179`) and `final` on `.local` rejected (`Runner.finalOf`)
    (decodeKernelText (wrapLocalKernel "" ".local .u32 a = 1;" "")).isOk = false ∧
    (Runner.verdictOf "name f\nexpect allowed\nblock 1\nlocal .local .u32 a;\nthread 0 0\n  st.local.u32 [a], 1;\nfinal a = 1\n").isOk = false ∧
    -- `Vars.of` `2^18` slot boundary
    (decodeKernelText (wrapLocalKernel "" ".local .align 4 .b8 big[262144];" "")).isOk = false ∧
    (decodeKernelText (wrapLocalKernel "" ".local .align 4 .b8 ok[262140];" "")).isOk = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

#print axioms spill_reload_depot
#print axioms two_threads_same_offset_no_race
#print axioms two_ctas_same_tid_no_race
#print axioms generic_pointer_from_other_lane_load
#print axioms generic_pointer_from_other_lane_store
#print axioms cvta_to_local_outside_window_undefined
#print axioms cvta_local_wrap_clamped_undefined
#print axioms local_outside_global_window_undefined
#print axioms wrong_space_param_local_undefined
#print axioms depot_bounds_gap_and_alignment
#print axioms read_before_write_leftover
#print axioms scoped_and_volatile_on_local_invalid
#print axioms proxy_generic_covers_local
#print axioms proxy_global_misses_local
#print axioms proxy_shared_misses_local
#print axioms proxy_cluster_misses_local
#print axioms static_local_checks

end Lachesis.Tests.Local
