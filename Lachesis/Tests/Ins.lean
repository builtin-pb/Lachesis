import Tools.Runner

/-!
# EVT: the decode's rules for common instructions, decided on programs

Each rule a check adds to the decode (`Front.lean`) on small programs, decided through the checker (`Runner.summary`:
the program's faults and whether `final x = v` is admitted; `mark`: the runner's mark and verdict, where a value is
open), the value PTX gives admitted and a plausible wrong reading's not:

* **An address `[r+k]`** is the sum at the register's width (S:5590; `Src.disp`): `addr_sum` (a store through
  `[%rd1+4]` writes `y[1]`, not `y[0]`, the offset dropped); `addr_neg` (`+-4` is a signed offset: the store writes
  `y[0]`, where an unsigned 32-bit offset would name nothing and fault; a base above `2^32` is not cut to 32 bits);
  `addr_guard` (the sum is read under the instruction's guard: a false guard reads no never-written base register,
  D82); `addr_spin` (a recognized polling loop on `[%rd1+4]` acquires: the stale value is not admitted, which a
  line-by-line loop leaves undecided). a check: `disp_no_register` (a displacement takes no extra line: 300 of them
  emit the same instruction count as their symbol twin, where a register sum per displacement would add 300 `add`
  lines), `disp_range` (the signed 32-bit range, S:5590, refused
  past it), `shared_width` and `shared_mismatch` (a `.shared` address is not truncated to 32 bits, S:5626–5627 over
  S:5616–5618: a 64-bit register holding `2^32` above `dst`, a global address or a generic address names no shared byte).
* **A special register the launch fixes** is a register the launch writes with its value at the thread's place
  (`PTX.launched`, `Front.sregOf`, S:46588–47410), for
  thread 33 of CTA 3 in a grid of 4 CTAs of 64 threads, clusters of 2 (CTA 6 of 8 in clusters of 4 for `%cluster_ctaid`,
  which is then not the cluster's id): `sreg_ctaid` (3, not the rank 1),
  `sreg_ctarank` (1, not `%ctaid.x`'s 3), `sreg_laneid` (1, not `%tid.x`'s 33), `sreg_cluster_ctaid` (1),
  `sreg_sizes` (`%nctaid.x` 4, `%ntid.x` 64, `%cluster_nctaid.x` 2, not each other), `sreg_yz`
  (`%ctaid.y` 0 and `%ntid.y` 1 in a 1-D launch), `sreg_lanemask` (the two masks at lane 1, `le` 3, not 1);
  a check: `sreg_label` (a line two CTAs reach reads each one's own `%ctaid.x`, S:46810–46823, not the body's owner's).
* **A special register that varies is open** (`varying`): `clock_open` (`%clock` and `%clock64` any
  value: 0 and 7 admitted), `sreg_smid` (`%smid`, which may change during execution, likewise).
* **A `try_wait` time hint in a register is read** (S:29884–29891, D82, replacing reading, which finding 7 refuted): `hint_register` (a never-written hint register faults, in a
  recognized retry loop and in a one-shot query; a written one is no fault).
* **`tcgen05.commit [r+k]`** (K:fa4-1cta:935): `commit_disp` (the arrive-on reaches the mbarrier at `r + k`).
* **`mbarrier.init`'s count in a register** is read at the step and range-checked (S:29127–29130; `Instr.mbInit`):
  `mbinit_register` (1 completes the phase on one arrival, 2 does not; 0 and a never-written register undefined).
* **A polling loop's comparand** may be another operand than the value read, and its lines computing alike in every
  iteration run once before it (`Front.loopAt`): `spin_register` (a shape of CUTLASS's Ampere stream-K GEMM, among the
  kernels studied: the register's value is the exit's, a never-written one read, D82), `cas_register` (another of its
  shapes: a swap value set inside the loop, an exit on the swap's own comparand) and `loop_lines` (lines before the poll
  and any after it), `loop_undefined` (a body with no result on a value that repeats the loop); a wait loop's line
  before its query likewise (`wait_line_hoisted`), one after it staying with the exit (`wait_lines_after`), and one
  closed by two branches, `@p bra X; bra L; X:` (`wait_two_branches`).
* **`ld.global.nc`** reads through a proxy only a launch's start and end cross (S:7056–7059, D-NC; `Exec.proxy`):
  `nc_unordered` (T074's arm: its load returning the store another thread makes after acquiring its later release is
  admitted; a plain load's is not), `nc_clean` (an nc load of a word no thread writes: clean, its initial value),
  `nc_dep` (an nc load may return a write its own release enables, and races with it, where a plain load's program is
  clean), `nc_launch` (a launch that starts after another ended orders the load and a write, one way or the other; an early
  start does not, nor a `griddepcontrol.wait` before the load), `nc_heard` (so does a launch two later; but a flag released
  after the load does not order it before what follows the flag).
* **A weak `.b128` access** is one access of 16 bytes, `mov.b128` packing and unpacking two 64-bit halves:
  `b128_weak` (the high half read back, not the low; another thread's store to its last word races with it, to the
  next word's not); a strong one is refused (`refusals`).
* **A signed load or `cvt` into a wider register** sign-extends to the register's width (S:17946–17949, S:8673–8675;
  `Compute.lean`): `sext_load` (`ld.s8` of 255 is `0xFFFFFFFF`, not 255), `sext_cvt` (`cvt.s16.s32` of
  `0x18000` is `0xFFFF8000`, not `0x8000`; `cvt.s16.u8` of `0xFF` is `0xFF`, the source zero-extended first);
  `sext_poll` (a polled signed load into a wider register compares the extended value).
* **`.shared` variables lie as the machines lay them** (`Vars.of`): `shared_next` (a store past `a` writes `c`,
  declared next; with `c` declared first, or past a gap its alignment leaves, it names nothing: undefined),
  `shared_unused` (a 64 KiB variable and an unused word leave the program decodable, finding),
  `shared_unnamed` (only named variables are laid out: past `a`, an unnamed `u` skipped, `b` races; `u` named, clean).
* **`cvta` of a `.shared` address** adds the shared window's generic base (`sharedGeneric`): `cvta_shared` (a
  generic store through the converted address writes the tile, read back generically, through `.shared` and through
  the address converted back; `.shared::cluster` alike; a `mov` instead would name nothing). `cvta.to` of an address
  outside the space gives any number: `cvta_to_outside`.
* **`cp.reduce.async.bulk`** is a unit reducing each element (`Instr.cpReduce`): `reduce_int` (`add.u32` makes
  each word 4 + 3, not either operand; `min.u32` 3; `add.u64` likewise), `reduce_float` (`add.f32` the exact sum,
  subnormals kept: 4 + 3 at `2^-149` is 7, 3 and 4 forbidden), `reduce_size` (a size not a multiple of 16 undefined),
  `reduce_relay` (a completion does not wait for the reduction in time, D-RC: behind a relaxed relay a peer's store
  may land first; behind a proxy fence and a release it may not), `reduce_stages` (it still orders the reduction before
  the thread's own later load, and its source read before the thread's later store to the source), `reduce_atomic` (two
  CTAs' reductions of one word lose no update).
* **`setmaxnreg` and `griddepcontrol`** are no line (D-SMR): `no_line` (each runs on; a `setmaxnreg`
  count outside [24, 256] or not a multiple of 8 refused).
* **A floating-point atomic `add`** writes an open value (as floating-point arithmetic, `Memory.lean`'s `atom`):
  an exchange with any value of its width, still atomic: `flt_atomic`; a packed one is an atomic access per half
  (S:27886–27888; `Instr.red`'s elements): `packed_red`.
* **`cp.async`'s source size** `n` (S:20881–20884; `Instr.cpAsync`): the first `n` bytes copied, the rest zero, no
  source read at 0 (T970), above the copy size undefined: `cp_src_size`; only the `n` bytes read must exist, the
  address aligned to the copy size (S:20891–20892; `Vars.locate`): `cp_src_short`.
* **Refused by name** (each needing a design of its own; the front end's forms): a 32-bit `cvta` of a shared, parameter or local address, a strong or vector `.b128` access,
  unmeasured `mma.sync` paths, `brx.idx.uni` (`refusals`, where the `.branchtargets` range shorthand decodes), an offset of `2^18` or more
  from a variable (`sym_offset_range`), `tcgen05.mma`'s `.collector::*` usages but the default `::discard` (`collector_refused`) and its block-scaled forms outside the measured blocks (`block_scale_read`, where DeepGEMM's and FlashInfer's spellings decode; a `.multicast::cluster` bulk copy and
  `clusterlaunchcontrol` decode: `Tests/Clc.lean`; `ldmatrix` and `stmatrix` decode: `Tests/Matrix.lean`; `.local`
  accesses and 64-bit `cvta` `.local` decode: `Tests/Local.lean`).
* **`.L2::cache_hint` and `createpolicy`** (D-POL, T971): each hinted access decodes with its policy in the last operand
  (`cache_hint_decodes`; tensor copies in `Tests/Tmap.lean`); it runs with a policy of `cachePolicies` and has no step
  with any other constant, nor `createpolicy` with a fraction outside (0.0, 1.0] (`cache_policy_values`); a policy the
  thread created passes, whatever 64 bits `createpolicy` gave (`created_policy_steps`), and those bits are open
  (`created_policy_bits`).
* **`brx.idx` with `.branchtargets`** (`Instr.brx`, `Front.codeOf`, S:26371–26406, S:48777–48784):
  zero-based unsigned 32-bit dispatch to forward and backward labels (`brx_dispatch`), out-of-range `index ≥ length`
  and negative `.s32` bit patterns undefined (`brx_oob`, `brx_mask32`), false guard skipping both `D82` and bounds check
  while true guard or unwritten guard predicate faults on unwritten register (`brx_guard`), `codeOf` rejecting `bra`
  to a `.branchtargets` table, `brx.idx` through a plain label, and a table entry naming another table (`brx_sort_decode`),
  `Runner.succs` guard fallthrough and full table reachability (`brx_reach_barrier`), and `.branchtargets` inside a retry
  loop keeping `D-Q1` loop recognition and `.acquire` ordering (`branchtargets_loop_acquire`).
* **`trap`** has no step (S:46393–46420; `Instr.trap`): `trap_undefined` (a run reaching it is undefined; a skipped one
  is nothing).
* **Vector and packed `atom` and `red`** (S:27258–27270, S:27690–27702): a vector `red` adds element `i`
  of `b` to element `i` of `[a]`, each element its own access (`vector_red`); an `atom` on a packed or vector type
  returns the old elements and adds each (`vector_atom`; one access, D-B128); `vector_red_race` (a scalar `.f32` on one
  element of a racing `.v4.f32` reduction is morally strong with it, a `.b32` store not; with a `.v4.f32` `atom`,
  neither).
* **`mov.b16` packs and unpacks two bytes** (S:17107–17125): `mov_b16` (`{a, b}` is `a | b << 8`, not
  `b | a << 8`).
* **An initializer is read at its declared type** (S:2433–2438, S:4153–4166): `init_types` (a `0d`
  literal at `.f32` its value, `1.5`, at `.f64` its bits; an integer at `.f32`, which ptxas rejects, and a `0f` literal
  at `.f64`, whose bits ptxas zero-extends instead of converting the value, not read).
-/

namespace Lachesis.Ins

open Lachesis Runner

/-- A one-thread program at CTA `cta`, `%tid.x` `tid` of the launch `head` (its `grid`, `block`, `cluster` lines), running
`body`, then storing `%r9` to the global word `x`, with `final x = v`. -/
def progAt (head : String) (cta tid : Nat) (body : String) (v : Nat) : String :=
  s!"name ins\nexpect allowed\n{head}decl .global .u32 x;\ndecl .global .u32 y[2];\n" ++
  s!"thread {cta} {tid}\n{body}  st.global.u32 [x], %r9;\nfinal x = {v}\n"

/-- `progAt` for thread 0 of a one-thread block. -/
def prog (body : String) (v : Nat) : String := progAt "block 1\n" 0 0 body v

/-- A litmus text's mark and verdict as the runner gives them (`Runner.markOf`, with `verdictOf`'s bounds). -/
def mark (text : String) : Option (String × String) := do
  let T ← (testOf text).toOption
  let (m, v) := markOf T (Id.run (searchOf T 400 64))
  pure (m.name, v)

/-- A litmus text's faults the checker finds (`verdictOf`), where an open value (`Found.opened`) is tried over the
written values only. -/
def faultsOf (text : String) : Option (List String) := (verdictOf text).toOption.map (·.1.faults)

/-- Whether a litmus text decodes. -/
def decodes (text : String) : Bool := (Front.readLitmus text).isOk

/-- Whether a litmus text is refused by name (`refused: …`, the runner's REFUSED). -/
def refused (text : String) : Bool :=
  match verdictOf text with
  | .error e => e.startsWith "refused:"
  | .ok _ => false

/-! ## Addresses `[r+k]` -/

def addrSum (v : Nat) : String :=
  prog "  mov.u64 %rd1, y;\n  mov.u32 %r1, 7;\n  st.global.u32 [%rd1+4], %r1;\n  ld.global.u32 %r9, [y+4];\n" v

/-- `[%rd1+4]` names `y[1]`: its 7 is read back there, its 0 is not (the offset dropped). -/
theorem addr_sum : summary (addrSum 7) = some ([], true) ∧ summary (addrSum 0) = some ([], false) := by
  constructor <;> native_decide

def addrNeg (v : Nat) : String :=
  prog ("  mov.u64 %rd1, y;\n  add.u64 %rd2, %rd1, 4;\n  mov.u32 %r1, 7;\n  st.global.u32 [%rd2+-4], %r1;\n" ++
    "  ld.global.u32 %r9, [y];\n") v

/-- A store through `[%rd2+4]`, `%rd2` being `y + 2^32`. -/
def addrHigh : String :=
  prog "  mov.u64 %rd1, y;\n  add.u64 %rd2, %rd1, 4294967296;\n  st.global.u32 [%rd2+4], 1;\n  mov.u32 %r9, 0;\n" 0

/-- `[%rd2+-4]` is `y + 4 - 4`, at 64 bits: no fault, and `y[0]` holds 7; `[%rd2+4]` with `%rd2` above `2^32` names
nothing (undefined), where a sum cut to 32 bits would name `y[1]` (a global address is 64 bits; `shared_width`). -/
theorem addr_neg : summary (addrNeg 7) = some ([], true) ∧ summary (addrNeg 0) = some ([], false) ∧
    (summary addrHigh).map (·.1) = some ["undefined"] := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

def addrGuard (v : Nat) : String :=
  prog "  mov.u32 %r1, 0;\n  setp.ne.u32 %p1, %r1, 0;\n  @%p1 st.global.u32 [%rd5+4], 1;\n  mov.u32 %r9, 3;\n" v

/-- Under a false guard, the sum does not read the never-written `%rd5`: no fault (an unguarded sum would fault, D82). -/
theorem addr_guard : summary (addrGuard 3) = some ([], true) := by native_decide

def addrSpin (v : Nat) : String :=
  s!"name ins\nexpect allowed\nblock 64\ndecl .global .u32 x;\ndecl .global .u32 y[2];\n" ++
  "thread 0 0\n  mov.u32 %r2, 5;\n  st.global.u32 [y], %r2;\n  mov.u32 %r3, 1;\n  st.release.gpu.global.u32 [y+4], %r3;\n" ++
  "thread 0 32\n  mov.u64 %rd1, y;\n  L:\n  ld.acquire.gpu.global.u32 %r1, [%rd1+4];\n  setp.eq.u32 %p1, %r1, 0;\n" ++
  s!"  @%p1 bra L;\n  ld.global.u32 %r9, [y];\n  st.global.u32 [x], %r9;\nfinal x = {v}\n"

/-- A polling loop on `[%rd1+4]` is recognized: leaving it acquires the release, so the stale 0 is not admitted, and the
program is clean. -/
theorem addr_spin : summary (addrSpin 5) = some ([], true) ∧ summary (addrSpin 0) = some ([], false) := by
  constructor <;> native_decide

/-! ## Special registers -/

/-- Thread 33 of CTA 3, in a grid of 4 CTAs of 64 threads in clusters of 2, storing special register `r`. -/
def sreg (r : String) (v : Nat) : String :=
  progAt "grid 4\nblock 64\ncluster 2\n" 3 33 s!"  mov.u32 %r9, {r};\n" v

theorem sreg_ctaid : summary (sreg "%ctaid.x" 3) = some ([], true) ∧ summary (sreg "%ctaid.x" 1) = some ([], false) := by
  constructor <;> native_decide

theorem sreg_ctarank :
    summary (sreg "%cluster_ctarank" 1) = some ([], true) ∧ summary (sreg "%cluster_ctarank" 3) = some ([], false) := by
  constructor <;> native_decide

theorem sreg_laneid : summary (sreg "%laneid" 1) = some ([], true) ∧ summary (sreg "%laneid" 33) = some ([], false) := by
  constructor <;> native_decide

def sreg8 (r : String) (v : Nat) : String :=
  progAt "grid 8\nblock 64\ncluster 4\n" 6 33 s!"  mov.u32 %r9, {r};\n" v

theorem sreg_cluster_ctaid :
    summary (sreg "%cluster_ctaid.x" 1) = some ([], true) ∧ summary (sreg "%cluster_ctaid.x" 3) = some ([], false) ∧
    summary (sreg8 "%cluster_ctaid.x" 2) = some ([], true) ∧ summary (sreg8 "%cluster_ctaid.x" 1) = some ([], false) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

theorem sreg_sizes :
    summary (sreg "%nctaid.x" 4) = some ([], true) ∧ summary (sreg "%nctaid.x" 2) = some ([], false) ∧
    summary (sreg "%ntid.x" 64) = some ([], true) ∧ summary (sreg "%ntid.x" 4) = some ([], false) ∧
    summary (sreg "%cluster_nctaid.x" 2) = some ([], true) ∧ summary (sreg "%cluster_nctaid.x" 4) = some ([], false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

theorem sreg_yz : summary (sreg "%ctaid.y" 0) = some ([], true) ∧ summary (sreg "%ntid.y" 1) = some ([], true) := by
  constructor <;> native_decide

theorem sreg_lanemask :
    summary (sreg "%lanemask_le" 3) = some ([], true) ∧ summary (sreg "%lanemask_le" 1) = some ([], false) ∧
    summary (sreg "%lanemask_ge" 0xFFFFFFFE) = some ([], true) := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

/-- `%smid` may change during execution (S:46921–46925): any value. -/
theorem sreg_smid :
    mark (prog "  mov.u32 %r9, %smid;\n" 0) = some ("PASS", "no fault found, outcome admitted") ∧
    mark (prog "  mov.u32 %r9, %smid;\n" 7) = some ("PASS", "no fault found, outcome admitted") := by
  constructor <;> native_decide

/-! ## Counters -/

def clock (v : Nat) : String := prog "  mov.u32 %r9, %clock;\n" v

def clock64 (v : Nat) : String := prog "  mov.u64 %rd9, %clock64;\n  cvt.u32.u64 %r9, %rd9;\n" v

/-- A counter's value is open: 0 and 7 are both admitted. -/
theorem clock_open :
    mark (clock 0) = some ("PASS", "no fault found, outcome admitted") ∧
    mark (clock 7) = some ("PASS", "no fault found, outcome admitted") ∧
    mark (clock64 7) = some ("PASS", "no fault found, outcome admitted") := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

/-! ## A time hint in a register -/

/-- A wait for phase 0 after its one arrival, with hint `%r5` (`init` writes it or not), in a retry loop (`loop`) or
alone. -/
def hintReg (init : String) (loop : Bool) (v : Nat) : String :=
  "name ins\nexpect allowed\nblock 1\ndecl .global .u32 x;\nlocal .shared .b64 bar;\nthread 0 0\n" ++ init ++
  "  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.shared::cta.b64 _, [bar];\n  L:\n" ++
  "  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0, %r5;\n" ++ (if loop then "  @!%p1 bra L;\n" else "") ++
  s!"  mov.u32 %r9, 1;\n  st.global.u32 [x], %r9;\nfinal x = {v}\n"

/-- The hint register `%r5` is read (D82): never written, the program is undefined, in a loop and alone; written, the
wait completes, no fault. -/
theorem hint_register :
    (summary (hintReg "" true 1)).map (·.1) = some ["undefined"] ∧
    (summary (hintReg "" false 1)).map (·.1) = some ["undefined"] ∧
    summary (hintReg "  mov.u32 %r5, 1000;\n" true 1) = some ([], true) ∧
    summary (hintReg "  mov.u32 %r5, 1000;\n" false 1) = some ([], true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

/-! ## `mbarrier.init` with a register count -/

/-- `mbarrier.init` with count `%r1` (set by `init`), one arrival, then a wait on phase 0. -/
def mbInitReg (init : String) : String :=
  progAt "block 1\nlocal .shared .align 8 .b64 bar;\n" 0 0
    (init ++ "  mbarrier.init.shared::cta.b64 [bar], %r1;\n  mbarrier.arrive.shared::cta.b64 %rd0, [bar];\n  L:\n" ++
      "  mbarrier.try_wait.parity.shared::cta.b64 %p2, [bar], 0;\n  @!%p2 bra L;\n  mov.u32 %r9, 1;\n") 1

/-- The count is the register's value at the step: 1 completes the phase on the one arrival, 2 does not (the wait
hangs); 0 is outside [1, 2^20 − 1] and a never-written register is read (D82): both undefined (from there any
outcome). -/
theorem mbinit_register :
    summary (mbInitReg "  mov.u32 %r1, 1;\n") = some ([], true) ∧
    summary (mbInitReg "  mov.u32 %r1, 2;\n") = some (["hang"], false) ∧
    summary (mbInitReg "  mov.u32 %r1, 0;\n") = some (["undefined"], true) ∧
    summary (mbInitReg "") = some (["undefined"], true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

/-! ## Polling loops on a register -/

/-- Thread 0 publishes `y[0] = 5` by a release of `y[1] = 1`; thread 32 sets `%r5` (by `init`) and polls `y[1]` until it
reads `%r5` (`setp.ne`, as in CUTLASS's Ampere stream-K GEMM, among the kernels studied), then reads `y[0]`. -/
def spinReg (init : String) (v : Nat) : String :=
  "name ins\nexpect allowed\nblock 64\ndecl .global .u32 x;\ndecl .global .u32 y[2];\n" ++
  "thread 0 0\n  st.global.u32 [y], 5;\n  st.release.gpu.global.u32 [y+4], 1;\n" ++
  s!"thread 0 32\n{init}  L:\n  ld.acquire.gpu.global.u32 %r1, [y+4];\n  setp.ne.u32 %p1, %r1, %r5;\n" ++
  s!"  @%p1 bra L;\n  ld.global.u32 %r9, [y];\n  st.global.u32 [x], %r9;\nfinal x = {v}\n"

/-- The loop is recognized with the register as its comparand: on `%r5 = 1` it exits acquiring the release (5 admitted,
the stale 0 not, the program clean); on `%r5 = 2`, never written, it hangs; a never-written `%r5` is read (D82). -/
theorem spin_register :
    summary (spinReg "  mov.u32 %r5, 1;\n" 5) = some ([], true) ∧
    summary (spinReg "  mov.u32 %r5, 1;\n" 0) = some ([], false) ∧
    summary (spinReg "  mov.u32 %r5, 2;\n" 5) = some (["hang"], false) ∧
    summary (spinReg "" 5) = some (["undefined"], true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

/-- A shape of CUTLASS's Ampere stream-K GEMM, among the kernels studied: a compare-and-swap loop whose swap value is
set by a line inside the loop (`mov.u32 %r6, 0`, computing alike in every iteration: it runs before the loop) and which
exits on reading its comparand `%r5`, the register it swaps on (`setp.ne.s32`): an iteration that repeats leaves the
word unchanged. -/
def casReg (v : Nat) : String :=
  "name ins\nexpect allowed\nblock 64\ndecl .global .u32 x;\ndecl .global .u32 y[2];\n" ++
  "thread 0 0\n  st.global.u32 [y], 5;\n  st.release.gpu.global.u32 [y+4], 1;\n" ++
  "thread 0 32\n  mov.u32 %r5, 1;\n  L:\n  mov.u32 %r6, 0;\n" ++
  "  atom.acquire.gpu.global.cas.b32 %r1, [y+4], %r5, %r6;\n  setp.ne.s32 %p1, %r1, %r5;\n" ++
  s!"  @%p1 bra L;\n  ld.global.u32 %r9, [y];\n  st.global.u32 [x], %r9;\nfinal x = {v}\n"

/-- The loop is one `casSpin`: 5 admitted, the stale 0 not, the program clean. -/
theorem cas_register : summary (casReg 5) = some ([], true) ∧ summary (casReg 0) = some ([], false) := by
  constructor <;> native_decide

/-- A polling loop of thread 0 whose lines are `lines` (`%r1` the value read from `y[1]`). -/
def spinLines (pre post : String) : String :=
  "name ins\nexpect allowed\nblock 1\ndecl .global .u32 x;\ndecl .global .u32 y[2];\nthread 0 0\n  L:\n" ++
  s!"{pre}  ld.relaxed.gpu.global.u32 %r1, [y+4];\n{post}  @%p1 bra L;\n  st.global.u32 [x], 1;\nfinal x = 1\n"

/-- A loop that repeats on 205 alone, the one number its body is defined on. -/
private def rareBody : String := spinLines "" ("  mul.lo.u32 %r2, %r1, 7;\n  setp.eq.u32 %p2, %r2, 1435;\n" ++
  "  selp.u32 %r3, 1, 0, %p2;\n  rem.u32 %r4, 5, %r3;\n  setp.eq.u32 %p1, 1, 1;\n")

/-- Lines after the poll are the loop's body, run on the value each attempt reads: one that reads the test's predicate
(`selp`) or the value read (`add`); a second test of what the first computes. A line that writes over the value read
(`mov`) is what the test then reads: this loop never leaves. One that no value makes repeat waits for nothing and has no
step: the value read compared with itself, or its `and` with 0, whose branch ptxas deletes (T016, T578). Lines before
the poll run once before the loop, a register written twice there included. A loop that the
values tried leave undefined may still wait on another (`rareBody`): left open, and a hang once that one is tried. -/
theorem loop_lines :
    summary (spinLines "" "  setp.ne.u32 %p1, %r1, 0;\n  selp.u32 %r7, 1, 0, %p1;\n") = some ([], true) ∧
    summary (spinLines "" "  add.u32 %r7, %r1, 1;\n  setp.ne.u32 %p1, %r7, 1;\n") = some ([], true) ∧
    summary (spinLines "" "  add.u32 %r7, %r1, 1;\n  setp.ne.u32 %p1, %r7, 2;\n") = some (["hang"], false) ∧
    summary (spinLines "" "  setp.ne.u32 %p1, %r1, %r1;\n") = some (["undefined"], true) ∧
    summary (spinLines "" "  and.b32 %r7, %r1, 0;\n  setp.ne.u32 %p1, %r7, 0;\n") = some (["undefined"], true) ∧
    summary (spinLines "" "  add.u32 %r7, %r1, 100;\n  setp.eq.u32 %p1, %r7, 117;\n") = some ([], true) ∧
    summary (spinLines "" "  add.u32 %r7, %r1, 1;\n  setp.eq.u32 %p1, %r1, 9;\n  mov.u32 %r1, 3;\n") = some ([], true) ∧
    summary (spinLines "" "  mov.u32 %r1, 0;\n  setp.ne.u32 %p1, %r1, 1;\n") = some (["hang"], false) ∧
    summary (spinLines "" "  mov.u32 %r6, 0;\n  setp.ne.u32 %p1, %r1, %r6;\n") = some ([], true) ∧
    summary (spinLines "  mov.u32 %r6, 1;\n  mov.u32 %r6, 0;\n" "  setp.ne.u32 %p1, %r1, %r6;\n") = some ([], true) ∧
    ["", "values 205\n"].map (fun vs => faultsOf (rareBody.replace "block" (vs ++ "block"))) = [some [], some ["hang"]] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- A loop whose body has no result on 1 (`rem` by 0, D-FL's open value), which it reads before the 2 it leaves on. -/
def undefinedMid (poll : String) : String :=
  "name ins\nexpect bad\ngrid 2\ndecl .global .u32 x;\nthread 0 0\n  st.relaxed.gpu.global.u32 [x], 1;\n" ++
  s!"  st.relaxed.gpu.global.u32 [x], 2;\nthread 1 0\n  L:\n  {poll};\n  sub.u32 %r2, %r1, 1;\n" ++
  "  rem.u32 %r3, 7, %r2;\n  setp.ne.u32 %p1, %r1, 2;\n  @%p1 bra L;\n"

/-- The attempts a loop's one step stands for are judged too: the first, which may read any value the loop reads, is an
invalid access where the body has no result on it (`Op.defined`), a load's and a compare-and-swap's alike. A reading that
runs the body on the last value alone calls both programs clean. -/
theorem loop_undefined :
    (summary (undefinedMid "ld.relaxed.gpu.global.u32 %r1, [x]")).map (·.1) = some ["invalid"] ∧
    (summary (undefinedMid "atom.relaxed.gpu.global.cas.b32 %r1, [x], 0, 0")).map (·.1) = some ["invalid"] := by
  constructor <;> native_decide

/-- Thread 32 waits on an mbarrier thread 0 arrives on after storing 5, its loop computing the barrier's address on a
line before the query (`line`), as PyTorch's TMA scatter-add kernel, among the kernels studied, computes its parity; the
loop closed by `back`. -/
def waitLine (line : String) (v : Nat) (back : String := "  @!%p2 bra L;\n") : String :=
  "name ins\nexpect allowed\nblock 64\ndecl .global .u32 x;\nlocal .shared .align 8 .b64 bar;\nlocal .shared .u32 d;\n" ++
  "thread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  bar.sync 0;\n  st.shared.u32 [d], 5;\n" ++
  "  mbarrier.arrive.shared::cta.b64 %rd0, [bar];\nthread 0 32\n  bar.sync 0;\n  L:\n" ++
  s!"{line}  mbarrier.try_wait.parity.shared::cta.b64 %p2, [%r1], 0;\n{back}" ++
  s!"  ld.shared.u32 %r9, [d];\n  st.global.u32 [x], %r9;\nfinal x = {v}\n"

set_option maxHeartbeats 1000000 in
/-- The line computes alike in every iteration and runs once before the loop, which is one `waitLoop`: 5 admitted, the
stale 0 not (run line by line, the loop would be left undecided). A `cvta` there is such a line too
(in that kernel); run line by line, the query would acquire nothing (D-Q1). -/
theorem wait_line_hoisted :
    summary (waitLine "  mov.u32 %r1, bar;\n" 5) = some ([], true) ∧
    summary (waitLine "  mov.u32 %r1, bar;\n" 0) = some ([], false) ∧
    summary (waitLine ("  cvta.shared::cta.u64 %rd5, bar;\n  cvta.to.shared::cta.u64 %rd6, %rd5;\n" ++
      "  cvt.u32.u64 %r1, %rd6;\n") 0) = some ([], false) := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

set_option maxHeartbeats 1000000 in
/-- A wait loop's lines after its query stay with the exit, which reads the constant one sets (the exit of a toy
mbarrier ring among the kernels studied, with its constant moved inside the loop): one `waitLoop`, the stale 0 not
admitted. -/
theorem wait_lines_after :
    summary (waitLine "  mov.u32 %r1, bar;\n" 0 ("  mov.b32 %r5, 0;\n  selp.b32 %r6, 1, %r5, %p2;\n" ++
      "  setp.eq.s32 %p7, %r6, 0;\n  @%p7 bra L;\n")) = some ([], false) := by
  native_decide

set_option maxHeartbeats 1000000 in
/-- A wait loop closed by two branches, the exit forward and the branch back, as CUTLASS's Blackwell GEMM, among the
kernels studied, writes it (`@%p2 bra X; bra L; X:`), is the same `waitLoop` (finding 6): 5 admitted, the
stale 0 not. The pair exiting on a false answer (`@!%p2 bra X`) reaches a wait with no step. -/
theorem wait_two_branches :
    summary (waitLine "  mov.u32 %r1, bar;\n" 5 "  @%p2 bra X;\n  bra L;\n  X:\n") = some ([], true) ∧
    summary (waitLine "  mov.u32 %r1, bar;\n" 0 "  @%p2 bra X;\n  bra L;\n  X:\n") = some ([], false) ∧
    summary (waitLine "  mov.u32 %r1, bar;\n" 5 "  @!%p2 bra X;\n  bra L;\n  X:\n") = some (["undefined"], true) := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

/-! ## `trap` -/

def trapAt (c : Nat) : String :=
  prog s!"  mov.u32 %r1, {c};\n  setp.ne.u32 %p1, %r1, 0;\n  @%p1 trap;\n  mov.u32 %r9, 1;\n" 1

/-- A run reaching `trap` is undefined (S:46393–46420: it aborts the kernel), from there any outcome; a `trap` its guard
skips is nothing. -/
theorem trap_undefined : summary (trapAt 1) = some (["undefined"], true) ∧ summary (trapAt 0) = some ([], true) := by
  constructor <;> native_decide

/-! ## `ld.global.nc` -/

/-- T074's arm (`litmus/memory/lb-nc-load-then-release-store-peer-acquire`): thread 0 of CTA 0 loads `x` (`load`), then
releases `y`; thread 0 of CTA 1 acquires `y`, then stores `x`; the load answers `r`, the acquire 1. -/
def ncLb (load : String) (r : Nat) : String :=
  "name ins\nexpect allowed\ngrid 2\ndecl .global .u32 x;\ndecl .global .align 128 .u32 y;\n" ++
  s!"thread 0 0\n{load}  st.release.gpu.global.u32 [y], 1;\nthread 1 0\n  ld.acquire.gpu.global.u32 %r1, [y];\n" ++
  s!"  st.relaxed.gpu.global.u32 [x], 1;\nreads 0 {r}\nreads 1 1\n"

/-- T074's outcome (HW+): the nc load returns the store thread 1 makes after acquiring thread 0's later release, as no
order leads out of the load within its launch; a plain load's same outcome is not admitted (causality, S:7576–7577).
Both programs race, the plain load's as the acquire may read 0. -/
theorem nc_unordered :
    summary (ncLb "  ld.global.nc.u32 %r1, [x];\n" 1) = some (["race"], true) ∧
    summary (ncLb "  ld.global.u32 %r1, [x];\n" 1) = some (["race"], false) ∧
    summary (ncLb "  ld.global.u32 %r1, [x];\n" 0) = some (["race"], true) := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

/-- Thread 0 of CTA 0 loads `y`, which no thread writes, through `ld.global.nc` and stores it to `x`; thread 0 of CTA 1
stores 5 to `z`. -/
def ncClean (v : Nat) : String :=
  "name ins\nexpect allowed\ngrid 2\ndecl .global .u32 x;\ndecl .global .u32 y;\ndecl .global .u32 z;\n" ++
  "thread 0 0\n  ld.global.nc.u32 %r1, [y];\n  st.global.u32 [x], %r1;\nthread 1 0\n  st.global.u32 [z], 5;\n" ++
  s!"final x = {v}\n"

/-- An nc load of a word no thread writes is clean and reads its initial value: 0 admitted, the written 5 not. -/
theorem nc_clean : summary (ncClean 0) = some ([], true) ∧ summary (ncClean 5) = some ([], false) := by
  constructor <;> native_decide

/-- scrutiny: thread 0 of CTA 0 loads `x` by `load` and releases the value to `y`; thread 0 of CTA 1 acquires
`y` and stores 1 to `x` only if it read 1; the load answers 1, the acquire 1. -/
def ncDep (load : String) : String :=
  "name ins\nexpect allowed\ngrid 2\ndecl .global .u32 x;\ndecl .global .align 128 .u32 y;\n" ++
  s!"thread 0 0\n{load}  st.release.gpu.global.u32 [y], %r1;\nthread 1 0\n  ld.acquire.gpu.global.u32 %r1, [y];\n" ++
  "  setp.ne.u32 %p1, %r1, 1;\n  @%p1 bra END;\n  st.relaxed.gpu.global.u32 [x], 1;\n  END:\nreads 0 1\nreads 1 1\n"

/-- The nc load may return the store its own release enables (no causality order leads out of it within its launch,
D-NC), and the two race; a plain load may not (S:7576–7577), so no run stores `x` and the program is clean, the outcome
forbidden. Read with causality for nc loads, the nc program would be clean too. -/
theorem nc_dep :
    summary (ncDep "  ld.global.nc.u32 %r1, [x];\n") = some (["race"], true) ∧
    summary (ncDep "  ld.global.u32 %r1, [x];\n") = some ([], false) := by
  constructor <;> native_decide

/-- Two launches of one thread each, the second started `after 0` or `early 0`; `x` starts at 0. -/
def ncLaunch (start first second reads : String) : String :=
  "name ins\nexpect allowed\ngrid 2\ndecl .global .u32 x;\ndecl .global .u32 y;\nlaunch 0\nthread 0 0\n" ++
  s!"  griddepcontrol.launch_dependents;\n{first}launch 0 {start} 0\nthread 1 0\n{second}{reads}\n"

/-- **A launch's start and end order an nc load and a write** (D-NC; T664): the load reads what an ended launch wrote,
not the value before, and never what a later launch writes once its own has ended, by a start or a wait. Started early,
the same pair races, either way round, and the wait does not order a load after it, which ptxas may issue first. -/
theorem nc_launch :
    let st := "  st.global.u32 [x], 1;\n"
    let nc := "  ld.global.nc.u32 %r1, [x];\n"
    let wait := "  griddepcontrol.wait;\n"
    summary (ncLaunch "after" st nc "reads 1 0") = some ([], false) ∧
    summary (ncLaunch "after" st nc "reads 1 1") = some ([], true) ∧
    summary (ncLaunch "early" st (wait ++ nc) "reads 1 0") = some (["race"], true) ∧
    summary (ncLaunch "early" st nc "reads 1 0") = some (["race"], true) ∧
    summary (ncLaunch "after" nc st "reads 0 1") = some ([], false) ∧
    summary (ncLaunch "early" nc (wait ++ st) "reads 0 1") = some ([], false) ∧
    summary (ncLaunch "early" nc st "reads 0 1") = some (["race"], true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- A running launch loads `x` by `load` and releases a flag; one of another stream acquires it, reading 1, and ends, and
the next in that stream stores `x`, which the load answers. -/
def ncHeard (load : String) : String :=
  "name ins\nexpect allowed\ngrid 3\ndecl .global .u32 x;\ndecl .global .align 128 .u32 y;\nlaunch 0\nthread 0 0\n" ++
  s!"  {load}.u32 %r1, [x];\n  st.release.sys.global.u32 [y], 1;\nlaunch 0\nthread 1 0\n" ++
  "  ld.acquire.sys.global.u32 %r9, [y];\nlaunch 0 after 1\nthread 2 0\n  st.global.u32 [x], 1;\nreads 0 1\nreads 1 1\n"

/-- Three launches, each started after the one before has ended; the first runs `first`, the second does nothing and the
third runs `last`. -/
def ncOn (first last reads : String) : String :=
  "name ins\nexpect allowed\ngrid 3\ndecl .global .u32 x;\nlaunch 0\nthread 0 0\n" ++
  s!"{first}launch 0 after 0\nthread 1 0\n  ret;\nlaunch 0 after 1\nthread 2 0\n{last}{reads}\n"

/-- **Only the end of its own launch orders an nc load before a write**, and hands it on: a store two launches later does
not race with the load (`ncOn`), though the host names only the launch before. But the load may return the store of a
launch that only follows a flag released after the load, as ptxas issues it after a later release store (T074); a plain
load may not, both programs racing, as the acquire may read 0. The two separate a start before which every proxy was
released, the texture proxy too, and one at which that proxy never surfaces (`Surfaces`). -/
theorem nc_heard :
    let st := "  st.global.u32 [x], 1;\n"
    let nc := "  ld.global.nc.u32 %r1, [x];\n"
    summary (ncOn nc st "reads 0 1") = some ([], false) ∧
    summary (ncOn st nc "reads 2 0") = some ([], false) ∧
    summary (ncHeard "ld.global.nc") = some (["race"], true) ∧
    summary (ncHeard "ld.global") = some (["race"], false) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

/-! ## `.b128` accesses -/

/-- One thread packs 1 and 2 into a 128-bit register, stores it to `g` with a weak `st.b128`, loads it back with a weak
`ld.b128`, unpacks it and stores the high half's low word. -/
def b128 (v : Nat) : String :=
  progAt "block 1\nlocal .reg .b128 %rq<2>;\ndecl .global .align 16 .b8 g[32];\n" 0 0
    ("  mov.b64 %rd1, 1;\n  mov.b64 %rd2, 2;\n  mov.b128 %rq0, {%rd1, %rd2};\n  st.global.b128 [g], %rq0;\n" ++
      "  ld.global.b128 %rq1, [g];\n  mov.b128 {%rd3, %rd4}, %rq1;\n  cvt.u32.u64 %r9, %rd4;\n") v

/-- Thread 0 of CTA 0 stores 16 bytes at `g` with a weak `st.b128`; thread 0 of CTA 1 stores a word at `g + off`. -/
def b128Race (off : Nat) : String :=
  "name ins\nexpect bad\ngrid 2\nlocal .reg .b128 %rq<2>;\ndecl .global .align 16 .b8 g[32];\n" ++
  "thread 0 0\n  mov.b64 %rd1, 1;\n  mov.b128 %rq0, {%rd1, %rd1};\n  st.global.b128 [g], %rq0;\n" ++
  s!"thread 1 0\n  st.global.u32 [g+{off}], 3;\n"

/-- The 16 bytes are one access: the high half 2 is read back, not the low half's 1; a store to their last word races
with them, one to the next word does not. -/
theorem b128_weak :
    summary (b128 2) = some ([], true) ∧ summary (b128 1) = some ([], false) ∧
    (summary (b128Race 12)).map (·.1) = some ["race"] ∧ (summary (b128Race 16)).map (·.1) = some [] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

/-! ## Sign-extension -/

/-- `ld.global.s8` of the byte 255 into a 32-bit register is -1, `0xFFFFFFFF`, not 255. -/
theorem sext_load :
    summary (prog "  mov.u32 %r2, 255;\n  st.global.u8 [y], %r2;\n  ld.global.s8 %r9, [y];\n" 0xFFFFFFFF) =
      some ([], true) ∧
    summary (prog "  mov.u32 %r2, 255;\n  st.global.u8 [y], %r2;\n  ld.global.s8 %r9, [y];\n" 255) =
      some ([], false) := by
  constructor <;> native_decide

/-- `cvt.s16.s32` into a 32-bit register: `0x18000` cut to 16 bits, `0x8000`, sign-extended to `0xFFFF8000`;
`cvt.s16.u8` of `0xFF`: the source zero-extended to 16 bits, `0x00FF`, then sign-extended, `0xFF` (not the source's
bit 7 extended, `0xFFFFFFFF`). -/
theorem sext_cvt :
    summary (prog "  mov.u32 %r1, 0x18000;\n  cvt.s16.s32 %r9, %r1;\n" 0xFFFF8000) = some ([], true) ∧
    summary (prog "  mov.u32 %r1, 0x18000;\n  cvt.s16.s32 %r9, %r1;\n" 0x8000) = some ([], false) ∧
    summary (prog "  mov.u32 %r1, 0xFF;\n  cvt.s16.u8 %r9, %r1;\n" 0xFF) = some ([], true) ∧
    summary (prog "  mov.u32 %r1, 0xFF;\n  cvt.s16.u8 %r9, %r1;\n" 0xFFFFFFFF) = some ([], false) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

/-- A polling loop on `[f]` loading with `ld` of type `ty` (scrutiny: `spins8`), exiting on -1. -/
def pollTy (ty : String) : String :=
  "name ins\nexpect allowed\ngrid 2\ndecl .global .align 4 .b8 f[4];\nthread 0 0\n  mov.u32 %r0, 255;\n" ++
  s!"  st.relaxed.gpu.global.u8 [f], %r0;\nthread 1 0\n  LF:\n  ld.relaxed.gpu.global.{ty} %r1, [f];\n" ++
  "  setp.ne.s32 %p1, %r1, -1;\n  @%p1 bra LF;\n"

/-- A polled signed byte in a wider register is compared extended: 255 is −1, on which the loop leaves; read unsigned it
is 255, and the loop hangs. -/
theorem sext_poll : (summary (pollTy "s8")).map (·.1) = some [] ∧ (summary (pollTy "u8")).map (·.1) = some ["hang"] := by
  constructor <;> native_decide

/-! ## `.shared` variables and `cvta` -/

/-- One thread with the shared variables `decls` zeroes `c`, stores 7 at `a + 4` and reads `c`. -/
def sharedNext (decls : String) (v : Nat) : String :=
  progAt ("block 1\n" ++ decls) 0 0
    "  st.shared.u32 [c], 0;\n  mov.u32 %r1, 7;\n  st.shared.u32 [a+4], %r1;\n  ld.shared.u32 %r9, [c];\n" v

/-- `a + 4` is `c` where `c` is declared right after `a` (T1010, T1011): 7 read back, 0 not; with `c` declared first,
`a + 4` lies past the last variable, and with `c` aligned to 16 it lies in the gap: it names nothing (undefined). -/
theorem shared_next :
    summary (sharedNext "local .shared .u32 a;\nlocal .shared .u32 c;\n" 7) = some ([], true) ∧
    summary (sharedNext "local .shared .u32 a;\nlocal .shared .u32 c;\n" 0) = some ([], false) ∧
    (summary (sharedNext "local .shared .u32 c;\nlocal .shared .u32 a;\n" 0)).map (·.1) = some ["undefined"] ∧
    (summary (sharedNext "local .shared .u32 a;\nlocal .shared .align 16 .u32 c;\n" 0)).map (·.1) =
      some ["undefined"] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

/-- finding: a 64 KiB shared variable and two words, one unused, made a program undecodable (their slots
did not fit below 2^18); laid out as the machines lay them, it decodes; a small layout with an unused variable aligned
to 1024 runs. -/
theorem shared_unused :
    decodes (progAt ("block 1\nlocal .shared .align 1024 .b8 big[65536];\nlocal .shared .u32 a;\n" ++
      "local .shared .u32 u;\n") 0 0 "  st.shared.u32 [a], 3;\n  ld.shared.u32 %r9, [a];\n" 3) = true ∧
    summary (progAt ("block 1\nlocal .shared .b8 big[64];\nlocal .shared .u32 a;\n" ++
      "local .shared .align 1024 .u32 u;\n") 0 0 "  st.shared.u32 [a], 3;\n  ld.shared.u32 %r9, [a];\n" 3) =
      some ([], true) := by
  constructor <;> native_decide

/-- Shared variables `a`, `u`, `b` declared in that order; thread 0 runs `pre` and stores 7 at `a + 4`; thread 32, in
another warp, stores 1 to `b`. -/
def sharedUnnamed (pre : String) : String :=
  "name ins\nexpect allowed\nblock 64\nlocal .shared .u32 a;\nlocal .shared .u32 u;\nlocal .shared .u32 b;\n" ++
  s!"thread 0 0\n{pre}  mov.u32 %r1, 7;\n  st.shared.u32 [a+4], %r1;\nthread 0 32\n  mov.u32 %r2, 1;\n" ++
  "  st.shared.u32 [b], %r2;\n"

/-- Only the variables an instruction names are laid out (`Vars.of`; ptxas 13.3 lays out the named ones in
declaration order from 0x400 and an unnamed one after them, CO): with `u` unnamed, `a + 4` is `b`,
racing with thread 32's store (scrutiny: laying `u` out made the program clean); with `u` named, `a + 4` is
`u`, and the program is clean. -/
theorem shared_unnamed :
    (summary (sharedUnnamed "")).map (·.1) = some ["race"] ∧
    (summary (sharedUnnamed "  st.shared.u32 [u], 0;\n")).map (·.1) = some [] := by
  constructor <;> native_decide

/-- One thread zeroes `tile`, converts its address to a generic one by `cvta` (`.shared`, or `.shared::cluster` when
`cl`), stores 7 through it and reads the tile back by `back`. -/
def cvtaShared (cl : Bool) (back : String) (v : Nat) : String :=
  progAt "block 1\nlocal .shared .align 16 .b8 tile[16];\n" 0 0
    ("  st.shared.u32 [tile], 0;\n  mov.u64 %rd1, tile;\n" ++
      s!"  cvta.shared{if cl then "::cluster" else ""}.u64 %rd2, %rd1;\n  mov.u32 %r1, 7;\n  st.u32 [%rd2], %r1;\n" ++ back) v

/-- The generic store writes the tile: 7 read back generically, through `.shared`, and through the address converted
back by `cvta.to.shared`, 0 not; the conversion as a `mov` would name no variable generically (undefined). -/
theorem cvta_shared :
    summary (cvtaShared false "  ld.u32 %r9, [%rd2];\n" 7) = some ([], true) ∧
    summary (cvtaShared false "  ld.u32 %r9, [%rd2];\n" 0) = some ([], false) ∧
    summary (cvtaShared false "  ld.shared.u32 %r9, [tile];\n" 7) = some ([], true) ∧
    summary (cvtaShared false "  cvta.to.shared.u64 %rd3, %rd2;\n  ld.shared.u32 %r9, [%rd3];\n" 7) = some ([], true) ∧
    summary (cvtaShared true "  ld.shared.u32 %r9, [tile];\n" 7) = some ([], true) ∧
    (summary (progAt "block 1\nlocal .shared .align 16 .b8 tile[16];\n" 0 0
      "  mov.u64 %rd2, tile;\n  st.u32 [%rd2], 7;\n  mov.u32 %r9, 0;\n" 0)).map (·.1) = some ["undefined"] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- A text's faults and whether its outcome is admitted, its open values tried on the program's own numbers alone. -/
private def shown (text : String) : Option (List String × Bool) :=
  (verdictOf text).toOption.map fun (v, _) => (v.faults, v.admits)

/-- A `.global` address converted to `space`, and `body` on the result `%rd3`. -/
private def cvtaOutside (space body : String) (v : Nat) : String :=
  progAt "block 1\ndecl .global .u32 g;\nlocal .shared .align 4 .u32 tile;\n" 0 0
    (s!"  mov.u64 %rd2, g;\n  cvta.to.{space}.u64 %rd3, %rd2;\n  mov.u32 %r9, 0;\n" ++ body) v

/-- **`cvta.to` of an address outside the space gives any number** (S:19565–19568). An access through it is undefined at
every displacement, and so is one through its low 32 bits or a peer's `mapa` of it, as some number names no byte. A
program that only computes with it is clean, and ends in one number as in another. Wrong readings separated: the all ones
of before, which 1,025 and 2^31 − 1,024 less than 2^32 wrap round to a byte of `.shared`, and any one other number. -/
theorem cvta_to_outside :
    (["  st.shared.u32 [%rd3+1025], 7;\n", "  st.shared.u32 [%rd3+-2147482624], 7;\n",
      "  cvt.u32.u64 %r1, %rd3;\n  add.u32 %r1, %r1, 1025;\n  st.shared.u32 [%r1], 7;\n",
      "  add.u64 %rd3, %rd3, 1025;\n  mapa.shared::cluster.u64 %rd4, %rd3, 0;\n  st.shared::cluster.u32 [%rd4], 7;\n"].map
        fun body => shown (cvtaOutside "shared" body 0)) = List.replicate 4 (some (["undefined"], true)) ∧
    (["shared", "shared::cluster", "local", "param"].all fun space => [0, 7].all fun v =>
      shown (cvtaOutside space "  cvt.u32.u64 %r9, %rd3;\n" v) = some ([], true)) = true := by
  constructor <;> native_decide

/-! ## Bulk reductions -/

/-- One thread fills `tile` with 3s and `g` with 4s, fences each for the async proxy, reduces `tile` into `g` by
`cp.reduce.async.bulk` with `op` and `ty` over `k` bytes, and waits for the bulk group; `final g = v`. -/
def reduce (op ty : String) (k v : Nat) : String :=
  "name ins\nexpect allowed\nblock 1\ndecl .global .align 16 .b8 g[16];\nlocal .shared .align 16 .b8 tile[16];\n" ++
  "thread 0 0\n  mov.u32 %r0, 3;\n  st.shared.v4.u32 [tile], {%r0, %r0, %r0, %r0};\n  fence.proxy.async.shared::cta;\n" ++
  "  mov.u32 %r0, 4;\n  st.global.v4.u32 [g], {%r0, %r0, %r0, %r0};\n  fence.proxy.async.global;\n" ++
  s!"  cp.reduce.async.bulk.global.shared::cta.bulk_group.{op}.{ty} [g], [tile], {k};\n" ++
  s!"  cp.async.bulk.commit_group;\n  cp.async.bulk.wait_group 0;\nfinal g = {v}\n"

set_option maxHeartbeats 4000000 in
/-- Each element is reduced as `atom` would (S:21600–21604): `add.u32` makes `g`'s first word 7, not 3 or 4; `min.u32`
3, not 4; `add.u64` likewise (its first word 7). -/
theorem reduce_int :
    summary (reduce "add" "u32" 16 7) = some ([], true) ∧ summary (reduce "add" "u32" 16 3) = some ([], false) ∧
    summary (reduce "add" "u32" 16 4) = some ([], false) ∧
    summary (reduce "min" "u32" 16 3) = some ([], true) ∧ summary (reduce "min" "u32" 16 4) = some ([], false) ∧
    summary (reduce "add" "u64" 16 7) = some ([], true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

set_option maxHeartbeats 4000000 in
/-- A floating-point reduction's element is now the exact sum rounded to nearest even, preserving subnormals
(`AluOp.flt`, S:21499–21503): `g`'s word 4 (`4·2^-149`) plus `tile`'s word 3 (`3·2^-149`) is `0x7`, so `g`'s first word
is 7, and 3 or 4 is forbidden — like `reduce_int`, no longer open. -/
theorem reduce_float :
    summary (reduce "add" "f32" 16 7) = some ([], true) ∧ summary (reduce "add" "f32" 16 3) = some ([], false) ∧
    summary (reduce "add" "f32" 16 4) = some ([], false) := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

/-- A size not a multiple of 16 has no step (S:21484–21486): undefined. -/
theorem reduce_size : (summary (reduce "add" "u32" 8 7)).map (·.1) = some ["undefined"] := by native_decide

/-- A test expecting `e`: thread 0 of CTA 0 reduces 1s into `g` by `cp.reduce.async.bulk`, waits for its bulk group, runs
`relay` and stores 1 to the flag `f` relaxed; thread 0 of CTA 1 polls `f` with an acquiring load until it reads 1, then stores 7s to `g` by a
weak `st.global.v4`; `final g = v`. T1086's shape (`litmus/proxies/global-bulk-reduction-wait-relaxed-relay-peer-store-lands-first`),
a flag in place of its mbarrier. -/
def reduceRelay (e relay : String) (v : Nat) : String :=
  s!"name ins\nexpect {e}\ngrid 2\ndecl .global .align 16 .b8 g[16];\ndecl .global .u32 f;\n" ++
  "local .shared .align 16 .b8 tile[16];\nthread 0 0\n  mov.u32 %r0, 1;\n" ++
  "  st.shared.v4.u32 [tile], {%r0, %r0, %r0, %r0};\n  fence.proxy.async.shared::cta;\n" ++
  "  cp.reduce.async.bulk.global.shared::cta.bulk_group.add.u32 [g], [tile], 16;\n  cp.async.bulk.commit_group;\n" ++
  s!"  cp.async.bulk.wait_group 0;\n{relay}  st.relaxed.gpu.global.u32 [f], 1;\nthread 1 0\n  LF:\n" ++
  "  ld.acquire.gpu.global.u32 %r1, [f];\n  setp.ne.u32 %p1, %r1, 1;\n  @%p1 bra LF;\n  mov.u32 %r3, 7;\n" ++
  s!"  st.global.v4.u32 [g], \{%r3, %r3, %r3, %r3};\nfinal g = {v}\n"

set_option maxHeartbeats 4000000 in
/-- A completion does not wait in time for the reduction it reports (`Enables`, D-RC; T1086): behind a relaxed relay the reduction
may read the peer's 7 and leave 8, the program racy (no proxy fence orders the async-proxy reduction and the generic
store, S:7343–7354), where waiting for it in time would forbid 8. With `fence.proxy.async.global` and a release fence
before the flag the reduction precedes the store in causality order: the program is clean and only 7 is admitted. -/
theorem reduce_relay :
    (mark (reduceRelay "allowed" "" 8)).map (fun (m, v) => (m, v.startsWith "bad [race]")) = some ("PASS", true) ∧
    (mark (reduceRelay "allowed" "" 7)).map (·.1) = some "PASS" ∧
    (mark (reduceRelay "forbidden" "  fence.proxy.async.global;\n  fence.acq_rel.gpu;\n" 8)).map
      (fun (m, v) => (m, v.startsWith "clean")) = some ("PASS", true) ∧
    (mark (reduceRelay "allowed" "  fence.proxy.async.global;\n  fence.acq_rel.gpu;\n" 7)).map (·.1) = some "PASS" := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

/-- I9 programs at `.add.u32` (`litmus/inherent/I9a-…`, `I9c-…` reduce `.f32`, now exact, `reduce_float`): one
thread fills `s` with 1s, reduces it into `g`, waits by `wait`, then runs `after`. -/
def reduceStage (wait after out : String) : String :=
  "name ins\nexpect allowed\nblock 1\ndecl .global .align 16 .b8 g[16];\nlocal .shared .align 16 .b8 s[16];\n" ++
  "thread 0 0\n  mov.u32 %r0, 1;\n  st.shared.v4.u32 [s], {%r0, %r0, %r0, %r0};\n  fence.proxy.async.shared::cta;\n" ++
  "  cp.reduce.async.bulk.global.shared::cta.bulk_group.add.u32 [g], [s], 16;\n  cp.async.bulk.commit_group;\n" ++
  s!"  cp.async.bulk.{wait} 0;\n{after}{out}\n"

/-- What the completion still orders: after `wait_group 0` the thread's own load of `g` sees the reduction (1, not 0;
S:23083–23093, S:20841–20843: causality, `AloneBefore`); after `wait_group.read 0` and a proxy fence a later store of 2 to the source
is not read by the reduction (`g` 1, not 2; S:23095–23100, S:20837–20839). -/
theorem reduce_stages :
    summary (reduceStage "wait_group" "  ld.global.u32 %r1, [g];\n" "reads 0 1") = some ([], true) ∧
    summary (reduceStage "wait_group" "  ld.global.u32 %r1, [g];\n" "reads 0 0") = some ([], false) ∧
    summary (reduceStage "wait_group.read" "  fence.proxy.async.shared::cta;\n  mov.u32 %r2, 2;\n  st.shared.u32 [s], %r2;\n" "final g = 1") =
      some ([], true) ∧
    summary (reduceStage "wait_group.read" "  fence.proxy.async.shared::cta;\n  mov.u32 %r2, 2;\n  st.shared.u32 [s], %r2;\n" "final g = 2") =
      some ([], false) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

/-- A test expecting `e`: two CTAs each reduce 1s into `g` by `add.u64`; `final g = v`. -/
def reduceTwo (e : String) (v : Nat) : String :=
  let t (c : Nat) := s!"thread {c} 0\n  mov.u32 %r0, 1;\n  st.shared.v4.u32 [tile], \{%r0, %r0, %r0, %r0};\n" ++
    "  fence.proxy.async.shared::cta;\n  cp.reduce.async.bulk.global.shared::cta.bulk_group.add.u64 [g], [tile], 16;\n" ++
    "  cp.async.bulk.commit_group;\n  cp.async.bulk.wait_group 0;\n"
  s!"name ins\nexpect {e}\ngrid 2\ndecl .global .align 16 .b8 g[16];\nlocal .shared .align 16 .b8 tile[16];\n" ++
    t 0 ++ t 1 ++ s!"final g = {v}\n"

set_option maxHeartbeats 4000000 in
/-- Each element's update is atomic at its scope (S:21600–21608): two CTAs' reductions of one word do not lose an update,
so 1 is forbidden (the search's mark). The admitted 2 needs a search too long for this file (`evtchk` finds its
witness in a minute). -/
theorem reduce_atomic : (mark (reduceTwo "forbidden" 1)).map (·.1) = some "PASS" := by native_decide

/-! ## `setmaxnreg` and `griddepcontrol` -/

/-- Each is no line: the thread runs on to its store; a `setmaxnreg` count below 24 or not a multiple of 8 is refused. -/
theorem no_line :
    summary (prog "  setmaxnreg.dec.sync.aligned.u32 32;\n  mov.u32 %r9, 1;\n" 1) = some ([], true) ∧
    summary (prog "  setmaxnreg.inc.sync.aligned.u32 240;\n  mov.u32 %r9, 1;\n" 1) = some ([], true) ∧
    refused (prog "  setmaxnreg.dec.sync.aligned.u32 16;\n  mov.u32 %r9, 1;\n" 1) = true ∧
    refused (prog "  setmaxnreg.dec.sync.aligned.u32 36;\n  mov.u32 %r9, 1;\n" 1) = true ∧
    summary (prog "  griddepcontrol.wait;\n  mov.u32 %r9, 1;\n" 1) = some ([], true) ∧
    summary (prog "  griddepcontrol.launch_dependents;\n  mov.u32 %r9, 1;\n" 1) = some ([], true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-! ## Floating-point atomics -/

/-- Thread 0 runs `t0`, thread 32 runs `t1` (`%r2` holds 1.0, `y[0]` starts 0); `fltAdd` adds and reads `y[0]` back
with a strong load. -/
def fltAtom (t0 t1 : String) (v : Nat) : String :=
  "name ins\nexpect allowed\nblock 64\ndecl .global .u32 x;\ndecl .global .u32 y[2];\n" ++
  s!"thread 0 0\n  mov.b32 %r2, 0f3F800000;\n{t0}thread 0 32\n  mov.b32 %r2, 0f3F800000;\n{t1}final x = {v}\n"

def fltAdd : String :=
  "  atom.global.add.f32 %r1, [y], %r2;\n  ld.relaxed.gpu.global.u32 %r9, [y];\n  st.global.u32 [x], %r9;\n"

/-- A floating-point atomic add writes the exact sum rounded to nearest even (`AluOp.flt`, item 3): adding 1.0 to
`y[0] = 0` gives 1.0 admitted and 0 (the pre-add value) forbidden — not havoc. It is atomic: it races with a plain store
to its word, not with another thread's `red.add.f32` (each wholly overlapping and morally strong, so both adds take
effect and 1.0 is one order's result); it races with a `red.add.noftz.f16x2` on its word, each of whose halves is its own
atomic access (S:27886–27888; finding 3, where a check claimed it clean), overlapping the word only
in part (S:7102–7108); its operand is read (a never-written one is undefined, D82). -/
theorem flt_atomic :
    mark (fltAtom fltAdd "  mov.u32 %r3, 0;\n" 0x3F800000) = some ("PASS", "clean, outcome admitted") ∧
    mark (fltAtom fltAdd "  mov.u32 %r3, 0;\n" 0) = some ("FAIL", "clean, outcome forbidden") ∧
    mark (fltAtom fltAdd "  st.global.u32 [y], 1;\n" 0x3F800000) = some ("PASS", "bad [race], outcome admitted") ∧
    mark (fltAtom fltAdd "  red.global.add.f32 [y], %r2;\n" 0x3F800000) =
      some ("PASS", "clean, outcome admitted") ∧
    mark (fltAtom fltAdd "  red.gpu.global.add.noftz.f16x2 [y], %r2;\n" 0x3F800000) =
      some ("PASS", "bad [race], outcome admitted") ∧
    mark (fltAtom "  atom.global.add.f32 %r1, [y], %r7;\n  mov.u32 %r9, 0;\n  st.global.u32 [x], %r9;\n"
      "  mov.u32 %r3, 0;\n" 0) = some ("PASS", "bad [undefined], outcome admitted") := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- One thread stores the word `w` into `m`, adds `w` to it with an `op`, and copies `m` to `x` (`declM`/`accM` give
`m`'s space). -/
def fltFlush (declM accM op : String) (w v : Nat) : String :=
  s!"name ins\nexpect allowed\nblock 1\ndecl .global .u32 x;\n{declM}\nthread 0 0\n  mov.b32 %r2, {w};\n" ++
  s!"  st{accM}.u32 [m], %r2;\n  {op}\n  ld{accM}.u32 %r9, [m];\n  st.global.u32 [x], %r9;\nfinal x = {v}\n"

/-- The subnormal-flush rule decided (T903, allowed): `.f32` atomic `add` flushes subnormals to zero on a settled
`.global` space and preserves them on `.shared` (`fltAtomFtz`); `red` follows `atom`. The smallest positive `.f32`
subnormal (`0x00000001`) plus itself is `0x00000002` (subnormal): global `atom`/`red` flush it to 0 (and `0x2` is then
forbidden), shared keeps `0x2` (and 0 is forbidden). Dropping global's flush, or adding shared's, fails a side. -/
theorem flt_atomic_flush :
    mark (fltFlush "decl .global .u32 m;" ".global" "atom.global.add.f32 %r1, [m], %r2;" 1 0) =
      some ("PASS", "clean, outcome admitted") ∧
    mark (fltFlush "decl .global .u32 m;" ".global" "atom.global.add.f32 %r1, [m], %r2;" 1 2) =
      some ("FAIL", "clean, outcome forbidden") ∧
    mark (fltFlush "local .shared .u32 m;" ".shared" "atom.shared.add.f32 %r1, [m], %r2;" 1 2) =
      some ("PASS", "clean, outcome admitted") ∧
    mark (fltFlush "local .shared .u32 m;" ".shared" "atom.shared.add.f32 %r1, [m], %r2;" 1 0) =
      some ("FAIL", "clean, outcome forbidden") ∧
    mark (fltFlush "decl .global .u32 m;" ".global" "red.global.add.f32 [m], %r2;" 1 0) =
      some ("PASS", "clean, outcome admitted") := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- The preserve arm decided (`fltAtomFtz`'s every-other-float case; `.noftz` keeps subnormals, S:27915–27917): a
global `red.add.noftz.f16x2` of `0x00010001` (the smallest positive `.f16` subnormal in each half) plus itself keeps
each half's `0x0002`, so `0x00020002` is admitted and 0 forbidden — on `.global`, where `.f32` flushes, so a reading
that flushes `.f16` there, or flushes by space alone, fails. -/
theorem flt_atomic_keep :
    mark (fltFlush "decl .global .u32 m;" ".global" "red.global.add.noftz.f16x2 [m], %r2;" 0x00010001 0x00020002) =
      some ("PASS", "clean, outcome admitted") ∧
    mark (fltFlush "decl .global .u32 m;" ".global" "red.global.add.noftz.f16x2 [m], %r2;" 0x00010001 0) =
      some ("FAIL", "clean, outcome forbidden") := by
  refine ⟨?_, ?_⟩ <;> native_decide

/-- CTA 0's `red.add.noftz.f16x2` on `x` against CTA 1's `t1`. -/
def packedRed (t1 : String) : String :=
  "name ins\nexpect allowed\ngrid 2\ndecl .global .align 4 .b32 x;\nlocal .reg .b16 %rs<1>;\nthread 0 0\n" ++
  "  mov.b32 %r1, 0x3c003c00;\n  red.relaxed.gpu.global.add.noftz.f16x2 [x], %r1;\n" ++ s!"thread 1 0\n{t1}final x = 0\n"

/-- A packed reduction is one atomic access per half (S:27886–27888): a scalar `f16` reduction on either half overlaps
that half completely, morally strong (S:7102–7108), so the program is clean (packed-reduction-scalar-half,
which a 4-byte access judged racy), as is another packed one; an `f32` reduction overlaps each half in part and races
(packed-reduction-f32-race, which a 4-byte access judged clean). `faultsOf` reports the program's faults only, never its
written values (which the reduction now settles exactly, `AluOp.flt`). -/
theorem packed_red :
    faultsOf (packedRed "  mov.b16 %rs0, 0x3c00;\n  red.relaxed.gpu.global.add.noftz.f16 [x], %rs0;\n") = some [] ∧
    faultsOf (packedRed "  mov.b16 %rs0, 0x3c00;\n  red.relaxed.gpu.global.add.noftz.f16 [x+2], %rs0;\n") = some [] ∧
    faultsOf (packedRed "  mov.b32 %r2, 0x3c003c00;\n  red.relaxed.gpu.global.add.noftz.f16x2 [x], %r2;\n") = some [] ∧
    faultsOf (packedRed "  mov.b32 %r2, 0x3f800000;\n  red.relaxed.gpu.global.add.f32 [x], %r2;\n") = some ["race"] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

/-! ## Vector and packed `atom` and `red`, `mov.b16`, initializers -/

/-- One thread running `body` with 16 zero bytes `v` (S:4179–4181) and 8- and 16-bit registers, then storing `%r9`. -/
def vec (body : String) (v : Nat) : String :=
  progAt "block 1\ndecl .global .align 16 .b8 v[16];\nlocal .reg .b8 %b<4>;\nlocal .reg .b16 %rs<4>;\n" 0 0 body v

/-- `.v4.f32` adds `{1, 2, 1, 2}` in order: element 1 is `2.0`, not the reversed `1.0`; `.v2.bf16x2` twice adds each of
its four halves alone: word 1 is `(6, 2)`, not one 32-bit sum (`0x80807F00`); `.v8.f16`'s element 5 is its sixth source,
the high half of word 2. -/
theorem vector_red :
    let r := "  mov.f32 %f1, 0f3F800000;\n  mov.f32 %f2, 0f40000000;\n  red.global.add.v4.f32 [v], {%f1, %f2, %f1, %f2};\n"
    let b := "  mov.b32 %r1, 0x3F804000;\n  mov.b32 %r2, 0x40403F80;\n  red.global.add.noftz.v2.bf16x2 [v], {%r1, %r2};\n"
    let h := "  mov.b16 %rs1, 0x3C00;\n  mov.b16 %rs2, 0x4000;\n" ++
      "  red.relaxed.gpu.global.add.noftz.v8.f16 [v], {%rs1, %rs1, %rs1, %rs1, %rs1, %rs2, %rs1, %rs1};\n"
    summary (vec (r ++ "  ld.global.u32 %r9, [v+4];\n") 0x40000000) = some ([], true) ∧
    summary (vec (r ++ "  ld.global.u32 %r9, [v+4];\n") 0x3F800000) = some ([], false) ∧
    summary (vec (b ++ b ++ "  ld.global.u32 %r9, [v+4];\n") 0x40C04000) = some ([], true) ∧
    summary (vec (b ++ b ++ "  ld.global.u32 %r9, [v+4];\n") 0x80807F00) = some ([], false) ∧
    summary (vec (h ++ "  ld.global.u32 %r9, [v+8];\n") 0x40003C00) = some ([], true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- `.v4.f32` on `{1, 2, 3, 4}` returns element 1's old `2.0` (not `3.0`) and leaves element 2 `3 + 1 = 4.0`; a packed
`.f16x2` adds each half, `(1, 2)` to `(2, 4)`, `0x40004400`, not the 32-bit integer sum `0x78008000`, and returns the old
word. -/
theorem vector_atom :
    let a := "  mov.f32 %f1, 0f3F800000;\n  mov.f32 %f2, 0f40000000;\n  mov.f32 %f3, 0f40400000;\n" ++
      "  mov.f32 %f4, 0f40800000;\n  st.global.v4.f32 [v], {%f1, %f2, %f3, %f4};\n" ++
      "  atom.global.add.v4.f32 {%f5, %f6, %f7, %f8}, [v], {%f1, %f1, %f1, %f1};\n"
    let p := "  mov.b32 %r1, 0x3C004000;\n  st.global.b32 [v], %r1;\n  atom.global.add.noftz.f16x2 %r2, [v], %r1;\n"
    summary (vec (a ++ "  mov.b32 %r9, %f6;\n") 0x40000000) = some ([], true) ∧
    summary (vec (a ++ "  mov.b32 %r9, %f6;\n") 0x40400000) = some ([], false) ∧
    summary (vec (a ++ "  ld.global.u32 %r9, [v+8];\n") 0x40800000) = some ([], true) ∧
    summary (vec (p ++ "  ld.global.u32 %r9, [v];\n") 0x40004400) = some ([], true) ∧
    summary (vec (p ++ "  ld.global.u32 %r9, [v];\n") 0x78008000) = some ([], false) ∧
    summary (vec (p ++ "  mov.b32 %r9, %r2;\n") 0x3C004000) = some ([], true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- Two CTAs: CTA 0's `.v4.f32` add on `v`, a reduction or an `atom` (`red`), against CTA 1's `t1`. -/
def vecRace (red : Bool) (t1 : String) : String :=
  "name ins\nexpect allowed\ngrid 2\ndecl .global .u32 x;\ndecl .global .align 16 .b8 v[16];\nthread 0 0\n" ++
  "  mov.f32 %f1, 0f3F800000;\n" ++ (if red then "  red.relaxed.gpu.global.add.v4.f32 [v], "
    else "  atom.relaxed.gpu.global.add.v4.f32 {%f4, %f5, %f6, %f7}, [v], ") ++ "{%f1, %f1, %f1, %f1};\n" ++
  s!"thread 1 0\n{t1}final x = 0\n"

/-- An `.f32` reduction on element 2 overlaps the reduction's element completely (clean, S:27886–27888) and the `atom`'s
one access only partly (a race, D-B128's stricter half); an `.f32` `atom` likewise; a `.b32` store races either. -/
theorem vector_red_race :
    faultsOf (vecRace true "  mov.f32 %f2, 0f3F800000;\n  red.relaxed.gpu.global.add.f32 [v+8], %f2;\n") = some [] ∧
    faultsOf (vecRace true "  st.global.b32 [v+8], 7;\n") = some ["race"] ∧
    faultsOf (vecRace false "  mov.f32 %f2, 0f3F800000;\n  red.relaxed.gpu.global.add.f32 [v+8], %f2;\n") = some ["race"] ∧
    faultsOf (vecRace false "  mov.f32 %f2, 0f3F800000;\n  atom.relaxed.gpu.global.add.f32 %f3, [v+8], %f2;\n") =
      some ["race"] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

/-- `mov.b16 %rs1, {0x12, 0x34}` is `0x3412`, not `0x1234`; unpacking `0x3412` gives `0x34` as the second byte. -/
theorem mov_b16 :
    summary (vec "  mov.b16 %rs1, {0x12, 0x34};\n  cvt.u32.u16 %r9, %rs1;\n" 0x3412) = some ([], true) ∧
    summary (vec "  mov.b16 %rs1, {0x12, 0x34};\n  cvt.u32.u16 %r9, %rs1;\n" 0x1234) = some ([], false) ∧
    summary (vec "  mov.b16 %rs1, 0x3412;\n  mov.b16 {%b1, %b2}, %rs1;\n  cvt.u32.u8 %r9, %b2;\n" 0x34) = some ([], true) ∧
    summary (vec "  mov.b16 %rs1, 0x3412;\n  mov.b16 {%b1, %b2}, %rs1;\n  cvt.u32.u8 %r9, %b2;\n" 0x12) = some ([], false) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

/-- `decl`'s initializer `i` at type `t`, its low word stored. -/
def initd (t i : String) (v : Nat) : String :=
  progAt s!"block 1\ndecl .global .align 8 {t} g = {i};\n" 0 0 "  ld.global.u32 %r9, [g];\n" v

theorem init_types :
    summary (initd ".f32" "0d3FF8000000000000" 0x3FC00000) = some ([], true) ∧
    summary (initd ".f32" "0d3FF8000000000000" 0) = some ([], false) ∧
    summary (initd ".f64" "0d3FF8000000000001" 1) = some ([], true) ∧
    !decodes (initd ".f32" "1" 0) ∧ !decodes (initd ".f64" "0f3FC00000" 0) ∧ decodes (initd ".f32" "1.5" 0x3FC00000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

#print axioms vector_red
#print axioms vector_atom
#print axioms vector_red_race
#print axioms mov_b16
#print axioms init_types

/-! ## `cp.async` with a source size -/

/-- One thread fills `src` with 1s and `tile` with 7s, copies 16 bytes with source size `%r5` (set by `size`) from `src`
(or the literal `0x10000` when `unmapped`) into `tile` (T939's row), waits, and stores the word at byte `word`. -/
def cpSize (size : String) (unmapped : Bool) (word v : Nat) : String :=
  "name ins\nexpect allowed\nblock 1\ndecl .global .u32 x;\ndecl .global .align 16 .b8 src[16];\n" ++
  "local .shared .align 16 .b8 tile[16];\nthread 0 0\n  mov.u32 %r0, 1;\n" ++
  "  st.global.v4.u32 [src], {%r0, %r0, %r0, %r0};\n  mov.u32 %r0, 7;\n  st.shared.v4.u32 [tile], {%r0, %r0, %r0, %r0};\n" ++
  s!"{size}  mov.u64 %rd1, {if unmapped then "0x10000" else "src"};\n  cp.async.ca.shared.global [tile], [%rd1], 16, %r5;\n" ++
  s!"  cp.async.commit_group;\n  cp.async.wait_group 0;\n  ld.shared.u32 %r9, [tile+{word}];\n  st.global.u32 [x], %r9;\n" ++
  s!"final x = {v}\n"

set_option maxHeartbeats 1000000 in
/-- Source size 8 of 16 copies the first 8 bytes (1) and zero-fills the rest (0, not the 7 left there); 0 copies nothing
and reads no source (T970: no fault from a never-mapped address), where 4 from it is undefined; 16 copies all; 17,
above the copy size, is undefined (S:20881–20884). -/
theorem cp_src_size :
    summary (cpSize "  mov.u32 %r5, 8;\n" false 0 1) = some ([], true) ∧
    summary (cpSize "  mov.u32 %r5, 8;\n" false 8 0) = some ([], true) ∧
    summary (cpSize "  mov.u32 %r5, 8;\n" false 8 7) = some ([], false) ∧
    summary (cpSize "  mov.u32 %r5, 0;\n" false 0 0) = some ([], true) ∧
    summary (cpSize "  mov.u32 %r5, 0;\n" true 0 0) = some ([], true) ∧
    (summary (cpSize "  mov.u32 %r5, 4;\n" true 0 0)).map (·.1) = some ["undefined"] ∧
    summary (cpSize "  mov.u32 %r5, 16;\n" false 8 1) = some ([], true) ∧
    (summary (cpSize "  mov.u32 %r5, 17;\n" false 0 1)).map (·.1) = some ["undefined"] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- One thread copies 16 bytes with source size `n` from `[a]` into `tile` (7s before), `src8` an 8-byte source of 1s
and `src16` a 16-byte one, each aligned to 16, waits, and stores the word at byte `word`. -/
def cpShort (a : String) (n word v : Nat) : String :=
  "name ins\nexpect allowed\nblock 1\ndecl .global .u32 x;\ndecl .global .align 16 .b8 src8[8] = " ++
  "{1, 1, 1, 1, 1, 1, 1, 1};\ndecl .global .align 16 .b8 src16[16];\nlocal .shared .align 16 .b8 tile[16];\nthread 0 0\n  mov.u32 %r0, 7;\n" ++
  "  st.shared.v4.u32 [tile], {%r0, %r0, %r0, %r0};\n" ++
  s!"  mov.u32 %r5, {n};\n  cp.async.ca.shared.global [tile], [{a}], 16, %r5;\n" ++
  s!"  cp.async.wait_all;\n  ld.shared.u32 %r9, [tile+{word}];\n  st.global.u32 [x], %r9;\nfinal x = {v}\n"

set_option maxHeartbeats 1000000 in
/-- A copy reads its source's first `n` bytes only (S:20881–20884), aligned to the copy size (S:20891–20892), so an
8-byte source backs a 16-byte copy of source size 8 (finding 5: no fault; bytes 0–7 copied, 8–15 zero);
source size 9 reads a byte past it (undefined). The alignment stays the copy size's: `[src16+8]`, 8 bytes backing it
but aligned to 8 only, is undefined with source size 8. -/
theorem cp_src_short :
    summary (cpShort "src8" 8 0 16843009) = some ([], true) ∧
    summary (cpShort "src8" 8 8 0) = some ([], true) ∧
    summary (cpShort "src8" 8 8 7) = some ([], false) ∧
    (summary (cpShort "src8" 9 0 16843009)).map (·.1) = some ["undefined"] ∧
    (summary (cpShort "src16+8" 8 0 0)).map (·.1) = some ["undefined"] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-! ## Refusals by name -/

/-- A one-thread program of a CTA of 64 with a 16-byte shared tile and an mbarrier, running `body`. -/
def oneLine (body : String) : String :=
  progAt ("block 64\nlocal .reg .b16 %rs<4>;\nlocal .reg .b128 %rq<2>;\nlocal .shared .align 16 .b8 tile[16];\nlocal .shared .align 16 .b8 resp[16];\n" ++
    "local .shared .align 8 .b64 bar;\n")
    0 0 (body ++ "  mov.u32 %r9, 0;\n") 0

/-- Each construct needing a design of its own is refused by name, not left uncovered; the controls (a membermask
in a register or immediate, a `bar.warp.sync` mask in a register, a barrier id and thread count in registers or
immediates, `cvta.global`) decode. -/
theorem refusals :
    decodes (oneLine "  mov.b32 %r1, -1;\n  shfl.sync.idx.b32 %r2, %r1, 0, 31, %r1;\n") = true ∧
    decodes (oneLine "  mov.b32 %r1, -1;\n  shfl.sync.idx.b32 %r2, %r1, 0, 31, -1;\n") = true ∧
    decodes (oneLine "  mov.u32 %r1, 0;\n  bar.sync %r1;\n") = true ∧
    decodes (oneLine "  mov.u32 %r1, 64;\n  bar.sync 0, %r1;\n") = true ∧
    decodes (oneLine "  bar.sync 0, 64;\n") = true ∧
    decodes (oneLine "  mov.u32 %r1, -1;\n  bar.warp.sync %r1;\n") = true ∧
    refused (oneLine "  mov.u32 %r2, tile;\n  cvta.shared.u32 %r1, %r2;\n") = true ∧
    decodes (oneLine "  mov.u64 %rd2, tile;\n  cvta.shared.u64 %rd1, %rd2;\n") = true ∧
    decodes (oneLine "  mov.u64 %rd2, x;\n  cvta.global.u64 %rd1, %rd2;\n") = true ∧
    refused (oneLine "  mov.u32 %r2, 0;\n  cvta.local.u32 %r1, %r2;\n") = true ∧
    decodes (oneLine "  mov.u64 %rd2, 0;\n  cvta.local.u64 %rd1, %rd2;\n") = true ∧
    refused (oneLine "  mov.b32 %r1, 1;\n  mov.b64 %rd1, {%r1, %r1};\n  mov.b128 %rq0, {%rd1, %rd1};\n  st.relaxed.gpu.global.b128 [y], %rq0;\n") = true ∧
    refused (oneLine "  ld.global.v2.b128 {%rq0, %rq1}, [y];\n") = true ∧
    decodes (oneLine "  mov.u16 %rs0, 1;\n  cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes.multicast::cluster [tile], [y], 16, [bar], %rs0;\n") = true ∧
    decodes (oneLine "  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.b128 [resp], [bar];\n") = true ∧
    decodes (oneLine "  mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%r0, %r1, %r2, %r3}, {%r4, %r5, %r6, %r7}, {%r8, %r9}, {%r0, %r1, %r2, %r3};\n") = true ∧
    decodes (oneLine "  mma.sync.aligned.m16n8k8.row.col.f32.f16.f16.f32 {%r0, %r1, %r2, %r3}, {%r4, %r5}, {%r8}, {%r0, %r1, %r2, %r3};\n") = true ∧
    decodes (oneLine "  mov.u32 %r1, 1;\n  st.local.u32 [%rd5], %r1;\n") = true ∧
    decodes (prog "  mov.u32 %r1, 0;\n  TB: .branchtargets L0, L1;\n  brx.idx %r1, TB;\n  L0:\n  L1:\n  mov.u32 %r9, 0;\n" 0) =
      true ∧
    refused (prog "  mov.u32 %r1, 0;\n  TB: .branchtargets L0, L1;\n  brx.idx.uni %r1, TB;\n  L0:\n  L1:\n  mov.u32 %r9, 0;\n" 0) =
      true ∧
    decodes (prog "  mov.u32 %r1, 0;\n  L0:\n  L1:\n  TB: .branchtargets L<2>;\n  brx.idx %r1, TB;\n  mov.u32 %r9, 0;\n" 0) =
      true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-! ## Operands: a displacement, a special register at a shared label, `commit [r+k]` -/

/-- `n` loads through `[%rd1+4]` (`sym`: through `[y+4]`). -/
def dispMany (sym : Bool) (n : Nat) : String :=
  prog ("  mov.u64 %rd1, y;\n" ++ String.join (List.replicate n
    (if sym then "  ld.global.u32 %r1, [y+4];\n" else "  ld.global.u32 %r1, [%rd1+4];\n")) ++ "  mov.u32 %r9, 0;\n") 0

/-- Thread 0's decoded instruction count. -/
def codeLen (text : String) : Option Nat := do
  let R ← (Front.readLitmus text).toOption
  R.d.threads[0]?.map (·.env.code.length)

/-- A displacement is one operand (`Src.disp`), emitting no `add` line before its instruction: 300 `[%rd1+4]` loads
decode to the same instruction count (`304`: `mov`, 300 `ld`, `mov`, `st`, the closing `exit`) as their `[y+4]` symbol
twin, whereas an `add` per displacement (`regAddr`) emits `604`. -/
theorem disp_no_register : codeLen (dispMany false 300) = some 304 ∧ codeLen (dispMany true 300) = some 304 := by
  constructor <;> native_decide

/-- A store through `[%rd1+k]`. -/
def dispAt (k : String) : String := prog s!"  mov.u64 %rd1, y;\n  st.global.u32 [%rd1+{k}], 1;\n  mov.u32 %r9, 0;\n" 0

/-- The displacement is a signed 32-bit constant (S:5590): its range's ends decode, one past either end is refused. -/
theorem disp_range :
    decodes (dispAt "2147483647") = true ∧ decodes (dispAt "-2147483648") = true ∧
    refused (dispAt "2147483648") = true ∧ refused (dispAt "-2147483649") = true ∧
    refused (dispAt "4294967296") = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- A variable's offset `x+k` or `[x+k]` (`Front.varAt`): `0 ≤ k < 2^18` decodes, `2^18 ≤ k < 2^31` is refused by
name (past the variable's `2^18`-byte slot or every shared byte, `Vars.of`), and `k < 0` stays not covered. -/
theorem sym_offset_range :
    decodes (oneLine "  mov.u64 %rd1, y+262143;\n  cvta.shared::cta.u64 %rd2, tile+262143;\n") = true ∧
    refused (oneLine "  mov.u64 %rd1, y+262144;\n") = true ∧
    refused (oneLine "  ld.global.u32 %r1, [y+262144];\n") = true ∧
    refused (oneLine "  cvta.shared::cta.u64 %rd1, tile+16777216;\n") = true ∧
    decodes (oneLine "  mov.u64 %rd1, y+-4;\n") = false ∧
    refused (oneLine "  mov.u64 %rd1, y+-4;\n") = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- `tcgen05.mma` without `.collector::*` decodes, and so it does with PTX's default usages, `.collector::a::discard` and
`.collector::b::discard` (S:44262–44263); each other `.collector::{a,b,b0..b3}::{fill,use,lastuse,discard}` qualifier
is refused by name (S:42430–42462, S:44234–44265, S:44799–44818). -/
theorem collector_refused :
    decodes (oneLine "  mov.u32 %r1, 0;\n  mov.u64 %rd1, 0;\n  setp.eq.u32 %p1, %r1, 1;\n  tcgen05.mma.cta_group::1.kind::f16 [%r1], %rd1, %rd1, %r1, %p1;\n") = true ∧
    (["a::discard", "b::discard"].all fun c =>
      decodes (oneLine s!"  mov.u32 %r1, 0;\n  mov.u64 %rd1, 0;\n  setp.eq.u32 %p1, %r1, 1;\n  tcgen05.mma.cta_group::1.kind::f16.collector::{c} [%r1], %rd1, %rd1, %r1, %p1;\n")) = true ∧
    (["a::fill", "a::use", "a::lastuse", "b::fill", "b0::use", "b3::discard"].all fun c =>
      refused (oneLine s!"  mov.u32 %r1, 0;\n  mov.u64 %rd1, 0;\n  setp.eq.u32 %p1, %r1, 1;\n  tcgen05.mma.cta_group::1.kind::f16.collector::{c} [%r1], %rd1, %rd1, %r1, %p1;\n")) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

/-- `tcgen05.mma.kind::tf32` and `.kind::i8` decode (`Front.tcMma`). `mma.sync`
decodes at each shape and type the B300's records measured (T1622; `Front.mmaSync`): FP8 A and B mixed, integers with
`.satfinite` in either place, `.m8n8k16`, 4-bit integers at K = 64, and m16n8k8 into `.f16`, with the register counts
their shapes give, and `.m8n8k4` at `.f64` in 64-bit registers; refused by name: `.m8n8k4` at `.f16` (four MMAs a warp)
and a 6-bit type. -/
theorem mma_forms :
    let tc (q : String) := oneLine s!"  mov.u32 %r1, 0;\n  mov.u64 %rd1, 0;\n  setp.eq.u32 %p1, %r1, 1;\n  tcgen05.mma.cta_group::1.{q} [%r1], %rd1, %rd1, %r1, %p1;\n"
    let sync (q : String) := oneLine s!"  mma.sync.aligned.{q};\n"
    let r4 := "{%r0, %r1, %r2, %r3}, {%r4, %r5, %r6, %r7}, {%r8, %r9}, {%r0, %r1, %r2, %r3}"
    decodes (tc "kind::tf32") = true ∧ decodes (tc "kind::i8") = true ∧
    (["m16n8k32.row.col.f32.e4m3.e5m2.f32 " ++ r4, "m16n8k32.row.col.f16.e5m2.e5m2.f16 {%r0, %r1}, {%r4, %r5, %r6, %r7}, {%r8, %r9}, {%r0, %r1}",
      "m16n8k32.row.col.s32.s8.s8.s32.satfinite " ++ r4, "m16n8k32.row.col.satfinite.s32.u8.s8.s32 " ++ r4,
      "m16n8k64.row.col.s32.s4.u4.s32 " ++ r4, "m8n8k16.row.col.satfinite.s32.s8.s8.s32 {%r0, %r1}, {%r4}, {%r8}, {%r0, %r1}",
      "m16n8k8.row.col.f16.f16.f16.f16 {%r0, %r1}, {%r4, %r5}, {%r8}, {%r0, %r1}",
      "m8n8k4.row.col.f64.f64.f64.f64 {%rd0, %rd1}, {%rd2}, {%rd3}, {%rd0, %rd1}"].all fun q => decodes (sync q)) = true ∧
    (["m8n8k4.row.col.f32.f16.f16.f32 {%r0, %r1, %r2, %r3, %r4, %r5, %r6, %r7}, {%r4, %r5}, {%r8, %r9}, {%r0, %r1, %r2, %r3, %r4, %r5, %r6, %r7}",
      "m16n8k32.row.col.f32.e3m2.e3m2.f32 " ++ r4].all fun q => refused (sync q)) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

/-- A block-scaled `tcgen05.mma` (S:43959–43969) decodes, its scale factors' Tensor Memory addresses in place of the
disable-output-lane vector: `.kind::mxf8f6f4.block_scale` bare (DeepGEMM's spelling, a block of 32 by default), with
`.scale_vec::1X` or `.block32`, and `.kind::mxf4nvf4.block_scale.block16.collector::a::discard` (FlashInfer's) or with
`.scale_vec::4X`; `.kind::mxf4.block_scale` bare, with `.scale_vec::2X` or `.block32`, and `.kind::mxf4nvf4` with a
block of 32 (read as `.kind::mxf4`, T1621). Refused by name: `.kind::mxf4nvf4` without a vector size (S:44219–44220);
`.kind::mxf4` with a block of 16; `.kind::mxf8f6f4` with `.scale_vec::2X` or without `.block_scale`, and
`.kind::f16.block_scale` (S:43969, S:44198–44220); another collector usage. -/
theorem block_scale_read :
    let mk (q : String) := oneLine s!"  mov.u32 %r1, 0;\n  mov.u64 %rd1, 0;\n  setp.eq.u32 %p1, %r1, 1;\n  tcgen05.mma.cta_group::1.{q} [%r1], %rd1, %rd1, %r1, [%r1], [%r1], %p1;\n"
    (["kind::mxf8f6f4.block_scale", "kind::mxf8f6f4.block_scale.scale_vec::1X", "kind::mxf8f6f4.block_scale.block32",
      "kind::mxf4nvf4.block_scale.block16.collector::a::discard", "kind::mxf4nvf4.block_scale.scale_vec::4X",
      "kind::mxf4.block_scale", "kind::mxf4.block_scale.scale_vec::2X", "kind::mxf4.block_scale.block32",
      "kind::mxf4nvf4.block_scale.block32", "kind::mxf4nvf4.block_scale.scale_vec::2X"].all
      fun q => decodes (mk q)) = true ∧
    (["kind::mxf4nvf4.block_scale", "kind::mxf4.block_scale.block16", "kind::mxf8f6f4.block_scale.scale_vec::2X",
      "kind::mxf8f6f4",
      "kind::f16.block_scale", "kind::mxf8f6f4.block_scale.collector::a::fill"].all fun q => refused (mk q)) = true := by
  refine ⟨?_, ?_⟩ <;> native_decide

/-- `ld`, `st`, `cp.async`, `cp.async.bulk`, `atom` and `red` with `.L2::cache_hint` (S:17922–17930, S:18412–18420,
S:20925–20930, S:21299–21307, S:27522–27531, S:27925–27934) decode with their policy in the last operand, a polled
load in a spin loop included (D-POL; `Front.readStmt`). -/
theorem cache_hint_decodes :
    decodes (oneLine "  mov.u64 %rd1, 0;\n  ld.global.L2::cache_hint.u32 %r1, [y], %rd1;\n") = true ∧
    decodes (oneLine "  mov.u64 %rd1, 0;\n  L:\n  ld.acquire.gpu.global.L2::cache_hint.u32 %r1, [y], %rd1;\n  setp.eq.u32 %p1, %r1, 0;\n  @%p1 bra L;\n") = true ∧
    decodes (oneLine "  mov.u64 %rd1, 0;\n  st.global.L2::cache_hint.u32 [y], 1, %rd1;\n") = true ∧
    decodes (oneLine "  mov.u64 %rd1, 0;\n  cp.async.ca.shared.global.L2::cache_hint [tile], [y], 16, %rd1;\n") = true ∧
    decodes (oneLine "  mov.u64 %rd1, 0;\n  cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes.L2::cache_hint [tile], [y], 16, [bar], %rd1;\n") = true ∧
    decodes (oneLine "  mov.u64 %rd1, 0;\n  atom.global.L2::cache_hint.add.u32 %r2, [y], 1, %rd1;\n") = true ∧
    decodes (oneLine "  mov.u64 %rd1, 0;\n  red.global.L2::cache_hint.add.u32 [y], 1, %rd1;\n") = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- One thread copies `x` (7) to `y` by `ld` and `st` with `.L2::cache_hint` and the policy `make` leaves in `%rd1`, the
two lines guarded by `@%p1` where `guard` holds `setp`'s test; the outcome `y = 7`. As
`litmus/memory/cache-policy-all-ones-ld-st-hint.litmus` (T971). -/
def hintCopy (make : String) (guard : Option String := none) : String :=
  "name cache hint copy\nexpect allowed\ndecl .global .u32 x = {7};\ndecl .global .u32 y;\nthread 0 0\n" ++ make ++
  match guard with
  | some t => s!"  mov.u32 %r5, 0;\n  setp.{t}.u32 %p1, %r5, 0;\n  @%p1 ld.global.L2::cache_hint.u32 %r1, [x], %rd1;\n" ++
      "  @%p1 st.global.L2::cache_hint.u32 [y], %r1, %rd1;\n"
  | none => "  ld.global.L2::cache_hint.u32 %r1, [x], %rd1;\n  st.global.L2::cache_hint.u32 [y], %r1, %rd1;\nfinal y = 7\n"

/-- A policy constant in `%rd1`. -/
def polConst (v : Nat) : String := s!"  mov.b64 %rd1, {v};\n"

/-- A policy from `createpolicy.fractional.L2::evict_last` (S:19353–19354), its fraction the `.f32` bits `f` in a register,
or omitted (1.0). -/
def polMade (f : Option Nat) : String :=
  match f with
  | some f => s!"  mov.b32 %r2, {f};\n  createpolicy.fractional.L2::evict_last.L2::evict_unchanged.b64 %rd1, %r2;\n"
  | none => "  createpolicy.fractional.L2::evict_last.b64 %rd1;\n"

/-- D-POL on both sides. The copy runs, and `y = 7` is admitted, with each of `cachePolicies` (`0`, `EVICT_NORMAL`,
`EVICT_FIRST`, `EVICT_LAST`); it has no step with all ones (T971's trap), with `0xDEADBEEFCAFEF00D` (accepted by the
B300 only, T971) and with 1. With a created policy it runs at a fraction of 1.0, written or omitted, and of the least
subnormal, and `createpolicy` has no step with a fraction of +0, −0, 1.5, +∞, a NaN or −0.5 (S:19425–19426). A statement whose guard is false runs neither line, the policy's included, so all ones there is clean.
Wrong readings separated: the hint dropped (all ones clean), only `createpolicy` results valid (`0` undefined), the
fraction's interval closed at 0 or open at 1, its upper end unchecked (1.5 clean), the check outside the statement's
guard. -/
theorem cache_policy_values :
    ([(hintCopy (polConst 0), ([], true)),
      (hintCopy (polConst 0x1000000000000000), ([], true)),
      (hintCopy (polConst 0x12F0000000000000), ([], true)),
      (hintCopy (polConst 0x14F0000000000000), ([], true)),
      (hintCopy (polConst 0xFFFFFFFFFFFFFFFF), (["undefined"], true)),
      (hintCopy (polConst 0xDEADBEEFCAFEF00D), (["undefined"], true)),
      (hintCopy (polConst 1), (["undefined"], true)),
      (hintCopy (polMade none), ([], true)),
      (hintCopy (polMade (some 0x3F800000)), ([], true)),
      (hintCopy (polMade (some 1)), ([], true)),
      (hintCopy (polMade (some 0)), (["undefined"], true)),
      (hintCopy (polMade (some 0x80000000)), (["undefined"], true)),
      (hintCopy (polMade (some 0x3FC00000)), (["undefined"], true)),
      (hintCopy (polMade (some 0x7F800000)), (["undefined"], true)),
      (hintCopy (polMade (some 0x7FC00000)), (["undefined"], true)),
      (hintCopy (polMade (some 0xBF000000)), (["undefined"], true)),
      (hintCopy (polConst 0xFFFFFFFFFFFFFFFF) (some "ne"), ([], true)),
      (hintCopy (polConst 0xFFFFFFFFFFFFFFFF) (some "eq"), (["undefined"], true))] :
      List (String × List String × Bool)).all (fun (t, v) => summary t == some v) = true := by native_decide

/-- A created policy passes a hinted access (D-POL): after `createpolicy` steps on any pick, a policy line naming its
destination steps. Wrong reading separated: `createpolicy` giving a value that is no policy of the launch. -/
theorem created_policy_steps {env : Env Nat Nat} {s s1 : TState Nat} {d : Nat} {fr : Src Nat} {r : StepOut Nat}
    {told told' : Told} {pick pick' : Pick} (h : Instr.step env s told pick (.createPolicy d fr) = some (r, s1)) :
    (Instr.step env s1 told' pick' (.policy (.reg d))).isSome := by
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨_, -, _, -, _, hp, -, rfl⟩ := h
  have hp := (Option.guard_eq_some' _).1 hp
  simp [-Nat.reducePow, Instr.step, TState.val, TState.set, TState.adv, hp]

/-- `createpolicy`'s 64 bits are opaque (S:19365–19367): a thread that compares its created policy with what ptxas
builds for `.L2::evict_first.L2::evict_unchanged` at 0.5 on the A100 and the B300 (`0x1270000000000000`, T971's
SASS) and stores on equality races with another thread's store. Wrong reading separated: `createpolicy` giving one of
`cachePolicies` (no race). -/
def createdBits : String :=
  "name created bits\nexpect bad\nblock 64\ndecl .global .u32 x;\nthread 0 0\n" ++
  "  createpolicy.fractional.L2::evict_first.L2::evict_unchanged.b64 %rd1, 0f3F000000;\n" ++
  "  setp.eq.u64 %p1, %rd1, 0x1270000000000000;\n  @%p1 st.global.u32 [x], 1;\nthread 0 32\n  st.global.u32 [x], 2;\n"

theorem created_policy_bits : ((verdictOf createdBits 64).toOption.map (·.1.faults)) = some ["race"] := by
  native_decide

/-- Warp 0 creates a policy and hands it to warp 1 behind a barrier. -/
def handedPolicy : String :=
  "name a policy handed to another warp\nexpect allowed\nprogram clean\nblock 64\ndecl .global .u32 x = {7};\n" ++
  "decl .global .u64 p;\nthread 0 0\n" ++ polMade none ++
  "  st.global.u64 [p], %rd1;\n  barrier.sync 0;\nthread 0 32\n  barrier.sync 0;\n  ld.global.u64 %rd1, [p];\n" ++
  "  ld.global.L2::cache_hint.u32 %r1, [x], %rd1;\nreads 1 _ 7\n"

/-- A policy that another thread created is one (D-POL): no fault found. Wrong reading separated: a policy only for the
thread that created it (undefined). -/
theorem handed_policy : (verdictOf handedPolicy).toOption.map (·.1.faults) = some [] := by native_decide

-- `createpolicy`'s other kinds are refused by name; a priority PTX does not spell, or a second primary, is not read
#guard refused (oneLine "  createpolicy.range.L2::evict_last.L2::evict_first.b64 %rd1, [y], 16, 32;\n")
#guard refused (oneLine "  createpolicy.cvt.L2.b64 %rd1, %rd2;\n")
#guard !decodes (oneLine "  createpolicy.fractional.L2::evict_last.L2::evict_normal.b64 %rd1, 0f3F800000;\n")
#guard decodes (oneLine "  createpolicy.fractional.L2::evict_first.L2::evict_unchanged.b64 %rd1, 0f3F000000;\n")

/-- A `.shared` store through `[%rd1+4]`, `%rd1` being `dst`'s address plus `hi`, then a load of `dst[1]`. -/
def sharedHigh (hi : String) (v : Nat) : String :=
  "name ins\nexpect allowed\nblock 1\ndecl .global .u32 x;\nlocal .shared .align 4 .u32 dst[2];\nthread 0 0\n" ++
  s!"  mov.u64 %rd1, dst;\n  add.u64 %rd1, %rd1, {hi};\n  mov.u32 %r1, 17;\n  st.shared.u32 [%rd1+4], %r1;\n" ++
  s!"  ld.shared.u32 %r9, [dst+4];\n  st.global.u32 [x], %r9;\nfinal x = {v}\n"

/-- A `.shared` address is not truncated to 32 bits (`Vars.locateIn`, S:5626–5627 over S:5616–5618): with `2^32` added,
the store names no shared byte (undefined), while with `0` added it names `dst[1]` (17 read back, no fault). -/
theorem shared_width :
    summary (sharedHigh "4294967296" 17) = some (["undefined"], true) ∧
    summary (sharedHigh "0" 17) = some ([], true) ∧ summary (sharedHigh "0" 0) = some ([], false) := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

/-- A `.shared` or `.shared::cluster` store given a global address (`mov.u64 %rd0, g; st.shared.u32 [%rd0+1024], 1`) or
a generic address (`cvta.shared.u64 %rd0, s; st.shared{,::cluster}.u32 [%rd0], 1`) is a state-space mismatch
(S:5626–5627) and faults (`undefined`); so does a store through a global address converted by `cvta.to.shared`, whose
result is undefined (S:19565–19568), cut to 32 bits. -/
theorem shared_mismatch :
    summary ("name ins\nexpect bad\nblock 1\ndecl .global .align 4 .u32 g;\nlocal .shared .align 4 .u32 s;\n" ++
      "thread 0 0\n  mov.u64 %rd0, g;\n  st.shared.u32 [%rd0+1024], 1;\n  ld.shared.u32 %r0, [s];\nreads 0 1\n") =
      some (["undefined"], true) ∧
    summary ("name ins\nexpect bad\nblock 1\nlocal .shared .align 4 .u32 s;\n" ++
      "thread 0 0\n  cvta.shared.u64 %rd0, s;\n  st.shared.u32 [%rd0], 1;\nfinal s = 1\n") =
      some (["undefined"], true) ∧
    summary ("name ins\nexpect bad\nblock 1\nlocal .shared .align 4 .u32 s;\n" ++
      "thread 0 0\n  cvta.shared.u64 %rd0, s;\n  st.shared::cluster.u32 [%rd0], 1;\nfinal s = 1\n") =
      some (["undefined"], true) ∧
    shown ("name ins\nexpect bad\nblock 1\ndecl .global .align 4 .b8 g[1028];\nlocal .shared .align 4 .u32 s;\n" ++
      "thread 0 0\n  mov.u64 %rd0, g;\n  cvta.to.shared.u64 %rd1, %rd0;\n  cvt.u32.u64 %r1, %rd1;\n" ++
      "  st.shared.u32 [%r1+1024], 1;\n  ld.shared.u32 %r0, [s];\nreads 0 1\n") =
      some (["undefined"], true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> native_decide

/-- CTA 0's thread skips its body's middle; CTA 1's thread branches into it (labels are the program's), reading
`%ctaid.x` there and storing it (`launch-cross-body-ctaid`). -/
def sregLabel (v : Nat) : String :=
  "name ins\nexpect allowed\ngrid 2\ndecl .global .u32 x;\nthread 0 0\n  bra DONE;\n  SHARED:\n" ++
  "  mov.u32 %r9, %ctaid.x;\n  st.global.u32 [x], %r9;\n  DONE:\n  ret;\nthread 1 0\n  bra SHARED;\n" ++
  s!"final x = {v}\n"

/-- The line reads the executing thread's `%ctaid.x` (S:46810–46823): CTA 1 stores 1, not the body's owner's 0. -/
theorem sreg_label : summary (sregLabel 1) = some ([], true) ∧ summary (sregLabel 0) = some ([], false) := by
  constructor <;> native_decide

/-- `tcgen05.commit` arriving on the mbarrier at `[a]` (`bar[1]` at `%r1+8` and `bar+8`, `bar[0]` at `%r1`), then a wait
for `bar[1]`'s phase 0. -/
def commitDisp (a : String) (v : Nat) : String :=
  "name ins\nexpect allowed\nblock 1\ndecl .global .u32 x;\nlocal .shared .align 8 .b64 bar[2];\nthread 0 0\n" ++
  "  mov.u32 %r1, bar;\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.init.shared::cta.b64 [bar+8], 1;\n" ++
  s!"  tcgen05.fence::after_thread_sync;\n  tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [{a}];\n" ++
  "  L:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar+8], 0;\n  @!%p1 bra L;\n" ++
  s!"  mov.u32 %r9, 1;\n  st.global.u32 [x], %r9;\nfinal x = {v}\n"

/-- `commit [%r1+8]` (K:fa4-1cta:935's form) arrives on `bar[1]`, as `commit [bar+8]` does: the wait completes;
`commit [%r1]` arrives on `bar[0]`, so the wait never completes and the store is never reached. -/
theorem commit_disp :
    summary (commitDisp "%r1+8" 1) = some ([], true) ∧
    summary (commitDisp "bar+8" 1) = some ([], true) ∧
    summary (commitDisp "%r1" 1) = some (["hang"], false) := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

/-! ## `brx.idx` with `.branchtargets` (#879) -/

/-- A 4-target `.branchtargets` table mixing 3 forward targets and 1 backward target (the shape of Triton's SM100
persistent descriptor matmul, among the kernels studied): `TB: .branchtargets L0, L1, LBACK, L3;` indexed by `%r1 =
idx`. -/
def brxFour (idx v : Nat) : String :=
  prog ("  bra ENTRY;\n  LBACK:\n  mov.u32 %r9, 30;\n  bra DONE;\n  ENTRY:\n" ++
    s!"  mov.u32 %r1, {idx};\n  TB: .branchtargets L0, L1, LBACK, L3;\n  brx.idx %r1, TB;\n" ++
    "  mov.u32 %r9, 99;\n  bra DONE;\n  L0:\n  mov.u32 %r9, 10;\n  bra DONE;\n" ++
    "  L1:\n  mov.u32 %r9, 20;\n  bra DONE;\n  L3:\n  mov.u32 %r9, 40;\n  DONE:\n") v

/-- Zero-based dispatch across forward and backward targets (S:26391–26392, S:26401–26402, S:48784): indices 0, 1, 2, 3
reach `L0` (10), `L1` (20), `LBACK` (30) and `L3` (40), never falling through (99) or shifting by 1 or reversing order. -/
theorem brx_dispatch :
    summary (brxFour 0 10) = some ([], true) ∧ summary (brxFour 0 20) = some ([], false) ∧
    summary (brxFour 0 99) = some ([], false) ∧
    summary (brxFour 1 20) = some ([], true) ∧ summary (brxFour 1 10) = some ([], false) ∧
    summary (brxFour 2 30) = some ([], true) ∧ summary (brxFour 2 40) = some ([], false) ∧
    summary (brxFour 3 40) = some ([], true) ∧ summary (brxFour 3 30) = some ([], false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- Out-of-range and signed-bit-pattern indexing into a 2-entry `.branchtargets L0, L1` table (`setIdx` sets `%r1`). -/
def brxTwo (setIdx : String) (v : Nat) : String :=
  prog (s!"  {setIdx}\n  TB: .branchtargets L0, L1;\n  brx.idx %r1, TB;\n" ++
    "  L0:\n  mov.u32 %r9, 10;\n  bra DONE;\n  L1:\n  mov.u32 %r9, 20;\n  DONE:\n") v

/-- `index ≥ length(tlist)` is undefined (S:26392–26393, S:26403–26405), and `index` is read as unsigned 32-bit bits
(S:26391): `1 < 2` is clean (20), while `2` (`= length`), `5`, and `.s32 -1` (`0xFFFFFFFF`) are undefined (neither
clamped, wrapped modulo `length`, compared signed, nor treated as fallthrough), and 32-bit wrap `0xFFFFFFFF + 1 = 0`
reaches `L0` (10). -/
theorem brx_oob :
    summary (brxTwo "mov.u32 %r1, 1;" 20) = some ([], true) ∧
    summary (brxTwo "mov.u32 %r1, 2;" 10) = some (["undefined"], true) ∧
    summary (brxTwo "mov.u32 %r1, 2;" 20) = some (["undefined"], true) ∧
    summary (brxTwo "mov.s32 %r1, -1;" 10) = some (["undefined"], true) ∧
    summary (brxTwo "mov.u32 %r1, 4294967295;\n  add.u32 %r1, %r1, 1;" 10) = some ([], true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- `Instr.brx` masks the register value to 32 unsigned bits (`% 2 ^ 32`, S:26391) before indexing `targets`; past the
table its line fails. -/
theorem brx_mask32 (env : Env Nat Unit) (told : Told) (pick : Pick) :
    let at' := fun x => Instr.step env ({ pc := 0, regs := fun _ => some x } : TState Nat) told pick (.brx (0 : Nat) [7, 9])
    (at' (2 ^ 32 + 1)).map (fun (r, s) => (r.fails, s.pc)) = some (false, 9) ∧
      (at' (2 ^ 32 + 2)).map (·.1.fails) = some true := by
  simp [Instr.step, TState.val, StepOut.fails, StepOut.fail]

/-- Predicated `brx.idx` (`S:26308`, `S:26379`, `S:26400`, D82): `setup` initializes predicate/index registers before
`@%p1 brx.idx %r1, TB`. -/
def brxGuarded (setup : String) (v : Nat) : String :=
  prog (s!"  {setup}\n  TB: .branchtargets L0, L1;\n  @%p1 brx.idx %r1, TB;\n" ++
    "  mov.u32 %r9, 99;\n  bra DONE;\n  L0:\n  mov.u32 %r9, 10;\n  bra DONE;\n" ++
    "  L1:\n  mov.u32 %r9, 20;\n  DONE:\n") v

/-- Under a true guard, `@%p1 brx.idx %r1, TB` branches to `TB[%r1]` and faults if `%r1` was never written (D82); under
a false guard, it falls through to `pc + 1` without reading an unwritten `%r1` or checking `%r1 < length(TB)`; an
unwritten guard predicate `%p1` faults (D82). -/
theorem brx_guard :
    summary (brxGuarded "setp.eq.u32 %p1, 0, 0;\n  mov.u32 %r1, 1;" 20) = some ([], true) ∧
    summary (brxGuarded "setp.eq.u32 %p1, 0, 0;\n  mov.u32 %r1, 1;" 99) = some ([], false) ∧
    summary (brxGuarded "setp.ne.u32 %p1, 0, 0;" 99) = some ([], true) ∧
    summary (brxGuarded "setp.ne.u32 %p1, 0, 0;\n  mov.u32 %r1, 50;" 99) = some ([], true) ∧
    summary (brxGuarded "setp.eq.u32 %p1, 0, 0;" 10) = some (["undefined"], true) ∧
    summary (brxGuarded "mov.u32 %r1, 0;" 10) = some (["undefined"], true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> native_decide

/-- Two-warp mbarrier message passing with `extra` inside T1's `try_wait.parity.acquire.cta` retry loop (`D-Q1`). -/
def loopWith (extra : String) (v : Nat) : String :=
  "name ins\nexpect allowed\nblock 64\ndecl .global .u32 x;\ndecl .global .u32 out;\n" ++
  "local .shared .align 8 .b64 mb;\n" ++
  "thread 0 0\n  mbarrier.init.shared::cta.b64 [mb], 1;\n  bar.sync 0;\n" ++
  "  st.global.u32 [x], 1;\n  mbarrier.arrive.release.cta.shared::cta.b64 _, [mb];\n" ++
  "thread 0 32\n  bar.sync 0;\n  WAIT:\n" ++
  s!"  mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %p1, [mb], 0;\n{extra}  @!%p1 bra WAIT;\n" ++
  s!"  ld.global.u32 %r9, [x];\n  st.global.u32 [out], %r9;\nfinal out = {v}\n"

/-- A `.branchtargets` table declaration inside a retry loop labels no pc (`Front/Decl.lean`, `Front/Loop.lean`), so
the loop is recognized (`Instr.waitLoop`) and acquires `[x] = 1` (stale `0` forbidden, clean); a control-flow label
`MID:` inside the body breaks single-entry loop recognition (`D-Q1`), leaving the line-by-line loop undecided (`none`). -/
theorem branchtargets_loop_acquire :
    summary (loopWith "  TB: .branchtargets WAIT;\n" 0) = some ([], false) ∧
    summary (loopWith "  TB: .branchtargets WAIT;\n" 1) = some ([], true) ∧
    summary (loopWith "  MID:\n" 0) = none := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

/-- Two lanes of one warp (`thread 0 0` and `thread 0 1`) diverge on `%laneid` through `brx.idx` (`S:26384–26389`, T784)
and reconverge at one `bar.warp.sync` line on the full mask: lane 0 takes index 0 (backward `LBACK`, storing 11 to `y`), lane 1 takes index 1
(forward `LFWD`, storing 22 to `x`). -/
def brxDiverged (v0 v1 : Nat) : String :=
  "name ins\nexpect allowed\nblock 32\ndecl .global .u32 x;\ndecl .global .u32 y;\n" ++
  "thread 0 0\n  bra DISPATCH;\n  LBACK:\n  mov.u32 %r2, 11;\n  st.global.u32 [y], %r2;\n  bra JOIN;\n" ++
  "  DISPATCH:\n  mov.u32 %r1, %laneid;\n  TB: .branchtargets LBACK, LFWD;\n  brx.idx %r1, TB;\n" ++
  "  LFWD:\n  mov.u32 %r2, 22;\n  st.global.u32 [x], %r2;\n  JOIN:\n  bar.warp.sync 0xffffffff;\n  ret;\n" ++
  "thread 0 1\n  bra DISPATCH;\n" ++
  s!"final y = {v0}\nfinal x = {v1}\n"

theorem brx_diverged_warp :
    summary (brxDiverged 11 22) = some ([], true) ∧
    summary (brxDiverged 22 11) = some ([], false) := by
  constructor <;> native_decide

/-- A `.branchtargets` table has no position in the code, and `brx.idx` is resolved only through a table: the front end
rejects `bra` to a `.branchtargets` table (`S:26338`), `brx.idx` through a plain label (`S:26391`), and a referenced
`.branchtargets` entry naming another table (`S:48784`). -/
def brxBraToTable : String :=
  prog "  TB: .branchtargets L0;\n  bra TB;\n  L0:\n  mov.u32 %r9, 0;\n" 0

def brxThroughLabel : String :=
  prog "  mov.u32 %r1, 0;\n  L0:\n  brx.idx %r1, L0;\n  mov.u32 %r9, 0;\n" 0

def brxTableOfTable : String :=
  prog "  mov.u32 %r1, 0;\n  TB0: .branchtargets L0;\n  TB1: .branchtargets TB0;\n  brx.idx %r1, TB1;\n  L0:\n  mov.u32 %r9, 0;\n" 0

theorem brx_sort_decode :
    (Front.readLitmus brxBraToTable).map (fun _ => ()) = .error "a branch to TB@0, not a label of the program" ∧
    (Front.readLitmus brxThroughLabel).map (fun _ => ()) = .error "an indexed branch through L0@0, not a .branchtargets table of the program" ∧
    (Front.readLitmus brxTableOfTable).map (fun _ => ()) = .error "a branch to TB0@0, not a label of the program" := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

/-- `Runner.reachFrom` reaches every `.branchtargets` target regardless of table width (`edges`, not `2 * code.length`),
and `Runner.succs` includes fallthrough `k + 1` after every `.brx`, guarded or not, since a failed one, its guard
never written or its index out of range, falls through (`Fails`, `S:26308`, `S:26400–26402`), as the lines a
decoded thread reaches from its entry (whose keys the launch numbers, `Runner.locsOf`) show: a 25-entry table's last
entry reaches its `bar.sync 0, 64`; guarded `@%p1 brx.idx` and unguarded `brx.idx` fall through to `bar.sync 0, 64`
(failing wrong readings `=> ts` and, for the unguarded, `if g.isSome then (k + 1) :: ts else ts`). -/
def brxWideReach : String :=
  let pad := String.join (List.replicate 24 "L0, ")
  oneLine (s!"  mov.u32 %r1, 0;\n  TB: .branchtargets {pad}L1;\n  brx.idx %r1, TB;\n" ++
    "  L0:\n  bar.sync 0;\n  bra END;\n  L1:\n  bar.sync 0, 64;\n  END:\n")

def brxFallthroughReach (g : String) : String :=
  oneLine (s!"  setp.eq.u32 %p1, 0, 0;\n  mov.u32 %r1, 0;\n  TB: .branchtargets END;\n  {g}brx.idx %r1, TB;\n" ++
    "  bar.sync 0, 64;\n  END:\n  bar.sync 0;\n")

/-- Whether thread 0's decoded code reaches a `bar.sync` counting 64 from its entry (`Runner.reachFrom`). -/
def reachesCounted (text : String) : Bool := Id.run do
  let some R := (Front.readLitmus text).toOption | return false
  return (R.d.threads[0]?).any fun th =>
    (reachFrom th.env.code [th.env.entry]).any fun k => (th.env.code[k]?).any fun (_, i) => i matches .bar _ (.imm 64) .sync

theorem brx_reach_barrier :
    reachesCounted brxWideReach = true ∧
    reachesCounted (brxFallthroughReach "@%p1 ") = true ∧
    reachesCounted (brxFallthroughReach "") = true := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

#print axioms addr_sum
#print axioms addr_neg
#print axioms addr_guard
#print axioms addr_spin
#print axioms sreg_ctaid
#print axioms sreg_ctarank
#print axioms sreg_laneid
#print axioms sreg_cluster_ctaid
#print axioms sreg_sizes
#print axioms sreg_yz
#print axioms sreg_lanemask
#print axioms sreg_smid
#print axioms clock_open
#print axioms hint_register
#print axioms mbinit_register
#print axioms spin_register
#print axioms cas_register
#print axioms wait_lines_after
#print axioms wait_line_hoisted
#print axioms wait_two_branches
#print axioms trap_undefined
#print axioms nc_unordered
#print axioms nc_clean
#print axioms nc_dep
#print axioms nc_launch
#print axioms nc_heard
#print axioms b128_weak
#print axioms sext_load
#print axioms sext_cvt
#print axioms sext_poll
#print axioms shared_next
#print axioms shared_unused
#print axioms shared_unnamed
#print axioms cvta_shared
#print axioms cvta_to_outside
#print axioms reduce_int
#print axioms reduce_float
#print axioms reduce_size
#print axioms reduce_relay
#print axioms reduce_stages
#print axioms reduce_atomic
#print axioms no_line
#print axioms cp_src_size
#print axioms cp_src_short
#print axioms flt_atomic
#print axioms flt_atomic_flush
#print axioms flt_atomic_keep
#print axioms packed_red
#print axioms refusals
#print axioms disp_no_register
#print axioms disp_range
#print axioms sym_offset_range
#print axioms collector_refused
#print axioms mma_forms
#print axioms block_scale_read
#print axioms cache_hint_decodes
#print axioms cache_policy_values
#print axioms created_policy_steps
#print axioms created_policy_bits
#print axioms handed_policy
#print axioms shared_width
#print axioms shared_mismatch
#print axioms sreg_label
#print axioms commit_disp
#print axioms brx_dispatch
#print axioms brx_oob
#print axioms brx_mask32
#print axioms loop_lines
#print axioms loop_undefined
#print axioms brx_guard
#print axioms brx_sort_decode
#print axioms branchtargets_loop_acquire
#print axioms brx_diverged_warp
#print axioms brx_reach_barrier

end Lachesis.Ins
