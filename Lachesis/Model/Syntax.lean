import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sum
import Model.Numerics
import Model.Alu
import Model.Tmap

/-!
# Instructions and the thread state

This module defines what the thread step (`Model/Step.lean`) reads: PTX's qualifiers, the instructions as the front end
decodes them, what the launch fixes for each thread, and the thread's own state. In the bases of departures, "the
production kernels studied" are the kernels from CUTLASS, FlashAttention, Triton and other libraries that the model
was developed against.

* **Qualifiers** are types: a memory operation's strength, its `.sem` at a scope (`Strength`), the state spaces
  (`Space`), the window an address lies in (`Win`), what an asynchronous instruction starts (`AsyncOp`), and the
  operand an asynchronous read names (`AsyncOperand`).
* **Instructions** (`Instr`) are decoded and typed once, by the front end (`Front/Decode.lean`). A recognized loop is
  a single instruction, its register-only lines after the poll a `LoopBody`.
* **The launch** (`Env`) fixes each thread's code and the locations it uses. It maps an address operand's value to a
  byte of a state space's window (`Env.locate`); a `.shared` address carries its CTA's rank (T941). An access of `k`
  bytes reaches the `k` bytes from its address, in significance order (`Env.bytes`, S:6819–6824), and a vector access
  has one footprint per element (`Env.elems`, S:6857–6860).
* **The thread state** (`TState`) holds the pc, the registers over the register type `R` (`none`: no value yet), the
  number of warp meetings made, and the cluster barrier's arrivals and waits. A line that reads a register holding no value fails (D82, `TState.val`).
* **Warp instances** (D-WARP): a lane's `n`-th warp meeting meets the `n`-th of the mates its membermask names
  (`Instr.mask`, `Env.meet`), at one line (`MeetOk`), so a collective in a loop meets at a new instance
  each time it runs. Each lane offers its line and an operand (`Offer`); an instance (`Offers`) holds each lane's
  offer, which the meeting's checks (`MeetOk`, `ArgOk`) and answers (`voteOf`, `reduxOf`) read. The participants are
  fixed by the launch (`Env.lanes`, `Env.ctaSize`, `Env.cluSize`, `Env.peers`), not by the run: every one must arrive,
  and a lane that has exited meets nothing and arrives nowhere (D-EX, `Step.syncEvs`). A warpgroup's `setmaxnreg` round,
  joined after the warp's meeting, waits for no thread, but it closes only when every thread of the warpgroup the launch
  holds has joined (`Env.wg`).
-/

namespace Lachesis

set_option linter.unusedSectionVars false


/-! ## Qualifiers -/

/-- A thread fence's order (S:27030–27050): `fence.acquire`, `fence.release`, `fence.acq_rel` or `fence.sc`. A
`fence.sc` releases and acquires as `fence.acq_rel` does: PTX's memory fence operation is "A membar, fence.sc or
fence.acq_rel instruction" (S:6937), the fence of its release and acquire patterns (S:7157–7170). A `fence.sc` also
joins the Fence-SC order (S:7261–7262, S:27041–27044). -/
inductive FOrd | acquire | release | acqRel | sc
  deriving DecidableEq, Repr, Hashable

/-- PTX's scopes (S:7010–7043): the threads of one CTA, of one cluster, of every launch on one device ("other kernel
grids invoked by the host program on the same compute device" included), and of every launch on every device
(`HostProgram`), "all kernel grids invoked by the host program on all compute devices" (S:7038–7040). A reading: where
several host processes map one memory, as the ranks of a multi-GPU job do, `.sys` holds the launches of all of them, and
a program is all those launches. The host program's own threads, which `.sys` names too, are no threads of a program:
the host accesses none of its memory while it runs (`SURFACE.md`, Premises). -/
inductive Scope | cta | cluster | gpu | sys
  deriving DecidableEq, Repr, Inhabited

/-- A strong read's order (S:6929–6958): `.relaxed` or `.acquire`. -/
inductive Rd | relaxed | acquire
  deriving DecidableEq, Repr, Hashable

/-- A strong write's order: `.relaxed` or `.release`. -/
inductive Wr | relaxed | release
  deriving DecidableEq, Repr, Hashable

/-- The strength of a memory operation (S:6929–6958, S:7010–7043): weak, or strong with an order at a scope. A
read-modify-write's order pairs its read's and its write's (`Rd × Wr`); `.acq_rel` is `(.acquire, .release)`. PTX's
grammar gives no mbarrier or barrier operation `.gpu` scope (S:29447, S:29876, S:26896–26898), and the front end
decodes none. -/
inductive Strength (O : Type) | weak | strong (o : O) (s : Scope)
  deriving DecidableEq, Repr

/-- The state spaces: `.shared` and `.global`, the two a proxy fence may name (S:27097–27101); `.param`, the read-only
kernel parameters (S:2921–2924), which only `ld.param` reaches (D-PWIN, at `Front/Decode.lean`'s `Vars.locateIn`);
`.local`, a thread's private memory (S:2911–2919, S:3066–3069); Tensor Memory, which only `tcgen05` units reach; and
`res`, for resources no state space holds, such as a barrier's word (S:26691–26693). No proxy fence names `res`. -/
inductive Space | shared | global | param | local | tmem | res
  deriving DecidableEq, Repr, Inhabited

/-- The width in bits of one location in state space `s`: 32 for a Tensor Memory cell ("each cell being 32-bits in
size", S:38618–38619), and otherwise 8, a byte (S:6815). A `.res` word holds an object's state, which has no slices. -/
def Space.bits : Space → Nat | .tmem => 32 | _ => 8

/-- The window an instruction's state-space qualifier names (S:3279–3292, S:5652–5661). Generic addressing covers all
of memory and names no state space. A state space names its own window, `.shared` the executing CTA's
(`.shared::cta`, S:3283–3288). The cluster window (`.shared::cluster`) holds the shared memory of every CTA in the
cluster. An access's address lies in a window (`Env.locate`), and a proxy fence orders the accesses to the locations
in the window it names (S:27009, S:27100–27102). -/
inductive Win | generic | sp (s : Space) | cluster
  deriving DecidableEq, Repr, Inhabited

/-- The restricted fences, each at cluster scope, whose effect applies only to a class of operations (S:26983–26998,
S:27046–27054): `fence.mbarrier_init.release.cluster`, a release whose class is the thread's prior `mbarrier.init`s;
`.sync_restrict::shared::cta`, a release whose class is the operations on objects in `.shared::cta`; and
`.sync_restrict::shared::cluster`, an acquire whose class is the operations on objects in `.shared::cluster`. The last
two are thread fences (`fence.release…`, `fence.acquire…`) or, with `proxy`, the uni-directional proxy fences from the
generic to the async proxy (`fence.proxy.async::generic.release…`, `….acquire…`). -/
inductive Restrict | mbarInit | sharedCta (proxy : Bool) | sharedCluster (proxy : Bool)
  deriving DecidableEq, Repr

/-- A fence (S:26981–27106, S:41255–41265): a thread fence; a restricted fence (`Restrict`); a bi-directional proxy
fence of a window (S:27085–27102), or `fence.proxy.alias`, between the addresses of one location (S:27098–27099);
`tcgen05`'s before- and after-thread-sync fences; or the uni-directional proxy fences from the generic proxy to the
tensormap proxy (S:27013, S:27081–27083, S:27104–27106): a release of every prior access
(`fence.proxy.tensormap::generic.release`, `none`) or of the prior accesses to the map at `a`
(`tensormap.cp_fenceproxy`'s, `some a`, where PTX names its copy, S:30272–30273: D-CFP), and `.acquire [a], 128`, of the
map at generic address `a` (`Instr.tmapAcquire`), which `Exec.ProxyFence` pairs, both at `.gpu` scope. -/
inductive Fence
  | thread (o : FOrd) (s : Scope)
  | restricted (c : Restrict)
  | proxy (w : Win)
  | aliased
  | tcBefore
  | tcAfter
  | tmapRelease (a : Option Nat)
  | tmapAcquire (a : Nat)
  deriving DecidableEq, Repr

/-- What an issuing instruction starts (S:7226–7232, S:41108–41118): a bulk copy that completes on an mbarrier
(`complete_tx`); a bulk copy or reduction that completes in a bulk async-group; a `try_cancel`'s response `r`; a
non-bulk `cp.async`; the signal of `cp.async.mbarrier.arrive`, an arrive-on or a complete-tx (D-CPTX); a
`tcgen05.mma`, `tcgen05.cp`, `tcgen05.ld` or `tcgen05.st`; `tcgen05.commit`'s arrive-on; or `.elem`, the element-wise
write of an `st.async` store or a `red.async` reduction (S:18568–18570, S:28100–28102; `Instr.stAsync`,
`Instr.redAsync`), which the model's rules treat alike.

A `try_cancel`'s response is written by "the asynchronous copy operations" with "weak async-proxy writes" and completes
on an mbarrier as they do (S:30354–30363). The response travels with the issue, where `Prog.Cancels` reads it.

An MMA's issue carries what PTX's pipelined pairs compare (S:41163–41197): the Tensor Memory address `d` and the shape
`(M, N)` of its accumulator D (S:38673–38675; "same N and accumulator address and shape", S:41177–41181). At M = 64 the
same dimensions can use different lanes (Layouts E and F, S:42865–42891). Conservatively require the same
layout. Whether an E and an F pipeline together is open (`hardware/b300-2026-12-26/weight-stationary` measured E after E).
K is not part of an accumulator's shape: on the B300, MMAs of K16 and K32 at one address and N kept issue order (T942). A
`tcgen05.cp`'s issue carries whether its pair asks a common address ("same N and address", S:41183): all but `.4x256b`'s
do ("same N", S:41185; `Exec.Pipe`). -/
inductive AsyncOp | bulkMb | bulkGroup | tryCancel (r : Nat) | cpAsync | cpArrive
  | mma (d : Nat) (shape : Nat × Nat) (ws : Bool := false)
  | tcCp (addr : Bool)
  | tcLd | tcSt | commit | elem
  deriving DecidableEq, Repr, Inhabited

/-- What `tcgen05.commit` tracks (S:41205–41221, S:45128–45135): the thread's MMAs and copies. -/
def AsyncOp.committed (c : AsyncOp) : Bool := c matches .mma .. | .tcCp _

/-- The issue of a `tcgen05` operation: an MMA, a copy, a load, a store or a commit. -/
def AsyncOp.tcgen05 (c : AsyncOp) : Bool := c.committed || (c matches .tcLd | .tcSt | .commit)

/-- An issue that completes as a bulk copy does (S:20841–20843; `Exec.IsBulk`): a bulk copy or reduction, and a
`try_cancel`, whose response is written by "the asynchronous copy operations" (S:30359–30360). -/
def AsyncOp.bulk (c : AsyncOp) : Bool := c matches .bulkMb | .bulkGroup | .tryCancel _

/-- Whether the operation acts in the asynchronous proxy (S:7056–7066): bulk copies and `tcgen05` operations do;
`cp.async`, `st.async` and `red.async` act in the generic proxy (S:20911–20912, S:18572, S:28104). -/
def AsyncOp.asyncProxy (c : AsyncOp) : Bool := c.bulk || c.tcgen05

/-- The operand an asynchronous read names. `tmem` and `acc` are the Tensor Memory operands PTX's pipelined pairs name
(S:41167–41194): `tmem` an MMA's A or metadata (a block-scaled MMA's scale factors) or a `tcgen05.ld`'s source, and `acc` an MMA's C. `src` is a source
outside Tensor Memory (S:41411–41413); an MMA's shared memory reads belong to no pair. An MMA's write is its D. `map a`
is a tile copy's map in memory, at generic address `a`, read in the tensormap proxy (S:22297–22300; `Instr.cpBulk`). -/
inductive AsyncOperand | src | tmem | acc | map (a : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A completion wait (S:21031–21035, S:23078–23099, S:42137–42141): `cp.async.wait_group n` (`group false n`),
`cp.async.bulk.wait_group n` (`group true n`), `cp.async.bulk.wait_group.read n`, `tcgen05.wait::ld` or
`tcgen05.wait::st`; the start of a launch with prerequisites (S:7284–7300, S:28635–28643; `Front.startAfter`,
`Exec.Starts`, `Exec.LetsStart`), which no line of a kernel is; or `griddepcontrol.wait` (`grid`), which "causes the executing thread to
wait until all prerequisite grids in flight have completed" (S:28645–28647; `Exec.WaitsFor`). -/
inductive AsyncWait
  | group (bulk : Bool) (n : Nat)
  | groupRead (n : Nat)
  | tc (store : Bool)
  | start
  | grid
  deriving DecidableEq, Repr

/-- The data-movement shapes of `tcgen05.ld` and `tcgen05.st` (S:39356–39375, S:39383–39484): `.32x32b`, 32 lanes of
Tensor Memory and 32 bits of each per repeat; `.16x64b`, `.16x128b` and `.16x256b`, 16 lanes and 64, 128 or 256 bits
of each; and `.16x32bx2`, two accesses of 16 lanes and 32 bits, the second at `taddr + immHalfSplitoff`
(S:41754–41757). -/
inductive TcShape | s32x32b | s16x64b | s16x128b | s16x256b | s16x32bx2
  deriving DecidableEq, Repr

/-- The shapes of `tcgen05.cp`, each `rows × bits` (S:39350–39371, S:42246–42250): `.128x256b`, `.128x128b` and
`.4x256b`, 128 or 4 rows of eight or four 32-bit words; `.64x128b`, which requires `.warpx2::02_13` or `.warpx2::01_23`
(`s64x128b0213`, `s64x128b0123`), 64 rows of four words "multicasted into warp pairs" (S:42283–42289); and `.32x128b`,
which requires `.warpx4` (S:42281), 32 rows of four words "multicasted into all 4 warps" (S:42291–42292), each
warp of a warpgroup reaching its own 32 lanes (S:41649–41670). Its copies are `CpShape.copies`, its lanes
`CpShape.lane`. -/
inductive CpShape | s128x256b | s128x128b | s4x256b | s64x128b0213 | s64x128b0123 | s32x128b
  deriving DecidableEq, Repr

/-- The `tcgen05.mma` variants the front end decodes (S:43955–43969): `.kind::f16`, 16-bit elements with K = 16,
`.kind::tf32`, 32-bit elements with K = 8, `.kind::f8f6f4`, 8-bit elements with K = 32, `.kind::i8`, signed or
unsigned 8-bit integers with K = 32 (S:42406; S:42514–42685); and with `.block_scale` (S:43195–43228), `.kind::mxf8f6f4`, 8-bit elements with K = 32 and one scale factor for each 32
(`.scale_vec::1X`, its only size), `.kind::mxf4`, 4-bit elements with K = 64 and one for each 32 (`.block32`,
`.scale_vec::2X`, its only size), and `.kind::mxf4nvf4`, 4-bit elements with K = 64 and one for each 16 (`.block16`,
`.scale_vec::4X`) (S:44198–44220; Tables 68 and 69, S:43229–43360).
`wsF16` is the distinct `.ws.kind::f16` form (S:44723–44731), K = 16, Layout E at M = 64 (S:38766–38788,
S:42865–42877). -/
inductive MmaKind | f16 | tf32 | f8f6f4 | i8 | mxf8f6f4 | mxf4 | mxf4nvf4 | wsF16
  deriving DecidableEq, Repr

/-- The Tensor Memory address `r` lanes and `c` columns past address `a`. An address is 32 bits, with the lane in bits
31–16 and the column in bits 15–0 (S:38627–38641), so one lane is `2^16` and one column is 1. Every access names its
cells through this function (`TcShape.off`, `Env.span`, `Env.mmaCells`). -/
def tmemAt (a r c : Nat) : Nat := (a + 2 ^ 16 * r + c) % 2 ^ 32

/-- The lane of the Tensor Memory address `a`: its bits 31–16 (S:38627–38641; `tmemAt`). -/
abbrev tmemLane (a : Nat) : Nat := a / 2 ^ 16

/-- The column of the Tensor Memory address `a`: its bits 15–0 (S:38627–38641; `tmemAt`). -/
abbrev tmemCol (a : Nat) : Nat := a % 2 ^ 16

/-- A CTA's Tensor Memory columns, in each of its `tmemLanes` lanes (S:38618–38619). -/
abbrev tmemCols : Nat := 512

/-- A CTA's Tensor Memory lanes (S:38618–38619). -/
abbrev tmemLanes : Nat := 128

/-- The threads of a warpgroup: "four contiguous warps such that the warp-rank of the first warp is a multiple of 4"
(S:36520–36521). -/
abbrev wgThreads : Nat := 4 * 32

/-- The columns of a Tensor Memory allocation unit, in every lane ("The unit of allocation and de-allocation is 32
columns and all of lanes per column", S:41467–41468). -/
abbrev unitCols : Nat := 32

/-- The number of Tensor Memory allocation units in a CTA. -/
abbrev allocUnits : Nat := tmemCols / unitCols

/-- The cell that register `j` of lane `l` loads or stores, as lanes and columns past the access's `taddr` (`tmemAt`),
`.16x32bx2`'s upper half-warp's from its second access's base (`Env.tcCells`). The layouts are those of PTX's figures
(Figures 186–190, S:39383–39484), which the text does not spell out; on the B300 every register of every shape, repeat
and lane lay so (T1661):
* `.32x32b`: lane `l`, column `j`;
* `.16x64b`: lane `l / 4 + 8·(l mod 2)`, column `2·j + ⌊l / 2⌋ mod 2`;
* `.16x128b`: lane `l / 4 + 8·(j mod 2)`, column `4·⌊j / 2⌋ + l mod 4`;
* `.16x256b`: lane `l / 4 + 8·⌊(j mod 4) / 2⌋`, column `8·⌊j / 4⌋ + 2·(l mod 4) + j mod 2`;
* `.16x32bx2`: lane `l mod 16`, column `j`. -/
def TcShape.off : TcShape → Nat → Nat → Nat × Nat
  | .s32x32b, l, j => (l, j)
  | .s16x64b, l, j => (l / 4 + 8 * (l % 2), 2 * j + l / 2 % 2)
  | .s16x128b, l, j => (l / 4 + 8 * (j % 2), 4 * (j / 2) + l % 4)
  | .s16x256b, l, j => (l / 4 + 8 * (j % 4 / 2), 8 * (j / 4) + 2 * (l % 4) + j % 2)
  | .s16x32bx2, l, j => (l % 16, j)

/-! ## Instructions, the launch and the thread state -/

/-- A named CTA barrier: PTX's 16 (S:26692–26693). -/
abbrev BarId := Fin 16

/-- `shfl.sync`'s modes (S:17318). -/
inductive ShflMode | up | down | bfly | idx
  deriving DecidableEq, Repr, Hashable

/-- `vote.sync`'s modes and its ballot form (S:28372–28378). -/
inductive VoteMode | all | any | uni | ballot
  deriving DecidableEq, Repr, Hashable

/-- What a lane offers at a warp instance: the line it executes (`site`; `MeetOk` asks one line per instance) and an
operand (`arg`). The operand is what the checks and answers read, such as a `shfl`'s value, a `vote`'s predicate, a
barrier's id or an `ldmatrix`'s row address. -/
structure Offer where
  site : Nat := 0
  arg : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- A warp instance as a lane meets it: each lane's offer, `none` for a lane not present, one the launch does not hold.
Every participant is present once the instance's word has counted them all (`Step.syncEvs`). -/
abbrev Offers := Fin 32 → Option Offer

/-- Every lane present offers what `p` accepts. -/
def Offers.all (i : Offers) (p : Offer → Bool) : Bool := (List.finRange 32).all fun k => (i k).all p

/-- An operand, whose value is the executing thread's when the instruction executes (`TState.val`): a register, special
registers the launch initializes included (S:46520–46522); an immediate; a shared variable's address, offset `n` in the
executing CTA's shared window (`Env.window`; "Variables declared in .shared state space refer to the memory addresses
in the current CTA", S:3290–3291); or an address `[r+k]`, "a sum of register reg containing a byte address plus a
constant integer byte offset (signed, 32-bit)" (S:5588–5590), which is `r`'s value plus `k` at `r`'s width `w`. -/
inductive Src (R : Type)
  | reg (r : R)
  | imm (n : Nat)
  | shared (n : Nat)
  | disp (r : R) (w : Nat) (k : Int)
  deriving DecidableEq, Repr

/-- The register an operand reads: `r` of `.reg r` and of an address `[r+k]` (`.disp`). -/
def Src.reg? {R : Type} : Src R → Option R
  | .reg r | .disp r _ _ => some r
  | _ => none

/-- An atomic update of `atom` and `red`: the new value from the old one and the operands (S:27533–27543). -/
inductive AtomOp
  /-- `add`, `and`, `or`, `xor`, `min`, `max`: the register computation of the old value and `b`. -/
  | alu (o : AluOp)
  | exch | cas | inc | dec
  deriving DecidableEq, Repr

/-- The number of operands besides the old value: two for `cas` (S:27533–27543). -/
def AtomOp.arity : AtomOp → Nat | .alu o => o.arity - 1 | .cas => 2 | _ => 1

/-- Register-only lines, each a register computation (`AluOp`): the body of a recognized loop after its poll. -/
abbrev LoopBody (R : Type) := List (AluOp × R × List (Src R))

/-- How a query's operand names the phase it tests (S:29895–29904): by the parity of an integer (`.parity`), or as a
state an `mbarrier.arrive` returned (`.token`), whose bit 63 is the parity of the phase it captured (`Phase.state`). -/
inductive Phase | parity | token
  deriving DecidableEq, Repr

/-- The parity that operand value `n` names. -/
def Phase.odd : Phase → Nat → Bool
  | .parity, n => n % 2 == 1
  | .token, n => n.testBit 63

/-- The coordinate map of `ldmatrix` and `stmatrix` on matrices of `k`-byte elements: `.m8n8.b16` (S:34886–34935,
S:35130–35185) and `.m16n8.b8`, whose elements 2 and 3 of a register lie 8 rows below its 0 and 1 (Figure 111,
S:35187–35192). For lane `lane`, matrix `m` and element `h` of its 32-bit fragment register, it gives the supplier lane
`8·m + row`, which holds that row's base address, and the byte offset `k·col` within the 16-byte row. `.trans`
exchanges row and column within the matrix, so its 8 columns are the rows in memory. -/
def matrixCoord (lane : Fin 32) (k : Nat) (trans : Bool) (m h : Nat) : Nat × Nat :=
  let (g, c) := (lane.val / 4 + 8 * (h / 2), 2 * (lane.val % 4) + h % 2)
  let (row, col) := if trans then (c, g) else (g, c)
  (8 * m + row, k * col)

/-- What a bulk copy moves (`Instr.cpBulk`, `Env.copies`): `k` bytes (`cp.async.bulk`); boxes of the tensor map that
the global side's address names, each by its coordinates: one (`cp.async.bulk.tensor`'s `.tile` mode, S:22215–22524), or
`.tile::gather4`'s rows, at `(x, y)` for each of its `y`s (S:4539–4567, S:22318–22324); or an im2col column, from
coordinates `cs` and the im2col offsets `os` (S:4572–4760, S:22406–22440). -/
inductive Span (R : Type) | bytes (k : Src R) | tile (bs : List (List (Src R))) | im2col (cs os : List (Src R))
  deriving DecidableEq, Repr

/-- The 64-bit cache eviction policies (S:19365–19367) that are policies in every launch (`Env.policy`; D-POL, at
`Instr.policy`): `0` and CUTLASS's named policies `EVICT_NORMAL`, `EVICT_FIRST` and `EVICT_LAST`, with each of which
the B300 copied every word exactly in T971. -/
def cachePolicies : List Nat := [0, 0x1000000000000000, 0x12F0000000000000, 0x14F0000000000000]

/-- A CTA barrier instruction's form (S:26668–26679): `.arrive`, which does not wait for the other warps; `.sync`,
which does (S:26702–26707); or `.red`, which waits as `.sync` does and writes into `d` the reduction `o` of the phase's
predicates `{!}c` (`neg`: `!c`), each 1 or 0 (S:26724–26732). `o` is a register computation on those values: `.popc`,
"the number of threads with a True predicate", is `.add 32`, and `.and` and `.or`, whether all or any of them are true,
are `.and 1` and `.or 1`. -/
inductive BarForm (R : Type)
  | arrive
  | sync
  | red (o : AluOp) (d : R) (c : Src R) (neg : Bool)
  deriving DecidableEq, Repr

/-- What a `multimem` instruction does at each memory (S:18856–18876): `multimem.st` stores `x`, `multimem.red` updates by
operation `o` with `x`, as `red` does, and `multimem.ld_reduce` loads, `d` taking the reduction `o` of what the memories
gave. One register holds all the instruction's elements, the first lowest. -/
inductive MultiOp (R : Type) | st (sem : Strength Wr) (x : Src R) | red (sem : Strength (Rd × Wr)) (o : AluOp) (x : Src R)
  | ldReduce (sem : Strength Rd) (o : Reduction) (d : R)
  deriving DecidableEq, Repr

/-- The instructions, decoded and typed once by the front end. The launch maps an address operand's value to a
location (`Env.locate`). -/
inductive Instr (R : Type)
  /-- `ld{.sem}{.scope}{.space}{.vN}.T d, [a]`. `sp` is the window the address lies in (S:17811). `k` is the size of
  `.T` in bytes: 1, 2, 4 or 8, the memory model's scalars (S:6857–6858), or 16 for a weak `.b128` (`Front.ld`). `ds`
  holds one destination per element. A vector access is one load of `k` bytes per element, element `i` at `a + i·k`,
  in an unspecified order (S:6857–6860); a scalar access is the one-element case. -/
  | ld (sem : Strength Rd) (sp : Win) (k : Nat) (ds : List R) (a : Src R)
  /-- `ld.global.nc{.vN}.T d, [a]`: a load from the global window through the non-coherent cache (S:18078–18223), with
  elements as `ld`'s. Each element is an `Op.nc` read, in the texture proxy, which only a launch's start and end
  cross (D-NC, `Exec.proxy`). -/
  | ldNc (k : Nat) (ds : List R) (a : Src R)
  /-- `st{.sem}{.scope}{.space}{.vN}.T [a], v`: one store of `k` bytes per source (S:6857–6860), a wider source cut to
  the size of `.T` (S:8063–8064). -/
  | st (sem : Strength Wr) (sp : Win) (k : Nat) (a : Src R) (vs : List (Src R))
  /-- A register computation `o` of sources `srcs` into `d`. A variable's address is an immediate, or `Src.shared` for a
  `.shared` one (S:17023–17030). -/
  | alu (o : AluOp) (d : R) (srcs : List (Src R))
  /-- An approximate `.f32` floating-point computation `g` (`rcp.approx`, `sqrt.approx`, `rsqrt.approx`, `ex2`, `lg2`,
  `tanh`, `div.approx`, `div.full`; `Front/Compute.lean`), with `.ftz` when `ftz`. `d` takes a result within PTX's
  stated error (`Model/Approx.lean`, `Float.Holds`) on the `g.arity` sources `srcs`, read with `.ftz`. The result is
  part of what the step picks, together with a proof that PTX admits it (`Pick`, `Model/Step.lean`). So `Instr.step`
  stays one computable function, and two runs on equal sources may differ (T909). Other approximations are
  `AluOp.any` (D-FL). -/
  | approx (g : Float.Fn) (ftz : Bool) (d : R) (srcs : List (Src R))
  /-- `mov.b{n·w} {d₀, …}, a`: `dᵢ` takes bits `i·w … i·w + w - 1` of `a` (S:17082–17166: unpack). -/
  | unpack (w : Nat) (ds : List R) (a : Src R)
  /-- `clusterlaunchcontrol.query_cancel` (S:30475–30534). `is_canceled` (`fld = none`) sets `d` to bit `ok` of `h`
  (S:30500–30502). `get_first_ctaid` (`fld = some (pos, len)`) sets `d` to the `len` bits of `h` from `pos` where bit
  `ok` of `h` is set; where it is clear, the request failed and the instruction has no step (undefined,
  S:30511–30512). -/
  | clcQuery (d : R) (h : Src R) (ok : Nat) (fld : Option (Nat × Nat))
  /-- `bra t`: a branch to `t` (S:26343–26353). A guard makes it conditional (the line's `Guard`). -/
  | bra (target : Nat)
  /-- `brx.idx idx, tlist`: a branch to `targets[idx]` (S:26371–26406), where `idx` is a 32-bit unsigned register
  indexing a zero-based `.branchtargets` table (S:26391–26393, S:48777–48784). An `idx` of at least `targets.length`
  fails: undefined (S:26392–26393, S:26403–26405). A guard makes it conditional (S:26379, S:26400). -/
  | brx (idx : R) (targets : List Nat)
  /-- A fence, whose event carries the same `Fence`. -/
  | fence (f : Fence)
  /-- `atom{.sem}{.scope}{.space}.op.T d, [a], b{, c}`: atomically reads the old value into `d` and writes `o`'s
  update (S:27227–27560; the default is `.relaxed.gpu`, S:27292–27299). `k` is the size of `.T`, and the old value and
  the update are the location's `k` bytes (`*a = operation(*a, b, c)` on the `.T` location, S:27534–27543), as for
  `red`, `spin` and `casSpin`. -/
  | atom (sem : Strength (Rd × Wr)) (sp : Win) (k : Nat) (o : AtomOp) (d : R) (a : Src R) (srcs : List (Src R))
  /-- `red{.sem}{.scope}{.space}.op.T [a], b`: the update without the old value (S:27665–28040), on `m` adjacent
  elements of `k` bytes. Each element is its own atomic access: "the atomicity is guaranteed separately for each of
  the individual scalar elements" (S:27886–27888), so a packed type has two and a scalar one. Element `i`'s operands
  are the sources' bits from bit `8k·i`. -/
  | red (sem : Strength (Rd × Wr)) (sp : Win) (k m : Nat) (o : AtomOp) (a : Src R) (srcs : List (Src R))
  /-- `multimem.st`, `multimem.red` and `multimem.ld_reduce` (`op`) at address `a`, of `m` elements of `k` bytes
  (S:18799–18979). `a` "points to multiple distinct memory locations across devices" (S:6848–6849), and the operation is
  performed at "all the memory locations" (S:18868–18876): each element is one ordinary access in each memory
  (`Env.multi`), with the instruction's strength and scope. None is ordered with another, as PTX orders the elements of a
  vector or a packed type "in an unspecified order" (S:6857–6868) and says nothing of the memories. So the memories keep
  their own coherence orders and nothing is one event at several places: on the B300 two GPUs' `multimem.st.relaxed.sys`
  to one line left different values in the two memories (T1856), a `multimem.st.release.sys` seen at one GPU was then
  read old at another (T1852), and `multimem.ld_reduce` summed the later of two relaxed writes without the earlier
  (T1853). The address is another than each memory's own, as an alias is (S:7049–7053; `HostProgram.mapped`). Where `a`
  is no multimem address there is no step (undefined, S:18878). -/
  | multimem (k m : Nat) (a : Src R) (op : MultiOp R)
  /-- `red.async.sem.scope{.ss}{.completion_mechanism}.op.type [a], b{, [mb]}` (S:28044–28212): the thread issues
  (`AsyncOp.elem`) "an asynchronous reduction operation" (S:28100–28102), performed in the generic proxy (S:28104), on
  the `k`-byte location at `a` with `b`. The reduction is its unit's read-modify-write at `sem`, in no thread's program
  order (S:7229–7231), so the thread's later instructions are not ordered after it.

  The form decides the window and the completion. Without `mb`, the `.release` form (S:28181–28193): a strong
  reduction with release semantics at its scope, on `a` in the global window, as a generic address must fall there
  (S:28190–28192), and with no completion the thread can observe. Its completion "synchronizes with the end of the
  CTA" (S:28140–28141), which no instruction of a grid observes: it orders the reduction for later grids, outside
  one launch. With `mb`, the `.relaxed.cluster` form (S:28152–28178): a relaxed reduction on `a` in the
  `.shared::cluster` window, then a complete-tx of `k` bytes on the mbarrier at `mb` (S:28134–28138), released at
  cluster scope (S:28156–28157; `Access.signal`). The destination and the mbarrier must lie in one CTA of the cluster,
  not the executing thread's (S:28160–28167): otherwise the instruction has no step. -/
  | redAsync (sem : Strength (Rd × Wr)) (k : Nat) (o : AtomOp) (a b : Src R) (mb : Option (Src R))
  /-- `st.async{.weak}.shared::cluster.mbarrier::complete_tx::bytes{.vN}.T [a], v, [mb]` (S:18546–18555, S:18566–18636):
  the thread issues (`AsyncOp.elem`) "an asynchronous store operation" (S:18568–18570), performed in the generic proxy
  (S:18572): one weak store of `k` bytes per source, as `st`'s (S:18615–18617), at `a` in the `.shared::cluster` window,
  in no thread's program order, then upon its completion a complete-tx of the bytes stored on the mbarrier at `mb`
  (S:18602–18607). That complete-tx is the unit's signal, a release at cluster scope as every completion's
  (`Access.signal`; D-CR, at `Exec.rel`). The destination and the mbarrier must lie in one CTA of the thread's cluster,
  and the cluster must hold more than one CTA (S:18619–18626): otherwise the instruction has no step. -/
  | stAsync (k : Nat) (a : Src R) (vs : List (Src R)) (mb : Src R)
  /-- `mbarrier.init.shared::cta.b64 [a], n`: a weak write of a fresh object (S:28747–28750). `n` is a 32-bit operand,
  an immediate or a register's value read at the step, and the count must lie in [1, 2^20 − 1] (S:29127–29130);
  otherwise the instruction has no step (undefined). -/
  | mbInit (a n : Src R)
  /-- `mbarrier.inval.shared::cta.b64 [a]`: the end of the object, a weak write as `mbarrier.init` is (PTX gives it no
  `.sem`, S:29193–29209). -/
  | mbInval (a : Src R)
  /-- `mbarrier.arrive.sem.scope{.shared{::cta}|.shared::cluster}.b64 d, [a]{, n}` and
  `mbarrier.arrive.expect_tx.sem.scope{…}.b64 d, [a], tx`: an expect-tx of `tx`, then an arrive-on of count `n`, which
  is 1 when no count is given and with `.expect_tx` (S:29452–29469, S:29486–29499). `n` and `tx` are 32-bit operands,
  an immediate or a register's value read at the step, and the count must lie in [1, 2^20 − 1] (S:29474–29475,
  S:28812–28846); otherwise the instruction has no step (undefined). -/
  | arrive (sem : Strength (Rd × Wr)) (sp : Win) (d : R) (a : Src R) (n tx : Src R)
  /-- `mbarrier.expect_tx.relaxed.scope{.shared{::cta}|.shared::cluster}.b64 [a], tx` (`expect`): an expect-tx of `tx`
  (S:29287–29290, S:28944–28946). `mbarrier.complete_tx.relaxed.scope{…}.b64 [a], tx` (not `expect`): a complete-tx of
  `tx` by the thread itself, which "does not involve any asynchronous memory operations" (S:29370–29377,
  S:28951–28956). Both are relaxed, the one `.sem` each takes, and they share one syntax (S:29272–29283,
  S:29355–29366). -/
  | mbTx (expect : Bool) (sc : Scope) (sp : Win) (a tx : Src R)
  /-- A `try_wait` or `test_wait`, on a parity or on a state (`ph`), whose answer no recognized retry loop consumes. It
  is relaxed and heads no acquire pattern (`Exec.HeadsAcquire`); its observation carries causality's arm as any read's
  (`Exec.Cause`).

  Departure from PTX (premise, stricter): D-Q1. A query whose answer no recognized retry loop consumes acquires
  nothing, however it is spelled, and heads no acquire pattern, not even with an acquire fence after it. PTX gives
  its `.acquire` form, the default, acquire semantics on a true answer, and makes any strong read followed by an
  acquire fence an acquire pattern. PTX: S:29939–29947, S:7184–7194. Basis: compiled code need not wait for such a
  query's answer. On the B300, the driver JIT 13.4 compiled a one-shot `.acquire.cta` query to the same code as a
  relaxed one, with no wait for its answer before the thread's later bulk copy, and after a true answer that copy
  carried data older than the release the query observed (61,182 of 14,610,803 true answers, T1414; also T438,
  T1413). After a true one-shot relaxed query, `fence.sc.cta`, whose code waits for no query, and the after-fence, the
  thread's `tcgen05.ld` read the accumulator from before the MMA whose commit the query observed (898,432 stale
  lane-trials, 1,148,290 true answers, ptxas 13.3, T481), and its `tcgen05.mma` an operand from before the observed
  bulk copy (T514; T513 for an `.acquire.cta` query); behind `fence.acq_rel.cta`, an acquire fence, that `tcgen05.ld`
  read stale under ptxas 12.9 and driver 610 (1,270,528 stale lane-trials, T481). `fence.acquire`'s code waits for
  the answer (T1578), as a retry loop's exit does.

  `hint`, a `try_wait`'s `suspendTimeHint`, is read (D82: one never written faults). It bounds only how long the thread
  may be suspended (S:29884–29891), which the step does not time. -/
  | test (sc : Scope) (d : R) (a : Src R) (ph : Phase) (par : Src R) (hint : Option (Src R) := none)
  /-- A recognized retry loop (`Front.loopAt`): `L: try_wait{.parity}.sem.scope d, [a], par; body; @p bra L` (`pos`)
  or `@!p bra L`. It is one step: a first attempt, a relaxed query whose value is open, and then the wait, a blocking
  read that returns on a true answer and acquires as the spelling says (S:29940–29947). The registers are those the
  body leaves after a true answer; `hint` is read as `test`'s is. Premise: the loop exits on a true answer and repeats
  on a false one; otherwise it has no step. -/
  | waitLoop (o : Rd) (sc : Scope) (d : R) (a : Src R) (ph : Phase) (par : Src R) (body : LoopBody R) (p : R)
    (pos : Bool) (hint : Option (Src R) := none)
  /-- A recognized polling loop on a load (`Front.loopAt`): `L: ld… d, [a]; body; @p bra L` (`pos`) or `@!p bra L`. It
  is one step: a first attempt, the load with its value open, then a blocking read that exits when the body run on the
  value read takes the branch out of the loop (`Cond.loop`, S:26343–26353). The registers are the last attempt's, `d`
  the value read and the rest the body's. A value the body is undefined on is undefined at every attempt. Premise, as
  `waitLoop`'s: the loop repeats on some number of the poll's `k` bytes; otherwise it has no step, as such a loop waits
  for nothing (where the text shows it, ptxas deletes its branch and issues later effects before the load; T578). -/
  | spin (sem : Strength Rd) (sp : Win) (k : Nat) (d : R) (a : Src R) (body : LoopBody R) (p : R) (pos : Bool)
  /-- A recognized compare-and-swap loop (`Front.loopAt`): `L: atom.cas… d, [a], b, c; body; @p bra L` (`pos`) or
  `@!p bra L`, with its exit as `spin`'s. It is one step: a first attempt, which swaps where the value read fails the
  loop's exit condition and writes back where it passes, then a blocking read-modify-write that repeats the swap until
  the value read exits. The registers are the last attempt's. The attempts in between are dropped, as one that repeats
  leaves the word unchanged: the loop exits on reading its comparand, or swaps a value for itself. Any other loop, and
  one that never repeats (`spin`), has no step. -/
  | casSpin (sem : Strength (Rd × Wr)) (sp : Win) (k : Nat) (d : R) (a : Src R) (srcs : List (Src R))
      (body : LoopBody R) (p : R) (pos : Bool)
  /-- `barrier{.cta}.sync{.aligned} b{, n}`, `barrier{.cta}.arrive{.aligned} b, n` and
  `barrier{.cta}.red.op{.aligned}.type d, b{, n}, {!}c`, by form `f`; `bar` is the `.aligned` form (S:26755–26757). `b`
  names the barrier and `n` counts the threads taking part: 32-bit operands, immediates or registers, read at the step
  (S:26691–26693). `.aligned` draws no distinction here, since every warp meeting is at one line (D-WARP, `MeetOk`). -/
  | bar (b n : Src R) (f : BarForm R)
  /-- `barrier.cluster.arrive{.sem}{.aligned}` (S:26895–26898), with order `o`: `.release`, the default, or `.relaxed`
  (S:26929–26937). Its scope is the cluster (synchronization "within a cluster", S:26902–26905).

  Departure from PTX (stricter): D-CW. A thread's cluster arrivals and waits alternate, starting with an
  arrival. A second arrival before a wait, a wait before any arrival, and a second wait for one arrival have no step.
  PTX makes only a second arrival before the barrier completes undefined ("Each thread must arrive at the barrier only
  once before the barrier completes", S:26918–26919), and defines one after it completes; a lone participant's first
  arrival completes it. PTX: S:26916–26919. Basis: simplicity: one count in the state, and a wait's round is its
  arrival's (`TState.clu`). -/
  | cluArrive (o : Wr)
  /-- `barrier.cluster.wait{.acquire}{.aligned}`, which acquires (S:26935–26937). -/
  | cluWait
  /-- `bar.warp.sync m` (S:26852–26863). -/
  | barWarp (m : Src R)
  /-- `shfl.sync.mode.b32 d|p, a, b, c, m` (S:17318–17390); `p` is a fresh register where the text has none.

  Departure from PTX (choice, stricter): D-SH. A lane whose source lane offers nothing at the instance, because the
  launch does not hold it, faults after its meeting, where PTX leaves its result undefined. PTX: S:17343–17344
  ("results are undefined if a thread sources a register from an inactive thread or a thread that is not in
  membermask"). Basis: simplicity: the step needs no value for it. On hardware such shuffles complete with values that
  differ between machines (T433), which is consistent with an undefined result. The source lane is one the mask does not
  name, or one the launch does not hold; an exited one never arrives (D-EX). -/
  | shfl (md : ShflMode) (d p : R) (a b c m : Src R)
  /-- `vote.sync.mode.pred d, {!}a, m` and `vote.sync.ballot.b32 d, {!}a, m` (`neg`: `!a`; S:28372–28419). -/
  | vote (md : VoteMode) (d : R) (a : Src R) (neg : Bool) (m : Src R)
  /-- `elect.sync d|p, m` (S:28672–28692); `d` is a fresh register for the sink `_`. The leader under a
  membermask is the launch's choice (`Env.elected`), the same every time. -/
  | elect (d p : R) (m : Src R)
  /-- `redux.sync.op.type d, a, m` and `redux.sync.op{.abs}{.NaN}.f32 d, a, m` (S:28559–28584): `d` is operation `o`
  over the 32-bit `a` of every thread of the mask (`reduxOf`), and the lane waits as `shfl.sync` does. `o` is
  `.op.type`'s register computation at 32 bits (S:28566–28573), `.add`, `.min`, `.max`, `.and`, `.or` or `.xor`, or the
  `.f32` pick (S:28575–28584), each associative and commutative, and `e` is its identity: `o.apply [e, x]` is `x` for
  every `x` `o` does not change (`Front/Memory.lean`'s `redux` builds no other). -/
  | redux (o : AluOp) (e : Nat) (d : R) (a m : Src R)
  /-- `activemask.b32 d` (S:28512–28524): a subset of the launched warp's lanes, including the executing lane.
  Open: the step can include a launched lane that has exited, is inactive or is predicated off. -/
  | activemask (d : R)
  /-- `mapa.shared::cluster.u32 d, a, b`: `a`'s address in the cluster's CTA of rank `b` (S:20536–20553). -/
  | mapa (d : R) (a b : Src R)
  /-- `cp.async.bulk.dst.src.completion [dst], [src], k{, [mb]}` (S:21092–21330): a copy of `k` bytes from `src` in
  window `sw` to `dst` in window `dw`. PTX gives three directions: from `.global` to `.shared::cta` or
  `.shared::cluster`, from `.shared::cta` to `.shared::cluster`, and from `.shared::cta` to `.global`
  (S:21244–21279). `k` is the 32-bit operand size, read when the instruction executes, and a multiple of 16
  (S:21219–21220); both addresses are 16-byte aligned (S:21223–21224). A copy from the executing CTA's shared memory to
  `.shared::cluster` writes another CTA's (S:21241–21242); on the B300, an own-rank copy faulted in a launch without
  cluster dimensions (T158). The copy completes on the mbarrier `mb` (`some`, S:21281–21285) or in the bulk
  async-group (`none`, S:21287–21288). PTX names no state space for `mb`, so it is read in the destination's window,
  the one `.shared` space the instruction names: a `.shared::cluster` copy's `mb` may lie in any CTA of the cluster.
  (The tensor form's `.cta_group::1` asks for the destination's CTA, S:22388–22393.)

  The copy is one read and one write of the `k` bytes. PTX gives the copy's operations no size, only that they are weak
  (S:21318–21320). A weak operation is morally strong only with operations of its own thread (S:7102–7104), and the
  copy's operations belong to its unit, in no thread's program order. So their size decides no race and no atomicity,
  and the simplest reading, one operation each way, is taken. Open: it orders the bytes of two racing copies alike.
  With a CTA mask `cm` (`.multicast::cluster`, S:21290–21297), the instruction copies to each CTA of the mask
  (`Env.dests`), and each destination's unit reads the source itself.

  `cp.async.bulk.tensor.Nd.dst.src{.tile}.completion` (S:22215–22524) is the same copy, of a tile (`Span.tile`). Its
  global side's address names a tensor map, whose box at the coordinates gives the copy's bytes (`Env.copies`). It
  copies from `.global` to `.shared::cta` or `.shared::cluster`, completing on `mb`, with `.multicast::cluster` giving
  the mask `cm`; or from `.shared::cta` to `.global`, completing in the bulk async-group (S:22362–22396). A load also
  writes zeros to its elements out of bounds (S:4522–4524). A map the launch places in a parameter (`Env.tmap`) is
  read by no event: `.param` space, which nothing writes (`Space.param`), so its reads through the tensormap proxy
  (S:22297–22300) race with nothing and need no order. Any other map lies in `.global` memory (S:5520–5522), and each
  destination's unit reads its 128 bytes in the tensormap proxy (`AsyncOperand.map`), all one value: they could
  differ only where a write races with one of them, a fault whatever they read. The launch reads the bytes as a map
  (`Env.mapOf`); where it reads none through which the copy has bytes, the line fails, each unit having read the map.

  Departure from PTX (looser): D-TMI. A map in memory before the launch needs no acquire: an initial value
  precedes every access. PTX says "the tensormap-proxy … is not acquired from generic-proxy at CUDA Kernel start and
  must therefore be acquired explicitly using fence.proxy.tensormap::generic.acquire when needed" (S:7313–7316).
  PTX: S:7313–7316. Basis: Shortcut: no production or proved kernel copies through a map in memory it did not write,
  and the kernels of the coverage scan that read the host's maps (TransformerEngine's grouped quantization) acquire
  them first.

  A `.shared::cluster` load's `mb` lies in the destination's CTA,
  or, with `.cta_group::2` (`g`), in that CTA or its peer. With `g`, each destination's signal goes to the member of
  its pair whose parity is `mb`'s (S:22387–22393, S:22465–22473; `route`). `g` belongs to the copy alone, since a bulk
  copy is not a `tcgen05` instruction (S:41557).

  Departure from PTX (choice, stricter): D-MC. A multicast copy reads its source once per destination, where "the
  source data is multicast" (S:21295) suggests a single read. So the copy's issuer, having observed its own CTA's
  completion, races with another destination's read if it then writes the source: only that destination's signal
  reports its read. PTX: S:21290–21297. Basis: simplicity: each destination is one unit, whose copy names its own read
  (`StepOut`). None of the production or example kernels studied issues a non-tensor multicast copy (their multicasts
  are `cp.async.bulk.tensor`'s), and none writes a copy's source. -/
  | cpBulk (dw sw : Win) (dst src : Src R) (sz : Span R) (mb cm : Option (Src R)) (g : Bool)
  /-- `clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes{.multicast::cluster::all}.b128
  [a], [mb]` (S:30321–30379): a request to cancel "the launch of a cluster that has not started running yet". Its
  16-byte response `r` (S:30373–30376) is any value at the step; which responses the launch gives, and which cluster a
  success cancels, are the run's (`Prog.Scheduled`). The response is written at `a` "using weak async-proxy writes" and
  signalled by a complete-tx of its 16 bytes on `mb` (S:30354–30365), in the executing CTA or, with `all`
  (`.multicast::cluster::all`), in every CTA of its cluster (`Env.everyCta`, `Env.dests`). Its issue,
  `AsyncOp.tryCancel r`, completes on an mbarrier as a bulk copy's does (`Exec.IsBulk`), since the response is written
  by "the asynchronous copy operations" (S:30359–30360). The plain form's writes are async-proxy writes too, although
  PTX names the proxy for `::all` only (S:30362–30363): on the B300, another warp's generic read of the slot, pending
  across a CTA barrier, was overtaken by the next response unless the issuer's proxy fence came between (T1162).

  Departure from PTX (looser): D-CLCF. The response's observed completion is followed by the implicit generic-async
  proxy fence of a bulk copy (`Surfaces`), so a generic access after the wait is ordered after the response's write. Under
  `::all`, each destination's own acquiring wait sees its response in the same way, performed in its CTA (`ctaOf`).
  The order goes on to a thread the observer releases to. PTX names that fence for `cp{.reduce}.async.bulk`
  only (S:20841–20843), and `try_cancel`'s example presumes it (a generic `ld.shared` after the acquiring wait,
  S:30441–30449). PTX: S:20841–20843, S:30336–30379. Basis: an order from hardware, besides PTX's example. On the
  B300, under ptxas 12.9 and 13.0–13.3, the response never overwrote the observer's later store to its slot, beyond
  what delay explains (T1157, T1172, T1176); in four-CTA clusters it held too, delay not excluded (T1141). One
  machine, so the order is provisional. On the B300, a third warp
  ordered after the observer by a `.cta` flag, `bar.sync` or an mbarrier, or a warp of the cluster's other CTA ordered
  by a `.cluster` flag or the cluster barrier, never read the response stale without a proxy fence, while the same
  relays sent before the observer's wait did (T1541, non-multicast; the relay's own hop not separated). Multicast
  relays decide nothing (T1119).
  Tests: `litmus/proxies/clc-relay-*`.

  `::all` is undefined if any CTA of the cluster has exited (S:30367–30368): each unit, the issuer's own included, lies
  in the lifetime of the CTA it lands in (`Exec.CancelIn`, D-CLCX). -/
  | tryCancel (a mb : Src R) (all : Bool)
  /-- `cp.reduce.async.bulk.global.shared::cta.bulk_group.op.type [dst], [src], k` (S:21425–21460): `cpBulk`'s copy
  from the executing CTA's shared memory to `.global` in the bulk async-group, except that each `n`-byte element of the
  destination is reduced with the source's element by `o` (S:21477–21478). The update is "element-wise atomic at the
  specified scope", `.relaxed.sys` where none is given (S:21600–21604), the one the front end reads; the source is read
  weakly (S:21603). `k` is a multiple of 16 (S:21485–21486). A floating-point `add` is `AluOp.flt`'s exact sum. The front end decodes this form
  only (`Front.cpReduce`). -/
  | cpReduce (dst src k : Src R) (o : AtomOp) (n : Nat)
  /-- `cp.async.{ca,cg}.shared{::cta}.global [dst], [src], k` (S:20856–20879): a copy of `k` bytes (4, 8 or 16) from
  global memory to the executing CTA's shared memory, each address aligned to `k` (S:20891–20892, S:5605–5614). It is
  "a weak memory operation performed in the generic proxy" (S:20911–20912), and its cache operator is a performance
  hint (S:20906–20909). It joins the thread's open `cp.async`-group (S:20981–20984) and completes by
  `cp.async.wait_group`, `cp.async.wait_all` or `cp.async.mbarrier.arrive` (S:20894–20901). `n`, the `src-size`, is a
  32-bit operand read at the step, or `k` where the instruction gives none. The copy reads `n` bytes from `src` and
  writes them to the first `n` bytes of `dst`, and zeros to the other `k − n` (S:20881–20884), so with `n` 0 it reads
  nothing. An `n` above `k` is undefined: the instruction has no step.

  Departure from PTX (looser): D57. A `src-size` equal to `cp-size` copies all `k` bytes, where PTX says
  `src-size` "must be less than cp-size" and names only a larger one undefined (S:20882–20884). PTX: S:20880–20884.
  Basis: hardware: at equality the machine copied every byte (T868, `.cg` at size 16; T939, `.ca` at 4, 8 and 16 bytes
  and `.cg` at 16, with run-time and immediate sizes). CUTLASS's example 92 passes a source size of 16 or 0. -/
  | cpAsync (dst src : Src R) (k : Nat) (n : Src R)
  /-- `cp.async.commit_group` (`bulk` false, S:20981–20986) and `cp.async.bulk.commit_group` (S:23033–23043) close the
  thread's open async-group of that kind: the operations issued since the last commit form one group. -/
  | groupCommit (bulk : Bool)
  /-- `griddepcontrol.launch_dependents` (S:28635–28643): the CTA lets the launches start that may start before its own
  ends (`Exec.LetsGo`). -/
  | launchDependents
  /-- A completion wait (`AsyncWait`): `cp.async.wait_group n` or `cp.async.bulk.wait_group{.read} n` (S:21031–21035,
  S:23078–23099). -/
  | asyncWait (d : AsyncWait)
  /-- `cp.async.mbarrier.arrive{.noinc}.shared{::cta}.b64 [mb]`: an arrive-on of the mbarrier, triggered by the system
  once every prior `cp.async` of the thread completes (S:29751–29756, S:29766–29769). Without `.noinc` (`inc`), the
  instruction counts one transaction instead: the thread's weak increment, an expect-tx of 1 (`Upd.mbInc`; it has no
  `.sem`, S:6943–6947), and, in place of the arrive-on, the system's complete-tx of 1 (`Upd.mb 0 (-1)`). So in the
  current phase it changes no count.

  Departure from PTX (both): D-CPTX. Without `.noinc`, the count raised and lowered is the tx-count, where PTX
  increments the pending count "prior to the asynchronous arrive-on operation" (S:29758–29760). The two updates commute,
  so no order joins them. A phase completes when both counts are zero (S:28984–28996), so the two countings differ only
  while one update has landed and the other has not; in both cases the model is stricter. If the transaction lands
  first, where a `complete_tx` has left the tx-count at −1, it completes a phase that PTX's pending count holds open
  (`Tests/Async.lean`, `cp_arrive_inc_negative_tx`). If the complete-tx lands first, as it may, since it follows no
  earlier instruction of the thread (S:7237–7240), it completes a phase an outstanding `expect_tx` holds open; and until
  the transaction lands it holds open a phase PTX's counts complete, so a one-shot query after the thread's own earlier
  arrive may answer false (`cp_arrive_inc_signal_first`, which D58 judges bad under either counting). The limit
  2^20 − 1 binds the tx-count (S:28813–28846), so at a phase already expecting 2^20 − 1 transactions the increment is
  undefined (stricter). PTX's own limit binds the increment too (S:29761–29764): it is undefined where the pending count
  it reads is 2^20 − 1 (`Upd.mbInc`). Open (looser): PTX's pending count also holds the increments of earlier such
  instructions whose arrive-on has not landed, and the model's does not, so with one outstanding, PTX's count can pass
  its limit where the model's does not. No kernel studied comes near it: CUTLASS's example 92, which uses this form,
  initializes every mbarrier with a count of at most 352. `mbarrier.pending_count`, which the front end does not decode,
  would read another number. PTX: S:29758–29766. Basis: compiled code. ptxas lowers the form to
  `SYNCS.ARRIVE.TRANS64.RED.A0T1` then `ARRIVES.LDGSTSBAR.64.TRANSCNT`, whose names count a transaction (T986), and
  `.noinc` to `ARRIVES.LDGSTSBAR.64.ARVCNT` (T1462). T986's runs measured when the update lands before a relayed arrive,
  not which count it raises or either count's limit. -/
  | cpArrive (inc : Bool) (mb : Src R)
  /-- `tcgen05.mma.cta_group::k.kind{.block_scale} [d + o], a, b, i{, ms}{, [sa + oa], [sb + ob]}, en`
  (S:43948–43969): the thread issues the MMA
  (`AsyncOp.mma`, S:41108–41118, S:44143–44144) computing D = A·B + D, or A·B where `en` is false (S:44111–44118;
  `Mma`). The MMA is one unit in each CTA it spans (`Env.sides`): the thread's own, or with `.cta_group::2` both CTAs
  of the pair, "performed on the Tensor Memory of both the current and the peer CTA" (S:44132–44136). Each unit reads
  its CTA's rows of A, from Tensor Memory at `a + o'` where `aT` is `some o'` and otherwise through `a`'s shared memory
  descriptor; B through `b`'s descriptor; and D's cells where `en` holds. The instruction descriptor `i` gives the shape
  and types. Each unit writes its rows of D at `d + o`, except in the lanes the disable-output-lane mask `ms` names
  (S:44171–44189; `Mma.on`, `Mma.cells`). A block-scaled kind (`MmaKind`) has no mask and reads its scale factors from
  Tensor Memory at `sa + oa` and `sb + ob` (`sc`, S:44194–44202; `Mma.scales`).
  With `.ws` (S:44723–44731, S:44750–44784) the same single thread issues the same operation in one CTA, with A
  and D placed by Layout E (`Mma.dAt`), no lane mask or scales and no B columns zeroed (`Front.tcMma`). -/
  | mma (k : MmaKind) (d : Src R) (o : Nat) (a : Src R) (aT : Option Nat) (b i : Src R) (ms : List (Src R))
      (sc : Option ((Src R × Nat) × (Src R × Nat))) (en : Src R)
  /-- `tcgen05.cp.cta_group::k.sh{.multicast} [d + o], sd` (S:42233–42320): the thread issues the copy
  (`AsyncOp.tcCp`), one unit in each CTA it spans for each of the shape's copies (`Env.sides`, `CpShape.copies`; "from
  the shared memory of the current and the peer CTA to the Tensor Memory of the respective CTA", S:42261–42266;
  `.warpx2` and `.warpx4` "multicasted", S:42281–42292). Each unit reads its CTA's rows of the shape that the shared
  memory descriptor `sd` gives (S:42254–42256), each row the shape's 32-bit words, and copies word `j` of row `r` to its
  CTA's cell at the copy's lane for the row (`CpShape.lane`) and `j` columns past `d + o`. PTX gives the source only by
  its descriptor, and the shape as rows by bits (S:39350–39371); the model reads it as a K-major matrix of 4-byte
  elements (`Desc.address`), the simplest reading. The B300 placed every shape so from unswizzled descriptors (T1572:
  `.32x128b.warpx4` from DeepGEMM's and FlashInfer's, 16 bytes a row; T1661: each other shape, from one with LBO 128
  and SBO 256); open: swizzled layouts, which no record decides.

  Departure from PTX (stricter): D-CPC. A copy whose first column is no multiple of 4 has no step. PTX: S:42251–42252,
  which put the copy at "the location specified by the address operand" and name no alignment. Basis: on the B300 every
  shape, on one CTA and paired, faulted with a misaligned address at columns 1–3 and 5–7, and landed whole at 0, 4, 8
  and 12 (T1731). -/
  | tcCp (sh : CpShape) (d : Src R) (o : Nat) (sd : Src R)
  /-- `tcgen05.commit.cta_group::k.mbarrier::arrive::one.shared::cluster{.multicast::cluster}.b64 [mb]{, cm}`
  (S:45111–45156): the thread's earlier MMAs and copies, of the kernel's one CTA group (S:41557), are tracked to an
  arrive-on of the mbarrier `mb` (S:45137–45140). With the CTA mask `cm`, they are tracked to the mbarrier at `mb`'s
  offset in each CTA of the mask, one signal each (S:45150–45156, `Env.dests`). -/
  | commit (mb : Src R) (cm : Option (Src R))
  /-- `tcgen05.alloc.cta_group::k.sync.aligned.shared::cta.b32 [a], n`: the warp allocates `n` columns of its CTA's
  Tensor Memory, or with `.cta_group::2` of each CTA of its pair (S:40995–41007), and writes the allocation's address
  at `a` (S:41445–41451, S:41520–41522). One lane performs the allocation for the warp (`Step.tcStep`). -/
  | alloc (a n : Src R)
  /-- `tcgen05.dealloc.cta_group::k.sync.aligned.b32 t, n`: the warp frees the `n` columns of the allocation at `t`
  (S:41452–41455). With `.cta_group::2` it frees its own CTA's columns, then may wait for the peer CTA's
  (`Instr.step`'s `.dealloc`). -/
  | dealloc (t n : Src R)
  /-- `tcgen05.relinquish_alloc_permit.cta_group::k.sync.aligned`: the CTA gives up the right to allocate
  (S:41509–41512). With `.cta_group::2` its own CTA does so, then may wait for the peer CTA's (`Instr.step`'s
  `.relinquish`). -/
  | relinquish
  /-- `tcgen05.ld.sync.aligned.sh.num{.pack::16b}.b32 ds, [t + o]{, h}` (S:41738–41905): the lane loads
  asynchronously, one cell of Tensor Memory per register of `ds`, or with `.pack::16b` (`pk`) two (`Env.tcCells`;
  `.num` is the length of `ds` over the shape's registers per repeat). Together the warp's lanes cover the shape's
  lanes from address `t + o` (S:41740–41745); `h` is the half-split offset of `.16x32bx2`, and 0 for the other shapes.
  From the step on, a register holds what its cells' reads returned (`tcPack`): "an intra-thread ordering through true
  register dependency will be respected" (S:41398–41400).
  Open: a write to a destination before `tcgen05.wait::ld`, the anti-dependency hazard the wait avoids
  (S:41404–41405), is no fault, and the register keeps the written value, where hardware may deliver the load's value
  after it. PTX reads both ways on whether the hazard covers a later write of the pending register, and the model takes
  the reading that allows the write; every build writes the register after the load, or deletes the load (T1520).
  Tests: `litmus/tcgen05/ld-dest-write-before-wait-ld`. -/
  | tcLd (sh : TcShape) (pk : Bool) (ds : List R) (t : Src R) (o h : Nat)
  /-- `tcgen05.st.sync.aligned.sh.num{.unpack::16b}.b32 [t + o]{, h}, xs` (S:41976–42095): the lane stores `xs`
  asynchronously, in the layout `tcLd` loads: one cell per source, or with `.unpack::16b` (`pk`) each 16-bit half of
  a source zero-extended into its own cell (`tcUnpack`). -/
  | tcSt (sh : TcShape) (pk : Bool) (t : Src R) (o h : Nat) (xs : List (Src R))
  /-- `tcgen05.wait::ld.sync.aligned` (`st` false) and `tcgen05.wait::st.sync.aligned` (`st` true): the thread waits for
  its prior `tcgen05.ld`s, or `tcgen05.st`s, to complete (S:42137–42141; `Exec.TrackedByArm`). -/
  | tcWait (st : Bool)
  /-- `ldmatrix.sync.aligned.m8n8.x{1,2,4}{.trans}.shared{::cta}.b16 ds, [a]` (S:34729–34960): the lane meets its
  warp's instance (`Step.syncEvs`), offering `a`. It then loads weak 16-bit elements from its CTA's shared memory at the
  supplier lanes' 16-byte-aligned row addresses (`matrixCoord`, S:34886–34935, S:34959), packing each matrix's two
  16-bit elements into one 32-bit register of `ds` (`cat 16`), one, two or four of them (S:34864). Open: each lane's step performs the 2-byte reads of its
  own destination registers, rather than the supplier lane's 16-byte row read (T269, R26), and `NoThinAir` does not
  follow a value across lanes through `Offer.arg` (D-NTA). -/
  | ldmatrix (trans : Bool) (ds : List R) (a : Src R)
  /-- `stmatrix.sync.aligned.shape.x{1,2,4}{.trans}.shared{::cta}.type [a], xs` (S:35081–35198), of `k`-byte elements:
  `.m8n8{.trans}.b16`, or `.m16n8.trans.b8`. The lane meets its warp's instance (`Step.syncEvs`), offering `a`. It then
  stores the weak elements of `xs` (`bits`; one, two or four registers, S:35121) to its CTA's shared memory at the
  supplier lanes' 16-byte-aligned row addresses (`matrixCoord`, S:35130–35195, S:35197). Open: each lane's step performs
  the writes of its own elements, rather than the supplier lane's 16-byte row write (T881), and `NoThinAir` does not
  follow a value across lanes through `Offer.arg` (D-NTA). -/
  | stmatrix (k : Nat) (trans : Bool) (a : Src R) (xs : List (Src R))
  /-- `prefetch.tensormap [a]` (S:19050–19136): brings the line at `a` in `.param` into the cache for a later tensor copy
  (S:19088–19090), whether or not the launch places a map there. It orders nothing (T976). No event stands for its read
  of the map, so an edit after it races with nothing: unrefuted on the B300, where the next copy read every edit so made,
  released and acquired, though nothing shows a prefetch still under way (T1830).

  Departure from PTX (choice, both): D-PF. Stricter: the instruction has no step where the 128 bytes at `a` lie neither
  in the launch's parameters (`Env.param`) nor, 128-byte aligned, in `.global`, where PTX names no fault. Looser: it has
  a step where they so lie in `.global`, where PTX names a line in `.const` or `.param`. PTX: S:19088–19090. Basis:
  hardware. On the B300, `prefetch.tensormap` of an unmapped address faulted, where a plain prefetch never does (T973).
  The production kernels studied prefetch only a parameter, by its `cvta.param` address, or the maps they edit in
  `.global` (FlashAttention 4's variable-length kernels); CUTLASS's GEMM without a C prefetches the zeros its host leaves
  in C's place. -/
  | prefetchMap (a : Src R)
  /-- `tensormap.replace.tile.f.ss.b1024.type [a], {ord,} v` (S:23116–23379): writes field `f` of the map at `a` in
  window `w`, `.global` or `.shared::cta` (S:23375–23377), with `v`. It "is treated as a weak memory operation, on the
  entire 1024-bit opaque tensor-map object" (S:23378–23379): a weak read-modify-write of the map's 128 bytes, writing
  bits that the launch reads as the map it read with the field replaced (`Env.mapOf`, `Tmap.set`), or any bits where it
  reads no map, the edit gives none, or no bits read as it (the B300 stores a dimension less one, T1583, so no bits hold
  0). PTX makes the object opaque (S:5520–5526), so the model fixes no layout: a kernel that copies whole maps, edits them only here and reads their
  bytes only to copy them is judged alike under every reading the launch gives that reads each of its edits
  (`Env.Reads`). -/
  | tmapReplace (w : Win) (a : Src R) (f : MapField) (v : Src R)
  /-- `tensormap.cp_fenceproxy.global.shared::cta.tensormap::generic.release.scope.sync.aligned [dst], [src], 128`
  (S:30249–30290): copies a map's 128 bytes from `src` in the CTA's shared memory to `dst` in `.global`, in the generic
  proxy, then "Establishes a uni-directional proxy release pattern on the ordering from the copy operation to the
  subsequent access performed in the tensormap proxy on the address dst" (S:30272–30274): the tensormap proxy's release
  of that copy (`Fence.tmapRelease (some dst)`). Every lane reads `src`, as PTX names no lane that copies, so a write
  the warp has not ordered before the instruction races with the copy; the warp writes one copy, by its lowest lane the
  launch holds (`Env.leads`), as it makes one allocation (`Instr.alloc`), and then meets (`meetStep`), all with one
  `dst` and `src` (`ArgOk`).

  Departure from PTX (choice, looser): D-CFP. The meeting orders memory as `bar.warp.sync`'s does (D-BW), so every
  lane's later accesses follow the copy and its release: a lane's acquire of `dst` (`Instr.tmapAcquire`) and its tile
  copies through it read the new map, whichever lane copied. PTX's `.sync` makes a lane wait for the warp
  (S:30283–30285), which orders no memory at the other `.sync.aligned` instructions (`syncEvs`). The release releases
  every write to `dst` before it, as a fence's does, where PTX names the copy (S:30272–30274). PTX: S:30272–30290.
  Basis: PTX's example acquires and copies through the map right after the instruction (S:30314–30318), as CUTLASS's
  grouped GEMM does in an elected lane; on the B300 the warp's lanes each copy a slice (T503), and lane 31's acquire
  and copy through `dst` read the map lane 0 edited in every trial, as compiled (T1582). -/
  | cpFenceProxy (dst src : Src R)
  /-- `fence.proxy.tensormap::generic.acquire.scope [a], 128` (S:26995–27106): the tensormap proxy's acquire fence of
  the map at generic address `a` (`Fence.tmapAcquire`), whose 128 bytes must lie in `.global`, at any alignment
  (S:27068–27073: otherwise undefined). -/
  | tmapAcquire (a : Src R)
  /-- `createpolicy.fractional.level::primary_priority{.level::secondary_priority}.b64 d{, fraction}`
  (S:19336–19460): `d` takes a cache eviction policy, "an opaque 64-bit register" (S:19365–19367): any of the
  launch's policies (`Env.policy`, D-POL at `policy`). The 32-bit
  floating-point `fraction` must lie in (0.0, 1.0] (S:19425–19426); otherwise the instruction has no step
  (undefined). The priorities and the fraction weigh only the cache's evictions, "a performance hint only"
  (S:17929–17930), so nothing else of them is kept. -/
  | createPolicy (d : R) (fraction : Src R)
  /-- The policy an access with `.level::cache_hint` names in its 64-bit `cache_policy` operand `p` (S:17922–17930,
  S:18158–18166, S:18412–18420, S:20925–20930, S:21299–21307, S:21591–21596, S:22481–22486, S:22742–22747,
  S:27522–27531, S:27925–27934): a line the front end puts before the access, under the access's guard
  (`Front.readStmt`). It has no step unless `p` holds a policy of the launch
  (`Env.policy`); the access then runs as it does without the hint.

  Departure from PTX (premise, stricter): D-POL. An access whose `cache_policy` is no policy of the launch has no step
  (undefined). A claim holds at every launch, so at the one whose only policies are `cachePolicies` and at each that has
  more: the hints of a safe program name one of `cachePolicies` or what a `createpolicy` gave, where
  PTX makes every policy "a hint to the cache subsystem" that "does not change the memory consistency behavior of the
  program" (S:17929–17930). PTX: S:17922–17930, S:19365–19367. Basis: T971 (`hardware/index/accesses.md`). An
  all-ones policy made `ld` and `st` with `.L2::cache_hint` and a hinted `cp.async.bulk` trap ("an illegal instruction
  was encountered") on the B300, the A100 and the H200, as did per-thread pseudo-random policies on the B300
  (`litmus/memory/cache-policy-all-ones-ld-st-hint.litmus`, `bad`), while `cachePolicies`' values and two
  `createpolicy` results copied every word exactly on the B300. T971 ran `ld`, `st` and `cp.async.bulk`; the other
  hinted instructions are read alike, PTX giving the operand one wording in each. The production kernels studied pass
  a `mov.b64` constant (`0` in FlashAttention 4's, `EVICT_NORMAL` in CUTLASS's and DeepGEMM's) or their own
  `createpolicy` result to their hinted accesses. -/
  | policy (p : Src R)
  /-- `mma.sync.aligned.m{m}n8k{k}.row.col{.satfinite}.dty.aty.bty.cty ds, as_, bs, cs` (S:34102–34310), with A's and
  B's element types `a` and `b`, C's and D's `acc`, and integer saturation `sat`: the lane meets its warp's instance
  (`Step.syncEvs`), offering its packed `A` and `B` registers `as_ ++ bs`. It reads its `C` registers `cs` and writes
  `D = A·B + C` into `ds` (`mmaSyncOuts`; D15 and D37 at `Model/Numerics.lean`), packed 32 bits a register, or one
  `.f64` element (S:33078–33460, S:32493–32580). A lane whose supplier lane is absent from the launch faults after the meeting, as under D-SH. -/
  | mmaSync (m k : Nat) (a b acc : Numerics.Elt) (sat : Bool) (ds : List R) (as_ bs cs : List (Src R))
  /-- `setmaxnreg.{inc,dec}.sync.aligned.u32 n` (S:46421–46517): a hint on the registers the warp owns
  (S:46435–46436), which no PTX register's value reads. The lane meets its warp (`.sync`, S:46477–46479; it meets no
  other warp, T099), then joins its warpgroup's round at the warpgroup's word (`Env.wg`, `Upd.wg`). "The same
  setmaxnreg instruction must be executed by all warps in a warpgroup", by "all threads in the warpgroup"
  (S:46453–46454, S:46481–46484). So a round is one line, joined once by each thread of the warpgroup the launch
  holds, and a round left open at the end is held (`Val.owed`, `Exec.Leak`; "If a setmaxnreg instruction is not
  executed by all warps in the warpgroup, then the behavior is undefined", S:46456–46457). The warpgroup "must
  synchronize explicitly before executing subsequent setmaxnreg instructions" (S:46454–46456). Coherence follows
  causality (`Exec.CohCause`), so where the warpgroup synchronizes, each round closes before the next opens; where it
  does not, some execution has a thread join an open round at another line or a second time, which is undefined
  (`Upd.eval`). The count `n` is not read (D-SMR, `Front/Table.lean`). -/
  | setmaxnreg
  | exit
  /-- `trap`: aborts the kernel with an interrupt to the host (S:46393–46420), an error. It has no step, so a run that
  reaches it is not safe (`Exec.Failed`), as with a fault. -/
  | trap
  deriving Repr

/-- A line's guard: `@p` (`some (p, true)`), `@!p` (`some (p, false)`), or none. -/
abbrev Guard (R : Type) := Option (R × Bool)

/-- The B300's device architecture, 103, which a launch has by default. It fixes an MMA's arithmetic (D15). -/
def Env.b300 : Nat := 103

/-- **A CTA pair** (S:40984–40990: the two CTAs whose `%cluster_ctarank` differ in the last bit), for what has no
address in a shared window; `mapa` names a peer's shared bytes (`Env.rank`).
* `peer` gives a Tensor Memory cell's place in the peer CTA, at the same lane and column, and
  `none` where the cluster has no peer: a single CTA, or the last rank of an odd size.
* `hand` is the pair's one byte in the even CTA's shared memory, through which a paired allocation hands its base to
  the odd CTA (`Instr.step`'s `.alloc`). ptxas hands it over through a hidden mbarrier there (T294). -/
structure Pair (L : Type) where
  peer : L → Option L
  hand : L

/-- What the launch fixes for one thread. -/
structure Env (R L : Type) where
  /-- The thread's code: each line an instruction and its guard. -/
  code : List (Guard R × Instr R)
  /-- The line the thread starts at. A litmus test's threads share one code, each entering at its own body. -/
  entry : Nat := 0
  /-- The registers the launch initializes (S:46520–46522); by default none (D82). -/
  initial : R → Option Nat := fun _ => none
  /-- The thread's index in its CTA, `x` fastest; its lane is this index modulo 32 (S:1656–1658). -/
  tid : Nat
  /-- Where the CTA's shared window begins (`Src.shared`). -/
  window : Nat := 0
  /-- The byte an address names in a state space, given that PTX guarantees the address aligned to `al`
  (`locate sp al n`). It is `none` where PTX does not (S:5611–5614) or where the address names nothing. A
  `.shared::cluster` address names a byte of the CTA whose shared memory it addresses. -/
  locate : Win → Nat → Nat → Option L
  /-- What `locate` is in `.global`, for each memory that multimem addresses point to (S:6846–6852). `locate` names no
  byte there, any other access being undefined. By default there is none. -/
  multi : List (Nat → Nat → Option L) := []
  /-- The address `mapa` gives for an address and a rank; `none` outside the cluster. -/
  mapa : Nat → Nat → Option Nat := fun _ _ => none
  /-- The threads a CTA barrier counts when no thread count is given: all its CTA's (S:26693–26694), in whole warps,
  32 for each warp that holds one, since an arrival marks its warp's (S:26702–26703; `Prog.Launch`). -/
  ctaSize : Nat
  /-- The threads of the cluster, each a participant of `barrier.cluster` (S:26910–26917; `Prog.Launch`). -/
  cluSize : Nat
  /-- The word of each of the CTA's barriers (S:26685–26686: sixteen per CTA). -/
  bar : BarId → L
  /-- The word of each round of the cluster barrier, from 0. Each thread arrives once per completion, and its arrivals
  and waits alternate (S:26909–26919; D-CW), so its own count of them names the round (`TState.clu`). -/
  round : Nat → L
  /-- The word of the warp's instance, under membermask `m`, of a lane's `n`-th meeting (`TState.meets`, `MeetOk`). The front end's premise:
  one per warp. -/
  meet : (m n : Nat) → L
  /-- The launch's device architecture, which fixes an MMA's arithmetic (D15, `Mma.arith`, `mmaSyncOuts`): by default
  the B300's (`Env.b300`; `Front.LitmusFile.arch`). -/
  arch : Nat := Env.b300
  /-- The tensor map at each generic address (S:22297–22298), as the host made it (S:5520–5526); `none` where the
  launch places none. -/
  tmap : Nat → Option Tmap := fun _ => none
  /-- Whether a generic address is that of a byte of the launch's parameters (S:5658–5661). A prefetch may name it
  (`Instr.prefetchMap`); no access does (D-PWIN). -/
  param : Nat → Bool := fun _ => false
  /-- The map the launch reads in a map's 1024 bits in memory (`Instr.cpBulk`), `none` where it reads none: PTX makes
  the object opaque, created "using CUDA APIs" (S:5520–5526), so its layout is the launch's, as a kernel's claim
  quantifies over launches. -/
  mapOf : Nat → Option Tmap := fun _ => none
  /-- The word of the Tensor Memory allocators that the thread's allocations take from (`Val.tmem`): its CTA's own ("512
  columns … per CTA", S:38618–38619; S:41509–41512: the CTA allocates), or its pair's two, where "one warp from each of
  the peer CTAs must collectively perform the allocation" (S:41551–41553). The front end's premise, as for `meet`: one
  word for the CTA or the pair. Open: on the B300, CTAs co-resident on one SM, which `relinquish_alloc_permit`
  lets start (T140, T254), share its 512 columns (T1412: a 512-column grant waited for a co-resident CTA's free). Here
  each CTA has its own allocator, so a program whose CTAs wait on each other's grants may hang where the model finds
  it clean. `none` in a hand-built launch without one, where the allocator's instructions have no step. -/
  alloc : Option L := none
  /-- The word of the warpgroup's `setmaxnreg` rounds (`Instr.setmaxnreg`; one per warpgroup, `wgThreads`); `none` in
  a hand-built launch without one, where `setmaxnreg` has no step. The front end's premise, as for `meet`: one word per
  warpgroup, and no two warpgroups sharing one, since their threads' bits, modulo `wgThreads`, would collide. -/
  wg : Option L := none
  /-- The threads of the warpgroup that the launch holds, one bit for each, by its index modulo `wgThreads`
  (`Prog.Launch`). -/
  wgLanes : Nat := 0
  /-- Which lane `elect.sync` elects under a membermask: its place among those the mask names (`Env.elected`). PTX names no rule,
  but the "Election of a leader thread happens deterministically", the same every time (S:28688–28689), so it is a choice
  of the launch, as an address is. The machines' rule, the lowest lane not exited (T071, T218), is not assumed. The front
  end's premise, as for `meet`: one choice for the warp. -/
  leader : Nat → Nat
  /-- The numbers that are cache policies, "opaque" to PTX (S:19365–19367): the values `createpolicy` may give and a
  hinted access may name (`Instr.policy`). -/
  policy : Nat → Bool
  /-- The CTA's pair, where the kernel's `tcgen05` instructions are `.cta_group::2`. It is `none` where they are
  `.cta_group::1`, and then no paired form has a step ("All tcgen05 instructions within a kernel must specify the same
  value for the .cta_group qualifier", S:41557–41558). The front end's premise: `peer` is the same cell in the CTA
  whose `%cluster_ctarank` differs in the last bit (S:40984–40990), and `hand` is one word for both CTAs of the pair. -/
  pair : Option (Pair L) := none

/-- The lanes of the thread's warp that the launch holds, one bit per lane (S:1656–1658): the warp's 32 bits of
`wgLanes`, which has one bit per warpgroup thread (`wgThreads`). -/
def Env.lanes {R L : Type} (env : Env R L) : Nat := bits env.wgLanes (32 * (env.tid % wgThreads / 32)) 32

/-- The thread's lane. -/
def Env.lane {R L : Type} (env : Env R L) : Fin 32 := ⟨env.tid % 32, Nat.mod_lt _ (by decide)⟩

/-- The lanes that membermask `m` names in the thread's warp, those the launch holds, from the lowest (S:17324–17330,
S:26852–26854, S:28680–28692; `Instr.mask`): an instance's participants. -/
def Env.mates {R L : Type} (env : Env R L) (m : Nat) : List (Fin 32) :=
  (List.finRange 32).filter fun k => env.lanes.testBit k.val && m.testBit k.val

/-- The number of participants in an instance under membermask `m`. -/
def Env.peers {R L : Type} (env : Env R L) (m : Nat) : Nat := (env.mates m).length

/-- The lane that membermask `m` elects, one "from among a set of threads specified by membermask" (S:28680–28681): the
launch's choice (`Env.leader`), counted from the lowest and round again past the last. -/
def Env.elected {R L : Type} (env : Env R L) (m : Nat) : Option (Fin 32) := (env.mates m)[env.leader m % env.peers m]?

/-- The thread's state: its pc; its registers over the register type `R` (`none`: no value); the warp meetings it has
made; and its cluster barrier arrivals and waits. -/
structure TState (R : Type) where
  pc : Nat := 0
  regs : R → Option Nat := fun _ => none
  /-- The number of warp meetings the thread has made, which numbers its next (`Env.meet`). -/
  meets : Nat := 0
  /-- The thread's cluster barrier arrivals and waits, alternating from an arrival (D-CW), whose count names its round
  (`Env.round`). -/
  clu : Nat := 0

/-- The thread starts at its entry with the launch's initial register values (S:46520–46522). -/
def Env.start {R L : Type} (env : Env R L) : TState R := { pc := env.entry, regs := env.initial }

variable {R L : Type} [DecidableEq R]

/-- An operand's value, `none` where its register has no value. Every operand a line reads is read here: a guard's
predicate (`Guard.eval`), the instruction's operands when the guard holds (`Instr.step`, each arm reading every operand
it names whatever it is told and picks), and a loop body's operands (`runBody`).

Departure from PTX (stricter): D82. Reading a register that has no value faults. PTX: S:2979–2998 and S:4179–4180
(ordinary registers lack initial values), S:46520–46522 (predefined special registers). Basis: a design choice, for
simplicity (`SURFACE.md`, D82). -/
def TState.val (env : Env R L) (s : TState R) : Src R → Option Nat
  | .reg r => s.regs r
  | .imm n => some n
  | .shared n => some (env.window + n)
  | .disp r w k => (s.regs r).map fun v => ofInt w (v + k)

/-- The state with register `d` set to `v`. -/
def TState.set (s : TState R) (d : R) (v : Nat) : TState R :=
  { s with regs := fun r => if r = d then some v else s.regs r }

/-- The state at the next line. -/
def TState.adv (s : TState R) : TState R := { s with pc := s.pc + 1 }

/-- The bytes an access of `k` bytes at address `n` reaches, in significance order (S:6819–6824): the byte each of its
addresses names (`Env.locate`). It is `none` where PTX does not guarantee `n` aligned to `al`, or where an address
names no byte; an access is aligned to its size unless its instruction states otherwise (S:5605–5614). Only the `k`
bytes reached must be named: a `cp.async` that reads `n` of its `k` bytes (S:20881–20892) is aligned to `k` and
reaches `n` bytes. -/
def Env.bytes (env : Env R L) (sp : Win) (al k n : Nat) : Option (List L) := do
  guard (env.locate sp al n).isSome
  (List.range k).mapM fun j => env.locate sp 1 (n + j)

/-- The bytes of an mbarrier object at address `n`: a `.b64`, 8-byte aligned (S:28760–28774). -/
abbrev Env.mbar (env : Env R L) (sp : Win) (n : Nat) : Option (List L) := env.bytes sp 8 8 n

/-- The `%cluster_ctarank` of the CTA whose shared memory holds the `.shared::cluster` address `a`: the rank at which
`mapa` maps `a` to itself (S:20536–20553). Ranks lie below 32, a CTA mask's width (S:45152–45154). -/
def Env.rank (env : Env R L) (a : Nat) : Option Nat := (List.range 32).find? fun r => env.mapa a r == some a

/-- The CTA mask of the thread's cluster: a bit for each rank to which `mapa` maps the CTA's own window, every CTA of
the cluster (S:30362–30365). Ranks lie below 32, as in `Env.rank`. -/
def Env.everyCta (env : Env R L) : Nat :=
  (((List.range 32).filter fun r => (env.mapa env.window r).isSome).map (2 ^ ·)).sum

/-- With `.cta_group::2` (`g`), the member of rank `r`'s pair whose parity is `q`'s; without it, `r` itself. For a
destination of rank `r` and an mbarrier of rank `q`, this is the rank a copy's mbarrier must have, or the rank its
signal reaches (the mbarrier "can be in shared memory of either the same CTA as the shared memory destination dstMem or
in its peer-CTA", S:22391–22392; the signal goes "either to the destination CTA or its peer-CTA based on the
%cluster_ctarank parity of the shared memory where the mbarrier object mbar resides", S:22472–22474). -/
def route (g : Bool) (r q : Nat) : Nat := if g then r - r % 2 + q % 2 else r

/-- **Where work lands**, one destination per unit (`StepOut`): the window in which an operand's address is read, and
the address it gives there. Without a CTA mask, this is the instruction's window `w` at the address itself. With mask
`m`, it is each CTA whose `%cluster_ctarank` is a set bit of `m` (S:21291–21294), at the address's CTA-relative
offset, in that CTA's shared memory (`mapa`: S:21295–21297, S:30362–30365); the address must lie in `w`
(S:30350–30352: otherwise undefined). PTX does not say what a bit for a rank outside the cluster does: here it has no
address (`mapa` gives `none`), so the instruction has no step, as for an address outside `w`. Nor does it say what a
mask that names no CTA does, though it asks for an address in `w` and a range within its bounds whatever the mask
(S:21219–21224, S:45158–45160): such an instruction has no step either (`Instr.step`). -/
def Env.dests (env : Env R L) (w : Win) : Option Nat → List (Win × (Nat → Option Nat))
  | none => [(w, some)]
  | some m => ((List.range (m.log2 + 1)).filter m.testBit).map fun r =>
    (.cluster, fun n => do guard (env.locate w 1 n).isSome; env.mapa n r)

/-- **A bulk copy's bytes** (`Instr.cpBulk`): each destination address with the source address it copies from, or `none`
where a tile load writes a zero (S:4522–4527). A copy of `k` bytes copies byte `j` from `src + j` to `dst + j`; `k` is a
multiple of 16, and both addresses are 16-byte aligned (S:21219–21224). A tile copy moves its map's bytes (`Tmap.rows`),
the map `m` that the global side's address names (`Instr.cpBulk`), over a tensor whose first element PTX guarantees
aligned to `Tmap.align` (`locate`). A store drops what lies out of bounds (S:4520–4527; T1434, T1440) and has no step
across a row's end off 16 bytes (`Tmap.endsWhole`, D-TE) nor through a map with padding, `.b4x16_p64`'s (S:21951–21952);
its coordinates must be non-negative (S:22046–22049); on hardware, stores at x = −8 and at (−8, −2) faulted (T1434).
Several boxes (`.tile::gather4`) are a load's, of one-row boxes (S:4567); on the B300 every byte of 420 rows landed so
and no other way (T1683: unpadded rows, a swizzle relative to the destination and rows in ascending `y` refuted). An
`.im2col` load moves the rows of its column (`Tmap.column`), a channel's bytes zero where its pixel lies outside the
image or the batch or past `C` (S:4752–4756); the filter's base lies within the bounding box (S:4659) and each offset
within its rank's range (S:4665–4677). An `.im2col_no_offs` store writes where such a load would read, with no offsets,
and drops what lies outside; it has no step where the map's bounding box leaves the image, which it "must stay within"
(S:22054–22059), a lower corner below 0 or an upper one above 0, and the B300 faulted there, the column inside the image
too, where loads through the same corners did not (T1683). On the B300 every byte of 22 load columns and 9 store columns
landed so, and nine other walks were refuted (T1683). PTX's own three examples of the mode (S:4679–4744) have no step:
their first coordinate, channel 7, puts the pixel off 16 bytes (S:4488–4489) at every element size of at most 8 bytes,
and in the second and third the filter's base lies outside the bounding box along `W`. A map has one mode
(S:23141–23142), tiled or im2col (S:4468–4478): a tile or `.tile::gather4` copy through an im2col map, or an im2col copy
through a tiled one, has no step.

Departure from PTX (choice, stricter): D-TF. A tile copy has no step where the B300 faults and PTX names no fault:
where PTX does not guarantee its shared side 128-byte aligned (`locate`: the variable's declared alignment and the
offset, whatever address the layout gives it), and where its map has 64-byte atoms (`Tmap.Ok`). Nor does a store whose
tensor's first element names no byte, since the tensor is located alike for both directions, although the B300
completed such a store when it touched no byte (T1434). PTX: S:4488–4489 (the box 16-byte aligned), S:5474–5517 (the
swizzle's base offset from the shared address over 128), S:5414–5473 (the 64-byte atom, Table 14). Basis: hardware. On
the B300, tile loads from shared sides aligned to 16, 32 or 64 bytes faulted at every swizzle, none included (T533,
T535); stores are taken to fault alike, untested: T541 and T543 stored only from 128-byte aligned sides. A map with a
128-byte swizzle and 64-byte atoms faulted (T172: one u16 shape, the map built on the device by `tensormap.replace`, a
host-built map untried), which is taken for every map of 64-byte atoms. No map recorded from the production kernels
studied has 64-byte atoms. -/
def Env.copies (env : Env R L) (s : TState R) (dw sw : Win) (dst src : Nat) (m : Option Tmap) :
    Span R → Option (List (Option Nat × Nat))
  | .bytes k => do
    let k := (← s.val env k) % 2 ^ 32
    guard (k % 16 = 0 ∧ (env.locate sw 16 src).isSome ∧ (env.locate dw 16 dst).isSome)
    pure ((List.range k).map fun j => (some (src + j), dst + j))
  | .tile bs => do
    let bs ← bs.mapM (·.mapM fun c => (s.val env c).map (toInt 32))
    let m ← m
    guard ((env.locate (.sp .global) m.align m.base).isSome ∧ m.im2col = none ∧
      (bs.length = 1 ∨ sw = .sp .global ∧ m.axes.tail.all (·.box = 1)))
    if sw = .sp .global then
      guard (env.locate dw 128 dst).isSome
      m.rows bs dst
    else
      guard ((env.locate sw 128 src).isSome ∧ m.pad = 0 ∧ ∀ cs ∈ bs, m.endsWhole (cs.headD 0) ∧ ∀ c ∈ cs, 0 ≤ c)
      pure ((← m.rows bs src).filterMap fun (g, a) => g.map (some a, ·))
  | .im2col cs os => do
    let cs ← cs.mapM fun c => (s.val env c).map (toInt 32)
    let os ← os.mapM fun o => (s.val env o).map (· % 2 ^ 16)
    let m ← m
    let i ← m.im2col
    guard ((env.locate (.sp .global) m.align m.base).isSome ∧ i.Ok m ∧ cs.length = m.axes.length ∧
      ((cs.drop 1).zip (i.spatial m)).all (fun (x, a, lo, hi) => lo ≤ x ∧ x ≤ (a.size : Int) - 1 + hi) ∧
      os.all (· < 2 ^ [16, 8, 5].getD (m.axes.length - 3) 0))
    let ps := m.column i cs (os.map Int.ofNat)
    if sw = .sp .global then
      guard (env.locate dw 128 dst).isSome
      m.rows ps dst
    else
      guard ((env.locate sw 128 src).isSome ∧ os = [] ∧ (i.spatial m).all (fun (_, lo, hi) => 0 ≤ lo ∧ hi ≤ 0) ∧
        m.pad = 0 ∧ m.endsWhole (cs.headD 0) ∧ ∀ c ∈ cs, 0 ≤ c)
      pure ((← m.rows ps src).filterMap fun (g, a) => g.map (some a, ·))

/-- The footprints of an access of `m` elements of `k` bytes at address `n`: element `i` covers the `k` bytes from
`n + i·k` (S:6857–6860), and the access is aligned to its whole size `m·k` (S:5605–5614). -/
def Env.elems (env : Env R L) (sp : Win) (k m n : Nat) : Option (List (List L)) := do
  guard (env.locate sp (k * m) n).isSome
  (List.range m).mapM fun i => (List.range k).mapM fun j => env.locate sp 1 (n + i * k + j)

/-- Whether a guard holds: the absent guard always does; `@p` holds where the predicate's value is nonzero, and `@!p`
where it is zero. `none` where the predicate was never written (D82). -/
def Guard.eval (env : Env R L) (s : TState R) : Guard R → Option Bool
  | none => some true
  | some (p, pos) => (s.val env (.reg p)).map fun v => (v != 0) == pos

/-- A loop body run from `s`, `val` its operands' values: each line takes its result on its sources. The run is `none`
where a source was never written (D82), an arity is wrong, or a result is one the model leaves open (`AluOp.unspec`:
PTX's own open values, and the model's D-FL choices). -/
def runBody (val : TState R → Src R → Option Nat) : TState R → LoopBody R → Option (TState R)
  | s, [] => some s
  | s, (o, d, srcs) :: b => do
    let xs ← srcs.mapM (val s)
    guard (srcs.length = o.arity ∧ (o.unspec xs).isNone)
    runBody val (s.set d (o.apply xs)) b

/-- One iteration of a recognized loop whose polled read put `x` in `d`: the registers after its body. -/
def iter (env : Env R L) (s : TState R) (d : R) (body : LoopBody R) (x : Nat) : Option (TState R) :=
  runBody (TState.val env) (s.set d x) body

/-- A loop body that names no launch and no register from before the loop, for its wait's condition (`Cond.loop`). The
registers the loop has written, `ws`, are named by their places in it, the polled value's first, and every other operand
is its value at the loop's start `s`. -/
def closeBody (env : Env R L) (s : TState R) : List R → LoopBody R → Option (LoopBody Nat)
  | _, [] => some []
  | ws, (o, d, srcs) :: b => do
    let xs ← srcs.mapM fun x => match x.reg?.filter ws.contains, x with
      | none, _ => .imm <$> s.val env x
      | some r, .reg _ => some (.reg (ws.idxOf r))
      | _, _ => none
    pure ((o, (ws ++ [d]).idxOf d, xs) :: (← closeBody env s (ws ++ [d]) b))

/-- A closed body's operand: a number, or the value of a register it has written. -/
def closedVal (s : TState Nat) : Src Nat → Option Nat
  | .reg r => s.regs r
  | .imm n => some n
  | _ => none

/-- The branch back, `@p bra` (`pos`) or `@!p bra`, reads `p` and is not taken, so the loop exits. The front end's
premise (`Front.loopAt`): the poll or the lines after it write `p`. A `p` never written never takes this branch out of
the loop. -/
def Exits (env : Env R L) (p : R) (pos : Bool) (s : TState R) : Bool := Guard.eval env s (some (p, pos)) == some false

/-- The full membermask, a barrier's or an `.aligned` instruction's (`Instr.mask`). -/
def full : Nat := 2 ^ 32 - 1

/-- A meeting's check: the instance holds one line, the executing lane's. So a lane's `n`-th meeting meets its mates'
`n`-th only at the same instruction, on the premise that a warp's lanes run one code (`Env.code`; the front end lays
out one code for every thread, `Front.codeOf`), and under the same membermask, which names the instance (`Env.meet`).

Departure from PTX (stricter): D-WARP. The lanes a membermask names meet only at their `n`-th warp meeting, counted over
every mask, and at one line. Where the instance holds another line, the meeting faults (undefined, after the meeting);
lanes whose counts differ, as after unequally many meetings within two parts of the warp, wait for each other and hang.
PTX lets non-aligned instructions meet across lines: a warp collective waits for the membermask's non-exited threads to
execute it "with the same qualifiers and same membermask" (S:17324–17326, S:28382–28384, S:28559–28561), and a
non-aligned barrier may be executed in divergent code (S:26734–26737 asks for one instruction only of `.aligned` ones).
The machines complete such a meeting across two lines (T101, T111). PTX calls `.aligned` lanes at two lines undefined
(S:26734–26737, S:26939–26942, S:34857–34860, S:41563–41566). `bar.warp.sync` takes the full mask only (`Instr.step`),
where PTX defines a partial one (S:26855–26859): D-BW's records used no other. A barrier's warp meeting is counted with
the rest, so lanes of one warp at two lines of a non-aligned barrier fault, as do lanes at one line that name two barriers (`ArgOk`). Different warps
still meet at a CTA barrier from different instructions, at its word (`Step.barEvs`, S:26739–26746), and at a cluster
barrier's round. PTX: S:17324–17330, S:26734–26746, S:28382–28387, S:28685–28686. Basis: a design choice, for
simplicity (`SURFACE.md`, D-WARP).
Tests: `litmus/collectives/cta-branched-aligned-bar-sync-two-sites`,
`litmus/collectives/shfl-group-then-whole-warp-sync-hangs` (the counts).

Departure from PTX (looser): D-APART. At an `.aligned` CTA barrier, `bar.sync` among them, only the lanes of a warp are
compared: a whole warp may come to it at another line, or skip it by a guard or a branch where the count leaves it out.
PTX asks one instruction, and one value of its condition, of all threads of the CTA. PTX: S:26734–26737. Basis: PTX's
own thread count, a barrier for some of the warps (S:26693–26696), which NVIDIA's kernels use so, each warp's role a
branch of its own; and on the B300 whole warps at two lines always met (T1506). Tests:
`litmus/collectives/aligned-bar-sync-two-warps-two-sites-undefined`, `aligned-bar-sync-whole-warp-skips-undefined`.

Departure from PTX (looser): D-PASS. Lanes of a warp that meet at one `.aligned` line on different passes of a loop, or
round a guard or branch that they evaluate unalike, meet as if on one pass, where PTX leaves this undefined. A lane that
skips the line arrives nowhere, so its mates hang unless it comes to the line later at the same count. PTX:
S:26734–26737, S:26939–26942, S:41563–41566. Basis: simplicity; a count of passes by line refuses good compiled code
(`SURFACE.md`, D-PASS). Witness: `Tests/Ends.lean`'s `aligned_skewed_open`. -/
def MeetOk (s : TState R) (i : Offers) : Bool := i.all (·.site == s.pc)

/-- An instance's operand check: each lane offers the same operand `x`.

At a `tcgen05` instance, the instruction is `.aligned`: all threads in the warp execute the same instruction
(S:41563–41566, S:41893–41898), which the instance's one line ensures (`MeetOk`). It is undefined "if all the threads
in the warp do not use the same values of nCols" (S:41568–41569), or "of taddr" (S:41900, S:42090). The further clause
"or if any thread in the warp has exited" (S:41568–41569, S:41900–41901) needs no check: an exited lane never arrives,
so its mates hang there (D-EX, `Step.syncEvs`), a bad verdict where PTX's is undefined.

At a CTA barrier, the operand is the barrier. The instruction "marks warps' arrival at barrier" (S:26702–26703), one
arrival for the warp at one barrier, so lanes of a warp that name two barriers (an id in a register) give it no
meaning and fault (undefined). This is a reading of that text, which states no rule on the id's uniformity; D-WARP's
warp meeting carries it. -/
def ArgOk (x : Nat) (i : Offers) : Bool := i.all (·.arg == x)

/-- The CTA barrier that a name operand's value names, one of the 16 ("with value 0 through 15", S:26691–26693). It is
`none` outside that range, where the instruction is undefined (no step), and where the operand was never written
(`TState.val`). -/
def TState.barId (env : Env R L) (s : TState R) (b : Src R) : Option BarId := do
  let n := (← s.val env b) % 2 ^ 32
  if h : n < 16 then some ⟨n, h⟩ else none

/-- The threads a CTA barrier's phase counts, given the count operand's value `n` (S:26693–26696): `n` itself where it
is a nonzero multiple of the warp size, and for a form that waits (`wait`: `.sync`, `.red`) with `n` 0, the omitted
count, all the CTA's threads (`ctaSize`). It is `none` otherwise, where the instruction is undefined: an `.arrive` needs
a nonzero count, and a count that is not a multiple of 32 faulted on the A100 and the H200 (T433). A count of 0, to
which PTX gives no meaning, is read as the omitted count, as the machines read it (T894: a run-time 0 on `barrier.sync`
and `barrier.red` acted as the omitted count),
and the front end decodes an omitted count as 0. A phase's arrivals share the value itself; an omitted count is a count
of its own (`BarState.arrive`). -/
def Env.barCount (env : Env R L) (n : Nat) (wait : Bool) : Option Nat :=
  if n = 0 then (if wait then some env.ctaSize else none) else if n % 32 = 0 then some n else none

/-- The membermask of a warp-synchronous instruction: its operand where it names one, a 32-bit integer read at the step
(S:17328–17329, S:26855–26857, S:28386–28387, S:28685–28686), and the full mask for a barrier or an `.aligned`
instruction, in which the whole warp takes part (S:26702–26703, S:26913–26914, S:34309–34310, S:41560–41561,
S:46477–46479). It is `none` for an instruction that meets nothing. A rendezvous step reads it (`Step.meetStep`: no
step of a lane it does not name, S:17351, S:28419), and so does the checker's bound on a thread's meetings. -/
def Instr.mask : Instr R → Option (Src R)
  | .barWarp m | .shfl _ _ _ _ _ _ m | .vote _ _ _ _ m | .elect _ _ m | .redux _ _ _ _ m => some m
  | .bar .. | .cluArrive _ | .cluWait | .alloc .. | .dealloc .. | .relinquish | .tcLd .. | .tcSt .. | .tcWait _
  | .ldmatrix .. | .stmatrix .. | .mmaSync .. | .setmaxnreg | .cpFenceProxy .. => some (.imm full)
  | _ => none

/-- The registers an instruction writes: its destinations, and those of a loop's body. A step that completes gives
each a number and changes no other (`Step.step`); `Fails` says what they may hold past a line that fails. -/
def Instr.dsts : Instr R → List R
  | .ld _ _ _ ds _ | .ldNc _ ds _ | .unpack _ ds _ | .tcLd _ _ ds .. | .ldmatrix _ ds _ | .mmaSync _ _ _ _ _ _ ds .. => ds
  | .alu _ d _ | .approx _ _ d _ | .clcQuery d .. | .atom _ _ _ _ d .. | .arrive _ _ d .. | .test _ d ..
  | .vote _ d .. | .redux _ _ d .. | .activemask d | .mapa d .. | .createPolicy d _ | .bar _ _ (.red _ d _ _)
  | .multimem _ _ _ (.ldReduce _ _ d) => [d]
  | .waitLoop _ _ d _ _ _ body _ _ _ | .spin _ _ _ d _ body _ _ | .casSpin _ _ _ d _ _ body _ _ => d :: body.map (·.2.1)
  | .shfl _ d p .. | .elect d p _ => [d, p]
  | _ => []

/-- Whether the thread is the lowest of its warp's 32 lanes (S:1659) that the launch holds (`Env.lanes`). At a CTA
barrier that lane adds the weight of the lanes the launch does not hold (`weight`), and it performs the warp's allocator
instructions (`Step.tcStep`). PTX gives those instructions to the warp, naming no lane (S:41560–41569; D-LEAD, at
`Step.tcStep`). -/
def Env.leads (env : Env R L) : Bool :=
  decide ((List.finRange 32).find? (fun k => env.lanes.testBit k.val) = some env.lane)

/-- The weight of a CTA barrier arrival. The warp arrives once for its 32 threads ("marks warps' arrival",
S:26702–26703; on hardware each arrival of a warp counted 32, T895). Each lane the launch holds adds one, synchronizing
for its own accesses (S:7273–7274, S:26712–26716), and the lowest (`Env.leads`) also adds the lanes the launch does not
hold, so a warp counts 32 only once every lane it holds has arrived. Open corner (`SURFACE.md`): the lanes arrive one
by one, so where more warp arrivals are in flight than a phase counts, one warp arrival's lanes may join two phases.
This happens when a warp arrives again before the reset, which PTX warns against (S:26746–26749), or when more warps
arrive than the count, as two warps at `bar.sync 0, 32`. The model then admits an outcome that T895's one credit per
arrival forbids (`Tests/Ends.lean`'s `straddle_open`); every machine run keeps a warp's lanes consecutive.
Tests: `litmus/collectives/bar-arrive-twice-counts-sync-96`, `litmus/collectives/warp-credit-cannot-straddle-reset`. -/
def weight (env : Env R L) : Nat := if env.leads then 33 - env.peers full else 1

/-- `shfl.sync`'s source lane for lane `lane` on operands `b` and `c`, and whether it is in range (the result `p`).
Out of range, the source is the lane's own (S:17361–17390). The caller supplies `Env.lane`, below 32.
So a successful `.up` stays below 32 too. The other modes compare against the five-bit `maxL`. -/
def shflSrc (md : ShflMode) (lane b c : Nat) : Nat × Bool :=
  let bv := b % 32
  let seg := (c / 256) % 32
  let select (x : Nat) := (lane &&& seg) ||| (x &&& (31 - seg))
  let maxL := select (c % 32)
  let test (j : Nat) := (j, decide (j ≤ maxL))
  let (j, ok) := match md with
    | .up => (lane - bv, decide (maxL + bv ≤ lane))
    | .down => test (lane + bv)
    | .bfly => test (lane ^^^ bv)
    | .idx => test (select bv)
  if ok then (j, true) else (lane, false)

/-- `vote.sync`'s answer over the instance's predicates (S:28388–28419), which include every participant's
(`Env.peers`). The ballot has the bit of each present lane whose predicate is true; a lane the launch does not hold
contributes 0, as one outside the mask does (S:28416–28417). -/
def voteOf (md : VoteMode) (i : Offers) : Nat := match md with
  | .all => if i.all (·.arg != 0) then 1 else 0
  | .any => if i.all (·.arg == 0) then 0 else 1
  | .uni => if i.all (·.arg != 0) || i.all (·.arg == 0) then 1 else 0
  | .ballot => ((List.finRange 32).filter fun k => (i k).any (·.arg != 0)).foldl (fun a k => a + 2 ^ k.val) 0

/-- `redux.sync`'s result: `o`'s computation (`.add` truncated to 32 bits, S:28573) over the values the instance's
lanes offer (S:28566–28568), in lane order, from `o`'s identity `e`. The order does not matter, since `redux.sync`'s
operations are each associative and commutative (`Instr.redux`). Each offer passes through `o`, a lone one too, so an
`.f32` reduction whose every input is a NaN gives the canonical NaN (S:28583–28584; `AluOp.apply`). An instance to which
no lane offers gives `e`, which no run reads: the instance a run meets holds the executing lane's offer (`Prog.Met`). -/
def reduxOf (o : AluOp) (e : Nat) (i : Offers) : Nat :=
  ((List.finRange 32).filterMap fun k => (i k).map (·.arg)).foldl (fun a y => o.apply [a, y]) e

/-- The thread has exited: there is no instruction at its pc. -/
def Exited (env : Env R L) (s : TState R) : Prop := env.code[s.pc]? = none

end Lachesis
