import Model.Event
import Front.Module

/-!
# The decoded program: threads, addresses and the launch

This module defines what the thread step (`Step.lean`) runs on, as the front end reads a kernel or a litmus file into it
(`Prog.lean`): each thread's code with its launch (`Env`), and the program's bytes with their initial contents. A
thread's launch fixes its index in its CTA (`x` fastest), the location each address reaches, and the words of its CTA's
barriers (`Env.bar`, one per id) and of its warp's meetings. The thread numbers its meetings (`TState.meets`) and its
cluster barrier's rounds (`TState.clu`) itself, at run time.

* **Registers** are numbered over the program in order of first appearance, one namespace for every kind (`regOf`); a
  sink `_` destination is a fresh register of its own (`freshReg`). The launched special registers the code uses come
  first, in order of use. The launch gives each thread their values at entry (S:46520–46522, S:46601–46607; `sregOf`,
  `threadEnv`), so a line two threads reach reads each thread's own values.
* **Variables** lie where `Vars.of` places them, under the premise D-LAY: the `.shared` variables an instruction names
  from 0x400, as ptxas lays them out (T1010, T1011), and each parameter, `.local` variable and global in a slot of
  `2^18` bytes. **Open:** an address carried `2^18` or more past a global, parameter or `.local` variable, by register
  arithmetic or a bulk copy's size, names the next variable, where PTX names none; no litmus test or decided program
  shows it.
* **Addresses.** An address names a byte of a variable only for an access whose alignment the variable's declared
  alignment and the offset guarantee (S:4262–4270, S:5605–5614; `Vars.locate`). A shared variable's byte is the thread's
  CTA's, and a `.local` one's the executing thread's. A variable operand is its address (`varAt`), and a register
  address `[r+k]` is the sum at the register's width, `k` a signed 32-bit displacement (S:5588–5595; `Src.disp`,
  `memOf`). A shared address is not truncated to 32 bits (S:5616–5618, S:5626–5627).
* **Generic addresses** (`Vars.locateIn`, D-LAY). The cluster's shared window and the `.local` window name their bytes,
  the executing thread's in `.local` (S:2840–2842, S:3066–3069, S:5653–5661; T966, T982); the `.param` window names no
  parameter byte (D-PWIN). Any other generic address is global (S:5655–5657).
* **A `try_cancel` response's fields** (`clcAnswer`).
-/

namespace Lachesis.Front

/-! ## Locations, threads, programs -/

/-- A thread's registers, numbered from 0 with no bound: "The number of registers is limited, and will vary from
platform to platform. When the limit is exceeded, register variables will be spilled to memory, causing changes in
performance" (S:2981–2983), so a limit changes no meaning. -/
abbrev Reg := Nat

/-- The program's locations. -/
inductive Loc
  /-- Byte `b` of variable `var`: a `.local` variable's instance in thread `(cta, tid)` (`some (cta, some tid)`),
  a `.shared` one's in CTA `cta` (`some (cta, none)`), a `.global` or `.param` one's `none` (Table 7, S:2905–2924). -/
  | byte (var : String) (place : Option (Nat × Option Nat)) (b : Nat)
  /-- The word of the CTA's barrier `b`. -/
  | bar (cta : Nat) (b : Fin 16)
  /-- Round `m` (from 0) of cluster `clu`'s barrier. -/
  | cround (clu : Nat) (m : Nat)
  /-- The warp's instance, under membermask `mask`, of a lane's `n`-th meeting (from 0, `Env.meet`). -/
  | meet (cta warp mask n : Nat)
  /-- The Tensor Memory allocators of the CTA (`n` 1), or of the pair whose even CTA it is (`n` 2; `Env.alloc`). -/
  | alloc (cta n : Nat)
  /-- The word of the CTA's warpgroup `g`'s `setmaxnreg` rounds (`Env.wg`). -/
  | wg (cta g : Nat)
  /-- The CTA's Tensor Memory cell of lane `lane` and column `col` (32 bits, S:38617–38641). -/
  | cell (cta lane col : Nat)
  /-- The word in the even CTA `cta`'s shared memory through which its pair's paired allocations hand their base over
  (`Pair.hand`). -/
  | hand (cta : Nat)
  /-- Byte `b` of global allocation `k` in the host's launch premise (`KLaunch.allocLoc`), or, past the allocations, of a
  memory's range of multimem addresses (`Launched.multi`); in a litmus file, of the `k`th `alias` line's variable. -/
  | heap (k b : Nat)
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- Coordinates of `i` in the front end's x-fastest order (`linearIndex`), the CTA's thread order in S:36520–36525. -/
def pos (e : Nat × Nat × Nat) (i : Nat) : Nat × Nat × Nat :=
  (i % e.1, i / e.1 % e.2.1, i / (e.1 * e.2.1))

/-- The front end's x-fastest index of coordinates in an extent (`pos`, S:36520–36525 for CTA thread order). -/
@[simp] def linearIndex (e : Nat × Nat × Nat) (p : Nat × Nat × Nat) : Nat :=
  p.1 + e.1 * (p.2.1 + e.2.1 * p.2.2)

/-- **A launch's clusters**: blocks of `shape` CTAs in `x`, `y` and `z` tiling a grid of `grid` CTAs ("each grid of
clusters has a 1D, 2D, or 3D shape", S:1690–1698; `PTX.Launchable` asks the tiling). A CTA is numbered by
its place in the grid, `x` fastest (`pos`). Its cluster is the block holding it: the block's coordinates are the
quotients of the CTA's own by the shape (`id`, `%clusterid`), and the CTA's coordinates in the block are the remainders
(`place`, `%cluster_ctaid`, S:47137–47146). Its rank is the index of those coordinates, `x` fastest (`rank`,
`%cluster_ctarank`). PTX gives no formula for the rank (S:47207–47218); the machines give `x + y·nx + z·nx·ny` in 14
shapes, 2-D and 3-D ones included (T941), and rank 2 to CTA (0, 1) of a 2×2 cluster (T397). The inverse, the CTA of each
rank in a CTA's cluster (`cta`), is read by `mapa`'s ranks, the `.shared::cluster` window and the pair. A cluster is
named by its first CTA (`clu`). Clusters along `x` have the shape `(n, 1, 1)`. -/
structure Clusters where
  grid : Nat × Nat × Nat
  shape : Nat × Nat × Nat

/-- CTA `c`'s cluster's coordinates in the grid of clusters (`%clusterid`, S:47055–47065): the CTA's coordinates divided
by the shape's. -/
def Clusters.id (K : Clusters) (c : Nat) : Nat × Nat × Nat :=
  let (x, y, z) := pos K.grid c
  (x / K.shape.1, y / K.shape.2.1, z / K.shape.2.2)

/-- CTA `c`'s coordinates in its cluster (`%cluster_ctaid`, S:47137–47146): the remainders of its coordinates by the
shape's. -/
def Clusters.place (K : Clusters) (c : Nat) : Nat × Nat × Nat :=
  let (x, y, z) := pos K.grid c
  (x % K.shape.1, y % K.shape.2.1, z % K.shape.2.2)

/-- CTA `c`'s rank in its cluster (`%cluster_ctarank`): its coordinates there, `x` fastest (T941). -/
def Clusters.rank (K : Clusters) (c : Nat) : Nat := linearIndex K.shape (K.place c)

/-- The CTA of rank `r` in CTA `c`'s cluster, `rank`'s inverse for `r` below the cluster's size: the block's corner,
its coordinates (`id`) times the shape, plus `r`'s coordinates in the shape. -/
def Clusters.cta (K : Clusters) (c r : Nat) : Nat :=
  let (i, j, k) := K.id c
  let (a, b, d) := pos K.shape r
  linearIndex K.grid (i * K.shape.1 + a, j * K.shape.2.1 + b, k * K.shape.2.2 + d)

/-- CTA `c`'s cluster, named by its first CTA, of rank 0, as a `try_cancel` response names the cluster it cancels
(S:30342–30343, `clcAnswer`). It is `KLaunch.prog`'s `clu`. -/
def Clusters.clu (K : Clusters) (c : Nat) : Nat := K.cta c 0

/-- The CTA paired with CTA `c` (ranks differing in the last bit, S:41076–41077), none past the cluster. In a 2×2
cluster the pairs are its rows: ranks 0 and 1, CTAs `(0, 0)` and `(1, 0)`; ranks 2 and 3, `(0, 1)` and `(1, 1)`. -/
def peerCta (K : Clusters) (c : Nat) : Option Nat :=
  if K.rank c ^^^ 1 < PTX.vol K.shape then some (K.cta c (K.rank c ^^^ 1)) else none

/-- The even CTA of CTA `c`'s pair (S:41076–41077), which names the pair's allocators and holds its hand-over byte. -/
def evenCta (K : Clusters) (c : Nat) : Nat := K.cta c (K.rank c - K.rank c % 2)

/-- CTA `c`'s pair (`Env.pair`, S:41076–41095: the CTAs whose ranks differ in the last bit): a cell's place in the peer
CTA (`peerCta`), and the even CTA's hand-over byte. -/
def pairOf (K : Clusters) (c : Nat) : Pair Loc :=
  { peer := fun | .cell c l k => (peerCta K c).map (.cell · l k) | _ => none,
    hand := .hand (evenCta K c) }

/-- A location's home CTA, the CTA of its initial value (`Prog.home`): for a CTA's own location, that CTA (for a
`.local` byte, its thread's CTA); for a cluster barrier's round, its cluster's name (`Clusters.clu`); and for a global,
parameter or host-allocation byte, CTA 0. The last is a choice: no CTA holds such a byte, and `Race` judges no initial
value. -/
def Loc.home : Loc → Nat
  | .byte _ (some (c, _)) _ | .bar c _ | .meet c .. | .alloc c _ | .wg c _ | .cell c .. | .hand c | .cround c _ => c
  | .byte _ none _ | .heap .. => 0

/-- A location's initial value (S:6873–6876):
* a global or parameter byte, `byte`: its variable's initializer (`Var.initByte`), or what a launch gives it, for a
  parameter its argument;
* a shared or `.local` byte, leftover contents (S:2915, S:4177–4179);
* a host byte, its allocation's contents (`KLaunch.init`);
* a Tensor Memory cell, unheld, since no allocation holds it (`Val.unheld`, S:38652–38656);
* a cluster barrier's round or a warp instance's word, no arrivals; a CTA barrier's word, its first phase with no
  arrival;
* an allocator, holding no allocation (`TmemState.init`); a warpgroup's `setmaxnreg` word, no round open; a pair's
  hand-over word, empty (0). -/
def Loc.init (byte : String → Nat → Val) (heap : Nat → Nat → Val) : Loc → Val
  | .byte v none b => byte v b
  | .byte _ (some _) _ => .leftover
  | .heap k b => heap k b
  | .cell .. => .unheld
  | .cround .. | .meet .. => .arrived 0
  | .bar .. => .bar ⟨[], 0, (0, none), 0⟩
  | .alloc _ n => .tmem (List.replicate n TmemState.init)
  | .wg .. => .wg 0 0
  | .hand _ => .num 0

/-! ## Variables and addresses -/

/-- A declared variable of the `.global`, `.shared`, `.param` or `.local` state space. -/
structure Var where
  name : String
  space : Space
  /-- Its address, a shared variable's in each CTA's window, a parameter's in the `.param` space, a `.local` one's in
  each thread's `.local` space (`Vars.of`). -/
  base : Nat
  size : Nat
  align : Nat
  /-- Its initializer's bytes (globals, S:4179–4181, S:6815), in order from its first. -/
  init : List (Fin 256) := []
  deriving Repr, Inhabited

/-- Its byte `b`'s initial value, 0 where its initializer gives none (S:4179–4181). -/
def Var.initByte (v : Var) (b : Nat) : Fin 256 := v.init.getD b 0

/-- The program's variables. -/
structure Vars where
  vars : List Var

/-- Where the CTA's `.shared` variables begin in its window: after the 1 KiB the B300 and H200 reserve (T1010, T1011).
PTX places no variable; it fixes only alignment (S:4262–4270). Part of the premise D-LAY (`Vars.of`). -/
def sharedBase : Nat := 0x400

/-- How far past a variable's start an address may lie (`varAt`): the size of a global's, parameter's or `.local`
variable's slot, the next variable of its space starting that far on (`Vars.of`), and the extent of the shared bytes the
layout may place, which a matrix descriptor's start address reaches (`(x & 0x3FFFF) >> 4`, S:39967). Part of the premise
D-LAY (`Vars.of`). -/
def slotSize : Nat := 2 ^ 18

/-- The size of the `.param` and `.local` spaces as the layout places them, `2^6` slots, and so of their generic windows
(`genericWindow`). `Vars.of` does not cover parameters and `.local` variables past it. Part of the premise D-LAY
(`Vars.of`). -/
def slotSpace : Nat := 2 ^ 24

/-- The state spaces a variable is declared in; a `.const` one is laid out nowhere (`decodeKernelText`). -/
def declSpaces : List (String × Space) := [("global", .global), ("shared", .shared), ("local", .local), ("param", .param)]

/-- The variable a declaration `d` gives name `i`, placed after `vs`, those before it: a `.shared` one, whose first lies at
`sharedBase`, at the next multiple of its alignment and of its type's natural alignment, a declared alignment below the
natural one being raised (S:4262–4270), and the `.extern` array at a multiple of 16 at least (at 0x410 after 12 bytes for
`.align 1` to `.align 16`, at 0x420 for `.align 32`); any other in the next slot of `2^18` bytes (`slotSize`), globals from
`2^32`, parameters and `.local` variables together from `2^18`, so apart from each other and below the next CTA's shared
window (an address used in another space is undefined, S:5624–5627).

An array of an omitted extent has its initializer's length (S:4147–4149), none without one. Refused: an initializer
outside `.global` (S:4160), one longer than the variable (S:4160–4167; the rest take the default), and a flat list for a
multi-dimensional or vector array, whose list PTX nests (S:4161–4164). Open: a braced list for a scalar is laid out,
though ptxas 13.3 rejects it. Not covered: a variable whose slot would leave no gap after it, or aligned beyond its slot
or `sharedBase`; parameters and `.local` variables past `2^24`; shared bytes past `2^18`, which a matrix descriptor's
start address does not reach (`(x & 0x3FFFF) >> 4`, S:39967) and which exceed a CTA's shared memory (228 KiB on B300). -/
def Vars.place (vs : List Var) (d : Decl) (i : Item) : Except String Var := do
  let some space := declSpaces.lookup d.space | throw s!"refused: a .{d.space} variable"
  if d.ty matches .pred | .f _ 2 then throw s!"refused: {i.name}, a .pred or packed variable (S:4101)"
  if vs.any (·.name == i.id) then throw s!"{i.id}: two variables of one name in the layout"
  let w := d.ty.width / 8
  let align := d.alignment
  let unit := (align.lcm (w * d.vec)).lcm (if d.linkage == some "extern" then 16 else 1)
  if unit.nextPowerOfTwo != unit then throw s!"alignment {align} is not a power of two (S:4262)"
  if i.init.isSome && (space != .global || i.dims.length > 1 || i.dims.length == 1 && d.vec != 1) then
    throw s!"{i.name}: an initializer outside .global (S:4160), or a flat one of a multi-dimensional or vector array (S:4162–4163)"
  let init := i.init.getD []
  let n := if i.dims == [none] then init.length else (i.dims.map (·.getD 0)).prod
  if init.length > n * d.vec then throw s!"{init.length} initializer values for {n * d.vec} elements (S:4160–4167)"
  let size := n * (w * d.vec)
  let last := fun (p : Space → Bool) => (vs.filter (p ·.space)).getLast?
  let base := match space with
    | .shared => ((last (· == .shared)).elim sharedBase (fun v => v.base + v.size) + unit - 1) / unit * unit
    | .global => (last (· == .global)).elim (2 ^ 32) (·.base + slotSize)
    | _ => (last fun s => s == .param || s == .local).elim slotSize (·.base + slotSize)
  let past := match space with
    | .shared => base + size > slotSize || align > sharedBase
    | .global => size ≥ slotSize || align > slotSize
    | _ => size ≥ slotSize || align > slotSize || base + slotSize > slotSpace
  if past then
    throw s!"not covered: {i.name}, too large, too strongly aligned or past its space's bytes (D-LAY)"
  -- little-endian (S:2578–2589, D-LE)
  pure { name := i.id, space, base, size, align, init := init.flatMap fun v => (List.range w).map fun b =>
    ⟨bits (ofInt (8 * w) v) (8 * b) 8, Nat.mod_lt _ (by decide)⟩ }

/-- Each declared variable at its address (`Vars.place`), a `.shared` one only where an instruction names it (`named`; another is not
checked), in the
order ptxas 12.9 and 13.3 use (compared over a thousand programs with `cuobjdump -sass`; no hardware record): the `.weak`
and `.visible` variables, then the others in the order of `ds` (the readers give the entry's declarations before the
module's), then the `.extern .shared` array, wherever it is declared (T1011). So an access running past a shared variable
names the next one's bytes, as on the machines, or nothing where it runs into the padding before it (`Vars.locate`).
ptxas places an unnamed variable after all of these (with `a`, `u` and `b` declared and `u` unnamed, `b` sits at 0x404),
and the model lays it out nowhere: an access running past the last named variable is undefined, where the machine may
reach the unnamed variable's bytes (a stricter reading). A variable's presence or order can push the layout past the
bytes covered, and the program is then not covered.

Not covered: a named `.extern .shared` declaration other than one array with an omitted extent, whose bytes the launch
gives (`KDecoded.vars`). T1011 records where the machines place one such window, not how two share it: CUDA aliases them
at one base, which naming bytes by variable would split into two locations. And ptxas 13.3 keeps a sized one in
declaration order, "ignoring extern qualifier", where the window goes last (as compiled;
`litmus/admission/sized-extern-shared-array-not-covered`).

Departure from PTX (premise, both): D-LAY. Each variable, and each generic window (`sharedGeneric`), sits at a base PTX
does not fix: an address is aligned beyond its declared alignment; a global's, parameter's or `.local` variable's
address is never 0; no two addresses alias one location (S:6841–6843) but where the host says so (`HostProgram.mapped`:
a litmus file's `alias` line, `Launched.memory`); an access between variables names nothing and has no step
(`Fails`), where PTX lets any thread read and write any address of its shared memory (S:3278–3280); an access
past a shared variable names the next one's bytes; and an address carried `2^18` or more past a global, parameter or
`.local` variable may name the next one of its space. A test of an address's alignment or nullness is therefore decided,
as is a tile's swizzle phase (`Tmap.bytes`), and in one launch an alias never arises. PTX: S:3101–3104, S:3278–3280,
S:4262–4266, S:5624–5627, S:5652–5662, S:6841–6843, S:19492–19493. Basis: the machines' layouts (96 B300 trials; T1010,
T1011), and CUDA's allocators, which never return 0 and map each allocation once. -/
def Vars.of (ds : List Decl) (named : List String) : Except String Vars := do
  let items := fun (p : Option String → Bool) => (ds.filter (p ·.linkage)).flatMap fun d =>
    (d.items.filter fun i => d.space != "shared" || named.contains i.id).map (d, ·)
  let ext := items (· == some "extern")
  if ext.length > 1 || ext.any (·.2.dims != [none]) then
    throw "not covered: .extern .shared declarations other than one unsized array (T1011)"
  let vs ← (items (fun l => l.isSome && l != some "extern") ++ items (·.isNone) ++ ext).foldlM
    (fun vs (d, i) => do pure (vs ++ [← Vars.place vs d i])) []
  pure ⟨vs⟩

/-- A location's state space (`Prog.space`): `.local` for a `.local` byte; `.shared` for a shared byte and for a pair's
hand-over word (the even CTA's); `.param` for a byte of a `.param` variable; `.global` for any other byte; `.tmem` for a
Tensor Memory cell; and a resource (`.res`) for the rest, the words of barriers, warp instances and `setmaxnreg` rounds,
and the allocators. -/
def Vars.spaceOf (V : Vars) : Loc → Space
  | .heap .. => .global
  | .byte _ (some (_, some _)) _ => .local
  | .byte _ (some (_, none)) _ => .shared
  | .byte v none _ => if V.vars.any (fun x => x.name == v && x.space == .param) then .param else .global
  | .cell .. => .tmem
  | .hand _ => .shared
  | _ => .res

/-- The byte that address `n` names for thread `(cta, tid)` in state space `sp`, where PTX guarantees `n` aligned to
`al`: byte `n - b` of the variable of that space whose bytes from its base `b` hold `n`, when the variable's declared or
default alignment (S:4262–4270) and the offset are multiples of `al` (S:5605–5614), whatever address the layout gave it.
An address between variables or past the last names nothing (`Vars.of`). `al` states only the alignment: each of an
access's other bytes is named by its own address (`Env.bytes`), so an access reading fewer bytes than it is aligned to
(a `cp.async` with a source size, S:20881–20892) needs only those. -/
def Vars.locate (V : Vars) (cta tid : Nat) (sp : Space) (al n : Nat) : Option Loc :=
  (V.vars.filter (·.space == sp)).findSome? fun v =>
      if v.base ≤ n && n < v.base + v.size && v.align % al == 0 && (n - v.base) % al == 0 then
        some (.byte v.name (match v.space with
          | .local => some (cta, some tid) | .shared => some (cta, none) | _ => none) (n - v.base)) else none

/-- The generic address of the cluster's shared window. Generic addressing maps a window of the `.shared` space, and PTX
gives it no address (S:5652–5661).

Each generic window lies at one base for every program and context: the cluster's shared window at `2^40`
(`sharedGeneric`), the kernel `.param` window at `2^42` (`paramGeneric`) and the thread-relative `.local` window at
`2^44` (`localGeneric`). Each is as long as its space, the shared window `PTX.ctaSharedWindow` bytes for each CTA of the
cluster (`genericWindow`). These bases are above the declared globals for up to `(2^40 - 2^32) / slotSize` global slots
(`Vars.of`). The reader does not bound their number, and launch allocations can lie higher (`KLaunch.Admits`). So `cvta`
of a `.shared`, `.param` or `.local` address adds its window's base, and a program that reads a converted address's
value, or asks `isspacep` of an address, rests on these bases. The model answers `isspacep` by these windows and their
lengths: `.shared::cta` gives 1 for any address in the executing CTA's part, where PTX gives 1 "only if the address is
of a variable declared in the executing CTA" (S:19492–19493); and no `.const` window is placed (`genericWindow`), so
`.global` gives 1 for any address outside the cluster's shared window and the `.local` one, where one in the machine's
`.const` window gives 0 (S:5655–5657). This is D-LAY's premise for the windows (at `Vars.of`; S:5652–5661, S:3101–3104:
each window has a base, and PTX gives none). The B300's bases are multiples of `2^32`, `2^7` and `2^24` that move
between contexts (T1145), and these bases are such multiples; the kernels convert their own addresses back (`cvta`). -/
def sharedGeneric : Nat := 2 ^ 40

/-- The generic address of the kernel `.param` window, which PTX does not give (S:5652–5661). `cvta.param` puts a
parameter's address there (`cvta`), and the launch its tensor maps (`tmapOf`); an access there reaches no parameter byte
(D-PWIN, `Vars.locateIn`), a prefetch does (`Env.param`). One base for every program and context (D-LAY, at `sharedGeneric`). -/
def paramGeneric : Nat := 2 ^ 42

/-- The generic address of the thread-relative `.local` window. Generic addressing maps a window of `.local` memory, and
PTX gives it no address (S:2840–2842, S:5653–5661). One base for every program and context (D-LAY, at `sharedGeneric`). -/
def localGeneric : Nat := 2 ^ 44

/-- The generic window of state space `s` for `n` CTAs: its base and its size. "Each window is defined by a window base
and a window size that is equal to the size of the corresponding state space" (S:5652–5661; D-LAY, at `sharedGeneric`):
`PTX.ctaSharedWindow` bytes for each CTA for the shared window, and `slotSpace` for the `.param` and `.local` windows.
The front end places no other window, `.const`'s included (S:5654–5656); a generic address outside them is a global one
(S:5657–5658). -/
def genericWindow (n : Nat) : Space → Option (Nat × Nat)
  | .shared => some (sharedGeneric, n * PTX.ctaSharedWindow)
  | .param => some (paramGeneric, slotSpace)
  | .local => some (localGeneric, slotSpace)
  | _ => none

/-- The byte an address in window `w` names from thread `(cta, tid)` in clusters `K`:
* a generic address in the cluster's shared window, its `.shared::cluster` address, and in the `.local` window, the
  executing thread's `.local` address (`genericWindow`; S:2842, S:5653–5661; T966, T982); any other generic address,
  its `.global` address;
* a `.global` address, a global's byte;
* a `.shared{::cta}` address in the executing CTA's window, its own byte, and elsewhere nothing (S:3283–3288);
* a `.shared::cluster` address `r·2^24 + a`, address `a` of the CTA of rank `r` (the machines' shared address is 32
  bits, with the rank in bits 24–31, T941);
* a Tensor Memory address, the cell its lane and column name among the CTA's `tmemLanes` lanes and `tmemCols` columns
  (`tmemLane`, `tmemCol`), and elsewhere nothing;
* a `.param` address, its parameter's byte, which no other window names.

Shared addresses are not truncated to 32 bits. PTX says both that "the state space specified by memory instructions must
match the state space of the address operand, otherwise the behavior is undefined" (S:5626–5627) and that an address is
"truncated if the register width exceeds the state space address width for the target architecture" (S:5616–5618). For a
number no shared address can be, the model takes the mismatch rule, the stricter one.

Departure from PTX (stricter): D-PWIN. A `.global` or generic address in the `.param` window names no parameter
byte. PTX says that "the kernel parameter space window is always contained within the global space window", and that a generic
address there "maps to an address in the underlying state space by subtracting the window base" (S:3102–3104,
S:5658–5661). Here a parameter is read by `ld.param` alone, and its window's address (`cvta.param`, `paramGeneric`)
can name the tensor map the launch places there (`Env.tmap`) and be prefetched (`Env.param`), and no allocation lies
there (`KLaunch.Admits`). So no instruction writes a kernel parameter, as none may (S:2921–2924, S:3112–3115):
`st.param` is refused by name (`Memory.lean`'s `st`), and `atom` and `red` on `.param` are refused. Nor can a store
whose address the model's unstated No Thin Air leaves free (D-NTA) justify itself by writing the pointer it was loaded
from (`litmus/operands/param-pointer-stores-justify-each-other`). PTX: S:3102–3104, S:5658–5661, S:19560–19577. Basis: in the 192 kernel files studied, a register holding a `cvta.param` result, followed
through every instruction, is only the map operand of a `cp.async.bulk.tensor` or `prefetch.tensormap` (348 uses), never
an `ld`'s, `st`'s or `atom`'s address nor a stored value, and every litmus file with a `cvta.param` has a tensor
instruction. It forbids no outcome a machine showed: the machine-run program that reads a parameter through its window,
T1145's generic load, is undefined here. -/
def Vars.locateIn (V : Vars) (K : Clusters) (cta tid : Nat) (w : Win) (k n : Nat) : Option Loc :=
  match w with
  | .generic =>
    let off s := (genericWindow (PTX.vol K.shape) s).bind fun (b, z) =>
      if b ≤ n ∧ n - b < z then some (n - b) else none
    if let some a := off .shared then
      V.locate (K.cta cta (a / PTX.ctaSharedWindow)) tid .shared k (a % PTX.ctaSharedWindow)
    else if let some a := off .local then V.locate cta tid .local k a
    else V.locate cta tid .global k n
  | .sp .shared =>
    if n / PTX.ctaSharedWindow = K.rank cta then V.locate cta tid .shared k (n % PTX.ctaSharedWindow)
    else none
  | .sp .tmem => if tmemLane n < tmemLanes ∧ tmemCol n < tmemCols then some (.cell cta (tmemLane n) (tmemCol n)) else none
  | .sp s => V.locate cta tid s k n
  | .cluster =>
    if n / PTX.ctaSharedWindow < PTX.vol K.shape then
      V.locate (K.cta cta (n / PTX.ctaSharedWindow)) tid .shared k (n % PTX.ctaSharedWindow)
    else none

/-- `mapa`'s address: `a`'s offset in the window part of the cluster's CTA of rank `b` (S:20536–20553); none where `a`
is not in the cluster's `.shared::cluster` window (S:20546–20547) or `b` is not a rank of the cluster
(S:20551–20553). -/
def mapaOf (csize a b : Nat) : Option Nat :=
  if a / PTX.ctaSharedWindow < csize ∧ b < csize then some (b * PTX.ctaSharedWindow + a % PTX.ctaSharedWindow) else none

/-- A dimension's component. -/
def coord : PTX.Dim3 → Nat × Nat × Nat → Nat
  | .x, (a, _, _) => a
  | .y, (_, b, _) => b
  | .z, (_, _, c) => c

/-- The fixed special registers' values at a thread's place, in the launch's clusters `K` (S:46520–46522, S:46601–46607,
S:46653–46659, S:46724–46725, S:46815–46823, S:46856–46858, S:47055–47065, S:47137–47146, S:47180–47184, S:47219–47224,
S:47098–47099, S:47253–47254, S:47311–47312, S:47367–47368). PTX gives each cluster a unique identifier within the grid
of clusters, below `%nclusterid` in each dimension, "the number of clusters in each grid dimension" (S:1697–1698,
S:47055–47065, S:47098–47099); `%cluster_nctarank` is "the number of CTAs within a cluster across all dimensions"
(S:47253–47254); and each CTA has a unique identifier within its cluster (S:47137–47146). PTX does not say how a CTA's
place in the grid maps to these. Under the front end's premise that clusters tile the grid (S:1690–1692,
`PTX.Launchable`), the simplest reading takes `%clusterid` as the quotient by the shape (`Clusters.id`),
`%nclusterid` as the grid's quotient by it, `%cluster_ctaid` as the remainder (`Clusters.place`), and `%cluster_ctarank`
as the remainder's index, `x` fastest (`Clusters.rank`, T941). `%gridid` is the launch's identifier `g`, one value for
the whole grid, "the per-grid temporal grid identifier" (S:46982), any 64-bit value (S:46988–46989). -/
def sregOf (K : Clusters) (block : Nat × Nat × Nat) (g c : Nat) (env : Env Reg Loc) : PTX.SReg → Nat :=
  let cta := pos K.grid c
  fun
    | .tid d => coord d (pos block env.tid)
    | .ntid d => coord d block
    | .laneid => env.lane
    | .ctaid d => coord d cta
    | .nctaid d => coord d K.grid
    | .clusterid d => coord d (K.id c)
    | .nclusterid d => coord d K.grid / coord d K.shape
    | .clusterCtaid d => coord d (K.place c)
    | .clusterNctaid d => coord d K.shape
    | .clusterCtarank => K.rank c
    | .clusterNctarank => PTX.vol K.shape
    | .lanemaskLe => 2 ^ (env.lane.val + 1) - 1
    | .lanemaskGe => 2 ^ 32 - 2 ^ env.lane.val
    | .gridid => g % 2 ^ 64

/-- The launch a thread sees at its CTA and thread indices, in the launch's clusters `K`, its grid identified by `g`. The clusters tile the grid
(`PTX.Launchable` asks it), and the caller supplies the number of the CTA's warps, the cluster's threads,
the mask of the warpgroup's participants (`Prog.Launch`, S:26693–26695, S:26702–26705, S:26910–26917,
S:36520–36525), the warp's choice of leaders and the cache policies. The CTA's rank fixes its shared window (T941), and its cluster's name its cluster barrier's rounds
(`Clusters`). -/
def threadEnv (K : Clusters) (block : Nat × Nat × Nat) (g c t : Nat) (code : List (Guard Reg × Instr Reg)) (entry : Nat)
    (sregs : List PTX.SReg) (locate : Win → Nat → Nat → Option Loc) (arch : Nat) (maps : List (Nat × Tmap))
    (mapOf : Nat → Option Tmap) (paired : Bool) (warps cluSize wgLanes : Nat) (leader : Nat → Nat) (policy : Nat → Bool) :
    Env Reg Loc :=
  let env : Env Reg Loc :=
    { code, entry, tid := t, window := K.rank c * PTX.ctaSharedWindow, locate, mapa := mapaOf (PTX.vol K.shape),
      ctaSize := 32 * warps, cluSize, wgLanes, leader, policy, bar := .bar c, round := .cround (K.clu c),
      meet := .meet c (t / 32), arch, alloc := some (if paired then .alloc (evenCta K c) 2 else .alloc c 1), tmap := fun n => maps.lookup n, mapOf,
      param := fun n => paramGeneric ≤ n && (locate (.sp .param) 1 (n - paramGeneric)).isSome,
      wg := some (.wg c (t / wgThreads)), pair := if paired then some (pairOf K c) else none }
  { env with initial := fun r => sregs[r]?.map (sregOf K block g c env) }

/-! ## Reading a program -/

/-- What a decode reads with a warning, counted for the tools to print (`Runner.warnings`) and carried by the decode
(`KDecoded.warned`, `LitmusRead.warned`): the floating-point `add`, `sub` and `mul` without a rounding modifier, each
read as its `.rn` form computed alone (D-UNF, `Compute.lean`'s `fltArith`); the unguarded `bra.uni`s, each read exactly as
`bra`; and the guarded ones, each read as the guarded `bra` under D-UNI's premise (`Table.lean`'s `bra`). -/
structure Warned where
  unfused : Nat := 0
  uni : Nat := 0
  guardedUni : Nat := 0

/-- The reader's state: the program's registers in order of first appearance, each a declared register's id or a fresh
register (`none`: a sink's, an open update's); and what it read with a warning (`Warned`). -/
structure DState where
  regs : List (Option Nat) := []
  warned : Warned := {}

abbrev DM := StateT DState (Except String)

/-- A register by its id: its number, a new one at its first appearance. -/
def regOf (id : Nat) : DM Reg := do
  let rs := (← get).regs
  let k := rs.idxOf (some id)
  if k == rs.length then modify fun st => { st with regs := rs ++ [some id] }
  pure k

/-- A fresh register: a sink `_` destination's, an open update's. -/
def freshReg : DM Reg := do
  let rs := (← get).regs
  modify fun st => { st with regs := rs ++ [none] }
  pure rs.length

/-- The environment a decode-time check steps in: no code and no launch, so a step reads only the operands given it. -/
def noLaunch : Env Reg Unit :=
  { code := [], tid := 0, locate := fun _ _ _ => none, ctaSize := 0, cluSize := 0, leader := fun _ => 0, policy := fun _ => false,
    bar := fun _ => (), round := fun _ => (), meet := fun _ _ => () }

/-! ## Cluster launch control -/

/-- **`try_cancel`'s response**, PTX's "16-byte opaque value" (S:30373–30376), in the B300's layout (D75; T202, T1078,
T1202): each field's position and length. The cancelled cluster's first CTA has its `x` coordinate in bits 0–31, `y` in
bits 32–47 and `z` in bits 48–63; bit 64 says whether the request succeeded (`clcSuccess`); every other bit is open.
Read by `clcAnswer` and by `query_cancel` (`Async.lean`'s `clcQuery`). -/
def clcField : PTX.Dim3 → Nat × Nat
  | .x => (0, 32)
  | .y => (32, 16)
  | .z => (48, 16)

/-- The response's success bit (`clcField`'s layout). -/
def clcSuccess : Nat := 64

/-- **What response `r` says** (`Prog.answer`) in the launch's clusters `K`: none where it is no 16-byte value
(S:30373–30376); a failure where its success bit is clear, whatever its other bits; and otherwise the cancelled cluster,
whose first CTA it names (S:30342–30343): the CTA at its coordinates, where that CTA names its cluster (`Clusters.clu`),
and none where it names no cluster's first CTA in the grid. -/
def clcAnswer (K : Clusters) (r : Nat) : Option (Option Nat) :=
  let get := fun d => bits r (clcField d).1 (clcField d).2
  let (x, y, z) := (get .x, get .y, get .z)
  let c := linearIndex K.grid (x, y, z)
  if 2 ^ 128 ≤ r then none else if !r.testBit clcSuccess then some none
  else if x < K.grid.1 ∧ y < K.grid.2.1 ∧ z < K.grid.2.2 ∧ K.clu c = c then some (some c) else none

end Lachesis.Front
