import Model.Prog
import Front.Decode

/-!
# A kernel decoded once, and its launch

A litmus file names its threads; a kernel, an `.entry` of a `.ptx` module, runs on every thread of a launch, which PTX
leaves to the host. The decode is the part of a launch that the text fixes, and the launch (`KLaunch`) is the rest.
`decodeKernelText` (`Prog.lean`) reads a kernel once, with no launch, into the one code every thread runs (`KDecoded`),
and `KLaunch.prog` is the program of every thread of a launch. A proof about a kernel for every launch is then a proof
about one decoded code, with the launch left open.

What a launch fixes enters as premises of the theorems that quantify over launches:
* **Shape:** a grid of CTAs of equal shape, within PTX's ranges, and each thread's place in it (`KLaunch.env`).
* **Clusters:** the shape every cluster of the launch has (`KLaunch.cluster`), within what the kernel's directives and
  pairing allow (`Admits`).
* **Special registers:** their values, from the launch and the thread's place (`KDecoded.sregs`).
* **Parameters and arguments:** each parameter initialized with its argument's bytes (`KDecoded.params`).
* **Allocations:** which global allocations exist, where, their sizes and initial bytes (`Alloc`).
* **Dynamic shared memory:** the bytes of the kernel's `.extern .shared` array (`KLaunch.dyn`).
* **Tensor maps:** each at its address in a parameter, over a tensor in an allocation (`KLaunch.maps`).
* **Choices PTX leaves open:** each warp's elected leaders (`KLaunch.leader`) and the cache policies (`KLaunch.policy`).

Which clusters start is not the launch's: a `try_cancel`'s response says which cluster it cancelled
(`Front.clcAnswer`, `Prog.answer`), and the runs (`Prog.Scheduled`) say which clusters never run.
-/

namespace Lachesis.Front

/-! ## The kernel decoded once -/

/-- A kernel decoded with no launch. -/
structure KDecoded where
  /-- The code every thread runs. -/
  body : List (Guard Reg × Instr Reg)
  /-- The fixed special registers the body reads, indexed by their register numbers: the decode gives them the first
  register slots, in order of use. They are among those a launch fixes (`PTX.launched`), predefined and read-only
  (S:46520–46522), and `threadEnv` gives them their initial values from the launch and the thread's place (`sregOf`,
  S:46588–47410). The front end reads special registers as sources (`Names.sreg`, `varying`). -/
  sregs : List PTX.SReg
  /-- The declared `.global`, `.shared`, `.param` and `.local` variables, the `.extern .shared` array with no bytes. -/
  V : Vars
  /-- The `.extern .shared` array an instruction names, if any. It is the launch's dynamic shared memory: the machines
  place that window after the static `.shared` variables at every dynamic size (T1011), so the decode places the array
  there with no bytes of its own, and the launch gives it its bytes (`KDecoded.vars`). -/
  ext : Option String
  /-- The module's target, which the launch's device runs (`PTX.Target.Runs`). -/
  target : PTX.Target
  /-- The entry directives a launch meets (`PTX.Launchable`). -/
  dirs : List PTX.EntryDir
  /-- Whether a statement names `.cta_group::2` (`needsPeers`): each CTA then needs its peer (S:41076–41077), so the
  launch's clusters have an even number of CTAs (`PTX.Launchable`). -/
  peers : Bool
  /-- Whether the kernel's `tcgen05` instructions are paired (`kernelGroup`, S:41557). Each CTA's step is then given its
  peer's Tensor Memory (`Env.pair`). -/
  paired : Bool
  /-- What the body reads with a warning (`Warned`). A verdict about `body` is about the program as so read, which
  ptxas need not emit (D-UNF, at ptxas's default options: T914; D-UNI, where a guarded `bra.uni`'s guard diverges:
  T1286). `KernelClaim` admits neither (`unfused`, `guardedUni`). -/
  warned : Warned

/-- The kernel's parameters, in declaration order: its `.param` variables. A parameter is an "addressable, read-only
variable declared in the .param state space", whose value the host passes and `ld.param` reads (S:3110–3115; per grid
and read-only, S:2921–2924). `mov` reads its `.param` address (S:3117–3118), and `cvta.param` converts that address to
the generic window (`paramGeneric`, `Compute.lean`'s `cvta`), where it can name a tensor map or be prefetched
(`Env.param`), and no access reaches the parameter's byte (D-PWIN). Each parameter sits in its `.param` slot (`Vars.of`), at a location in
`Space.param` (`Vars.spaceOf`) that only `ld.param` reaches. The launch initializes it with its argument's bytes,
least significant first (`KLaunch.init`). -/
def KDecoded.params (d : KDecoded) : List Var := d.V.vars.filter (·.space == .param)

/-- The declared variables at `n` bytes of dynamic shared memory: the `.extern .shared` array (`ext`) made `n` bytes
long. -/
def KDecoded.vars (d : KDecoded) (n : Nat) : Vars :=
  ⟨d.V.vars.map fun v => if v.space = .shared ∧ d.ext = some v.name then { v with size := n } else v⟩

/-! ## The launch -/

/-- A global allocation the host made: its address, its size, and its initial bytes (`none`: never written, leftover
contents, S:4177–4179). PTX defines no host allocation, so which allocations exist, where, and their sizes and initial
bytes are premises of the launch. So is which allocation a pointer argument points into (a theorem's premise
`p = A.base + off`). -/
structure Alloc where
  base : Nat
  size : Nat
  init : Nat → Option (Fin 256)

/-- What a launch fixes (the module doc): the grid's and each CTA's shape, the bytes of dynamic shared memory, the
arguments, the allocations, the device's architecture (`Env.arch`, D15), the tensor maps, each warp's elected leaders, the
cache policies and the cluster shape. -/
structure KLaunch where
  grid : Nat × Nat × Nat
  block : Nat × Nat × Nat
  /-- The bytes of dynamic shared memory, the "size of shared memory allocated dynamically at kernel launch" (S:47766,
  describing `%dynamic_smem_size`, which the front end does not read). No default supplies it. They are the bytes of
  the `.extern .shared` array (`KDecoded.ext`, `KDecoded.vars`), so a shared address past them names no byte; a kernel
  naming no such array reads none. -/
  dyn : Nat
  /-- The arguments, one number per parameter: the parameter's bytes. -/
  args : List Nat
  allocs : List Alloc
  /-- The device's architecture, `sm_<arch>` (`Admits.target`): the B300's is `Env.b300`. -/
  arch : Nat
  /-- The tensor maps the host created "using CUDA APIs" (S:5522–5526), each at its generic address in a parameter
  (`Env.tmap`), over a tensor in an allocation (`Admits`). -/
  maps : List (Nat × Tmap) := []
  /-- The maps the launch reads in maps' bits in memory (`Env.mapOf`: an opaque object, S:5520–5526). -/
  mapOf : Nat → Option Tmap := fun _ => none
  /-- The grid's `%gridid`, "the temporal grid launch number for this context" (S:46985–46986), which PTX does not
  otherwise fix: a claim about the kernel holds at every value, as at every argument. -/
  gridid : Nat := 0
  /-- Which lane membermask `m` elects in warp `w` of CTA `c`, the same every time (S:28688–28689, `Env.leader`). -/
  leader : (c w m : Nat) → Nat
  /-- The numbers that are cache policies, opaque to PTX (S:19365–19367, `Env.policy`), besides `cachePolicies`. -/
  policy : Nat → Bool
  /-- The shape of the launch's clusters, its CTAs in `x`, `y` and `z`: the host's where it gives one; else the
  `.reqnctapercluster` directive's (S:49985–49986); else one CTA, an implicit launch's "default dimension 1x1x1"
  (S:1681–1685). A kernel with no `.reqnctapercluster` is so launched at any shape its directives and pairing allow
  (`Admits`), and a claim about it either holds at every such shape or states the shape as its premise. Each launch
  is taken as the explicit one of its shape: an implicit launch of an `.explicitcluster` kernel fails (S:50025–50027),
  so runs nowhere, and the front end does not read `%is_explicit_cluster`, the only difference PTX draws between the
  two (S:1683–1685). The contract's premise is that all the launch's clusters have this shape. Not covered: a launch
  whose device may group CTAs otherwise, as under CUDA's preferred cluster dimension, where a device may form clusters
  of either shape. -/
  cluster : Nat × Nat × Nat := (1, 1, 1)

namespace KLaunch

variable (ℓ : KLaunch)

def nctas : Nat := PTX.vol ℓ.grid
def nthreads : Nat := PTX.vol ℓ.block

/-- The launch's clusters: its grid tiled by blocks of its cluster shape (`KLaunch.cluster`; `Admits` requires that they
tile it). A CTA's rank is its place in its block, `x` fastest (`Clusters`). -/
abbrev clusters : Clusters := ⟨ℓ.grid, ℓ.cluster⟩

/-- The byte an address `n` names in an allocation: byte `n - A.base` of the allocation `A` holding `n`, if `n` is a
multiple of `al`, the alignment PTX guarantees the access (S:5605–5614). As in `Vars.locate`, `al` states only that
alignment. -/
def allocLoc (al n : Nat) : Option Loc :=
  if n % al = 0 then
    ℓ.allocs.zipIdx.findSome? fun (A, k) =>
      if A.base ≤ n ∧ n < A.base + A.size then some (.heap k (n - A.base)) else none
  else none

/-- The byte an address names: a variable's or a parameter's, at the launch's dynamic shared bytes and in its
clusters (`Vars.locateIn` of `KDecoded.vars`); else, in the global or the generic window, an allocation's
(`allocLoc`). An allocation's byte has the same address in both windows, where `cvta.to.global` is the identity
(`cvta`). -/
def locate (d : KDecoded) (c t : Nat) (w : Win) (al n : Nat) : Option Loc :=
  let byte := (d.vars ℓ.dyn).locateIn ℓ.clusters c t w al n
  match w with
  | .generic | .sp .global => match byte with | some l => some l | none => ℓ.allocLoc al n
  | _ => byte

/-- Thread `t` of CTA `c`, as `readLitmus` gives a litmus thread: its code and initial registers; its linear `%tid`,
which gives its lane; its CTA's shared window; its CTA's threads in whole warps and its cluster's threads
(`Prog.Launch`); the words of its CTA's barriers, its cluster barrier's rounds and its warp's meetings; its CTA's
Tensor Memory allocator; its warpgroup's `setmaxnreg` word and threads (`wgThreads`, S:36520–36521); its warp's
leaders and the launch's cache policies; and its CTA's peer where the kernel is paired. Its cluster has the launch's shape (`KLaunch.cluster`).
A thread's place is its `%ctaid` in the grid and its `%tid` in its CTA (S:46588–46610, S:46802–46820), numbered `x`
fastest (`Front.pos`). A warp is consecutive threads (S:1657–1659), and the last warp may be partial. Every admitted
launch's program meets `Prog.Launch` (`KLaunch.prog_launch` in `Proofs/Kit/Launch.lean`). -/
def env (d : KDecoded) (c t : Nat) : Env Reg Loc :=
  let wgLanes := (((List.range wgThreads).filter fun k => t / wgThreads * wgThreads + k < ℓ.nthreads).map (2 ^ ·)).sum
  threadEnv ℓ.clusters ℓ.block ℓ.gridid c t d.body 0 d.sregs (ℓ.locate d c t) ℓ.arch ℓ.maps ℓ.mapOf d.paired
    ((ℓ.nthreads + 31) / 32) (PTX.vol ℓ.cluster * ℓ.nthreads) wgLanes (ℓ.leader c (t / 32))
    fun n => cachePolicies.contains n || ℓ.policy n

/-- A location's initial value (`Loc.init`). A parameter's byte is its argument's, a declared global's its
initializer's (0 where none, S:4179–4181, `Var.initByte`), and an allocation's what the launch says. That a module's
`.global` variable still holds its initializer when the launch begins is a premise, since `.global` persists across
launches (S:1746–1747): a kernel that writes one is judged at the module's first launch. -/
def init (d : KDecoded) : Loc → Val :=
  Loc.init
    (fun v b =>
      match (d.params.zip ℓ.args).find? (·.1.name == v) with
      | some (_, a) => .num (bits a (8 * b) 8)
      | none => match d.V.vars.find? (·.name == v) with
        | some x => .num (x.initByte b)
        | none => .leftover)
    (fun k b =>
      match (ℓ.allocs[k]?).bind (·.init b) with
      | some n => .num n.val
      | none => .leftover)

/-- **The program of a launch**: every thread of every CTA. Each CTA's cluster is named by its first CTA
(`Clusters.clu`), and a cancellation response is read in the grid (`Front.clcAnswer`). -/
def prog (d : KDecoded) : Prog (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc Reg :=
  { env := fun t => ℓ.env d t.1 t.2, cta := fun t => t.1, clu := ℓ.clusters.clu, init := ℓ.init d,
    space := d.V.spaceOf, home := Loc.home, answer := clcAnswer ℓ.clusters }

/-- **The launches of `d` that a host can make and the front end covers**, those a claim speaks of (`KernelClaim`). A
contract says what else its host establishes.

Open: allocations keep off declared variables' bytes, not off their slots, so an access past a variable's end (`[g+4]`
for a 4-byte `g`) may name an allocation's byte. -/
structure Admits (d : KDecoded) : Prop where
  /-- The grid is within the ranges of `%nctaid` (S:46856–46885). -/
  grid : ℓ.grid.1 < 2 ^ 31 ∧ ℓ.grid.2.1 ≤ 65535 ∧ ℓ.grid.2.2 ≤ 65535
  /-- A CTA is within the ranges of `%ntid` (S:46653–46687). -/
  block : ℓ.block.1 ≤ 1024 ∧ ℓ.block.2.1 ≤ 1024 ∧ ℓ.block.2.2 ≤ 64
  /-- PTX allows the entry the launch, in clusters the front end covers. -/
  launchable : PTX.Launchable d.dirs d.peers ℓ.grid ℓ.block ℓ.cluster
  /-- The device runs the text (S:47975–47992). -/
  target : d.target.Runs ℓ.arch
  /-- The dynamic shared memory ends within the bytes the layout may give a CTA's `.shared` variables, as every other one
  does (`Vars.place`; a B300's CTA has 227 KiB). -/
  shared : ∀ v ∈ (d.vars ℓ.dyn).vars, v.space = .shared → v.base + v.size ≤ slotSize
  /-- There is one argument per parameter. -/
  args : ℓ.args.length = d.params.length
  /-- Each argument is within its parameter's bytes. -/
  sizes : ∀ p n, (p, n) ∈ d.params.zip ℓ.args → n < 256 ^ p.size
  /-- An allocation ends below `2^64`, so none holds the last address, `cvta`'s result for one outside its space. -/
  below : ∀ A ∈ ℓ.allocs, A.base + A.size < 2 ^ 64
  /-- Allocations are apart. -/
  apart : ∀ (k k' : Nat) (A A' : Alloc), ℓ.allocs[k]? = some A → ℓ.allocs[k']? = some A' → k ≠ k' →
    A.base + A.size ≤ A'.base ∨ A'.base + A'.size ≤ A.base
  /-- They are off the generic windows, whose addresses are of other spaces (S:5655–5658). -/
  windows : ∀ A ∈ ℓ.allocs, ∀ s b n, genericWindow (PTX.vol ℓ.cluster) s = some (b, n) →
    A.base + A.size ≤ b ∨ b + n ≤ A.base
  /-- They hold no declared variable's byte. -/
  vars : ∀ A ∈ ℓ.allocs, ∀ c t n, A.base ≤ n → n < A.base + A.size →
    (d.vars ℓ.dyn).locateIn ℓ.clusters c t .generic 1 n = none
  /-- The tensor maps' 128 bytes are apart. -/
  mapsApart : ℓ.maps.Pairwise fun p q => p.1 + 128 ≤ q.1 ∨ q.1 + 128 ≤ p.1
  /-- Each tensor map is well formed; it lies inside a parameter, where nothing writes it (S:5522–5524), and the launch
  reads the parameter's bits there as it in memory (`Env.mapOf`), so a kernel that copies its maps whole and edits them
  only by `tensormap.replace` reads the same maps under every launch whose reading reads each of its edits
  (`Env.Reads`); and it is over a tensor whose first element is aligned (`Tmap.align`) in an allocation (`Env.copies`;
  T1435: a wholly out-of-bounds load touches its page). -/
  maps : ∀ p ∈ ℓ.maps, p.2.Ok ∧ (∃ q n, (q, n) ∈ d.params.zip ℓ.args ∧ paramGeneric + q.base ≤ p.1 ∧
    p.1 + 128 ≤ paramGeneric + q.base + q.size ∧ ℓ.mapOf (bits n (8 * (p.1 - paramGeneric - q.base)) 1024) = some p.2) ∧
    (ℓ.allocLoc p.2.align p.2.base).isSome

end KLaunch

/-! ## A program of several launches

A host may run several launches over one memory: on several devices at once, one after another in a stream, or the next
started before the last ends (`griddepcontrol.launch_dependents`). Their program is one `Prog` with the threads of all
of them. Each launch keeps its own CTAs, clusters, shared and Tensor Memory, parameters and words, named by its number,
and only the memories its allocations map are common. A CTA's lifetime and a `try_cancel`'s grid are thus its launch's
own. What PTX says of launches together is the model's (`HostProgram`, `Exec.AfterGrid`, `Exec.ScopeIncludes`,
`Exec.KeptBack`). -/

/-- The environment with its places renamed by `f`, its pair `pr`. -/
def _root_.Lachesis.Env.map {R L L' : Type} (f : L → L') (pr : Option (Pair L')) (e : Env R L) : Env R L' :=
  { code := e.code, entry := e.entry, initial := e.initial, tid := e.tid, window := e.window, mapa := e.mapa,
    ctaSize := e.ctaSize, cluSize := e.cluSize, arch := e.arch, tmap := e.tmap, param := e.param,
    mapOf := e.mapOf, wgLanes := e.wgLanes, leader := e.leader, policy := e.policy,
    locate := fun w al n => (e.locate w al n).map f, multi := e.multi.map fun g al n => (g al n).map f,
    bar := f ∘ e.bar, round := f ∘ e.round, meet := fun m n => f (e.meet m n), alloc := e.alloc.map f, wg := e.wg.map f, pair := pr }

/-- The code of a thread whose launch has prerequisites: it begins at its launch's start (`Exec.Starts`,
`Exec.LetsStart`), placed past the end, then goes to its entry. -/
def startAfter {L : Type} (e : Env Reg L) : Env Reg L :=
  { e with code := e.code ++ [(none, .asyncWait .start), (none, .bra e.entry)], entry := e.code.length }

/-- One launch of several: its kernel, what it fixes alone (`KLaunch`), its device, its prerequisite launches by number
(S:1712–1713), those that complete before it starts (`prereqs`) and those the host lets it start before the end of, once
they run `griddepcontrol.launch_dependents` (`inFlight`; S:28635–28639). Its allocations are the host's mappings of the program's memories: allocation `j` maps memory `memory
j` from its start, at the address the launch uses. So two launches may name one memory at two addresses, and one launch
may too, a peer's own address and a group's among them. -/
structure Launched where
  d : KDecoded
  ℓ : KLaunch
  device : Nat := 0
  prereqs : List Nat := []
  inFlight : List Nat := []
  memory : Nat → Nat := id
  /-- The launch's multimem addresses, which the host makes (S:6848–6849, S:18808): for each memory a range of them points
  to, the range's base and size, so several at one base, numbered for `memory` past the allocations. Only `multimem`
  instructions name bytes there (`Env.multi`). A launch alone (`KernelClaim`) has none. -/
  multi : List (Nat × Nat) := []

/-- **Several launches over one memory**, numbered in the order the host makes them, and each memory's initial bytes. -/
structure Launches where
  launches : List Launched
  init : Nat → Nat → Option (Fin 256)

namespace Launches

variable (S : Launches)

/-- **What the host fixes of the launches**: each cluster's launch, its first number; each launch's device and
prerequisites; and the byte each location a launch names is, a byte of an allocation being the byte of the memory it
maps (`none`), through the allocation's address: the address is the proxy (`HostProgram.mapped`, S:7049–7061). -/
def host : HostProgram (Nat × Nat) (Option Nat × Loc) :=
  let g? := fun (o : Option Nat) => o.bind (S.launches[·]?)
  { launch := Prod.fst
    device := fun k => (g? k).elim 0 (·.device)
    prereqs := fun k => (g? k).elim [] (·.prereqs)
    inFlight := fun k => (g? k).elim [] (·.inFlight)
    mapped := some fun
      | (o, .heap j b) => match g? o with
        | some g => ((none, .heap (g.memory j) b), (g.ℓ.allocs[j]?).elim ((g.multi[j - g.ℓ.allocs.length]?).elim 0 (·.1)) (·.base))
        | none => ((o, .heap j b), 0)
      | l => (l, 0) }

/-- **The program of several launches.** A location a thread names is its launch's own (`some k`; `host`). A
`try_cancel`'s response names its launch in the bits PTX leaves opaque (`clcAnswer`, S:30373–30376). -/
def prog : Prog ((k : Fin S.launches.length) × (Fin S.launches[k].ℓ.nctas × Fin S.launches[k].ℓ.nthreads))
    (Nat × Nat) (Nat × Nat) (Option Nat × Loc) Reg S.host :=
  let g? := fun (o : Option Nat) => o.bind (S.launches[·]?)
  { env := fun ⟨k, c, t⟩ =>
      let g := S.launches[k]
      let e := g.ℓ.env g.d c t
      let own := fun l => (some k.val, l)
      let e := e.map own (e.pair.map fun p => ⟨fun (o, l) => if o = some k.val then (p.peer l).map own else none, own p.hand⟩)
      let e := { e with multi := g.multi.zipIdx.map fun ((b, n), j) al a =>
        if a % al = 0 ∧ b ≤ a ∧ a < b + n then some (own (.heap (g.ℓ.allocs.length + j) (a - b))) else none }
      if g.prereqs.isEmpty && g.inFlight.isEmpty then e else startAfter e
    cta := fun ⟨k, c, _⟩ => (k, c)
    clu := fun (k, c) => (k, (g? k).elim c (·.ℓ.clusters.clu c))
    init := fun
      | (none, .heap m b) => match S.init m b with | some n => .num n.val | none => .leftover
      | (o, l) => (g? o).elim .leftover fun g => g.ℓ.init g.d l
    space := fun (o, l) => (g? o).elim .global (·.d.V.spaceOf l)
    home := fun (o, l) => (o.getD 0, l.home)
    answer := fun r => let k := bits r 65 63
      (g? k).bind fun g => (clcAnswer g.ℓ.clusters r).map (·.map (k, ·)) }

/-- What every host establishes of its launches of the kernels `ds`: there is one at least, and each runs one of `ds` and
is one the front end admits (`KLaunch.Admits`); a prerequisite is an earlier launch, one in flight (`inFlight`) on the
launch's own device (D-FAIR, `Exec.HangAt`), and what may be in flight when it starts is a prerequisite of the launch of
the same kind (`HostProgram`); an allocation's initial bytes are its memory's; and a memory's range of multimem
addresses (`Launched.multi`) lies where one more allocation could, apart from every other such range or the same range,
of another memory (S:6848–6849). Not covered: a kernel with a declared `.global` variable, which the launches of one
module on one device share. The launches of one device are taken to share one memory synchronization domain, as by
default: between two, `.gpu` does not reach (S:28640–28643). -/
def Admits (ds : List KDecoded) : Prop :=
  S.launches ≠ [] ∧ (∀ g ∈ S.launches, g.d ∈ ds ∧ g.ℓ.Admits g.d ∧ (∀ v ∈ g.d.V.vars, v.space ≠ .global) ∧
    (∀ (j : Nat) (A : Alloc), g.ℓ.allocs[j]? = some A → A.init = S.init (g.memory j)) ∧
    (∀ p ∈ g.multi, ({ g.ℓ with allocs := g.ℓ.allocs ++ [⟨p.1, p.2, fun _ => none⟩] } : KLaunch).Admits g.d) ∧
    (g.multi.zipIdx g.ℓ.allocs.length).Pairwise fun (p, i) (q, j) => p.1 + p.2 ≤ q.1 ∨ q.1 + q.2 ≤ p.1 ∨ p = q ∧ g.memory i ≠ g.memory j) ∧
  ∀ (k : Nat) (g : Launched), S.launches[k]? = some g →
    (∀ p ∈ g.prereqs, p < k ∧ ∀ q, S.launches[p]? = some q → q.inFlight ⊆ g.prereqs) ∧
    ∀ p ∈ g.inFlight, p < k ∧ ∀ q, S.launches[p]? = some q → q.device = g.device ∧ q.inFlight ⊆ g.inFlight

end Launches

end Lachesis.Front
