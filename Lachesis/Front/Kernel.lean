import Model.Step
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
* **Clusters:** the cluster shape the code is read at (`KDecoded.cluster`), which every cluster of the launch has.
* **Special registers:** their values, from the launch and the thread's place (`KDecoded.sregs`).
* **Parameters and arguments:** each parameter initialized with its argument's bytes (`KDecoded.params`).
* **Allocations:** which global allocations exist, where, their sizes and initial bytes (`Alloc`).
* **Dynamic shared memory:** the bytes of the kernel's `.extern .shared` array (`KLaunch.dyn`).
* **Tensor maps:** each at its address in a parameter, over a tensor in an allocation (`KLaunch.maps`).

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
  register slots, in order of use. They are among those a launch fixes (`Front.launched`), predefined and read-only
  (S:46520–46522), and `threadEnv` gives them their initial values from the launch and the thread's place (`sregOf`,
  S:46588–47410). The front end reads special registers as sources (`Names.sreg`, `varying`). -/
  sregs : List PTX.SReg
  /-- The declared `.global`, `.shared`, `.param` and `.local` variables, the `.extern .shared` array with no bytes. -/
  V : Vars
  /-- The `.extern .shared` array an instruction names, if any. It is the launch's dynamic shared memory: the machines
  place that window after the static `.shared` variables at every dynamic size (T1011), so the decode places the array
  there with no bytes of its own, and the launch gives it its bytes (`KDecoded.vars`). -/
  ext : Option String
  /-- The entry directives the launch checks (`PTX.checkLaunchDirectives`). -/
  dirs : List PTX.EntryDir
  /-- The cluster shape the code is read at, its CTAs in `x`, `y` and `z`. PTX leaves a kernel's cluster to its launch
  (`PTX.checkLaunchDirectives`), so the decode chooses one (`decodeKernelText`): the `.reqnctapercluster` directive's;
  else two CTAs along `x` where an instruction names `.cta_group::2`, the fewest that give each CTA its pair
  (S:41076–41077), a choice PTX's text does not make; else one CTA. Its number of CTAs (`Names.cluster`) is what
  `cvta.shared::cluster`'s and `isspacep.shared::cluster`'s window and `try_cancel`'s `::all` mask read.
  A launch is held to this shape (`KLaunch.Admits`). So a kernel with no `.reqnctapercluster`, including one with only
  `.maxclusterrank` or `.explicitcluster`, is covered at this cluster only, though PTX and its directives let its host
  launch others: a paired kernel in clusters of 4, or an unpaired one in clusters of 2, which a `mapa` of rank 1 needs.
  Not covered: another cluster shape, or a launch whose clusters differ in shape. -/
  cluster : Nat × Nat × Nat
  /-- Whether the kernel's `tcgen05` instructions are paired (`kernelGroup`, S:41557). Each CTA's step is then given its
  peer's Tensor Memory (`Env.pair`). -/
  paired : Bool
  /-- What the body reads with a warning (`Warned`). A claim about `body` is about the program as so read, which ptxas
  need not emit (D-UNF, at ptxas's default options: T914; D-UNI, where a guarded `bra.uni`'s guard diverges: T1286). -/
  warned : Warned

/-- The kernel's parameters, in declaration order: its `.param` variables. A parameter is an "addressable, read-only
variable declared in the .param state space", whose value the host passes and `ld.param` reads (S:3110–3115; per grid
and read-only, S:2921–2924). `mov` reads its `.param` address (S:3117–3118), and `cvta.param` converts that address to
the generic window (`paramGeneric`, `Compute.lean`'s `cvta`), where it can name a tensor map or an independent
allocation, never the parameter's byte (D-PWIN, `KLaunch.locate`). Each parameter sits in its `.param` slot (`Vars.of`), at a location in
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
arguments, the allocations, the tensor maps, the device's architecture (`Env.arch`, D15; by default the B300's,
`Env.b300`) and the cluster shape the host gives, if any. -/
structure KLaunch where
  grid : Nat × Nat × Nat
  block : Nat × Nat × Nat
  /-- The bytes of dynamic shared memory, the "size of shared memory allocated dynamically at kernel launch" (S:47766,
  describing `%dynamic_smem_size`, which the front end does not read). No default supplies it. They are the bytes of
  the `.extern .shared` array (`KDecoded.ext`, `KDecoded.vars`), so a shared address past them names no byte; a kernel
  naming no such array reads none. Open: nothing bounds `dyn`. A launch past the machine's maximum, 227 KiB, does not
  run, and no matrix descriptor names a byte past `2^18`. A generic address past the array may name an allocation's
  byte, as one past a variable's end may (`Admits`). -/
  dyn : Nat
  /-- The arguments, one number per parameter: the parameter's bytes. -/
  args : List Nat
  allocs : List Alloc
  /-- The tensor maps the host created "using CUDA APIs" (S:5522–5526), each at its generic address in a parameter
  (`Env.tmap`), over a tensor in an allocation (`Admits`). -/
  maps : List (Nat × Tmap) := []
  arch : Nat := Env.b300
  /-- The cluster shape the host gives at launch: `some e` for an explicit cluster launch of shape `e`, `none` for an
  implicit one. From it `PTX.checkLaunchDirectives` gives the launch's cluster. The contract's premise is that all the
  launch's clusters have that shape. Not covered: a launch whose device may group CTAs otherwise, as under CUDA's
  preferred cluster dimension, where a device may form clusters of either shape. -/
  cluster : Option (Nat × Nat × Nat) := none

namespace KLaunch

variable (ℓ : KLaunch)

def nctas : Nat := PTX.vol ℓ.grid
def nthreads : Nat := PTX.vol ℓ.block

/-- The launch's clusters: its grid tiled by blocks of the shape the code is read at (`KDecoded.cluster`, which
`Admits` requires). A CTA's rank is its place in its block, `x` fastest (`Clusters`). -/
abbrev clusters (d : KDecoded) : Clusters := ⟨ℓ.grid, d.cluster⟩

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
  let byte := (d.vars ℓ.dyn).locateIn (ℓ.clusters d) c t w al n
  match w with
  | .generic | .sp .global => match byte with | some l => some l | none => ℓ.allocLoc al n
  | _ => byte

/-- Thread `t` of CTA `c`, as `readLitmus` gives a litmus thread: its code and initial registers; its linear `%tid`,
which gives its lane; its CTA's shared window; its CTA's threads in whole warps and its cluster's threads
(`Prog.Launch`); the words of its CTA's barriers, its cluster barrier's rounds and its warp's meetings; its CTA's
Tensor Memory allocator; its warpgroup's `setmaxnreg` word and threads (`wgThreads`, S:36520–36521); and its CTA's
peer where the kernel is paired. Its cluster has the shape `KDecoded.cluster`, as `Admits` requires of the launch.
A thread's place is its `%ctaid` in the grid and its `%tid` in its CTA (S:46588–46610, S:46802–46820), numbered `x`
fastest (`Front.pos`). A warp is consecutive threads (S:1657–1659), and the last warp may be partial. Every admitted
launch's program meets `Prog.Launch` (`KLaunch.prog_launch` in `Proofs/Kit/Launch.lean`). -/
def env (d : KDecoded) (c t : Nat) : Env Reg Loc :=
  let wgLanes := (((List.range wgThreads).filter fun k => t / wgThreads * wgThreads + k < ℓ.nthreads).map (2 ^ ·)).sum
  threadEnv (ℓ.clusters d) ℓ.block c t d.body 0 d.sregs (ℓ.locate d c t) ℓ.arch ℓ.maps d.paired
    ((ℓ.nthreads + 31) / 32) (PTX.vol d.cluster * ℓ.nthreads) wgLanes

/-- A location's initial value (`Loc.init`). A parameter's byte is its argument's, a declared global's its
initializer's (0 where none, S:4179–4181, `Var.initByte`), and an allocation's what the launch says. -/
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
  { env := fun t => ℓ.env d t.1 t.2, cta := fun t => t.1, clu := (ℓ.clusters d).clu, init := ℓ.init d,
    space := d.V.spaceOf, home := Loc.home, answer := clcAnswer (ℓ.clusters d) }

/-- The launches the contract admits. The grid and block are within PTX's ranges (S:46653–46687, S:46856–46885). The
launch meets the entry's dimensions (S:49047–49053, S:49089–49095) and cluster directives, and the cluster they give it
(`PTX.checkLaunchDirectives`) is the one the code is read at (`KDecoded.cluster`). There is one argument per
parameter, within its bytes. Allocations lie below `2^64`, are disjoint, and hold no declared variable's byte; a
parameter's generic address names no parameter byte (D-PWIN), so an allocation may lie there, and a theorem over every
launch then says more. Each tensor map is well formed (`Tmap.Ok`); their 128 bytes are disjoint and inside a parameter, where
nothing writes them (S:5522–5524); and each is over a tensor whose first element is 16-byte aligned in an allocation
(`Env.copies`; T1435: a wholly out-of-bounds load touches its page). An allocation's initial bytes are bytes
(`Fin 256`).
Open: `Admits` keeps allocations off declared variables' bytes, not off their slots, so an access past a variable's
end (`[g+4]` for a 4-byte `g`) may name an allocation's byte. -/
def Admits (d : KDecoded) : Prop :=
  (ℓ.grid.1 < 2 ^ 31 ∧ ℓ.grid.2.1 ≤ 65535 ∧ ℓ.grid.2.2 ≤ 65535) ∧
  (ℓ.block.1 ≤ 1024 ∧ ℓ.block.2.1 ≤ 1024 ∧ ℓ.block.2.2 ≤ 64) ∧
  ℓ.args.length = d.params.length ∧ (∀ p n, (p, n) ∈ d.params.zip ℓ.args → n < 256 ^ p.size) ∧
  (∀ A ∈ ℓ.allocs, A.base + A.size ≤ 2 ^ 64) ∧
  (∀ (k k' : Nat) (A A' : Alloc), ℓ.allocs[k]? = some A → ℓ.allocs[k']? = some A' → k ≠ k' →
    A.base + A.size ≤ A'.base ∨ A'.base + A'.size ≤ A.base) ∧
  (∀ A ∈ ℓ.allocs, ∀ c t n, A.base ≤ n → n < A.base + A.size → (d.vars ℓ.dyn).locateIn (ℓ.clusters d) c t .generic 1 n = none) ∧
  ℓ.maps.Pairwise (fun p q => p.1 + 128 ≤ q.1 ∨ q.1 + 128 ≤ p.1) ∧
  (∀ p ∈ ℓ.maps, p.2.Ok ∧ (∃ q ∈ d.params, paramGeneric + q.base ≤ p.1 ∧ p.1 + 128 ≤ paramGeneric + q.base + q.size) ∧
    (ℓ.allocLoc 16 p.2.base).isSome) ∧
  (PTX.checkLaunchDirectives d.dirs { grid := ℓ.grid, block := ℓ.block, cluster := ℓ.cluster }).toOption =
    some d.cluster

end KLaunch

end Lachesis.Front
