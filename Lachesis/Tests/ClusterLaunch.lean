import Front.Litmus
import Proofs.Kit.Launch

/-!
# Cluster launches, decided

The front end reads a kernel's code with no cluster shape; the launch gives it (`KLaunch.cluster`, `Front/Kernel.lean`'s
module doc), and `KLaunch.Admits` holds it to what the kernel's directives and pairing allow. Each rule is decided on
both sides, on small kernels (and programs where they fit); `Tests/ClusterLaunchFA4.lean`
decides two of them on FlashAttention-4's two-CTA kernel.

* **The rank domain** (`rank_domain`). A cluster of 1 to 32 CTAs is covered, in `x`, `y` and `z`; one of 33, 64 or 257
  CTAs or of none is not: a rank is a bit of a CTA mask, 32 bits at most (S:45152–45154, `Env.rank`), and rank 256's
  `mapa.u32` address would not fit its destination (S:20536–20553). A directive giving such a shape is refused at the
  decode, and a launch giving one is not admitted. At 32 CTAs the last rank's address is found as that rank
  (`Env.rank`) and fits 32 bits.
* **Clusters in `x`, `y` and `z`** (`blocks_*`). A cluster is a block of CTAs tiling the grid (`Front.Clusters`): a
  CTA's rank its place in the block `x` fastest (T941, T397), `%clusterid` the quotient; `mapa`'s rank 2 in a 2×2
  cluster is the CTA one row down; the pairs are the block's rows; a `try_cancel` response names a cluster by its
  first CTA, whose `y` may be past 0. Each is decided against two wrong readings, ranks `y` fastest and clusters of
  consecutive CTAs (the reading along `x` alone), which give other values at the CTAs checked.
* **Targets are the premise's** (`targets`, `explicit_target`). Forms ptxas rejects at their target (`tcgen05`,
  `try_cancel`, `mapa`, the cluster directives) are read, as the premise that ptxas accepts the program covers them
  (`SURFACE.md`).
* **The launch gives the cluster** (`stated`). A kernel with `.reqnctapercluster` is admitted at its directive's shape
  alone (S:49983–49992); one with none at any shape its directives and pairing allow, as PTX leaves it to the host
  (S:1681–1685): `.maxclusterrank` bounds its CTAs (S:50058–50060), and `.explicitcluster` asks nothing more of a
  launch that states its shape, as each launch here does (S:50025–50027).
* **One decode, every shape** (`one_decode`, `cancel_lands`). The code reads the launch's cluster where PTX's
  instructions do: the `%cluster_nctarank` a `.shared::cluster` window reads (`spaceWindow`) and the CTAs a
  `try_cancel … ::all` reaches (`Env.everyCta`) are each the launch's at 1, 2, 2×2 and 4 CTAs; the window's size from
  that register is decided on the litmus route, by the same `spaceWindow` (`Tests/FrontMore.lean`'s `isspacep_cluster`
  at 2 CTAs, `isspacep_blocks` at 2×2).
* **A paired kernel's peers** (`pairs`). `.cta_group::2` needs each CTA's peer, the rank differing in the last bit
  (S:41076–41077), in whichever dimension: an odd count is refused, by its directive at the decode or else at the
  launch, though ptxas 13.3 accepts it; an even one is admitted along `x` or `y`. A kernel paired only on its tensor
  copy needs peers too, its `tcgen05` unpaired (`KDecoded.paired`; `mixed_groups`).
* **A kernel has a launch** (`no_launch`). A kernel whose directives and pairing admit no launch is refused at the
  decode, its least launch checked (`decodeKernelText`), so no claim about its launches is vacuous for them: paired under `.maxclusterrank 1`, which
  excludes every even cluster, or unpaired under `.maxclusterrank 0`, or with a `.reqntid` of no thread.
* **Both routes read the same clusters** (`routes_agree`). A kernel's directive, a launch and a litmus launch are held
  to one rule (`PTX.Launchable`): 1 to 32 CTAs, an even number where a statement pairs CTAs.
* **Two `.reqnctapercluster`** (`two_extents`): two of different extents are refused in either order, as no launch
  equals both (S:49989–49991); two of one extent are read, and admitted at it.
-/

namespace Lachesis.Tests.ClusterLaunch
open Lachesis Lachesis.Front

/-- A kernel at `target` with entry directives `dirs` and body `body`, no parameters. -/
def kern (target dirs body : String) : String :=
  ".version 9.4\n.target " ++ target ++ "\n.address_size 64\n.visible .entry k() " ++ dirs ++ " {\n" ++ body ++
    "\nexit;\n}"

/-- The front end's message for a kernel, `""` where it reads it. -/
def msg (t : String) : String := match decodeKernelText t with
  | .error m => m
  | .ok _ => ""

/-- The message for a kernel whose least launch PTX does not allow. -/
def noLaunch : String := "refused: a kernel whose directives and pairing admit no launch (`PTX.Launchable`)"

/-- A launch of `grid` CTAs of 32 threads in clusters `cl`, no arguments, allocations or tensor maps, on a device of
architecture `arch`. -/
def launch (grid cl : Nat × Nat × Nat) (arch : Nat := Env.b300) : KLaunch :=
  { grid, block := (32, 1, 1), arch, dyn := 0, leader := fun _ _ _ => 0, policy := fun _ => false, args := [], allocs := [], cluster := cl }

/-- What `Admits` asks of such a launch of a kernel with no parameters: the grid's ranges, what PTX asks of a launch at
its cluster (`PTX.Launchable`), a device that runs the target, and the shared variables within their bound. -/
def Asks (grid cl : Nat × Nat × Nat) (arch : Nat) (d : KDecoded) : Prop :=
  (grid.1 < 2 ^ 31 ∧ grid.2.1 ≤ 65535 ∧ grid.2.2 ≤ 65535) ∧ PTX.Launchable d.dirs d.peers grid (32, 1, 1) cl ∧
    d.target.Runs arch ∧ ∀ v ∈ (d.vars 0).vars, v.space = .shared → v.base + v.size ≤ slotSize

instance (g c : Nat × Nat × Nat) (a : Nat) (d : KDecoded) : Decidable (Asks g c a d) := by unfold Asks; infer_instance

theorem admits_iff {grid cl : Nat × Nat × Nat} {arch : Nat} {d : KDecoded} (hp : d.params = []) :
    (launch grid cl arch).Admits d ↔ Asks grid cl arch d :=
  ⟨fun h => ⟨h.grid, h.launchable, h.target, h.shared⟩, fun ⟨h1, h2, h3, h4⟩ =>
    ⟨h1, by simp [launch], h2, h3, h4, by simp [launch, hp], by simp [launch], by simp [launch], by simp [launch],
      by simp [launch], by simp [launch], by simp [launch], by simp [launch]⟩⟩

/-- The device a target names, which runs it. -/
def device : PTX.Target → Nat | .a n | .f n | .plain n => n

/-- Whether a kernel with no parameters decodes, and then whether `Admits` holds of the launch on its target's device
(`admitted_spec`). -/
def admitted (text : String) (grid cl : Nat × Nat × Nat) : Option Bool :=
  match decodeKernelText text with
  | .ok d => if d.params = [] then some (decide (Asks grid cl (device d.target) d)) else none
  | .error _ => none

theorem admitted_spec {text : String} {grid cl : Nat × Nat × Nat} {b : Bool}
    (h : admitted text grid cl = some b) :
    ∃ d, decodeKernelText text = .ok d ∧ ((launch grid cl (device d.target)).Admits d ↔ b = true) := by
  unfold admitted at h
  split at h
  · next d hd =>
    split at h
    · next hp =>
      cases h
      exact ⟨d, hd, by rw [admits_iff hp, decide_eq_true_iff]⟩
    · cases h
  · cases h

/-! ## The rank domain -/

/-- A cluster of 32 CTAs, its last rank's `mapa`. -/
def ranks32 : String := kern "sm_100a" ".reqnctapercluster 32" "  .reg .u32 %r;
  .shared .align 16 .b8 x[16];
  mapa.shared::cluster.u32 %r, x, 31;"

/-- `oversizedText`, a cluster of 257 whose rank 256's address does not fit 32 bits, is refused,
as are 33 CTAs, 4×4×4 or none; 32 CTAs are read, rank 31's address found as rank 31, below `2^32`, and
admitted on a launch of one cluster of 32; a 2×2 cluster is read. A kernel with no directive is admitted on a launch of
32 CTAs a cluster and not of 33 or 64 (wrong reading separated: the bound held on directives alone). -/
theorem rank_domain :
    ([".reqnctapercluster 257", ".reqnctapercluster 33", ".reqnctapercluster 4,4,4", ".reqnctapercluster 0",
      ".reqnctapercluster 2,0,1"].map fun dirs => msg (kern "sm_100a" dirs "")) = List.replicate 5 noLaunch ∧
    msg (kern "sm_100a" ".reqnctapercluster 2,2,1" "") = "" ∧
    (decodeKernelText ranks32).toOption.map (fun d =>
      let env := (launch (32, 1, 1) (32, 1, 1)).env d 0 0
      ((env.mapa sharedBase 31).bind env.rank, (env.mapa sharedBase 31).map fun a => decide (a < 2 ^ 32))) =
      some (some 31, some true) ∧
    admitted ranks32 (32, 1, 1) (32, 1, 1) = some true ∧
    [admitted (kern "sm_100a" "" "") (64, 1, 1) (32, 1, 1), admitted (kern "sm_100a" "" "") (66, 1, 1) (33, 1, 1),
      admitted (kern "sm_100a" "" "") (64, 1, 1) (64, 1, 1)] = [some true, some false, some false] := by
  native_decide

/-! ## Targets -/

/-- A paired `relinquish_alloc_permit` at `target`, under `dirs`. -/
def relinquish (target dirs : String) : String :=
  kern target dirs "  tcgen05.relinquish_alloc_permit.cta_group::2.sync.aligned;"

/-- An unpaired `relinquish_alloc_permit` at `target`. -/
def relinquish1 (target : String) : String :=
  kern target "" "  tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;"

/-- `copyText` at `target`: a tensor copy paired by its `.cta_group::2`, no `tcgen05`. -/
def copy (target : String) : String := kern target "" "  .reg .b64 %map;
  .reg .b32 %coord;
  .shared .align 16 .b8 dst[16];
  .shared .align 8 .b64 mb;
  mov.u64 %map, 0;
  mov.u32 %coord, 0;
  cp.async.bulk.tensor.1d.shared::cluster.global.tile.mbarrier::complete_tx::bytes.cta_group::2 [dst], [%map, {%coord}], [mb];"

/-- `tcgen05.fence` at `target` (`fence`). -/
def fence (target : String) : String := kern target "" "  tcgen05.fence::before_thread_sync;"

/-- `try_cancel` with `.multicast::cluster::all` at `target` (`tryCancel`). -/
def tryCancel (target : String) : String := kern target "" "  .shared .align 16 .b8 h[16];
  .shared .align 8 .b64 mb;
  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.multicast::cluster::all.b128 [h], [mb];"

/-- `mapa` at `target` (`mapa`). -/
def mapa (target : String) : String := kern target "" "  .reg .u32 %r;
  .shared .align 16 .b8 x[16];
  mapa.shared::cluster.u32 %r, x, 0;"

/-- **Targets are the premise's** (`SURFACE.md`, "ptxas accepts the program"): ptxas 13.3 rejects each of these at its
target, and the front end reads each, so a verdict on it claims nothing (probes, rerun):
`tcgen05.fence` at sm_90 and sm_100 ("not supported on .target"), the paired relinquish at sm_90a, paired
tensor copy at sm_90a, `try_cancel` at sm_90 ("requires .target sm_100 or higher"), `mapa` at sm_80, and
`.reqnctapercluster` and `.explicitcluster` at sm_80 ("requires .target sm_90 or higher"). What the front end refuses stays
refused: a target of sm_75 or below or of the `sm_12x` family, whose meaning it does not read (`checkTarget`), nor does
a plain target's text run on a device of that family (`PTX.Target.Runs`). -/
theorem targets :
    [fence "sm_90", fence "sm_100", relinquish "sm_90a" "", copy "sm_90a", tryCancel "sm_90", mapa "sm_80",
      kern "sm_80" ".reqnctapercluster 2" "", kern "sm_80" ".explicitcluster" ""].map
      msg = List.replicate 8 "" ∧
    ["sm_75", "sm_120a", "sm_120f", "sm_120"].all (fun t => msg (fence t) != "") = true ∧
    [103, 110, 120, 121].map (fun a => decide ((PTX.Target.plain 90).Runs a)) = [true, true, false, false] := by
  native_decide

/-- A kernel with no `.reqnctapercluster` is admitted at one CTA a cluster and at two, at sm_80 as at sm_90 (`sm80ExplicitSingleton`: what a target's device supports is the premise's). -/
theorem explicit_target :
    [admitted (kern "sm_80" "" "") (2, 1, 1) (1, 1, 1), admitted (kern "sm_80" "" "") (2, 1, 1) (2, 1, 1),
     admitted (kern "sm_90" "" "") (2, 1, 1) (1, 1, 1), admitted (kern "sm_90" "" "") (2, 1, 1) (2, 1, 1)] =
      [some true, some true, some true, some true] := by
  native_decide

/-! ## The launch gives the cluster -/

/-- A kernel under `.maxclusterrank 2`. -/
def maxRank2 : String := kern "sm_100a" ".maxclusterrank 2" ""

/-- On a grid of 4×2 CTAs: a kernel with `.reqnctapercluster 4` is admitted at clusters of 4 alone, not 2×2, 2 or 1
(S:49983–49992); one with no directive, unpaired, at 1, 2, 2×2 and 4 (S:1681–1685; `regularAndPreferredViews`: each launch is of one shape); paired (`relinquish`), at 2, 1×2, 2×2 and 4, not 1, whose CTA
has no peer; under `.maxclusterrank 2` at 1 and 2, not 4 (S:50058–50060); under `.explicitcluster`, at 1 and 2, each
launch stating its shape (S:50025–50027). Wrong readings separated: a directive-less kernel held to one shape (the
front end's former reading, 1, or 2 where paired, which refuses 4 and 2×2); `.maxclusterrank` ignored (admits 4); a
pair taken along `x` alone (refuses 1×2). -/
theorem stated :
    [(kern "sm_100a" ".reqnctapercluster 4" "", (4, 1, 1)), (kern "sm_100a" ".reqnctapercluster 4" "", (2, 2, 1)),
     (kern "sm_100a" ".reqnctapercluster 4" "", (2, 1, 1)), (kern "sm_100a" ".reqnctapercluster 4" "", (1, 1, 1)),
     (kern "sm_100a" "" "", (1, 1, 1)), (kern "sm_100a" "" "", (2, 1, 1)), (kern "sm_100a" "" "", (2, 2, 1)),
     (kern "sm_100a" "" "", (4, 1, 1)),
     (relinquish "sm_100a" "", (2, 1, 1)), (relinquish "sm_100a" "", (1, 2, 1)), (relinquish "sm_100a" "", (2, 2, 1)),
     (relinquish "sm_100a" "", (4, 1, 1)), (relinquish "sm_100a" "", (1, 1, 1)),
     (maxRank2, (1, 1, 1)), (maxRank2, (2, 1, 1)), (maxRank2, (4, 1, 1)),
     (kern "sm_100a" ".explicitcluster" "", (1, 1, 1)), (kern "sm_100a" ".explicitcluster" "", (2, 1, 1))].map
      (fun (t, cl) => admitted t (4, 2, 1) cl) =
      [some true, some false, some false, some false, some true, some true, some true, some true,
       some true, some true, some true, some true, some false, some true, some true, some false,
       some true, some true] := by
  native_decide

/-- A kernel with no directive asking `isspacep.shared::cluster` of a generic address and issuing a
`try_cancel … ::all`; it names no special register. -/
def anyShape : String := kern "sm_100a" "" "  .reg .u64 %a;
  .reg .pred %p;
  .shared .align 16 .b8 h[16];
  .shared .align 8 .b64 mb;
  mov.u64 %a, 0;
  isspacep.shared::cluster %p, %a;
  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.multicast::cluster::all.b128 [h], [mb];"

/-- **One decode, every shape**: the decode holds no cluster; `%cluster_nctarank`, which `isspacep.shared::cluster`'s
window reads though the text names it nowhere (`spaceWindow`, its slot given by `launchedUsedOf`), and the cluster's
threads (`Env.cluSize`) are the launch's at 1, 2, 2×2 and 4 CTAs, on one grid of 4×2. -/
theorem one_decode :
    (decodeKernelText anyShape).toOption.map (fun d =>
      (d.sregs, ([(1, 1, 1), (2, 1, 1), (2, 2, 1), (4, 1, 1)] : List (Nat × Nat × Nat)).map fun cl =>
        let env := (launch (4, 2, 1) cl).env d 0 0
        (env.initial 0, env.cluSize))) =
      some ([.clusterNctarank], [(some 1, 32), (some 2, 64), (some 4, 128), (some 4, 128)]) := by
  native_decide

/-- **A `try_cancel … ::all` lands in each CTA of the launch's cluster** (S:30362–30365; `Env.everyCta`,
`Env.dests`): one decode, `::all` read as such (`Instr.tryCancel`'s `all`), reaches 1, 2, 4 and 4 CTAs at clusters of 1,
2, 2×2 and 4, each by its rank. Wrong reading separated: the mask fixed at the decode (the former two-CTA mask of a
paired kernel, `3`, at every shape). -/
theorem cancel_lands :
    (decodeKernelText anyShape).toOption.map (fun d =>
      (d.body.filterMap fun p => match p.2 with | .tryCancel _ _ all => some all | _ => none,
       ([(1, 1, 1), (2, 1, 1), (2, 2, 1), (4, 1, 1)] : List (Nat × Nat × Nat)).map fun cl =>
        let env := (launch (4, 2, 1) cl).env d 0 0
        (env.everyCta, (env.dests (.sp .shared) (some env.everyCta)).length))) =
      some ([true], [(1, 1), (3, 2), (15, 4), (15, 4)]) := by
  native_decide

/-- A cluster must tile `x` (`xMustTileSeparately`): clusters of 2 on a grid of 3×2 are not admitted, on 4×2
they are, CTA 5 (`%ctaid` (1, 1)) at rank 1 of the cluster named by its first CTA, 4, its cluster's round homed there
(`tiledLaunch`). -/
theorem tiles :
    admitted (kern "sm_100a" ".reqnctapercluster 2" "") (3, 2, 1) (2, 1, 1) = some false ∧
    admitted (kern "sm_100a" ".reqnctapercluster 2" "") (4, 2, 1) (2, 1, 1) = some true ∧
    (decodeKernelText (kern "sm_100a" ".reqnctapercluster 2" "  .reg .u32 %r;
  mov.u32 %r, %cluster_ctarank;")).toOption.map (fun d =>
      let ℓ := launch (4, 2, 1) (2, 1, 1)
      ((ℓ.prog d).clu 5, (ℓ.env d 5 0).initial 0, (ℓ.env d 5 0).cluSize, (ℓ.prog d).home (Loc.cround ((ℓ.prog d).clu 5) 0))) =
      some (4, some 1, 64, 4) := by
  native_decide

/-! ## A paired kernel's peers -/

/-- A paired kernel needs an even number of CTAs, its last rank with a peer: a directive of 1 or 3 is refused by name
at the decode, though ptxas 13.3 accepts it (`pairedDirectiveCases`; `odd3.ptx`), one of 4
read; with no directive, a launch of 3 or 5 CTAs a cluster is not admitted and one of 2 or 6 is. A copy paired by its
`.cta_group::2` alone needs peers, `tcgen05` unpaired (`copyOnlyUsesPair`): not admitted at 1 CTA, admitted at 2, where
rank 1 is reached. -/
theorem pairs :
    ([relinquish "sm_100a" ".reqnctapercluster 1", relinquish "sm_100a" ".reqnctapercluster 3",
      relinquish "sm_100a" ".reqnctapercluster 4", relinquish "sm_100a" ""].map fun s =>
      (decodeKernelText s).toOption.map fun d => (d.peers, d.paired)) =
      [none, none, some (true, true), some (true, true)] ∧
    msg (relinquish "sm_100a" ".reqnctapercluster 3") =
      noLaunch ∧
    [admitted (relinquish "sm_100a" "") (30, 1, 1) (3, 1, 1), admitted (relinquish "sm_100a" "") (30, 1, 1) (5, 1, 1),
      admitted (relinquish "sm_100a" "") (30, 1, 1) (2, 1, 1), admitted (relinquish "sm_100a" "") (30, 1, 1) (6, 1, 1)] =
      [some false, some false, some true, some true] ∧
    (decodeKernelText (copy "sm_100a")).toOption.map (fun d =>
      (d.peers, d.paired, ((launch (2, 1, 1) (2, 1, 1)).env d 0 0).mapa 0 1 |>.isSome)) =
      some (true, false, true) ∧
    [admitted (copy "sm_100a") (2, 1, 1) (1, 1, 1), admitted (copy "sm_100a") (2, 1, 1) (2, 1, 1)] =
      [some false, some true] := by
  native_decide

/-- A tensor copy paired by its `.cta_group::2` beside an unpaired `tcgen05` instruction (`mixed`). -/
def mixed (target : String) : String := kern target "" "  .reg .b64 %map;
  .reg .b32 %coord;
  .shared .align 16 .b8 dst[16];
  .shared .align 8 .b64 mb;
  mov.u64 %map, 0;
  mov.u32 %coord, 0;
  tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;
  cp.async.bulk.tensor.1d.shared::cluster.global.tile.mbarrier::complete_tx::bytes.cta_group::2 [dst], [%map, {%coord}], [mb];"

/-- **Two groups, two meanings** (`mixed_groups`): a kernel whose copy names `.cta_group::2` and whose
`tcgen05` names `.cta_group::1` needs peers (any statement's group, `needsPeers`), admitted at 2 CTAs a cluster and not
1, with its `tcgen05` unpaired (the `tcgen05` statements' group, `kernelGroup`). -/
theorem mixed_groups :
    (decodeKernelText (mixed "sm_100a")).toOption.map (fun d => (d.peers, d.paired)) = some (true, false) ∧
    [admitted (mixed "sm_100a") (2, 1, 1) (1, 1, 1), admitted (mixed "sm_100a") (2, 1, 1) (2, 1, 1)] =
      [some false, some true] := by
  native_decide

/-- **A kernel whose directives and pairing admit no launch is refused** (Scrutiny): paired under `.maxclusterrank 1`, which
excludes every even cluster, by the bound its least cluster, of two CTAs, exceeds; unpaired under `.maxclusterrank 0`,
by one CTA's; with `.reqntid 0`, by its block of no thread. Before, each was read and no launch of it admitted. Paired
under `.maxclusterrank 2`, it is read and admitted at 2 CTAs a cluster and not 1 (wrong reading separated: the least
cluster taken as one CTA where it pairs them, which refuses this kernel). -/
theorem no_launch :
    [relinquish "sm_100a" ".maxclusterrank 1", kern "sm_100a" ".maxclusterrank 0" "",
      kern "sm_100a" ".reqntid 0" ""].map msg =
      List.replicate 3 noLaunch ∧
    [admitted (relinquish "sm_100a" ".maxclusterrank 2") (2, 1, 1) (2, 1, 1),
      admitted (relinquish "sm_100a" ".maxclusterrank 2") (2, 1, 1) (1, 1, 1)] = [some true, some false] := by
  native_decide

/-! ## Both routes read the same clusters -/

/-- The front end's message for a litmus program, `""` where it reads it. -/
def lmsg (t : String) : String := match readLitmus t with
  | .error m => m
  | .ok _ => ""

/-- A litmus program of one cluster of `shape` CTAs (its `grid` and `cluster` lines), CTA 0's thread 0 running
`body`. -/
def oneCluster (shape body : String) : String :=
  "grid " ++ shape ++ "\ncluster " ++ shape ++ "\nthread 0 0\n" ++ body ++ "  ret;"

/-- The message for a litmus launch PTX does not allow. -/
def badLaunch : String := "refused: a launch PTX or the entry's directives do not allow (`PTX.Launchable`)"

/-- `relinquish`'s statement, paired. -/
def paired : String := "  tcgen05.relinquish_alloc_permit.cta_group::2.sync.aligned;\n"

/-- **A kernel's directive, a launch and a litmus launch are held to one rule** (`PTX.Launchable`; for a launch,
`rank_domain` and `pairs`): clusters of 33 or 64 CTAs, or of 4×4×4, are refused, the kernel's by its
`.reqnctapercluster` and the litmus launch's by its `cluster` line; a paired cluster of 3 is refused on both; of 3 unpaired, or of 4 paired, or of 32, both read. Before, the litmus route read a cluster of
64 and a paired one of 3 (`e-cluster64`, `f-odd-paired`, each then judged bad, undefined). Wrong readings
separated: an odd cluster refused unpaired too (3 unpaired); the size bound on one route alone (33, 64). -/
theorem routes_agree :
    ([(".reqnctapercluster 33", "33 1 1"), (".reqnctapercluster 64", "64 1 1"), (".reqnctapercluster 4,4,4", "4 4 4")].map
      fun (k, l) => (msg (kern "sm_100a" k ""), lmsg (oneCluster l ""))) =
      List.replicate 3 (noLaunch, badLaunch) ∧
    (msg (relinquish "sm_100a" ".reqnctapercluster 3"), lmsg (oneCluster "3 1 1" paired)) = (noLaunch, badLaunch) ∧
    ([(kern "sm_100a" ".reqnctapercluster 3" "", oneCluster "3 1 1" ""),
      (relinquish "sm_100a" ".reqnctapercluster 4", oneCluster "4 1 1" paired),
      (kern "sm_100a" ".reqnctapercluster 32" "", oneCluster "32 1 1" "")].map fun (k, l) => (msg k, lmsg l)) =
      List.replicate 3 ("", "") := by
  native_decide

/-! ## Two `.reqnctapercluster` -/

/-- The message for two different directives on `x`. -/
def conflicting (x : String) : String :=
  s!"refused: two different entry directives on {x} (S:49095, S:50062; stated twice, S:49030–50075, ptxas keeps the last)"

/-- A paired relinquish under two `.reqnctapercluster` directives (`twoDirs`). -/
def twoDirs (dirs : String) : String := relinquish "sm_100a" dirs

/-- **Two extents, refused in either order** (`order_matters`, kept as its witness; question 2, a check must-fix 1): two `.reqnctapercluster` of different extents are refused by the one rule for a
repeated entry directive (`PTX.conflict`), as no launch meets both (ptxas 13.3 keeps the
last; PTX is silent, S:49030–50075), though ptxas accepts both orders; before, `2` then `3` decoded at clusters of 2 and
`3` then `2` was refused as an odd paired cluster; no launch of either was admitted. Two of one extent are read, and a
launch at it admitted. -/
theorem two_extents :
    msg (twoDirs ".reqnctapercluster 2 .reqnctapercluster 3") =
      conflicting "a cluster's CTAs" ∧
    msg (twoDirs ".reqnctapercluster 3 .reqnctapercluster 2") =
      conflicting "a cluster's CTAs" ∧
    admitted (twoDirs ".reqnctapercluster 2 .reqnctapercluster 2") (2, 1, 1) (2, 1, 1) = some true := by
  native_decide

/-- **A repeated entry directive, refused by name** (a check must-fix 1): one rule (`PTX.conflict`) refuses any
entry directive stated twice with different values. A `.reqntid` of 128 then 256 is refused (ptxas 13.3 keeps the last,
0x100; two differing `.reqntid` would each demand `block == e`, admitting no launch); an equal repeat still reads. -/
theorem reqntid_repeat :
    msg (kern "sm_100a" ".reqntid 128 .reqntid 256" "") =
      conflicting "a CTA's threads" ∧
    msg (kern "sm_100a" ".reqntid 128 .reqntid 128" "") = "" := by
  native_decide

/-! ## Clusters in `x`, `y` and `z` -/

/-- Two wrong readings of a CTA's rank in clusters of shape `e` on a grid `g`: clusters of consecutive CTAs (the
reading along `x` alone, `c` modulo the cluster's size) and ranks `y` fastest. -/
def consecutiveRank (e : Nat × Nat × Nat) (c : Nat) : Nat := c % PTX.vol e

def yFastestRank (g e : Nat × Nat × Nat) (c : Nat) : Nat :=
  let (x, y, z) := pos g c
  y % e.2.1 + e.2.1 * (x % e.1 + e.1 * (z % e.2.2))

/-- A kernel in clusters of `shape`, reading `%cluster_ctarank`, `%clusterid.x`, `%clusterid.y`, `%cluster_ctaid.x`
and `%cluster_ctaid.y` (`sregOf`) into its first five registers, and holding a shared word `x`. -/
def blockKern (shape : String) : String := kern "sm_100a" (".reqnctapercluster " ++ shape) "  .reg .u32 %r<6>;
  .shared .align 4 .b32 x;
  mov.u32 %r1, %cluster_ctarank;
  mov.u32 %r2, %clusterid.x;
  mov.u32 %r3, %clusterid.y;
  mov.u32 %r4, %cluster_ctaid.x;
  mov.u32 %r5, %cluster_ctaid.y;
  mapa.shared::cluster.u32 %r0, x, 2;
  st.shared::cluster.u32 [%r0], %r1;"

/-- **A 2×2 cluster's ranks** (T397: "2×2 clusters of a 4×2 grid are rectangles with x-fast `%cluster_ctarank`
(CTA (0,1) is rank 2)"; T941's `x + y·nx`): on a 4×2 grid, CTAs 0–7 (`%ctaid` `(c mod 4, c / 4)`) have ranks
0 1 0 1 2 3 2 3, `%clusterid` (0,0) (0,0) (1,0) (1,0) (0,0) (0,0) (1,0) (1,0), `%cluster_ctaid` their remainders, their
clusters named 0 0 2 2 0 0 2 2 (each by its first CTA), 128 threads each; the launch is admitted at its directive's
shape and not along `x` or at one CTA, nor on a grid the shape does not tile. Clusters of consecutive CTAs give ranks 0 1 2 3 0 1 2 3
and ranks `y` fastest 0 2 0 2 1 3 1 3, both refuted here. -/
theorem blocks_ranks :
    (decodeKernelText (blockKern "2, 2, 1")).toOption.map (fun d =>
      let ℓ := launch (4, 2, 1) (2, 2, 1)
      ((List.range 8).map fun c =>
        ((List.range 5).map fun r => (ℓ.env d c 0).initial r, (ℓ.prog d).clu c, (ℓ.env d c 0).cluSize))) =
      some ([([0, 0, 0, 0, 0], 0, 128), ([1, 0, 0, 1, 0], 0, 128), ([0, 1, 0, 0, 0], 2, 128),
        ([1, 1, 0, 1, 0], 2, 128), ([2, 0, 0, 0, 1], 0, 128), ([3, 0, 0, 1, 1], 0, 128), ([2, 1, 0, 0, 1], 2, 128),
        ([3, 1, 0, 1, 1], 2, 128)].map fun (vs, k, n) => (vs.map some, k, n)) ∧
    [admitted (blockKern "2, 2, 1") (4, 2, 1) (2, 2, 1), admitted (blockKern "2, 2, 1") (4, 2, 1) (1, 1, 1),
      admitted (blockKern "2, 2, 1") (4, 2, 1) (4, 1, 1), admitted (blockKern "2, 2, 1") (4, 3, 1) (2, 2, 1)] =
      [some true, some false, some false, some false] ∧
    (List.range 8).map (consecutiveRank (2, 2, 1)) = [0, 1, 2, 3, 0, 1, 2, 3] ∧
    (List.range 8).map (yFastestRank (4, 2, 1) (2, 2, 1)) = [0, 2, 0, 2, 1, 3, 1, 3] := by
  native_decide

/-- In three dimensions (T941's 2×2×2 shape): on a 4×2×2 grid of 2×2×2 clusters, CTA 13 (`%ctaid` (1, 1, 1)) has
rank 7 and CTA 6 ((2, 1, 0)) rank 2 of the cluster named 2; in a 1×4 cluster (SGLang's M ≤ 16 shape) CTA 4 of a 2×4
grid ((0, 2)) has rank 2. -/
theorem blocks_3d :
    let K : Clusters := ⟨(4, 2, 2), (2, 2, 2)⟩
    let K' : Clusters := ⟨(2, 4, 1), (1, 4, 1)⟩
    (K.rank 13, K.rank 6, K.cta 6 0, K'.rank 4, K'.cta 4 0, K'.cta 0 2) = (7, 2, 2, 2, 0, 4) := by
  decide

/-- **`mapa` to rank 2 is the CTA one row down** (`blockKern`'s `mapa … x, 2` then its `st.shared::cluster`): from
CTA 0 the address names CTA 4's `x` (`%ctaid` (0, 1)), from CTA 3 ((3, 0), rank 1) CTA 6's ((2, 1)); clusters of
consecutive CTAs would name CTAs 2 and 2, ranks `y` fastest CTAs 1 and 3. -/
theorem blocks_mapa :
    (decodeKernelText (blockKern "2, 2, 1")).toOption.map (fun d =>
      let ℓ := launch (4, 2, 1) (2, 2, 1)
      [0, 3].map fun c =>
        let env := ℓ.env d c 0
        (env.mapa (env.window + sharedBase) 2).bind (env.locate .cluster 4)) =
      some [some (.byte "x" (some (4, none)) 0), some (.byte "x" (some (6, none)) 0)] := by
  native_decide

/-- A paired kernel in 2×2 clusters (`tcgen05`'s `.cta_group::2`), holding a shared word `x`. -/
def pairedBlock : String := kern "sm_100a" ".reqnctapercluster 2, 2, 1" "  .reg .u32 %r;
  .shared .align 8 .b64 x;
  mapa.shared::cluster.u32 %r, x, 0;
  tcgen05.relinquish_alloc_permit.cta_group::2.sync.aligned;"

/-- **A 2×2 cluster's pairs are its rows** (ranks differing in the last bit, S:41076–41077): on a 4×2 grid CTA 0's
peer is CTA 1, CTA 4's ((0, 1), rank 2) CTA 5, CTA 5's CTA 4, CTA 6's CTA 7, each pair sharing one allocator word (`Env.alloc`)
and handing over through its even CTA (`Pair.hand`); CTA 5's own rank, read off its window (`Env.rank`), is 3, and its rank-2 shared address names CTA 4's
byte, the pair's even member. Ranks `y` fastest would pair CTA 0 with CTA 4. -/
theorem blocks_pairs :
    (decodeKernelText pairedBlock).toOption.map (fun d => (d.paired, d.peers)) = some (true, true) ∧
    (decodeKernelText pairedBlock).toOption.map (fun d =>
      [0, 4, 5, 6].map fun c => ((launch (4, 2, 1) (2, 2, 1)).env d c 0).pair.map fun p =>
        ((p.peer (.cell c 1 2) : Option Loc), (p.hand : Loc))) =
      some [some (some (.cell 1 1 2), .hand 0), some (some (.cell 5 1 2), .hand 4), some (some (.cell 4 1 2), .hand 4),
        some (some (.cell 7 1 2), .hand 6)] ∧
    (decodeKernelText pairedBlock).toOption.map (fun d => [0, 4, 5, 6].map fun c =>
      (((launch (4, 2, 1) (2, 2, 1)).env d c 0).alloc, ((launch (4, 2, 1) (2, 2, 1)).env d c 0).side)) =
      some [(some (.alloc 0 2), 0), (some (.alloc 4 2), 0), (some (.alloc 4 2), 1), (some (.alloc 6 2), 0)] ∧
    (decodeKernelText pairedBlock).toOption.map (fun d =>
      let env := (launch (4, 2, 1) (2, 2, 1)).env d 5 0
      (env.rank env.window, (env.mapa (env.window + sharedBase) 2).bind (env.locate .cluster 8))) =
      some (some 3, some (.byte "x" (some (4, none)) 0)) ∧
    yFastestRank (4, 2, 1) (2, 2, 1) 4 ^^^ 1 = yFastestRank (4, 2, 1) (2, 2, 1) 0 := by
  native_decide

/-- A `try_cancel` with `.multicast::cluster::all` in 2×2 clusters. -/
def cancelBlock : String := kern "sm_100a" ".reqnctapercluster 2, 2, 1" "  .shared .align 16 .b8 h[16];
  .shared .align 8 .b64 mb;
  clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.multicast::cluster::all.b128 [h], [mb];"

/-- A successful response naming the CTA at `(x, y, 0)` (D75's fields, `clcField`). -/
def success (x y : Nat) : Nat := 2 ^ clcSuccess + x + y * 2 ^ 32

/-- **A response names its cluster by its first CTA** (S:30342–30343, D75): on a 4×4 grid of 2×2 clusters, the success
naming CTA (2, 2), CTA 10, cancels the cluster named 10, the one holding CTA 15 ((3, 3)); one naming (2, 3) or (3, 2),
a CTA of rank 2 or 1, names no cluster's first CTA, so the launch gives no such response; `::all` reaches the
cluster's four ranks (`Env.everyCta`). Clusters of four consecutive CTAs would take CTA 10 for rank 2 of the cluster of CTAs 8–11, and
the reading along `x` would refuse `x = 2` for want of `x mod 4 = 0`. -/
theorem blocks_cancel :
    (decodeKernelText cancelBlock).toOption.map (fun d =>
      let ℓ := launch (4, 4, 1) (2, 2, 1)
      let P := ℓ.prog d
      ([success 2 2, success 2 3, success 3 2].map P.answer, P.clu 15, (ℓ.env d 15 0).everyCta)) =
      some ([some (some 10), none, none], 10, 15) ∧
    consecutiveRank (2, 2, 1) 10 = 2 := by
  native_decide

#print axioms admitted_spec
#print axioms rank_domain
#print axioms targets
#print axioms explicit_target
#print axioms stated
#print axioms one_decode
#print axioms cancel_lands
#print axioms tiles
#print axioms pairs
#print axioms routes_agree
#print axioms mixed_groups
#print axioms two_extents
#print axioms reqntid_repeat
#print axioms blocks_ranks
#print axioms blocks_3d
#print axioms blocks_mapa
#print axioms blocks_pairs
#print axioms blocks_cancel

end Lachesis.Tests.ClusterLaunch
