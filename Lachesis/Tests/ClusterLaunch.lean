import Proofs.Kit.Launch

/-!
# Cluster launches, decided

The front end reads a kernel's code at one cluster (`KDecoded.cluster`, `Front/Kernel.lean`'s module doc), and a
launch is held to it (`KLaunch.Admits`). Each rule is decided on both sides, on small kernels (and
programs where they fit); `Tests/ClusterLaunchFA4.lean` decides two of them on FlashAttention-4's
two-CTA kernel.

* **The rank domain** (`rank_domain`). A cluster of 1 to 32 CTAs is read, in `x`, `y` and `z`; one of 33, 64 or 257
  CTAs or of none is not covered: a rank is a bit of a CTA mask, 32 bits at most (S:45152–45154, `Env.rank`),
  and rank 256's `mapa.u32` address would not fit its destination (S:20536–20553). At 32 CTAs the last rank's address
  is found as that rank (`Env.rank`) and fits 32 bits.
* **Clusters in `x`, `y` and `z`** (`blocks_*`). A cluster is a block of CTAs tiling the grid (`Front.Clusters`): a
  CTA's rank its place in the block `x` fastest (T941, T397), `%clusterid` the quotient; `mapa`'s rank 2 in a 2×2
  cluster is the CTA one row down; the pairs are the block's rows; a `try_cancel` response names a cluster by its
  first CTA, whose `y` may be past 0. Each is decided against two wrong readings, ranks `y` fastest and clusters of
  consecutive CTAs (the reading along `x` alone), which give other values at the CTAs checked.
* **Targets are the premise's** (`targets`, `explicit_singleton`). Forms ptxas rejects at their target (`tcgen05`,
  `try_cancel`, `mapa`, the cluster directives) are read, as the premise that ptxas accepts the program covers them
  (`SURFACE.md`); a launch's stated cluster shape changes nothing of its program, so for a kernel with no
  `.reqnctapercluster` an explicit launch of one CTA a cluster is admitted wherever the implicit one is.
* **The launch states its cluster** (`stated`). A kernel read at clusters of 4 (its `.reqnctapercluster`) is admitted on
  a launch of that cluster, given by the host or, given none, by the directive (S:49983–49986), and not on clusters of
  2, so a launch whose device may form clusters of either size (a regular 2 and a preferred 4) is no launch of it
  (`KLaunch.cluster`'s premise). `.explicitcluster` with no directive needs the host's shape (S:50025–50027).
* **With no `.reqnctapercluster`, one CTA or a pair** (`stated`, `chosen`, `pairs`). A kernel with none is read at one
  CTA a cluster or, naming `.cta_group::2`, two, the front end's choice; a launch of another, which PTX
  leaves its host free to give (S:1681–1685), is not covered, though its directives admit it.
* **A paired kernel's peers** (`pairs`). `.cta_group::2` gives clusters of 2 CTAs, or the directive's even count, each
  rank with a peer; an odd cluster is refused, though ptxas 13.3 accepts it (S:41076–41077). A kernel paired only on
  its tensor copy has clusters of 2, its `tcgen05` unpaired (`KDecoded.paired`; `mixed_groups`).
* **Both routes read the same clusters** (`routes_agree`). A kernel's cluster and a litmus launch's are held to one
  rule (`Front.checkCluster`): 1 to 32 CTAs, an even number where a statement pairs CTAs.
* **Two `.reqnctapercluster`** (`two_extents`): two of different extents are refused in either order, as no launch
  equals both (S:49989–49991); two of one extent are read at it.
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

/-- A launch of `grid` CTAs of 32 threads in clusters `cl`, no arguments, allocations or tensor maps. -/
def launch (grid : Nat × Nat × Nat) (cl : Option (Nat × Nat × Nat)) : KLaunch :=
  { grid, block := (32, 1, 1), dyn := 0, args := [], allocs := [], cluster := cl }

/-- What `Admits` asks of such a launch of a kernel with no parameters: the grid's ranges and the directives' cluster. -/
theorem admits_iff {grid : Nat × Nat × Nat} {cl : Option (Nat × Nat × Nat)} {d : KDecoded} (hp : d.params = []) :
    (launch grid cl).Admits d ↔
      (0 < grid.1 ∧ grid.1 < 2 ^ 31 ∧ 0 < grid.2.1 ∧ grid.2.1 ≤ 65535 ∧ 0 < grid.2.2 ∧ grid.2.2 ≤ 65535) ∧
      (PTX.checkLaunchDirectives d.dirs { grid, block := (32, 1, 1), cluster := cl }).toOption =
        some d.cluster := by
  simp [KLaunch.Admits, launch, hp]
  intro hc
  have hg := pos_lt (checkLaunchDirectives_tiles _ _ _ hc).1
  simp [pos] at hg
  omega

/-- Whether a kernel with no parameters decodes, and then whether `Admits` holds of the launch (`admitted_spec`). -/
def admitted (text : String) (grid : Nat × Nat × Nat) (cl : Option (Nat × Nat × Nat)) : Option Bool :=
  match decodeKernelText text with
  | .ok d =>
    if d.params = [] then
      some (decide ((0 < grid.1 ∧ grid.1 < 2 ^ 31 ∧ 0 < grid.2.1 ∧ grid.2.1 ≤ 65535 ∧ 0 < grid.2.2 ∧
        grid.2.2 ≤ 65535) ∧
        (PTX.checkLaunchDirectives d.dirs { grid, block := (32, 1, 1), cluster := cl }).toOption =
          some d.cluster))
    else none
  | .error _ => none

theorem admitted_spec {text : String} {grid : Nat × Nat × Nat} {cl : Option (Nat × Nat × Nat)} {b : Bool}
    (h : admitted text grid cl = some b) :
    ∃ d, decodeKernelText text = .ok d ∧ ((launch grid cl).Admits d ↔ b = true) := by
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

/-- The message for a cluster the front end does not cover. -/
def notCovered : String :=
  "not covered: a cluster of no CTA or of more than 32 (a rank is a bit of a CTA mask, 32 bits at most, S:45152-45154; Env.rank)"

/-- A cluster of 32 CTAs, its last rank's `mapa`. -/
def ranks32 : String := kern "sm_100a" ".reqnctapercluster 32" "  .reg .u32 %r;
  .shared .align 16 .b8 x[16];
  mapa.shared::cluster.u32 %r, x, 31;"

/-- `oversizedText`, a cluster of 257 whose rank 256's address does not fit 32 bits, is not covered,
nor are 33 CTAs, 4×4×4 or none; 32 CTAs are read, rank 31's address found as rank 31, below `2^32`, and
admitted on a launch of one cluster of 32; a 2×2 cluster is read. -/
theorem rank_domain :
    ([".reqnctapercluster 257", ".reqnctapercluster 33", ".reqnctapercluster 4,4,4", ".reqnctapercluster 0",
      ".reqnctapercluster 2,0,1"].map fun dirs => msg (kern "sm_100a" dirs "")) = List.replicate 5 notCovered ∧
    msg (kern "sm_100a" ".reqnctapercluster 2,2,1" "") = "" ∧
    (decodeKernelText ranks32).toOption.map (fun d =>
      let env := (launch (32, 1, 1) (some (32, 1, 1))).env d 0 0
      (d.cluster, (env.mapa sharedBase 31).bind env.rank, (env.mapa sharedBase 31).map fun a => decide (a < 2 ^ 32))) =
      some ((32, 1, 1), some 31, some true) ∧
    admitted ranks32 (32, 1, 1) (some (32, 1, 1)) = some true := by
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
`.reqnctapercluster` and `.explicitcluster` at sm_80 ("requires .target sm_90 or higher"). A `.target` naming two
architectures is read too; ptxas 13.3 accepts this paired relinquish at `.target sm_90, sm_100a` (`-arch=sm_100a`). What the front end refuses stays
refused: a target of sm_75 or below, whose meaning it does not read (`checkTarget`). -/
theorem targets :
    [fence "sm_90", fence "sm_100", relinquish "sm_90a" "", copy "sm_90a", tryCancel "sm_90", mapa "sm_80",
      kern "sm_80" ".reqnctapercluster 2" "", kern "sm_80" ".explicitcluster" "", relinquish "sm_90, sm_100a" ""].map
      msg = List.replicate 9 "" ∧
    msg (fence "sm_75") ≠ "" := by
  native_decide

/-- **A launch's stated cluster shape is not its program's** (`prog_ignores_cluster`): `KLaunch.prog`
reads the cluster the code is read at (`KDecoded.cluster`), never `KLaunch.cluster`, which only `Admits` checks. -/
theorem explicit_singleton (ℓ : KLaunch) (d : KDecoded) (c : Option (Nat × Nat × Nat)) :
    ({ ℓ with cluster := c } : KLaunch).prog d = ℓ.prog d := rfl

/-- So for a kernel with no `.reqnctapercluster`, an explicit launch of one CTA a cluster is admitted wherever the
implicit one is, at sm_80 as at sm_90 (`sm80ExplicitSingleton`: which device runs a target is the
premise's). -/
theorem explicit_target :
    [admitted (kern "sm_80" "" "") (2, 1, 1) none, admitted (kern "sm_80" "" "") (2, 1, 1) (some (1, 1, 1)),
     admitted (kern "sm_90" "" "") (2, 1, 1) none, admitted (kern "sm_90" "" "") (2, 1, 1) (some (1, 1, 1))] =
      [some true, some true, some true, some true] := by
  native_decide

/-! ## The launch states its cluster -/

/-- On a grid of 4 CTAs: a kernel read at clusters of 4 (`.reqnctapercluster 4`) is admitted on a launch giving none, the
directive giving it (S:49983–49986; `directive_resolves`), or 4, and not 2; a paired kernel with no
directive, read at 2, on 2 alone; an unpaired one, read at 1, on none or 1 and not 2; and an `.explicitcluster` one only
where the host gives a shape (`regularAndPreferredViews`: neither kernel's launch can be the other's
shape; `explicitLaunchWithoutHostCluster`). -/
theorem stated :
    [(kern "sm_100a" ".reqnctapercluster 4" "", none), (kern "sm_100a" ".reqnctapercluster 4" "", some (2, 1, 1)),
     (kern "sm_100a" ".reqnctapercluster 4" "", some (4, 1, 1)),
     (relinquish "sm_100a" "", none), (relinquish "sm_100a" "", some (4, 1, 1)), (relinquish "sm_100a" "", some (2, 1, 1)),
     (kern "sm_100a" "" "", none), (kern "sm_100a" "" "", some (1, 1, 1)), (kern "sm_100a" "" "", some (2, 1, 1)),
     (kern "sm_100a" ".explicitcluster" "", none), (kern "sm_100a" ".explicitcluster" "", some (1, 1, 1))].map
      (fun (t, cl) => admitted t (4, 1, 1) cl) =
      [some true, some false, some true, some false, some false, some true, some true, some true, some false,
       some false, some true] := by
  native_decide

/-- **A directive-less kernel's cluster is the front end's choice, not PTX's** (`paired_default`): such a
kernel leaves its cluster to the host (S:1681–1685), and its directives admit a launch of clusters of 2 or 4 alike; the
front end reads it at one cluster, 1 or, paired, 2, so `stated`'s other launches are not covered. -/
theorem chosen :
    ([kern "sm_100a" "" "", relinquish "sm_100a" ""].map fun s => (decodeKernelText s).toOption.map fun d =>
      (d.cluster, ([2, 4] : List Nat).all fun k =>
        (PTX.checkLaunchDirectives d.dirs { grid := (4, 1, 1), block := (32, 1, 1), cluster := some (k, 1, 1) }).toOption ==
          some (k, 1, 1))) = [some ((1, 1, 1), true), some ((2, 1, 1), true)] := by
  native_decide

/-- A cluster must tile `x` (`xMustTileSeparately`): clusters of 2 on a grid of 3×2 are not admitted, on 4×2
they are, CTA 5 (`%ctaid` (1, 1)) at rank 1 of the cluster named by its first CTA, 4, its cluster's round homed there
(`tiledLaunch`). -/
theorem tiles :
    admitted (kern "sm_100a" ".reqnctapercluster 2" "") (3, 2, 1) (some (2, 1, 1)) = some false ∧
    admitted (kern "sm_100a" ".reqnctapercluster 2" "") (4, 2, 1) (some (2, 1, 1)) = some true ∧
    (decodeKernelText (kern "sm_100a" ".reqnctapercluster 2" "  .reg .u32 %r;
  mov.u32 %r, %cluster_ctarank;")).toOption.map (fun d =>
      let ℓ := launch (4, 2, 1) (some (2, 1, 1))
      ((ℓ.prog d).clu 5, (ℓ.env d 5 0).initial 0, (ℓ.env d 5 0).cluSize, (ℓ.prog d).home (Loc.cround ((ℓ.prog d).clu 5) 0))) =
      some (4, some 1, 64, 4) := by
  native_decide

/-! ## A paired kernel's peers -/

/-- A paired kernel's cluster is 2 CTAs, or the directive's even count, its last rank with a peer; an odd count is
refused by name, though ptxas 13.3 accepts it (`pairedDirectiveCases`; `odd3.ptx`). A copy paired by its `.cta_group::2` alone gives clusters of 2,
`tcgen05` unpaired (`copyOnlyUsesPair`). -/
theorem pairs :
    ([relinquish "sm_100a" ".reqnctapercluster 1", relinquish "sm_100a" ".reqnctapercluster 3",
      relinquish "sm_100a" ".reqnctapercluster 4", relinquish "sm_100a" ""].map fun s =>
      (decodeKernelText s).toOption.map fun d =>
        (d.cluster, d.paired, (peerCta ⟨d.cluster, d.cluster⟩ (PTX.vol d.cluster - 1)).isSome)) =
      [none, none, some ((4, 1, 1), true, true), some ((2, 1, 1), true, true)] ∧
    msg (relinquish "sm_100a" ".reqnctapercluster 3") =
      "refused: .cta_group::2 in a cluster of an odd number of CTAs, whose last rank has no peer (S:41076-41077)" ∧
    (decodeKernelText (copy "sm_100a")).toOption.map (fun d =>
      (d.cluster, d.paired, ((launch (2, 1, 1) (some (2, 1, 1))).env d 0 0).mapa 0 1 |>.isSome)) =
      some ((2, 1, 1), false, true) := by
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
`tcgen05` names `.cta_group::1` decodes at clusters of 2 (any statement's group, `decodeKernelText`'s `pairs`) with
its `tcgen05` unpaired (the `tcgen05` statements' group, `kernelGroup`). -/
theorem mixed_groups :
    (decodeKernelText (mixed "sm_100a")).toOption.map (fun d => (d.cluster, d.paired)) = some ((2, 1, 1), false) := by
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

/-- The message for a paired cluster of an odd number of CTAs. -/
def oddPaired : String :=
  "refused: .cta_group::2 in a cluster of an odd number of CTAs, whose last rank has no peer (S:41076-41077)"

/-- `relinquish`'s statement, paired. -/
def paired : String := "  tcgen05.relinquish_alloc_permit.cta_group::2.sync.aligned;\n"

/-- **A kernel and a litmus launch are held to one rule** (`checkCluster`): clusters of 33 or 64 CTAs, or of 4×4×4, are
not covered, the kernel's by its `.reqnctapercluster` and the litmus launch's by its `cluster` line; a paired cluster
of 3 is refused on both; of 3 unpaired, or of 4 paired, or of 32, both read. Before, the litmus route read a cluster of
64 and a paired one of 3 (`e-cluster64`, `f-odd-paired`, each then judged bad, undefined). Wrong readings
separated: an odd cluster refused unpaired too (3 unpaired); the size bound on one route alone (33, 64). -/
theorem routes_agree :
    ([(".reqnctapercluster 33", "33 1 1"), (".reqnctapercluster 64", "64 1 1"), (".reqnctapercluster 4,4,4", "4 4 4")].map
      fun (k, l) => (msg (kern "sm_100a" k ""), lmsg (oneCluster l ""))) =
      List.replicate 3 (notCovered, notCovered) ∧
    (msg (relinquish "sm_100a" ".reqnctapercluster 3"), lmsg (oneCluster "3 1 1" paired)) = (oddPaired, oddPaired) ∧
    ([(kern "sm_100a" ".reqnctapercluster 3" "", oneCluster "3 1 1" ""),
      (relinquish "sm_100a" ".reqnctapercluster 4", oneCluster "4 1 1" paired),
      (kern "sm_100a" ".reqnctapercluster 32" "", oneCluster "32 1 1" "")].map fun (k, l) => (msg k, lmsg l)) =
      List.replicate 3 ("", "") := by
  native_decide

/-! ## Two `.reqnctapercluster` -/

/-- A paired relinquish under two `.reqnctapercluster` directives (`twoDirs`). -/
def twoDirs (dirs : String) : String := relinquish "sm_100a" dirs

/-- **Two extents, refused in either order** (`order_matters`, kept as its witness; question 2, a check must-fix 1): two `.reqnctapercluster` of different extents are refused by the one rule for a
repeated entry directive (`checkEntryDirectives`, `EntryDir.clashes`), as no launch meets both (ptxas 13.3 keeps the
last; PTX is silent, S:49030–50075), though ptxas accepts both orders; before, `2` then `3` decoded at clusters of 2 and
`3` then `2` was refused as an odd paired cluster; no launch of either was admitted. Two of one extent are read at it. -/
theorem two_extents :
    msg (twoDirs ".reqnctapercluster 2 .reqnctapercluster 3") =
      "refused: .reqnctapercluster stated twice with different values, ptxas keeps the last (S:49030–50075)" ∧
    msg (twoDirs ".reqnctapercluster 3 .reqnctapercluster 2") =
      "refused: .reqnctapercluster stated twice with different values, ptxas keeps the last (S:49030–50075)" ∧
    (decodeKernelText (twoDirs ".reqnctapercluster 2 .reqnctapercluster 2")).toOption.map (·.cluster) = some (2, 1, 1) := by
  native_decide

/-- **A repeated entry directive, refused by name** (a check must-fix 1): one rule (`EntryDir.clashes`) refuses any
entry directive stated twice with different values. A `.reqntid` of 128 then 256 is refused (ptxas 13.3 keeps the last,
0x100; two differing `.reqntid` would each demand `block == e`, admitting no launch); an equal repeat still reads. -/
theorem reqntid_repeat :
    msg (kern "sm_100a" ".reqntid 128 .reqntid 256" "") =
      "refused: .reqntid stated twice with different values, ptxas keeps the last (S:49030–50075)" ∧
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
shape and not along `x`, nor on a grid the shape does not tile. Clusters of consecutive CTAs give ranks 0 1 2 3 0 1 2 3
and ranks `y` fastest 0 2 0 2 1 3 1 3, both refuted here. -/
theorem blocks_ranks :
    (decodeKernelText (blockKern "2, 2, 1")).toOption.map (fun d =>
      let ℓ := launch (4, 2, 1) (some (2, 2, 1))
      (d.cluster, (List.range 8).map fun c =>
        ((List.range 5).map fun r => (ℓ.env d c 0).initial r, (ℓ.prog d).clu c, (ℓ.env d c 0).cluSize))) =
      some ((2, 2, 1), [([0, 0, 0, 0, 0], 0, 128), ([1, 0, 0, 1, 0], 0, 128), ([0, 1, 0, 0, 0], 2, 128),
        ([1, 1, 0, 1, 0], 2, 128), ([2, 0, 0, 0, 1], 0, 128), ([3, 0, 0, 1, 1], 0, 128), ([2, 1, 0, 0, 1], 2, 128),
        ([3, 1, 0, 1, 1], 2, 128)].map fun (vs, k, n) => (vs.map some, k, n)) ∧
    [admitted (blockKern "2, 2, 1") (4, 2, 1) (some (2, 2, 1)), admitted (blockKern "2, 2, 1") (4, 2, 1) none,
      admitted (blockKern "2, 2, 1") (4, 2, 1) (some (4, 1, 1)), admitted (blockKern "2, 2, 1") (4, 3, 1) none] =
      [some true, some true, some false, some false] ∧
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
      let ℓ := launch (4, 2, 1) (some (2, 2, 1))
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
peer is CTA 1, CTA 4's ((0, 1), rank 2) CTA 5, CTA 5's CTA 4, CTA 6's CTA 7, each pair handing over through its even
CTA (`Pair.hand`); CTA 5's own rank, read off its window (`Env.rank`), is 3, and its rank-2 shared address names CTA 4's
byte, the pair's even member. Ranks `y` fastest would pair CTA 0 with CTA 4. -/
theorem blocks_pairs :
    (decodeKernelText pairedBlock).toOption.map (fun d => (d.paired, d.cluster)) = some (true, (2, 2, 1)) ∧
    (decodeKernelText pairedBlock).toOption.map (fun d =>
      [0, 4, 5, 6].map fun c => ((launch (4, 2, 1) (some (2, 2, 1))).env d c 0).pair.map fun p =>
        ((p.peer (.alloc c) : Option Loc), (p.hand : Loc))) =
      some [some (some (.alloc 1), .hand 0), some (some (.alloc 5), .hand 4), some (some (.alloc 4), .hand 4),
        some (some (.alloc 7), .hand 6)] ∧
    (decodeKernelText pairedBlock).toOption.map (fun d =>
      let env := (launch (4, 2, 1) (some (2, 2, 1))).env d 5 0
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
a CTA of rank 2 or 1, names no cluster's first CTA, so the launch gives no such response; the `::all` mask is the
cluster's four ranks. Clusters of four consecutive CTAs would take CTA 10 for rank 2 of the cluster of CTAs 8–11, and
the reading along `x` would refuse `x = 2` for want of `x mod 4 = 0`. -/
theorem blocks_cancel :
    (decodeKernelText cancelBlock).toOption.map (fun d =>
      let P := (launch (4, 4, 1) (some (2, 2, 1))).prog d
      ([success 2 2, success 2 3, success 3 2].map P.answer, P.clu 15,
        d.body.filterMap fun p => match p.2 with | .tryCancel _ _ (some (.imm m)) => some m | _ => none)) =
      some ([some (some 10), none, none], 10, [15]) ∧
    consecutiveRank (2, 2, 1) 10 = 2 := by
  native_decide

#print axioms admitted_spec
#print axioms rank_domain
#print axioms targets
#print axioms explicit_singleton
#print axioms explicit_target
#print axioms stated
#print axioms chosen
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
