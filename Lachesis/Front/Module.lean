import Front.Instr

/-!
# Declarations and entry directives

What a module's text declares, as the readers (`Decl.lean`) build it and the layout (`Vars.of`) and the launch take it: a
variable or register declaration (`Decl`), and an entry's directives (`EntryDir`) with what PTX asks of a launch
(`Launchable`), and its target with the devices that run it (`Target.Runs`).
-/

namespace Lachesis.Front

/-- One declared name after range expansion (S:4283–4298), with its array extents (`[]` a scalar, `none` an omitted one,
S:4133–4155) and its initializer's values in order, if it has one (S:4160–4199). -/
structure Item where
  name : String
  /-- A variable's name in the layout (`apart`). -/
  id : String := name
  /-- Whether a register range declared it (`rangeKey`). -/
  ranged : Bool := false
  dims : List (Option Nat) := []
  init : Option (List Int) := none
  deriving DecidableEq, Repr

/-- A declaration (S:2808–3321, S:4113–4270): its linkage, `.reg` or a state space, its alignment, vector arity (2 or 4
for `.v2` or `.v4`, else 1, S:4113–4132) and type, and its names. -/
structure Decl where
  linkage : Option String := none
  space : String
  align : Option Nat := none
  vec : Nat := 1
  ty : PTX.Ty
  items : List Item
  deriving DecidableEq, Repr

/-- The alignment PTX guarantees a declared variable: its `.align`, or its type's or whole vector's size (S:4262–4270). -/
def Decl.alignment (d : Decl) : Nat := d.align.getD (d.ty.width / 8 * d.vec)

end Lachesis.Front

namespace Lachesis.PTX

/-! ## Entry directives -/

/-- An `.entry`'s performance-tuning and cluster directives (S:49037–49349, S:49952–50070). `.maxntid`, `.reqntid`
and `.reqnctapercluster` take a 1-D, 2-D or 3-D extent, kept as `(x, y, z)` with each omitted component 1, so its total
is the product of the components given (S:49040–49043, S:49083–49085, S:49982–49984). -/
inductive EntryDir
  | maxntid (e : Nat × Nat × Nat)
  | reqntid (e : Nat × Nat × Nat)
  | reqnctapercluster (e : Nat × Nat × Nat)
  | explicitcluster
  | maxclusterrank (n : Nat)
  | minnctapersm (n : Nat)
  | maxnreg (n : Nat)
  deriving DecidableEq, Repr, BEq

/-- An extent's size, the product of its components: a CTA's threads, or a grid's or a cluster's CTAs
(S:49040–49043, S:49083–49085, S:49982–49984). -/
@[simp] def vol : Nat × Nat × Nat → Nat
  | (x, y, z) => x * y * z

/-- The size of one CTA's part of the cluster's shared window. The shared address `a` of the cluster's CTA of rank
`r` is `r·2^24 + a`, in that CTA's own window and in the cluster's alike; the `.shared::cta` window lies within the
`.shared::cluster` one (S:3285–3286). PTX leaves the encoding unstated (S:20546–20550). In the ptxas versions recorded,
a CTA's own shared address and `mapa`'s result carry the rank in bits 24–31, rank 0 in an ordinary launch (T941). -/
def ctaSharedWindow : Nat := 2 ^ 24

/-- What an entry directive limits. Two directives on one thing conflict unless they are equal (`conflict`): `.maxntid`
"cannot be used in conjunction with" `.reqntid` (S:49095), nor `.maxclusterrank` with `.reqnctapercluster` (S:50062). -/
def EntryDir.limits : EntryDir → String
  | .maxntid _ | .reqntid _ => "a CTA's threads" | .maxclusterrank _ | .reqnctapercluster _ => "a cluster's CTAs"
  | .explicitcluster => "the launch" | .minnctapersm _ => "an SM's CTAs" | .maxnreg _ => "a thread's registers"

/-- Refuses two different directives on one thing (`EntryDir.limits`): those PTX keeps apart, and one stated twice with
different values, on which PTX is silent (S:49030–50075) and of which ptxas keeps the last. -/
def conflict (dirs : List EntryDir) : Except String Unit := do
  if let some d := dirs.find? fun d => dirs.any fun d' => d != d' && d.limits == d'.limits then
    throw s!"refused: two different entry directives on {d.limits} (S:49095, S:50062; stated twice, S:49030–50075, ptxas keeps the last)"

/-- Whether CTAs of shape `block`, in clusters of shape `cluster`, meet an entry directive: at most `.maxntid`'s threads
(S:49047–49053), exactly `.reqntid`'s shape (S:49089–49091), exactly `.reqnctapercluster`'s (S:49990–49992), at most
`.maxclusterrank`'s CTAs (S:50058–50060). The others ask nothing of a launch whose cluster is given. -/
def EntryDir.Meets (block cluster : Nat × Nat × Nat) : EntryDir → Prop
  | .maxntid e => vol block ≤ vol e
  | .reqntid e => block = e
  | .reqnctapercluster e => cluster = e
  | .maxclusterrank n => vol cluster ≤ n
  | .explicitcluster | .minnctapersm _ | .maxnreg _ => True

instance (b c : Nat × Nat × Nat) (d : EntryDir) : Decidable (d.Meets b c) := by
  cases d <;> unfold EntryDir.Meets <;> infer_instance

/-- **What PTX asks of a launch** of a grid of CTAs of shape `block` in clusters of shape `cluster`: a CTA and a thread
at least; whole clusters (S:1690–1692); an even number of CTAs in each where a statement pairs them (`peers`,
`Front.needsPeers`), the last rank of an odd number having no peer (S:41076–41077; ptxas 13.3 accepts it); and what the
entry's directives ask (`EntryDir.Meets`). Not covered: a cluster of more than 32 CTAs, a rank being a bit of a CTA mask
of at most 32 bits (S:45152–45154, `Env.rank`); PTX states no number for the most CTAs a cluster may hold
(S:1690–1691). -/
def Launchable (dirs : List EntryDir) (peers : Bool) (grid block cluster : Nat × Nat × Nat) : Prop :=
  0 < vol grid ∧ 0 < vol block ∧ (cluster.1 ∣ grid.1 ∧ cluster.2.1 ∣ grid.2.1 ∧ cluster.2.2 ∣ grid.2.2) ∧
    vol cluster ≤ 32 ∧ (peers → 2 ∣ vol cluster) ∧ ∀ d ∈ dirs, d.Meets block cluster

instance (dirs : List EntryDir) (p : Bool) (g b c : Nat × Nat × Nat) : Decidable (Launchable dirs p g b c) := by
  unfold Launchable; infer_instance

/-- A module's target architecture, `sm_<n>`, by its suffix (S:47958–47971). -/
inductive Target | a (n : Nat) | f (n : Nat) | plain (n : Nat)
  deriving DecidableEq, Repr

/-- A device of architecture `arch` runs a text of the target (S:47975–47992, Table 70): an "a" target's "on the
specified architecture only", an "f" target's "only on later generation devices in the same family", `sm_10x` and so on,
and a plain one's "on later generation devices", each on its own too, but for the `sm_12x` family, which the front end
does not read (`Front.checkTarget`). -/
def Target.Runs (arch : Nat) : Target → Prop
  | .a n => arch = n
  | .f n => n ≤ arch ∧ arch / 10 = n / 10
  | .plain n => n ≤ arch ∧ arch / 10 ≠ 12

instance (arch : Nat) (t : Target) : Decidable (t.Runs arch) := by cases t <;> unfold Target.Runs <;> infer_instance

/-- The cluster an entry's `.reqnctapercluster` gives a launch that states none (S:49985–49986). -/
def reqCluster (dirs : List EntryDir) : Option (Nat × Nat × Nat) :=
  dirs.findSome? fun | .reqnctapercluster e => some e | _ => none

end Lachesis.PTX
