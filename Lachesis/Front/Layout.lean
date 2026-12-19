import Front.Module

/-!
# Layout and launch

This module lays out a module's variables (`buildLayout`), checks a launch against an entry's directives
(`checkLaunchDirectives`), and builds a litmus file's launch (`LitmusFile.buildLaunch`).
-/

namespace Lachesis.PTX

/-! ## Variables laid out, threads placed -/

/-- A launch's dimensions: the grid in CTAs, the block in threads, and the cluster shape where the host gives one. -/
structure LaunchConfig where
  grid : Nat × Nat × Nat := (1, 1, 1)
  block : Nat × Nat × Nat := (1, 1, 1)
  cluster : Option (Nat × Nat × Nat) := none
  deriving DecidableEq, Repr, Inhabited

/-- An extent's size, the product of its components: a CTA's threads, or a grid's or a cluster's CTAs
(S:49040–49043, S:49083–49085, S:49982–49984). -/
@[simp] def vol : Nat × Nat × Nat → Nat
  | (x, y, z) => x * y * z

/-- `off` rounded up to a multiple of `align`. Its caller passes an `align` of at least 1 (`buildLayout`'s
`placeAlign`). -/
def alignUp (off align : Nat) : Nat :=
  ((off + align - 1) / align) * align

/-- A variable's number of elements: 1 for a scalar, the product of an array's extents (S:4133–4155), and zero for
an array with an omitted extent, such as an unsized `.extern .shared` array, whose bytes the launch gives
(`Front/Kernel.lean`'s `KDecoded.vars`). -/
def VarShape.elemCount : VarShape → Nat
  | .scalar => 1
  | .array dims => (dims.map (·.getD 0)).prod

/-- A declared variable's slot in its state space (S:2808–3321, S:4262–4270): its offset among the CTA's `.shared`
variables (0 for a variable of another space, whose slot `Vars.of` gives), its size and alignment, and its
initializer's bytes in order from the variable's first byte. -/
structure VarSlot where
  varId : Nat
  space : Space
  offset : Nat
  byteSize : Nat
  align : Nat
  /-- Each byte has eight bits (S:6815). -/
  initBytes : List (Fin 256)
  deriving DecidableEq, Repr

/-- The size of one CTA's part of the cluster's shared window. The shared address `a` of the cluster's CTA of rank
`r` is `r·2^24 + a`, in that CTA's own window and in the cluster's alike; the `.shared::cta` window lies within the
`.shared::cluster` one (S:3285–3286). PTX leaves the encoding unstated (S:20546–20550). In the ptxas versions recorded,
a CTA's own shared address and `mapa`'s result carry the rank in bits 24–31, rank 0 in an ordinary launch (T941). -/
def ctaSharedWindow : Nat := 2 ^ 24

/-- The layout of a loaded `.ptx` entry or litmus test: each variable's slot, and the `.shared` bytes per CTA. -/
structure MemLayout where
  slots : Array VarSlot
  sharedBytesPerCta : Nat
  deriving DecidableEq, Repr

/-- The low bytes of an integer initializer, least significant first (S:2578–2589, D-LE). -/
private def packLittleEndianBytes (elemBytes : Nat) (v : Int) : List (Fin 256) :=
  let u := ofInt (elemBytes * 8) v
  (List.range elemBytes).map fun i => ⟨bits u (i * 8) 8, Nat.mod_lt _ (by decide)⟩

/-- Lay out the declared `.shared`, `.global`, `.param` and `.local` variables (S:4262–4270), a `.shared` one only
where an instruction names it (`named`). External declarations must be shared (`Front.checkVarDecls`, S:49837–49840).
They go in the order ptxas 12.9 and 13.3 use (compared over a thousand
programs with `cuobjdump -sass`; no hardware record): the `.weak` and `.visible` variables, then the others in the
order of `decls` (the readers give the entry's declarations before the module's), then the `.extern` array. Each sits
at a multiple of its alignment and of its type's natural alignment, a declared alignment below the natural one being
raised (S:4262–4270). The `.extern` array sits at a multiple of 16 at least: after 12 bytes of variables, at 0x410 for
`.align 1` to `.align 16` and at 0x420 for `.align 32`. ptxas places an unnamed variable after all of these (with `a`,
`u` and `b` declared and `u` unnamed, `b` sits at 0x404), and the model lays it out nowhere. So an access running past
the last named variable names no byte and is undefined, where the machine may reach the unnamed variable's bytes (a
stricter reading).
Not covered: a named `.extern .shared` declaration other than one array with an omitted extent. T1011 records where
the machines place one such window, not how two share it: CUDA aliases them at one base, which naming bytes by variable
would split into two locations. And ptxas 13.3 keeps a sized one in declaration order, "ignoring extern qualifier",
where the window goes last (as compiled; `litmus/admission/sized-extern-shared-array-not-covered`). -/
def buildLayout (decls : List VarDecl) (named : List Nat) : Except String MemLayout := do
  -- the `.extern .shared` window goes after the static variables, wherever it is declared (T1011)
  let link := fun l => decls.filter (·.linkage == l)
  let decls := link .exported ++ link .none ++ link .extern
  let ext := decls.flatMap fun d => if d.linkage == .extern then
    d.items.filter (named.contains ·.varId) else []
  if ext.length > 1 || ext.any (·.shape != .array [none]) then
    throw "not covered: .extern .shared declarations other than one unsized array (T1011)"
  let mut shOff := 0
  let mut slots : Array VarSlot := #[]
  for d in decls do
    if d.ty == .pred then throw "refused: a .pred variable outside the register state space (S:4101)"
    let elemBytes := d.ty.width / 8 * d.vec
    let al := d.align.getD elemBytes
    if al == 0 || (al &&& (al - 1)) != 0 then
      throw s!"alignment {al} is not a power of two (S:4262)"
    for item in d.items.filter fun i => d.space != .shared || named.contains i.varId do
      -- "a scalar takes a single value, while vectors and arrays take nested lists" (S:4161–4163). Only flat lists are
      -- parsed, so a flat list for a multi-dimensional or vector array fails. A one-dimensional array of scalars takes
      -- its list's length as an omitted extent (S:4147–4149); without an initializer, `elemCount` reads the extents.
      -- Open: a braced list for a scalar variable is laid out, though PTX and ptxas 13.3 reject it.
      let nestedList : Bool := match item.shape, item.init with
        | .array dims, .array _ => dims.length != 1 || d.vec != 1
        | _, _ => false
      if nestedList then
        throw "a flat initializer list for a multi-dimensional or vector array (PTX nests it, S:4162–4163; nested lists are not parsed)"
      let cnt := match item.shape, item.init with
        | .array [none], .array vs => vs.length
        | sh, _ => sh.elemCount
      let sz := cnt * elemBytes
      let placeAlign := max al (max elemBytes (if d.linkage == .extern then 16 else 1))
      let base := if d.space == .shared then alignUp shOff placeAlign else 0
      if d.space == .shared then shOff := base + sz
      if !(item.init matches .none) && d.space != .global then
        throw "initializer only permitted in .global/.const (S:4160)"
      let rawVals : List Int := match item.init with | .none => [] | .scalar v => [v] | .array vs => vs
      -- one value per scalar element, a vector's elements included (S:4160–4167); the rest take the default
      let w := d.ty.width / 8
      if rawVals.length > cnt * d.vec then
        throw s!"{rawVals.length} initializer values for {cnt * d.vec} elements (S:4160–4167)"
      slots := slots.push {
        varId := item.varId, space := d.space, offset := base,
        byteSize := sz, align := al, initBytes := rawVals.flatMap (packLittleEndianBytes w)
      }
  pure { slots := slots, sharedBytesPerCta := shOff }

/-- An entry directive's spelling, for a refusal that names it. -/
def EntryDir.spelling : EntryDir → String
  | .maxntid _ => ".maxntid" | .reqntid _ => ".reqntid" | .reqnctapercluster _ => ".reqnctapercluster"
  | .explicitcluster => ".explicitcluster" | .maxclusterrank _ => ".maxclusterrank"
  | .minnctapersm _ => ".minnctapersm" | .maxnreg _ => ".maxnreg"

/-- Two entry directives of the same kind with different values. -/
def EntryDir.clashes (d d' : EntryDir) : Bool := d.spelling == d'.spelling && d != d'

/-- Refuses, at decode, the incompatible pairs `.maxntid` with `.reqntid` (S:49095) and `.maxclusterrank` with
`.reqnctapercluster` (S:50062), a `.maxntid` of zero (S:49047–49053, S:46653–46659), and any entry directive stated
twice with different values, which no launch meets (PTX is silent, S:49030–50075; ptxas keeps the last). -/
def checkEntryDirectives (dirs : List EntryDir) : Except String Unit := do
  for d in dirs do
    match d with
    | .maxntid e =>
        if dirs.any (· matches .reqntid _) then
          throw "refused: .maxntid with .reqntid (S:49095)"
        if vol e == 0 then throw "refused: .maxntid with a zero extent (S:49047–49053, S:46653–46659)"
    | .maxclusterrank _ =>
        if dirs.any (· matches .reqnctapercluster _) then
          throw "refused: .maxclusterrank with .reqnctapercluster (S:50062)"
    | _ => pure ()
    if dirs.any (d.clashes ·) then
      throw s!"refused: {d.spelling} stated twice with different values, ptxas keeps the last (S:49030–50075)"

/-- **A launch's cluster**, after the entry's directives are checked against the launch `cfg`. It is the host's
shape where the host gives one (an explicit cluster launch); else the `.reqnctapercluster` directive's ("runtime will
use the specified values for configuring the launch if the same are not specified at launch time", S:49985–49986);
else one CTA, an implicit cluster launch's "default dimension 1x1x1" (S:1681–1685). The checks, after
`checkEntryDirectives`: a host's shape equals the directive's (S:49990–49992); the host or a directive gives one where
`.explicitcluster` is stated (S:50025–50027); the cluster has at most `.maxclusterrank` CTAs (S:50058–50060); the grid
is whole clusters (S:1690–1692); and the block meets `.maxntid` and `.reqntid` (S:49047–49050, S:49089–49091). -/
def checkLaunchDirectives (dirs : List EntryDir) (cfg : LaunchConfig) : Except String (Nat × Nat × Nat) := do
  checkEntryDirectives dirs
  let bThreads := vol cfg.block
  if bThreads == 0 then throw "launch block has 0 threads"
  let (gx, gy, gz) := cfg.grid
  if vol cfg.grid == 0 then throw "launch grid has 0 CTAs"
  let mut reqCluster : Option (Nat × Nat × Nat) := cfg.cluster
  let mut maxRank : Option Nat := none
  for d in dirs do
    match d with
    | .maxntid e =>
        if bThreads > vol e then
          throw s!"block threads {bThreads} exceeds .maxntid {vol e} (S:49047–49053)"
    | .reqntid e =>
        if cfg.block != e then
          throw s!"block {cfg.block} does not match .reqntid {e} (S:49085)"
    | .reqnctapercluster e =>
        if let some c := reqCluster then
          if c != e then throw s!"cluster {c} does not match .reqnctapercluster {e} (S:49952)"
        reqCluster := some e
    | .maxclusterrank n =>
        maxRank := some n
    | .explicitcluster | .minnctapersm _ | .maxnreg _ => pure ()
  if dirs.contains .explicitcluster && reqCluster.isNone then
    throw "refused: .explicitcluster on a launch with no cluster dimension, which fails (S:50025-50027)"
  let eff := reqCluster.getD (1, 1, 1)
  let (cx, cy, cz) := eff
  -- No zero extent divides an axis of the nonempty grid.
  if gx % cx != 0 || gy % cy != 0 || gz % cz != 0 then
    throw s!"grid {cfg.grid} not divisible by cluster {eff} (S:49952)"
  if let some mr := maxRank then
    if vol eff > mr then
      throw s!"cluster rank {vol eff} exceeds .maxclusterrank {mr} (S:50058–50060)"
  pure eff

/-- A litmus file's launch configuration and cluster extent (format: `Tools/Runner.lean`), its threads checked against
them: each place given once, within the grid and the block. -/
def LitmusFile.buildLaunch (L : LitmusFile) : Except String (LaunchConfig × (Nat × Nat × Nat)) := do
  let cfg : LaunchConfig := {
    grid := L.grid, block := (L.block, 1, 1),
    cluster := if L.cluster == (1, 1, 1) then none else some L.cluster
  }
  let cDims ← checkLaunchDirectives L.dirs cfg
  -- one thread runs at a place
  if (L.threads.map fun t => (t.cta, t.tid)).eraseDups.length != L.threads.length then throw "a thread place given twice"
  for t in L.threads do
    if t.cta ≥ vol L.grid then throw s!"thread CTA {t.cta} ≥ grid {L.grid}"
    if t.tid ≥ L.block then throw s!"thread TID {t.tid} ≥ block {L.block}"
  pure (cfg, cDims)

end Lachesis.PTX
