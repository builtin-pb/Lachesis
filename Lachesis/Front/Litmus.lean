import Front.Prog

/-!
# A litmus file read into a program

A litmus file (the runner's format, `Tools/Runner.lean`'s module doc) names its threads, each with its own body, and its
launch, where a kernel's text gives one body and leaves the launch open (`Prog.lean`, `Kernel.lean`). Its declarations
and bodies are read, laid out and assembled as a kernel's are (`readLitmus`). No kernel's claim (`KernelClaim`) rests on
this module.
-/

namespace Lachesis.Front

/-! ## The header -/

/-- A litmus file's tensor map line,
`tensormap VAR = TENSOR .type dims {..} strides {..} box {..} steps {..} [im2col lower {..} upper {..} pixels N]
swizzle none|32|64|128 [atom 32|64]` (`Tools/Runner.lean`). The launch places the map at the `.param` variable `var`
(`Env.tmap`), whose first 128 bytes are its bits (`mapBits`), over the `.global` variable `tensor`. It holds the element
type (`.b 4` for `.b4x16`) and its padding (`Tmap.pad`: `.b4x16_p64` is `.b 4` with 8), the sizes, the strides from axis
1 in bytes, the box and traversal strides (`Axis`), an im2col map's lower and upper corners and pixels per column
(`Im2col`), the swizzle's span (16 for none) and its atom (16 where the line gives none). -/
structure TmapDecl where
  var : String
  tensor : String
  ty : PTX.Ty
  pad : Nat := 0
  dims : List Nat
  strides : List Nat
  box : List Nat
  steps : List Nat
  im2col : Option (List Int × List Int × Nat) := none
  span : Nat
  atom : Nat
  deriving DecidableEq, Repr

/-- A litmus file as read (`readHeader`): the launch, `grid` and `cluster` in `x`, `y` and `z` and `block` in `x`, the
last line of each kind winning; the architecture (`arch`; a second `arch` line is refused); the variables in order, each
flagged `true` if a `local` line declares it and `false` if a `decl` line does; the entry directives and tensor maps,
each in file order; the `local` registers; the threads, each its CTA and thread index (`thread CTA TID`) with its body;
and the `launch` and `alias` lines. A launch, numbered in file order, has its device, its prerequisites, those
that may be in flight when it starts (`Front.Launched`), and the place of its first thread; a file of one launch has none. An
alias is a `.global` variable's name, and the one whose bytes it names at another address; named by several `alias`
lines, it is a multimem address, of one memory for each (S:6848–6849). The outcome a test asks about
and its expectations belong to the checker (`Runner.testOf`). -/
structure LitmusFile where
  grid : Nat × Nat × Nat
  block : Nat
  cluster : Nat × Nat × Nat
  arch : Option Nat
  vars : List (Bool × Decl)
  dirs : List PTX.EntryDir
  tmaps : List TmapDecl
  regs : List Decl
  threads : List ((Nat × Nat) × List BItem)
  launches : List (Nat × List Nat × List Nat × Nat)
  aliases : List (String × String)

/-! ## The decoded program -/

/-- A decoded thread: its CTA and its launch, which holds its index in its CTA (`Env.tid`). -/
structure Thr where
  cta : Nat
  env : Env Reg Loc

/-- A decoded program. -/
structure Decoded where
  /-- The threads, in file order. -/
  threads : List Thr
  /-- Every byte of the program's variables, with its initial value: `some n` for a global's or parameter's byte, its
  initializer's or else 0, a tensor map's 128 bytes the litmus launch's encoding of it (`mapBits`); `none`, leftover
  contents, for a shared or `.local` byte (S:2915, S:4177–4179). -/
  bytes : List (Loc × Option Nat)
  /-- What the host fixes of the launches, where the file has `launch` or `alias` lines. -/
  host : Option (HostProgram Nat Loc) := none
  /-- The launch's clusters (`readLitmus`: the `grid` and `cluster` lines or `.reqnctapercluster`,
  S:49952). -/
  clusters : Clusters

/-! ## Tensor maps -/

/-- The bits a litmus launch reads as a map (`Env.mapOf`), a choice of its own, as it chooses addresses (D-LAY): from
bit 0, the global address (64 bits), the rank and the padding (4 bits each), the swizzle's span and its atom (8 bits
each), each axis's size and stride (32 and 64 bits), then, past the first 64 bytes, each axis's box and step (32 bits
each), as the B300's maps hold the box's byte count there (T1069, T1120), and from bit 888 an im2col map's flag, its
pixels per column (32 bits) and its lower corners from bit 921 and its upper ones from bit 969 (16 bits each, two's
complement, `W` first), and the elements axis 0 counts as one from bit 1017 (7 bits); a rank outside [1, 5] reads no map.
An edit of a map it reads (`Tmap.set`) cuts its field to the field's width, so where the edit gives a map, it reads that
map in `mapBits`'s bits. An outcome that reads a map's bytes is this launch's, as one that reads an address is: the B300
places the fields elsewhere (T1583). -/
def mapOfBits (n : Nat) : Option Tmap := do
  let r := bits n 64 4
  guard (1 ≤ r ∧ r ≤ 5)
  let corner := fun i => toInt 16 (bits n (921 + 16 * i) 16)
  let im2col := if bits n 888 1 = 1 then
    some ⟨([0, 1, 2].map corner).take (r - 2), ([3, 4, 5].map corner).take (r - 2), bits n 889 32⟩ else none
  pure { base := bits n 0 64, span := bits n 72 8, atom := bits n 80 8, im2col, pack := bits n 1017 7, pad := bits n 68 4,
         axes := (List.range r).map fun i =>
           { size := bits n (88 + 96 * i) 32, stride := bits n (120 + 96 * i) 64, box := bits n (568 + 64 * i) 32,
             step := bits n (600 + 64 * i) 32 } }

/-- The bits in which `mapOfBits` reads a map whose fields fit their widths: the litmus launch's encoding (D-LAY). -/
def mapBits (m : Tmap) : Nat :=
  m.base % 2 ^ 64 + 2 ^ 64 * (m.axes.length % 2 ^ 4) + 2 ^ 68 * (m.pad % 2 ^ 4) + 2 ^ 72 * (m.span % 2 ^ 8) +
    2 ^ 80 * (m.atom % 2 ^ 8) + 2 ^ 1017 * (m.pack % 2 ^ 7) +
    (m.axes.zipIdx.map fun (a, i) => 2 ^ (88 + 96 * i) * (a.size % 2 ^ 32 + 2 ^ 32 * (a.stride % 2 ^ 64)) +
      2 ^ (568 + 64 * i) * (a.box % 2 ^ 32 + 2 ^ 32 * (a.step % 2 ^ 32))).sum +
    (m.im2col.map fun c => 2 ^ 888 + 2 ^ 889 * (c.pixels % 2 ^ 32) +
      ((c.lower.take 3).zipIdx.map fun (x, i) => 2 ^ (921 + 16 * i) * ofInt 16 x).sum +
      ((c.upper.take 3).zipIdx.map fun (x, i) => 2 ^ (969 + 16 * i) * ofInt 16 x).sum).getD 0

/-- A declared tensor map (`TmapDecl`) where the launch places it: at its `.param` variable's generic address
(`paramGeneric`), over its `.global` variable, with axis 0 in containers of `8 / gcd 8 w` elements of `w` bits, or 16
where padded (S:4419–4420), whose size is its stride. Refused: a tensor outside `.global` (S:4382–4383, S:22224–22274,
S:22305–22306; T1434). Not covered: a `.param` variable smaller than the map's 128 bytes (S:5522–5524); an element type
the copy does not move raw (S:4390–4396: `.tf32` is rounded, the 6-bit types padded otherwise); a tensor or a box of a
part of a container along axis 0, which the host's API refuses; and anything but one size, box and step per axis and a
stride per axis past 0. A map that fails `Tmap.Ok` has no copy (`Tmap.bytes`), nor does one of more than five axes,
since a copy gives at most five coordinates (S:4388, S:22305–22308). -/
def tmapOf (V : Vars) (d : TmapDecl) : Except String (Nat × Tmap) := do
  let raw : List PTX.Ty := [.b 4, .b 32, .b 64, .u 8, .u 16, .u 32, .s 32, .u 64, .s 64, .f Float.f16 1, .f Float.bf16 1,
    .f Float.f32 1, .f Float.f64 1]
  let n := d.dims.length
  let pack := if d.pad = 0 then 8 / Nat.gcd 8 d.ty.width else 16
  let some t := V.vars.find? fun v => v.name == d.tensor && v.space == .global |
    throw "refused: a tensor map over a variable outside .global (S:4382–4383, S:22224–22274, S:22305–22306; T1434)"
  let some p := V.vars.find? (·.name == d.var) | throw "not covered: a tensor map's variables"
  if p.space != .param || p.size < 128 || !raw.contains d.ty || d.box.length != n ||
    d.steps.length != n || d.strides.length + 1 != n ||
    [d.dims, d.box].any (·.headD 0 % pack != 0) then
    throw s!"not covered: tensor map {p.name}"
  let axes := ((((d.dims.modifyHead (· / pack)).zip (d.ty.width * pack / 8 :: d.strides)).zip
    (d.box.modifyHead (· / pack))).zip d.steps).map fun (((n, s), x), q) => ⟨n, s, x, q⟩
  let im2col := d.im2col.map fun (lower, upper, pixels) => ⟨lower, upper, pixels⟩
  pure (paramGeneric + p.base, { base := t.base, axes, span := d.span, atom := d.atom, im2col, pack, pad := d.pad })

/-! ## Reading the file -/

/-- The words of a litmus file's header line. -/
def words (raw : String) : List String :=
  ((raw.replace "\t" " ").splitOn " ").map (·.trimAscii.toString) |>.filter (· != "")

/-- A litmus file's line as its reader takes it: none for a blank line or a comment, else whether it is indented (a
thread body's) and its text. -/
def lineOf (raw : String) : Option (Bool × String) :=
  let line := raw.trimAscii.toString
  if line.isEmpty || line.startsWith "#" then none else some (raw.startsWith " " || raw.startsWith "\t", line)

/-- The tokens of a line, or the error. -/
def toks (s : String) : Except String (List Tok) := match lex s with
  | some ts => pure ts
  | none => throw s!"lex: {s}"

def readHeader (src : String) : Except String LitmusFile := do
  let mut grid := (1, 1, 1)
  let mut block := 1
  let mut cluster := (1, 1, 1)
  let mut arch : Option Nat := none
  let mut dirs : Array PTX.EntryDir := #[]
  let mut threads : Array ((Nat × Nat) × List BItem) := #[]
  let mut cur : Option (Nat × Nat × Array String) := none
  let mut decls : Array (Bool × Decl) := #[]   -- `decl` (`false`) and `local` (`true`) variables, in order
  let mut regs : Array Decl := #[]
  let mut tmaps : Array TmapDecl := #[]
  let mut launches : Array (Nat × List Nat × List Nat × Nat) := #[]
  let mut aliases : Array (String × String) := #[]
  -- the current thread, its indented lines read as a body
  let close : Nat × Nat × Array String → Except String ((Nat × Nat) × List BItem) := fun (c, t, ls) => do
    let ts ← toks ("\n".intercalate ls.toList)
    let (b, r) ← bodyOf (ts ++ [.punct '}'])   -- a thread's body ends with its lines
    if !r.isEmpty then throw "a thread body's unmatched }"
    pure ((c, t), b)
  for raw in src.splitOn "\n" do
    let some (indented, line) := lineOf raw | continue
    if indented then
      match cur with
      | some (c, t, ls) => cur := some (c, t, ls.push line)
      | none => throw s!"indented line outside thread: `{line}`"
      continue
    if let some th := cur then threads := threads.push (← close th)
    cur := none
    let ws := words raw
    let head := ws.headD ""
    -- kept, not read; the outcome and its expectations are the checker's (`Runner.testOf`)
    if ["name", "records", "status", "note", "expect", "program", "reads", "values", "final"].contains head then continue
    let rest := (line.drop head.length).toString.trimAscii.toString
    match ws with
    | ["grid", n] => grid := (← natOf n, 1, 1)
    | ["grid", x, y, z] => grid := (← natOf x, ← natOf y, ← natOf z)
    | ["block", n] => block := ← natOf n
    | ["cluster", n] => cluster := (← natOf n, 1, 1)
    | ["cluster", x, y, z] => cluster := (← natOf x, ← natOf y, ← natOf z)
    | ["arch", n] =>
      if arch.isSome then throw "an arch given twice"
      let a ← natOf n
      checkTarget s!"sm_{a}" s!"arch {n}"
      arch := some a
    | ["alias", y, x] => aliases := aliases.push (y, x)
    | "launch" :: dev :: opts =>
      let (after, early) := opts.span (· != "early")
      let ks : String → List String → Except String (List Nat) := fun
        | _, [] => pure []
        | kw, k :: ks => if k == kw && !ks.isEmpty then ks.mapM natOf else
          throw s!"bad line `{line}`: launch DEVICE [after LAUNCH…] [early LAUNCH…]"
      let (ps, fs) := (← ks "after" after, ← ks "early" early)
      if launches.isEmpty && !threads.isEmpty then throw "a thread before the first launch line"
      if (ps ++ fs).any (launches.size ≤ ·) then throw s!"`{line}` names a launch not before it"
      let flight := fun (p : Nat) => (launches[p]?).elim [] (·.2.2.1)
      if let some q := (ps.flatMap flight).find? (!ps.contains ·) <|> (fs.flatMap flight).find? (!fs.contains ·) then
        throw s!"not covered: `{line}`, a launch after one that launch {q} may be in flight for, not after {q} alike (HostProgram)"
      let dev ← natOf dev
      if fs.any (fun p => (launches[p]?).map (·.1) != some dev) then
        throw s!"not covered: `{line}`, a launch started early after one on another device (D-FAIR)"
      launches := launches.push (dev, ps, fs, threads.size)
    | ["thread", c, t] => cur := some (← natOf c, ← natOf t, #[])
    | "decl" :: _ | "local" :: _ =>
      let (d, r) ← Decl.of true (← toks rest)
      if r != [.punct ';'] then throw s!"trailing tokens in `{line}`"
      if d.space == "reg" then
        if head == "decl" then throw "`decl` cannot declare `.reg`"
        regs := regs.push d
      else if head == "local" && d.space == "param" then
        throw "not covered: a local .param declaration outside a thread body (S:3084-3087)"
      else decls := decls.push (head == "local", d)
    | "directive" :: _ =>
      match ← toks rest with
      | .word d :: ts => do
        let (xs, r) ← natsOf ts
        if !r.isEmpty then throw s!"trailing tokens in `{line}`"
        dirs := dirs.push (← dirOf d xs)
      | _ => throw s!"unknown directive `{rest}`"
    | "tensormap" :: _ =>
        let bad := s!"bad tensormap `{rest}`"
        let ts ← toks rest
        let group : String → List Tok → Except String (List Nat × List Tok) := fun kw ts => match ts with
          | .word k :: .punct '{' :: r =>
            if k != kw then throw bad else do
              let (ns, r) ← natsOf r
              match r with
              | .punct '}' :: r' => pure (ns, r')
              | _ => throw bad
          | _ => throw bad
        let .word v :: .punct '=' :: .word t :: .word tyS :: r := ts | throw bad
        let some (ty, pad) := (match tyS with   -- packed, and padded in shared memory (S:4415–4422)
          | ".b4x16" => some (.b 4, 0) | ".b4x16_p64" => some (.b 4, 8)
          | _ => (PTX.types.lookup (tyS.drop 1).toString).map (·, 0)) | throw bad
        let (dims, r) ← group "dims" r
        let (strides, r) ← group "strides" r
        let (box, r) ← group "box" r
        let (steps, r) ← group "steps" r
        let int : List Tok → Except String (Int × List Tok) := fun
          | .word w :: ts => do pure (← (parseIntLit? w).elim (throw bad) pure, ts)
          | _ => throw bad
        let ints : String → List Tok → Except String (List Int × List Tok) := fun kw ts => match ts with
          | .word k :: .punct '{' :: r => if k != kw then throw bad else do
              let (ns, r) ← commas int r
              match r with
              | .punct '}' :: r' => pure (ns, r')
              | _ => throw bad
          | _ => throw bad
        let (im2col, r) ← match r with
          | .word "im2col" :: r => do
            let (lo, r) ← ints "lower" r
            let (hi, r) ← ints "upper" r
            let .word "pixels" :: .word n :: r := r | throw bad
            let some n := n.toNat? | throw bad
            pure (some (lo, hi, n), r)
          | r => pure (none, r)
        if (r.reverse matches .word "nan" :: .word "fill" :: _) || (r matches .word "swizzle" :: .word "96" :: _) then
          throw s!"refused: a tensor map's fill or swizzle mode: tensormap {rest}"
        let some (span, atom) := (match r with
          | [.word "swizzle", .word "none"] => some (16, 16)
          | [.word "swizzle", .word n] => n.toNat?.map (·, 16)
          | [.word "swizzle", .word n, .word "atom", .word a] => do
              let a ← a.toNat?; if a == 16 then none else pure (← n.toNat?, a)
          | _ => none) | throw bad
        tmaps := tmaps.push { var := v, tensor := t, ty, pad, dims, strides, box, steps, im2col, span, atom }
    | _ => throw s!"unknown litmus line `{line}`"
  if let some th := cur then threads := threads.push (← close th)
  let (locals, modules) := decls.toList.partition (·.1)
  checkVarDecls (modules.map (·.2)) (regs.toList ++ locals.map (·.2)) (threads.toList.flatMap (·.2))
  pure { grid, block, cluster, arch, vars := decls.toList, dirs := dirs.toList, tmaps := tmaps.toList, regs := regs.toList,
         threads := threads.toList, launches := launches.toList, aliases := aliases.toList }

/-- The litmus file format gives each thread four implicit register declarations `%r<32>`, `%rd<32>`, `%p<16>`
and `%f<16>`. Their lengths are part of the format. Their names expand from zero (S:4283–4298). -/
def litmusRegDecls : List Decl :=
  [("%r", .b 32, 32), ("%rd", .b 64, 32), ("%p", .pred, 16), ("%f", .f Float.f32 1, 16)].map fun (x, ty, n) =>
    { space := "reg", ty, items := (List.range n).map fun j => { name := s!"{x}{j}", ranged := true } }

/-- A litmus file decoded: its program with its variables, the file as read, and what it read with a
warning (`Warned`). -/
structure LitmusRead where
  d : Decoded
  V : Vars
  L : LitmusFile
  warned : Warned

/-- A litmus text decoded. The runner's kernel is one block, inside the module's. The kernel's block holds the `local`
declarations, the runner's registers and every thread body, so a body's top-level declarations are in scope in the
bodies after it; the module's block holds the `decl` ones. A `thread c t` line's thread is at `pos grid c` in the grid
(`x` fastest) and at `(t, 0, 0)` in its CTA. A thread's warpgroup is the threads the file places in its CTA's aligned
group of `wgThreads` threads. The launch is one PTX allows the directives, as a kernel's is (`PTX.Launchable`). The
program stands for a module whose address size is 64: a litmus file has no module directives, so `decodeKernelText`'s
check (S:48416–48426) does not apply, and the front end's generic windows are 64-bit (`cvta`, `sharedGeneric`). Likewise
it stands for a target `checkTarget` accepts, above sm_75 (`arch a` is the target `sm_a`, `readHeader`). Its `arch` line
names the device, which fixes only an MMA's arithmetic (`Env.arch`, D15). Its grid's `%gridid` is 0, one launch's
(`KLaunch.gridid`); each warp's leader is its lowest lane, and the cache policies are
`cachePolicies` (the checker tries the others, `Runner.searchOf`). Where `launch` lines give several launches (`HostProgram`), the file's one grid numbers the CTAs of
all of them, each cluster in one launch; `%ctaid` and the like are read in that grid. -/
def readLitmus (text : String) : Except String LitmusRead := do
  let L ← readHeader text
  PTX.conflict L.dirs
  -- the file's cluster, else the directive's, else an implicit launch's one CTA (S:1681–1685)
  let some cluster := (if L.cluster == (1, 1, 1) then none else some L.cluster) <|> PTX.reqCluster L.dirs <|>
      (if L.dirs.contains .explicitcluster then none else some (1, 1, 1)) |
    throw "refused: .explicitcluster on a launch with no cluster dimension, which fails (S:50025-50027)"
  let ((vars, bodies), _) := (do pure (← L.vars.mapM fun (k, d) => do pure (k, ← apart d),
    ← L.threads.mapM (apartIn ·.2)) : StateM (List String) _).run []
  let used := launchedUsedOf bodies.flatten
  let (sreg, initial) := launchedSlots used
  let (top, n) ← (litmusRegDecls ++ L.regs).foldlM (fun (acc, n) d => do
    let rs ← regNamesOf d n
    pure (acc ++ rs, n + rs.length)) (([] : Frame), initial.regs.length)
  Frame.once top
  -- the variables a `local` line declares, in the kernel's block, and those a `decl` line does, in the module's
  let (locals, mods) := (vars.partition (·.1)).map (·.map (·.2)) (·.map (·.2))
  let ds := locals ++ bodies.flatMap bodyVars ++ mods
  let regNames := (litmusRegDecls ++ L.regs).flatMap (·.items.map (·.name))
  let V ← Vars.of ds (← namedOf ds regNames bodies.flatten)
  let K : Clusters := ⟨L.grid, cluster⟩
  let stmts := bodies.flatten.filterMap fun | .stmt s => some s | _ => none
  registerPool L.dirs (some L.block) stmts
  let paired ← kernelGroup stmts
  if ¬ PTX.Launchable L.dirs (needsPeers stmts) L.grid (L.block, 1, 1) cluster then
    throw "refused: a launch PTX or the entry's directives do not allow (`PTX.Launchable`)"
  let places := L.threads.map (·.1)
  if places.eraseDups.length != places.length then throw "a thread place given twice"
  if places.any fun (c, t) => c ≥ PTX.vol L.grid || t ≥ L.block then throw "a thread outside the grid or the block"
  let E : Names := { name := fun _ => none, sreg, dependent := !L.launches.isEmpty || !L.aliases.isEmpty }
  let modFrame := mods.flatMap (varFrame V)
  let kernel := locals.flatMap (varFrame V) ++ top
  let step := fun (acc : List Body × Nat × Nat × Frame) (b : List BItem) => do
    let (bs, k, nb, f) := acc
    let (b, k, nb, f) ← readBody E V [f, modFrame] k b nb
    pure (bs ++ [b], k, nb, f)
  let ((bs, _), st) ← ((bodies.foldlM step ([], n, 1, kernel) : DM _)).run initial
  let (code, starts) ← codeOf bs
  let ctas := (places.map (·.1)).eraseDups
  let maps ← L.tmaps.mapM fun d => tmapOf V d
  if (maps.map (·.1)).eraseDups.length != maps.length then throw "not covered: two tensor maps for one variable"
  let arch := L.arch.getD Env.b300
  for (_, i) in code do
    if let .mmaSync m k a b acc sat .. := i then
      if (Numerics.Key.sync a b acc m k sat arch).check.toOption.isNone then
        throw s!"refused: mma.sync path unmeasured on arch {arch} (D15; S:34102-34310)"
  -- the launches: each thread's, each cluster's, and a start where it has prerequisites (`startAfter`)
  let own := (List.range places.length).map fun i => (L.launches.filter (·.2.2.2 ≤ i)).length - 1
  if (List.range L.launches.length).any (!own.contains ·) then throw "a launch with no thread"
  let launchOf := ((places.zip own).map fun ((c, _), k) => (K.clu c, k)).eraseDups
  if (launchOf.map (·.1)).eraseDups.length != launchOf.length then throw "a cluster in two launches"
  let global := fun (x : String) => (V.vars.find? (·.name == x)).bind fun v => if v.space == .global then some v else none
  for (y, x) in L.aliases do
    match global y, global x with
    | some v, some w => if v.size != w.size || (L.aliases.map (·.1)).contains x || v.init != [] || L.aliases.count (y, x) != 1 then
        throw s!"bad line `alias {y} {x}`: two .global variables of one size, the first uninitialized, the line given once"
    | _, _ => throw s!"bad line `alias {y} {x}`: no such .global variables"
  let host : Option (HostProgram Nat Loc) := if L.launches.isEmpty && L.aliases.isEmpty then none else some
    { launch := fun c => (launchOf.lookup c).getD 0, device := fun k => (L.launches[k]?).elim 0 (·.1),
      prereqs := fun k => (L.launches[k]?).elim [] (·.2.1), inFlight := fun k => (L.launches[k]?).elim [] (·.2.2.1),
      mapped := if L.aliases.isEmpty then none else some fun
        | .heap i b => match L.aliases[i]? with
          | some (y, x) => (.byte x none b, L.aliases.findIdx (·.1 == y) + 1)
          | none => (.heap i b, 0)
        | l => (l, 0) }
  -- an aliasing variable's byte, one for each of its `alias` lines, by the line's number: an ordinary access names it
  -- where there is one, and only a `multimem` one where there are several (S:6848–6852)
  let lines : Loc → List Loc := fun
    | .byte y none b => (L.aliases.zipIdx.filter (·.1.1 == y)).map (.heap ·.2 b)
    | _ => []
  let held := own.map fun k => (L.launches[k]?).any fun (_, ps, fs, _) => !(ps ++ fs).isEmpty
  let threads := ((places.zip starts).zip held).map fun (((cta, tid), e), held) =>
    let here := places.filter (·.1 == cta)
    let warps := (here.map (·.2 / 32)).eraseDups.length
    let cluSize := (places.filter fun th => K.clu th.1 == K.clu cta).length
    let wgLanes := ((here.filter (·.2 / wgThreads == tid / wgThreads)).map fun th => 2 ^ (th.2 % wgThreads)).sum
    let env := threadEnv K (L.block, 1, 1) 0 cta tid code e (used.map (·.2)) (fun w al n =>
        (V.locateIn K cta tid w al n).bind fun l => match lines l with | [] => some l | [l] => some l | _ => none)
      arch maps mapOfBits paired warps cluSize wgLanes
      (fun _ => 0) cachePolicies.contains
    let env := { env with multi := (List.range L.aliases.length).map fun j al n => do
      let ls := lines (← V.locateIn K cta tid (.sp .global) al n)
      if 1 < ls.length then ls[j]? else none }
    { cta, env := if held then startAfter env else env : Thr }
  let bytes := V.vars.flatMap fun v => match v.space with
    | .shared => ctas.flatMap fun k => (List.range v.size).map fun b => (Loc.byte v.name (some (k, none)) b, none)
    | .local => places.flatMap fun (c, t) => (List.range v.size).map fun b => (Loc.byte v.name (some (c, some t)) b, none)
    | _ => (List.range v.size).map fun b => (Loc.byte v.name none b,
      match (L.tmaps.zip maps).find? (·.1.var == v.name) with
      | some (_, _, m) => if b < 128 then some (bits (mapBits m) (8 * b) 8) else some (v.initByte b)
      | none => some (v.initByte b))
  pure ⟨{ threads, bytes, clusters := K, host }, V, L, st.warned⟩

end Lachesis.Front
