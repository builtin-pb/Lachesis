import Front.Table
import Front.Decl
import Front.Loop
import Front.Kernel

/-!
# A kernel read from its text

The front end end to end, for a kernel (`decodeKernelText`); a litmus file is read by the same readers (`Litmus.lean`).
Declarations, bodies and statements are read by the declaration reader (`Decl.lean`) and the table (`Table.lean`, with
its entries in `Compute.lean`, `Memory.lean` and `Async.lean`), and loops by the pass over the decoded lines
(`Loop.lean`). Variables are laid out by `Vars.of` (`Decode.lean`), and the code is assembled by `Loop.lean`'s `codeOf`.
No typed copy of PTX's statements is made.

* **Registers** are block-scoped (S:26277–26280). A statement reads the declarations of its block and the blocks
  around it, innermost first, a declaration counting from its line. ptxas does the same: an inner block's use before
  its own declaration writes the outer register (`cuobjdump -sass`). A launched special register (`launchedNames`) is
  a register numbered first, in order of use. Declaring the name of a special register the front end reads
  (`launchedNames`, `varying`) as a register, variable or parameter is refused by name (`itemOf`). ptxas reads a
  register so named as the special register until it is written (`.reg .b32 %clock;` then `add.u32 %r1, %clock, 1`
  adds to `SR_CLOCKLO`; after `mov.u32 %clock, 5`, `mov.u32 %r1, %clock` gives 5), and a variable so named as the
  variable, which neither scope reading gives.
* **Labels** are block-scoped too (inline assembly declares its own in braces). A branch names the label of its
  innermost block declaring that name, and a label's key is its name and its block.
-/

namespace Lachesis.Front

/-! ## The variables' names -/

/-- A declaration, its variables' names in the layout given (`Item.id`): a name declared before (`seen`), as in an outer
block (S:26277–26280), stands for another variable, which is named apart by its place among the declarations. -/
def apart (d : Decl) : StateM (List String) Decl := do
  let items ← d.items.mapM fun i => modifyGet fun seen =>
    ({ i with id := if seen.contains i.name then s!"{i.name}@{seen.length}" else i.name }, i.name :: seen)
  pure { d with items }

/-- Whether a body's declaration is laid out: not its registers, nor its calls' `.param` variables (`Bind.frame`). -/
def Decl.laid (d : Decl) : Bool := d.space != "reg" && d.space != "param"

/-- A body's variable declarations named apart (`apart`). -/
def apartIn (items : List BItem) : StateM (List String) (List BItem) :=
  items.mapM fun | .decl d => if d.laid then .decl <$> apart d else pure (.decl d) | it => pure it

/-- The words a body's statements name, in order. -/
def bodyWords (items : List BItem) : List String :=
  items.flatMap fun | .stmt st => st.words | _ => []

/-- The variables of `ds` the bodies `items` name, found by their words, each by its name in the layout. Of the `.shared`
ones the layout places only these (`Vars.of`). Refused by name: a `.shared` variable whose name another declaration also
takes (another variable's; `others`, the names declared around the bodies; or a body's register, call argument or label),
since a word may then name the other (S:26277–26280), and ptxas places the unnamed variable elsewhere. -/
def namedOf (ds : List Decl) (others : List String) (items : List BItem) : Except String (List String) := do
  let vars := ds.flatMap (·.items)
  let names := vars.map (·.name) ++ others ++ items.flatMap fun
    | .decl d =>
      if d.laid then [] else d.items.map (·.name)
    | .label l | .targets l _ => [l]
    | _ => []
  let shared := (ds.filter (·.space == "shared")).flatMap fun d => d.items.map (·.name)
  if let some x := shared.find? fun x => names.count x > 1 then
    throw s!"refused: the .shared variable {x}, its name declared again (S:26277-26280)"
  let words := bodyWords items
  pure ((vars.filter fun i => words.contains i.name).map (·.id))

/-- Whether a statement reads the cluster's shared window (`windowOf`), whose size is the cluster's CTA count's
(S:47253–47254): `cvta` (S:19528–19614) or `isspacep` (S:19469–19477) at `.shared::cluster`, `isspacep.global`, the
generic space outside it and the `.local` window, and, with no state space, `mapa` (`Front.mapa`) and the mbarrier
forms whose generic address is in it (`mbMem`): `expect_tx`, `complete_tx` and `tcgen05.commit`. -/
def Stmt.clusterWindow (s : Stmt) : Bool :=
  let generic := !s.op.any (·.startsWith "shared")
  match s.op with
  | "cvta" :: q => q.contains "shared::cluster"
  | "isspacep" :: q => q.contains "shared::cluster" || q.contains "global"
  | "mapa" :: _ | "mbarrier" :: "expect_tx" :: _ | "mbarrier" :: "complete_tx" :: _ | "tcgen05" :: "commit" :: _ => generic
  | _ => false

/-- The fixed special registers the statements read, each once in order of use (`PTX.launched`): those they name, and
`%cluster_nctarank` where a statement reads the cluster's shared window, whose size it gives (`Stmt.clusterWindow`,
`spaceWindow`). -/
def launchedUsedOf (items : List BItem) : List (String × PTX.SReg) :=
  ((items.flatMap fun i => bodyWords [i] ++ match i with
      | .stmt st => if st.clusterWindow then ["%cluster_nctarank"] else []
      | _ => []).filterMap fun s => (PTX.launched.lookup s).map (s, ·)).eraseDups

/-- The launched special registers' names and the decoder state for the first register slots, indexed by `used` as in
`threadEnv`. -/
def launchedSlots (used : List (String × PTX.SReg)) : (String → Option Reg) × DState :=
  (fun s => used.findIdx? (·.1 == s), { regs := (List.range used.length).map some })

/-! ## Scopes and bodies -/

/-- A block's declarations, each name with what it stands for. -/
abbrev Frame := List (String × Bind)

/-- A register frame from a declaration, the same in a body or on a litmus `local` line, a range's element under its
name in the range (`rangeKey`). Binders are scalar. A vector register cannot bind its name as that of a single element
(S:4115–4118, S:5683–5697). -/
def regNamesOf (d : Decl) (n : Nat) : Except String Frame := do
  if d.vec != 1 then throw "not covered: a vector register (S:4115-4118)"
  pure (d.items.zipIdx.map fun (i, j) => ((if i.ranged then rangeKey i.name else none).getD i.name, .reg (n + j) d.ty))

/-- What a spelling names in a block's frame: its own declaration, or the element of a range its numeral names
(`rangeKey`, S:4283–4298); never both, one block declaring no name twice (`Frame.once`). -/
def Frame.named (fr : Frame) (s : String) : Option Bind :=
  (List.lookup s fr).orElse fun _ => (rangeKey s).bind (List.lookup · fr)

/-- A declaration's variables, each declared name with its variable in the layout. Only variables laid out are included: a
`.shared` one no statement names is not (`Vars.of`). -/
def varFrame (V : Vars) (d : Decl) : Frame :=
  d.items.filterMap fun i => (V.vars.find? (·.name == i.id)).map fun v => (i.name, .var v)

/-- Checks a block's names `xs`: one declaration per name (ptxas: "Duplicate definition"). It is checked on a body's
register and variable declarations in each of its blocks, on the module's variables and the selected entry's name
(`checkVarDecls`), and on a litmus file's runner and `local` registers. Open: a second declaration that ptxas rejects is
not refused among an entry's parameters or between them and the body's top level, among a litmus file's `local`
variables or between them and its registers, or between a label and another name of its block. -/
def onceEach {m : Type → Type} [Monad m] [MonadExcept String m] (xs : List String)
    (message : String → String := fun x => s!"{x} declared twice in one block (ptxas: \"Duplicate definition\")") :
    m Unit := do
  if let some x := xs.find? fun x => xs.count x > 1 then throw (message x)

/-- Checks a block's frame: one declaration per name (`onceEach`), a range's element (S:4283–4298) counted under each
spelling that names it (`Frame.named`), the first name declared twice reported. -/
def Frame.once {m : Type → Type} [Monad m] [MonadExcept String m] (fr : Frame) : m Unit := do
  onceEach (fr.map (·.1))
  if let some (x, _) := fr.find? fun (x, _) => (rangeKey x).any fun r => fr.any (·.1 == r) then
    throw s!"{x} declared twice in one block, also by a range (ptxas: \"Duplicate definition\")"

/-- Outside coverage are a module variable's name declared more than once or used also as the selected entry's
name, since the model reads one declaration per name (PTX lets an `.extern` declaration repeat, S:49837–49840); and an
`.extern` variable outside `.shared`, which external linkage resolves against another module's definition
(S:49837–49840, S:49852). -/
def checkVarDecls (moduleDecls locals : List Decl) (body : List BItem) (entry : Option String := none) :
    Except String Unit := do
  onceEach (entry.toList ++ moduleDecls.flatMap fun d => d.items.map (·.name)) fun x =>
    s!"not covered: {x} declared more than once in the module, the model reads one declaration per name (S:49837-49840)"
  let bodyDecls := body.filterMap fun | .decl d => some d | _ => none
  if let some d := (moduleDecls ++ locals ++ bodyDecls).find?
      (fun d => d.linkage == some "extern" && d.space != "shared") then
    throw s!"not covered: .extern .{d.space} {", ".intercalate (d.items.map (·.name))}, external linkage (S:49837-49840, S:49852)"

/-- The call's `.param` variables a body's declaration makes (`Bind.frame`): a fresh register for each byte of its type,
by its vector and array extents (S:4133–4155). Not covered: an array of no size. -/
def frameVars (d : Decl) : DM Frame :=
  d.items.mapM fun i => do
    if d.ty == .pred then throw s!"{i.name}: a .param of type .pred"
    let some ds := i.dims.mapM id | throw s!"not covered: {i.name}, a .param array of no size"
    let k := d.ty.width / 8 * d.vec * ds.foldl (· * ·) 1
    pure (i.name, .frame d.alignment (← (List.range k).mapM fun _ => freshReg))

/-- A body read. Each statement is read by the table against the names in scope; labels and `.branchtargets` tables are
keyed by name and block, and each branch goes to the key of the innermost block around it declaring its label. The
blocks around the body are `frames`, innermost first; the first is the body's own, which its top-level declarations
join. A declaration joins its block's frame, one declaration per register or variable name in a block (`Frame.once`),
and a statement reads each name as the innermost frame declaring it gives it (`Frame.named`), a register or a variable
alike (S:26277–26280). `n` is the first id the body's register declarations take, and `nb0` the first number its inner
blocks take. It gives the body, the next register id and block number, and its own frame. -/
def readBody (E0 : Names) (V : Vars) (frames0 : List Frame) (n : Nat) (items : List BItem) (nb0 : Nat := 1) :
    DM (Body × Nat × Nat × Frame) := do
  let mut frames := frames0
  let mut blocks : List Nat := [0]
  let mut nb := nb0
  let mut next := n
  -- each statement's reading with its chain of blocks
  let mut code : Array (Stm × List Nat) := #[]
  let mut labels : List (String × Nat × Nat) := []
  let mut tables : List (String × List Nat × List String) := []
  for it in items do
    match it with
    | .open => frames := [] :: frames; blocks := nb :: blocks; nb := nb + 1
    | .close => frames := frames.drop 1; blocks := blocks.drop 1
    | .decl d =>
      let bs : Frame ← if d.space == "reg" then do
          let rs ← regNamesOf d next
          next := next + rs.length
          pure rs
        else if d.space == "param" then frameVars d
        else pure (varFrame V d)
      let frame := bs ++ frames.headD []
      Frame.once frame
      frames := frame :: frames.drop 1
    | .label l => labels := labels ++ [(l, blocks.headD 0, code.size)]
    | .targets l ls => tables := tables ++ [(l, blocks, ls)]
    | .stmt st =>
      let fs := frames
      let (g, o, _) ← readStmt table { E0 with name := fun s => fs.findSome? (Frame.named · s) } st
      code := code.push ((g, o), blocks)
  -- a label's key in a chain of blocks: the innermost declaring it
  let names := labels.map (fun (l, b, _) => (l, b)) ++ tables.map (fun (l, c, _) => (l, c.headD 0))
  let keyIn := fun (chain : List Nat) (l : String) =>
    -- Block 0 is shared by a litmus file's thread bodies.
    s!"{l}@{(chain.find? (fun b => names.contains (l, b))).getD 0}"
  let resolved := code.map fun ((g, o), chain) => match o with
    | .bra l => (g, Out.bra (keyIn chain l))
    | .brx i t => (g, .brx i (keyIn chain t))
    | o => (g, o)
  let tbls := tables.map fun (l, c, ls) => (s!"{l}@{c.headD 0}", ls.map (keyIn c))
  pure (⟨resolved, labels.map (fun (l, b, q) => (s!"{l}@{b}", q)), tbls⟩, next, nb, frames.headD [])

/-- A body's variable declarations, laid out with the module's (`Decl.laid`). -/
def bodyVars (items : List BItem) : List Decl :=
  items.filterMap fun | .decl d => if d.laid then some d else none | _ => none

/-! ## A kernel -/

/-- Whether a statement of `ss` pairs CTAs: one naming `.cta_group::2`, a copy included (S:22391–22392). Each CTA then
needs its peer, the CTA whose rank differs in the last bit (S:41076–41077; `PTX.Launchable`). -/
def needsPeers (ss : List Stmt) : Bool := ss.any (·.ctaGroup == some "cta_group::2")

/-- **The kernel decode** (`Kernel.lean`): a kernel's text read with no launch. The kernel is the `.entry` named `name`,
or with no name the module's one `.entry`; each `.entry` "defines a kernel entry point" (S:48474), the others other
kernels. Its variables are laid out (`Vars.of`), the entry's parameters and variables before the module's, a `.shared`
one only where a statement names it (`namedOf`). So the `.extern .shared` array a statement names sits after the static
`.shared` variables with no bytes of its own; the launch gives its bytes (`KDecoded.vars`). `Vars.of` does not cover any
other named `.extern .shared` declaration. The code gives the fixed special registers its first register slots, in order
of use. The entry's body is a block inside its parameters', inside the module's. It is read with no
cluster shape, which the launch gives (`KLaunch.cluster`). A kernel whose directives and pairing admit no launch is
refused, so no claim about its launches is vacuous for them. Its least launch, which is `PTX.Launchable` if any
launch is, finds it: one cluster of the `.reqnctapercluster` shape, else of two CTAs where the kernel pairs them
(`needsPeers`), else of one, in blocks of the `.reqntid` shape, else of one thread. Not covered: a module-level `.param`
variable (S:3084–3087). Refused: a module not beginning
with `.version` and `.target` (S:1890–1891); a target `targetOf` refuses; several `.entry` declarations and no name; a
`setmaxnreg.inc` no release can serve (`registerPool`). The module's `.const` variables (S:3007–3025) are laid out
nowhere: `ld.const` is refused (`ld`), and a word naming one names nothing, so is not covered. -/
def decodeKernelText (text : String) (name : Option String := none) (dependent : Bool := false) : Except String KDecoded := do
  let some ts := lex text | throw "lex"
  -- each module begins with `.version` and then `.target` (S:1890–1891; ptxas 13.3: "Missing .version directive at
  -- start of file", "Missing .target directive at start of file")
  let .word ".version" :: .word _ :: .word ".target" :: ts := ts
    | throw "refused: a module not beginning with .version and .target (S:1890-1891)"
  let (target, ts) ← targetOf ts
  let tops ← topsOf ts
  -- the address size holds throughout the module and is given once (S:48416, S:48419). The front end's generic windows
  -- are 64-bit (`cvta`, `sharedGeneric`), so a module whose address size is not 64 is refused; an omitted directive
  -- means 32 (S:48426)
  if tops.filterMap (fun | .addressSize n => some n | _ => none) != [64] then
    throw "refused: a module whose address size is not 64 (omitted defaults to 32, S:48426; given once, S:48419; the front end's generic windows are 64-bit)"
  let (entry, ps, dirs, body) ← match tops.filterMap fun
      | .entry nm ps dirs body => if name.all (· == nm) then some (nm, ps, dirs, body) else none | _ => none with
    | [e] => pure e
    | [] => throw "not covered: no .entry (of the name given)"
    | _ => throw s!"refused: multiple .entry declarations, {if name.isSome then "one name twice" else "none named"} (S:48465-48478)"
  PTX.conflict dirs
  let stmts := body.filterMap fun | .stmt s => some s | _ => none
  registerPool dirs (dirs.findSome? fun | .reqntid e | .maxntid e => some (PTX.vol e) | _ => none) stmts
  -- `paired`: the `tcgen05` group (S:41557); `peers`: any `.cta_group::2`, a copy's included (S:22391–22392). So a
  -- kernel that pairs only its copies needs even clusters with `tcgen05` unpaired (`ClusterLaunch.mixed_groups`)
  let paired ← kernelGroup stmts
  let peers := needsPeers stmts
  -- the kernel's least launch
  let cluster := (PTX.reqCluster dirs).getD (if peers then (2, 1, 1) else (1, 1, 1))
  let block := (dirs.findSome? fun | .reqntid e => some e | _ => none).getD (1, 1, 1)
  if ¬ PTX.Launchable dirs peers cluster block cluster then
    throw "refused: a kernel whose directives and pairing admit no launch (`PTX.Launchable`)"
  let declarations := tops.filterMap fun | .decl d => some d | _ => none
  if declarations.any (·.space == "param") then throw "not covered: a .param variable outside an .entry (S:3084-3087)"
  if declarations.any (·.space == "reg") then throw "refused: a .reg at module scope (ptxas: \"not allowed with ABI\")"
  checkVarDecls declarations ps body (some entry)
  let ((mods, ps, body), _) := (do pure (← (declarations.filter (·.space != "const")).mapM apart, ← ps.mapM apart,
    ← apartIn body) : StateM (List String) _).run []
  let vars := ps ++ bodyVars body ++ mods
  let named ← namedOf vars [entry] body
  let V ← Vars.of vars named
  let used := launchedUsedOf body
  let (sreg, initial) := launchedSlots used
  let E : Names := { name := fun _ => none, sreg, dependent }
  let frames := [[], ps.flatMap (varFrame V), mods.flatMap (varFrame V)]
  let ((b, _), st) ← (readBody E V frames initial.regs.length body).run initial
  let (body, _) ← codeOf [b]
  let ext := ((vars.filter (·.linkage == some "extern")).flatMap (·.items.map (·.id))).find? named.contains
  pure { body, sregs := used.map (·.2), V, ext, target, dirs, peers, paired, warned := st.warned }

/-- **The claim about a kernel**, one form for every kernel: its text decodes with every floating-point `add`, `sub` and
`mul` marked with its rounding, so that the compiler may not fuse them (D-UNF), and no guarded `bra.uni`,
whose guard need not agree across the warp (D-UNI); its contract holds of some launch that a
host can make (`KLaunch.Admits`); and every such launch of which it holds is safe (`Prog.Safe`) and has a complete run
(`Realizable`). A contract states only what the host establishes about the launch beyond that (its sizes, grid,
parameter words, buffers and initial memory), never a property of the program's runs or code. What a kernel computes is
stated beside its claim.

One thing the claim does not show: a `griddepcontrol.wait` reads as no line
(`griddep`), so the claim stays as true with the wait deleted: that no earlier launch is still writing what the kernel
reads is a premise (`SURFACE.md`, the program is closed), and a kernel its host starts early wants a `LaunchesClaim`. -/
def KernelClaim (text : String) (Contract : KLaunch → KDecoded → Prop) : Prop :=
  ∃ d, decodeKernelText text = .ok d ∧ (d.warned.unfused = 0 ∧ d.warned.guardedUni = 0) ∧ (∃ ℓ, ℓ.Admits d ∧ Contract ℓ d) ∧
    ∀ ℓ, ℓ.Admits d → Contract ℓ d → (ℓ.prog d).Safe ∧ Realizable (ℓ.prog d)

/-- **The claim about a program of several launches**, `KernelClaim`'s form: the kernels' texts decode, every float
operation marked and no `bra.uni` guarded; the contract holds of some program of launches of them that a host can make (`Launches.Admits`); and
every such program of which it holds is safe and has a complete run. The contract states what else the host establishes
about the launches: beside each one's own (`KLaunch`), the devices, the order and the memories their allocations map. -/
def LaunchesClaim (texts : List String) (Contract : Launches → List KDecoded → Prop) : Prop :=
  ∃ ds, texts.mapM (decodeKernelText · (dependent := true)) = .ok ds ∧
    (∀ d ∈ ds, d.warned.unfused = 0 ∧ d.warned.guardedUni = 0) ∧ (∃ S, S.Admits ds ∧ Contract S ds) ∧
    ∀ S, S.Admits ds → Contract S ds → S.prog.Safe ∧ Realizable S.prog

end Lachesis.Front
