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

/-- The bytes of a `.param` declaration's variable `i`: its type's, by its vector and array extents (S:4133–4155); none for
an array of no size, which a function's last parameter may be, "an arbitrary number of parameters … packed into a
single array object" (S:48597–48599). -/
def paramBytes (d : Decl) (i : Item) : Except String (Option Nat) := do
  if d.ty == .pred then throw s!"{i.name}: a .param of type .pred"
  pure ((i.dims.mapM id).map fun ds => d.ty.width / 8 * d.vec * ds.foldl (· * ·) 1)

/-- The call's `.param` variables a body's declaration makes (`Bind.frame`): a fresh register for each byte. Not covered:
an array of no size, outside a function's parameters. -/
def frameVars (d : Decl) : DM Frame :=
  d.items.mapM fun i => do
    let some k ← paramBytes d i | throw s!"not covered: {i.name}, a .param array of no size outside a function's parameters"
    pure (i.name, .frame (← (List.range k).mapM fun _ => freshReg))

/-- A direct call's parts (S:26441–26444): whether it is `.uni`, its return parameters, its callee and its arguments. -/
def callOf (st : Stmt) : Option (Bool × List Opd × String × List Opd) := do
  guard (st.op == ["call"] || st.op == ["call", "uni"])
  let (rs, os) := match st.opds with | .paren rs :: os => (rs, os) | os => ([], os)
  match os with
  | [.word f] => some (st.op.length == 2, rs, f, [])
  | [.word f, .paren as] => some (st.op.length == 2, rs, f, as)
  | _ => none

/-- The functions of `fs` that `items` call (S:26441–26444), directly or through one another, each once (`callOf`):
each round adds one at least, so `fs.length` rounds reach them all. -/
def reachable (fs : List (String × Func)) (items : List BItem) : List Func :=
  (go fs.length (callees items) []).map (·.2)
where
  callees (items : List BItem) : List String := items.filterMap fun | .stmt st => (callOf st).map (·.2.2.1) | _ => none
  go : Nat → List String → List (String × Func) → List (String × Func)
    | 0, _, acc => acc
    | k + 1, todo, acc =>
      let new := fs.filter fun (f, _) => todo.contains f && !acc.any (·.1 == f)
      if new.isEmpty then acc else go k (new.flatMap fun (_, F) => callees F.body) (acc ++ new)

/-- An operand reader run on its own against the names `E`. -/
def alone {α : Type} (E : Names) (x : R α) : DM α := (x.run E).run' { quals := [], opds := [] }

/-- A call's frame: each formal of the function `F` bound to what it stands for in the call, with the copies
(destination, source) that pass the arguments in and the results out ("Arguments are pass-by-value", S:26467; S:48591–48595). A `.param` formal's
actual is a `.param` variable of the caller with as many bytes (any number for an array of no size, which an omitted
last argument leaves empty, S:48601–48604): an input formal stands for its actual's bytes, which the callee only reads
("it is illegal to write to an input parameter", S:3242–3243), a return one for fresh bytes copied into its actual's
after the body, so an actual passed both in and out keeps its input until the call returns. A `.reg` formal is a fresh
register numbered from `n`: an input one set from its actual, a register or a literal, by `mov` before the body, a
return one copied into its actual, a register, after it. Not covered: another actual, or a call with other numbers of
them. -/
def callFrame (E : Names) (F : Func) (rets args : List Opd) (n : Nat) :
    DM (Frame × List (Reg × Src Reg) × List (Reg × Src Reg) × Nat) := do
  let args := args ++ (List.replicate (F.ps.length - args.length) (Opd.paren [])).take
    (if F.ps.getLast?.any (fun d => d.items.any (·.dims.contains none)) then 1 else 0)
  if rets.length != F.rets.length || args.length != F.ps.length then
    throw "a call's operands other than its callee's parameters"
  let mut fr : Frame := []
  let mut pre : List (Reg × Src Reg) := []
  let mut post : List (Reg × Src Reg) := []
  let mut k := n
  for (ret, d, o) in (F.rets.zip rets).map (fun (d, o) => (true, d, o)) ++ (F.ps.zip args).map fun (d, o) => (false, d, o) do
    let some i := d.items.head? | throw "a parameter without a name"
    if d.space == "param" then
      let bs ← match o, E.name (match o with | .word s => s | _ => "") with
        | _, some (.frame bs) => pure bs
        | .paren [], _ => pure []
        | _, _ => throw s!"not covered: {i.name}'s argument, other than a .param variable"
      if let some m ← paramBytes d i then
        if bs.length != m then throw s!"not covered: an argument of another size than {i.name}"
      let own ← if ret then bs.mapM fun _ => freshReg else pure bs
      fr := fr ++ [(i.name, .frame own)]
      if ret then post := post ++ bs.zip (own.map .reg)
    else
      if d.vec != 1 || !i.dims.isEmpty then throw "not covered: a vector or array register parameter (S:4115-4118)"
      let r ← regOf k
      fr := fr ++ [(i.name, .reg k d.ty)]
      k := k + 1
      if ret then post := post ++ [(← alone E (dstOf d.ty.kind o), .reg r)]
      else pre := pre ++ [(r, ← alone E (srcOf d.ty o))]
  pure (fr, pre, post, k)

/-- What a body's calls of the module's functions are read against (`readBody`): the functions the module defines,
those being inlined around the body (`inside`), and the module's frame, the only names a function's body sees besides
its parameters (S:48591–48592). -/
structure Callees where
  /-- The module's function definitions (S:48558–48569), each name once (`decodeKernelText`). -/
  funcs : List (String × Func) := []
  inside : List String := []
  module : Frame := []

/-- A body read. Each statement is read by the table against the names in scope; labels and `.branchtargets` tables are
keyed by name and block, and each branch goes to the key of the innermost block around it declaring its label. The
blocks around the body are `frames`, innermost first; the first is the body's own, which its top-level declarations
join. A declaration joins its block's frame, one declaration per register or variable name in a block (`Frame.once`),
and a statement reads each name as the innermost frame declaring it gives it (`Frame.named`), a register or a variable
alike (S:26277–26280). `n` is the first id the body's register declarations take, `nb0` the first number its inner
blocks take and `top` its own. It gives the body, the numbers its statements name (`Rest.lits`), the next register id
and block number, and its own frame.

A direct call of a function of `C` (`callOf`) is read in place (S:26456–26459): its frame (`callFrame`), its body read
as a block of its own against its parameters and the module's names, each return a branch to the point after it, and
the results passed out there. A guarded call skips all of it where its guard fails, the guard read once (S:7741–7745)
before the call reads or writes a register. A recursive call, of a function being read around it, which inlining
cannot end (PTX allows recursion, S:48618–48620), is refused by name (`SURFACE.md`, Refusals by name), as is a guarded
`call.uni`, whose promise that its guard agrees across the warp (S:26460–26462) D-UNI does not take. A call of any other
callee is a statement (`call`). `fuel`, at least the number of `C`'s functions not being
read, bounds the nesting. -/
def readBody (E0 : Names) (V : Vars) (frames0 : List Frame) (n : Nat)
    (items : List BItem) (nb0 : Nat := 1) (C : Callees := {}) (fuel : Nat := 0)
    (top : Nat := 0) :
    DM (Body × List Nat × Nat × Nat × Frame) := do
  let mut frames := frames0
  let mut blocks : List Nat := [top]
  let mut nb := nb0
  let mut next := n
  let mut lits : Array Nat := #[]
  -- each statement's reading with its chain of blocks; a function's statements, read in place, have theirs resolved
  let mut code : Array (Stm × Option (List Nat)) := #[]
  let mut labels : List (String × Nat × Nat) := []
  let mut tables : List (String × List Nat × List String) := []
  let mut keyed : List (String × Nat) := []
  let mut keyedTables : List (String × List String) := []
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
    | .label l => labels := labels ++ [(l, blocks.headD top, code.size)]
    | .targets l ls => tables := tables ++ [(l, blocks, ls)]
    | .stmt st =>
      let fs := frames
      let E := { E0 with name := fun s => fs.findSome? (Frame.named · s) }
      let some (uni, rets, f, args, F) := (callOf st).bind fun (u, rs, f, as) => (C.funcs.lookup f).map (u, rs, f, as, ·)
        | let (g, o, r) ← readStmt table E st
          code := code.push ((g, o), some blocks)
          lits := lits ++ r.lits
      let recursive := s!"refused: a recursive call of {f}, which the front end's inlining cannot end (S:48618-48620)"
      if C.inside.contains f then throw recursive
      let fuel' + 1 := fuel | throw recursive
      let g : Guard Reg ← match st.guard with
        | some (p, pos) => do
          if uni then throw s!"refused: a guarded call.uni of {f}, whose promise (S:26460-26462) D-UNI does not take"
          pure (some ((← alone E (regNamed (· == .pred) p)).1, pos))
        | none => pure none
      let (fr, pre, post, k) ← callFrame E F rets args next
      -- the points where the body returns and after the call: keys no label takes, a label's key being its name, `@`,
      -- its block
      let (back, past) := (s!"@{nb}", s!"@{nb}+")
      let (b, ls, k, nb', _) ←
        readBody E0 V [[], fr, C.module] k F.body (nb + 1) { C with inside := f :: C.inside } fuel' nb
      next := k
      nb := nb'
      lits := lits ++ ls.toArray
      -- the skip where the guard fails, the arguments' copies, the body, each return a branch to the results' copies
      let copies := fun (ms : List (Reg × Src Reg)) => ((none, Out.ins (ms.map fun (d, a) => .alu .mov d [a])), none)
      let head := g.toList.map (fun (p, pos) => ((some (p, !pos), Out.bra past), none)) ++ [copies pre]
      let inner := b.code.map fun (g', o) => ((g', match o with | .ret => Out.bra back | o => o), none)
      let base := code.size + head.length
      keyed := keyed ++ b.labels.map (fun (l, q) => (l, base + q)) ++ [(back, base + inner.size), (past, base + inner.size + 1)]
      keyedTables := keyedTables ++ b.tables
      code := code ++ head.toArray ++ inner ++ #[copies post]
  -- a label's key in a chain of blocks: the innermost declaring it
  let names := labels.map (fun (l, b, _) => (l, b)) ++ tables.map (fun (l, c, _) => (l, c.headD top))
  let keyIn := fun (chain : List Nat) (l : String) =>
    -- Block 0 is shared by a litmus file's thread bodies.
    s!"{l}@{(chain.find? (fun b => names.contains (l, b))).getD top}"
  let resolved := code.map fun ((g, o), chain) => match chain, o with
    | some chain, .bra l => (g, Out.bra (keyIn chain l))
    | some chain, .brx i t => (g, .brx i (keyIn chain t))
    | _, o => (g, o)
  let tbls := tables.map fun (l, c, ls) => (s!"{l}@{c.headD top}", ls.map (keyIn c))
  pure (⟨resolved, labels.map (fun (l, b, q) => (s!"{l}@{b}", q)) ++ keyed, tbls ++ keyedTables⟩, lits.toList, next, nb,
    frames.headD [])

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
of use. The entry's body is a block inside its parameters', inside the module's, and the module's functions it calls are
read in place (`readBody`), their bodies counted among its statements wherever the decode reads them. It is read with no
cluster shape, which the launch gives (`KLaunch.cluster`). A kernel whose directives and pairing admit no launch is
refused, so no claim about its launches is vacuous for them. Its least launch, which is `PTX.Launchable` if any
launch is, finds it: one cluster of the `.reqnctapercluster` shape, else of two CTAs where the kernel pairs them
(`needsPeers`), else of one, in blocks of the `.reqntid` shape, else of one thread. Not covered: a module-level `.param`
variable (S:3084–3087); a function defined twice, or declaring a variable in its body. Refused: a module not beginning
with `.version` and `.target` (S:1890–1891); a target `targetsOf` refuses; several `.entry` declarations and no name; a
`setmaxnreg.inc` no release can serve (`registerPool`). The module's `.const` variables (S:3007–3025) are laid out
nowhere: `ld.const` is refused (`ld`), and a word naming one names nothing, so is not covered. -/
def decodeKernelText (text : String) (name : Option String := none) (dependent : Bool := false) : Except String KDecoded := do
  let some ts := lex text | throw "lex"
  -- each module begins with `.version` and then `.target` (S:1890–1891; ptxas 13.3: "Missing .version directive at
  -- start of file", "Missing .target directive at start of file")
  let .word ".version" :: .word _ :: .word ".target" :: ts := ts
    | throw "refused: a module not beginning with .version and .target (S:1890-1891)"
  let tops ← topsOf (← targetsOf ts)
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
  let funcs := tops.filterMap fun | .func nm f => some (nm, f) | _ => none
  onceEach (funcs.map (·.1)) fun x => s!"not covered: .func {x} defined twice"
  -- the bodies of the functions the entry calls, read in place (`readBody`); not covered: a variable declared in one
  let called := reachable funcs body
  let calls := called.flatMap (·.body)
  if !(bodyVars calls).isEmpty then throw "not covered: a variable declared in a .func body"
  let stmts := (body ++ calls).filterMap fun | .stmt s => some s | _ => none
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
  let formals := called.flatMap fun f => (f.rets ++ f.ps).flatMap (·.items.map (·.name))
  let vars := ps ++ bodyVars body ++ mods
  let named ← namedOf vars (entry :: formals) (body ++ calls)
  let V ← Vars.of vars named
  let used := launchedUsedOf (body ++ calls)
  let (sreg, initial) := launchedSlots used
  let E : Names := { name := fun _ => none, sreg, dependent }
  let module := mods.flatMap (varFrame V)
  let frames := [[], ps.flatMap (varFrame V), module]
  let ((b, _), st) ← (readBody E V frames initial.regs.length body 1
    { funcs, module } funcs.length).run initial
  let (body, _) ← codeOf [b]
  let ext := ((vars.filter (·.linkage == some "extern")).flatMap (·.items.map (·.id))).find? named.contains
  pure { body, sregs := used.map (·.2), V, ext, dirs, peers, paired, warned := st.warned }

/-- **The claim about a kernel**, one form for every kernel: its text decodes with every floating-point `add`, `sub` and
`mul` marked with its rounding, so that the compiler may not fuse them (D-UNF), its contract admits a launch, and every
launch its contract admits is safe (`Prog.Safe`) and has a complete run (`Realizable`). A contract states only what the
host establishes about the launch (its sizes, grid, parameter words, buffers and initial memory), never a property of
the program's runs or code (`Tests/ContractLint.lean` checks the kernels'). What a kernel computes is stated beside its
claim. -/
def KernelClaim (text : String) (Contract : KLaunch → KDecoded → Prop) : Prop :=
  ∃ d, decodeKernelText text = .ok d ∧ d.warned.unfused = 0 ∧ (∃ ℓ, Contract ℓ d) ∧
    ∀ ℓ, Contract ℓ d → (ℓ.prog d).Safe ∧ Realizable (ℓ.prog d)

/-- **The claim about a program of several launches**, `KernelClaim`'s form: the kernels' texts decode, every float
operation marked, the contract admits a program of launches of them, and every program it admits is safe and has a
complete run. The contract states what the host establishes about the launches: beside each one's own (`KLaunch`), the
devices, the order and the memories their allocations map (`Launches.Admits`). -/
def LaunchesClaim (texts : List String) (Contract : Launches → List KDecoded → Prop) : Prop :=
  ∃ ds, texts.mapM (decodeKernelText · (dependent := true)) = .ok ds ∧
    (∀ d ∈ ds, d.warned.unfused = 0) ∧ (∃ S, Contract S ds) ∧
    ∀ S, Contract S ds → S.prog.Safe ∧ Realizable S.prog

end Lachesis.Front
