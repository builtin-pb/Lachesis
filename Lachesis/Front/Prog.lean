import Front.Table
import Front.Decl
import Front.Loop
import Front.Kernel

/-!
# A program read from its text

The front end end to end, for a kernel (`decodeKernelText`) or a litmus file (`readLitmus`). Declarations, bodies and
statements are read by the declaration reader (`Decl.lean`) and the table (`Table.lean`, with its entries in
`Compute.lean`, `Memory.lean` and `Async.lean`), and loops by the pass over the decoded lines (`Loop.lean`). Variables
are laid out by `Front.Layout`'s `buildLayout` and `Vars.of`, and the code is assembled by `Loop.lean`'s `codeOf`. No
typed copy of PTX's statements is made: a declaration enters the layout's terms (`PTX.VarDecl`), and nothing else does.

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

/-! ## Declarations in the layout's terms -/

/-- A variable's or a tensor map's type: the one its spelling names (`PTX.types`); a packed pair is refused. -/
def scalarOf (s : String) : Except String PTX.Ty :=
  match PTX.types.lookup s with
  | none | some (.f _ 2) => throw s!"refused: a variable of type .{s}"
  | some t => pure t

def spaceOfDecl : String → Except String Space
  | "global" => pure .global | "shared" => pure .shared | "local" => pure .local | "param" => pure .param
  | s => throw s!"refused: a .{s} variable"

/-- A variable declaration in the layout's terms, its names given ids from `n` on. -/
def varDeclOf (d : Decl) (n : Nat) : Except String PTX.VarDecl := do
  let link : PTX.Linkage := match d.linkage with
    | some "visible" | some "weak" => .exported | some "extern" => .extern | _ => .none
  let space ← spaceOfDecl d.space
  pure { linkage := link, space, align := d.align, vec := d.vec,
         ty := ← scalarOf d.ty,
         items := d.items.zipIdx.map fun (i, k) =>
           { varId := n + k, shape := if i.dims.isEmpty then .scalar else .array i.dims,
             init := i.init } }

/-- The variables of declarations `ds`, numbered in order from `n`: their names and their declarations in the layout's
terms. -/
def varsOf (ds : List Decl) (n : Nat := 0) : Except String (Array String × List PTX.VarDecl) :=
  ds.foldlM (fun (names, out) d => do
    let v ← varDeclOf d (n + names.size)
    pure (names ++ (d.items.map (·.name)).toArray, out ++ [v])) (#[], [])

/-- The variables' names in the layout. A name declared again, as in an inner block (S:26277–26280), stands for another
variable, which is named apart by its place among the declarations. -/
def apart (xs : Array String) : Array String :=
  xs.mapIdx fun i x => if (xs.extract 0 i).contains x then s!"{x}@{i}" else x

/-! ## Operands' names -/

mutual
/-- The words an operand names, in order; for a nested list (`mem`, `vec`, `paren`), its elements' words in order
(`Opd.wordsList xs = xs.flatMap Opd.words`). It is total by structural recursion over the nested inductive `Opd`. -/
def Opd.words : Opd → List String
  | .word s => [s]
  | .sum a _ => [a]
  | .neg a => a.words
  | .pipe a b => a.words ++ b.words
  | .mem xs | .vec xs | .paren xs => Opd.wordsList xs
  | .sink => []
def Opd.wordsList : List Opd → List String
  | [] => []
  | x :: xs => x.words ++ Opd.wordsList xs
end

/-- The words a body's statements name, in order. -/
def bodyWords (items : List BItem) : List String :=
  items.flatMap fun | .stmt st => (st.guard.map (·.1)).toList ++ Opd.wordsList st.opds | _ => []

/-- The variables the bodies `items` name, found by their words (`texts`: each variable's declared name). Of the
`.shared` variables of `ds`, the layout places only these (`PTX.buildLayout`). Refused by name: a `.shared` variable
whose name another declaration also takes (`others`, the names declared around the bodies; or a body's register, call
argument or label), since a word may then name the other (S:26277–26280), and ptxas places the unnamed variable
elsewhere. -/
def namedOf (texts : Array String) (ds : List PTX.VarDecl) (others : List String) (items : List BItem) :
    Except String (List Nat) := do
  let names := texts.toList ++ others ++ items.flatMap fun
    | .decl d =>
      if d.space == "reg" || d.space == "param" then d.items.map (·.name) else []
    | .label l | .targets l _ => [l]
    | _ => []
  let shared := (ds.filter (·.space == .shared)).flatMap fun d => d.items.map fun i => texts.getD i.varId ""
  if let some x := shared.find? fun x => names.count x > 1 then
    throw s!"refused: the .shared variable {x}, its name declared again (S:26277-26280)"
  let words := bodyWords items
  pure (texts.toList.findIdxs words.contains)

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

/-- The fixed special registers the statements read, each once in order of use (PTX spellings, S:2314–2393): those they
name, and `%cluster_nctarank` where a statement reads the cluster's shared window, whose size it gives
(`Stmt.clusterWindow`, `spaceWindow`). -/
def launchedUsedOf (items : List BItem) : List PTX.SReg :=
  ((items.flatMap fun i => bodyWords [i] ++ match i with
      | .stmt st => if st.clusterWindow then [PTX.SReg.clusterNctarank.print] else []
      | _ => []).filterMap fun name => launched.find? (fun r => r.print == name)).eraseDups

/-- The launched special registers' names and the decoder state for the first register slots, indexed by `used` as in
`threadEnv`. -/
private def launchedSlots (used : List PTX.SReg) : (String → Option Reg) × DState :=
  (fun s => used.findIdx? (fun r => r.print == s), { regs := (List.range used.length).map some })

/-! ## Scopes and bodies -/

/-- A block's declarations, each name with what it stands for. -/
abbrev Frame := List (String × Bind)

/-- A register frame from a declaration, the same in a body or on a litmus `local` line, a range's element under its
name in the range (`rangeKey`). Binders are scalar. A vector register cannot bind its name as that of a single element
(S:4115–4118, S:5683–5697). -/
def regNamesOf (d : Decl) (n : Nat) : Except String Frame := do
  if d.vec != 1 then throw "not covered: a vector register (S:4115-4118)"
  let some t := PTX.declTypes.lookup d.ty | throw s!"a register of unknown type .{d.ty}"
  pure (d.items.zipIdx.map fun (i, j) => ((if i.ranged then rangeKey i.name else none).getD i.name, .reg (n + j) t))

/-- What a spelling names in a block's frame: its own declaration, or the element of a range its numeral names
(`rangeKey`, S:4283–4298); never both, one block declaring no name twice (`Frame.once`). -/
def Frame.named (fr : Frame) (s : String) : Option Bind :=
  (List.lookup s fr).orElse fun _ => (rangeKey s).bind (List.lookup · fr)

/-- The variables `ids` of a layout, each declared name with its variable (`names`: the layout's names; `texts`: the
declared ones). Only variables laid out are included: a `.shared` one no statement names is not (`PTX.buildLayout`). -/
def frameOf (V : Vars) (texts names : Array String) (ids : List Nat) : Frame :=
  ids.filterMap fun k => (V.vars.find? (·.name == names.getD k "")).map fun v => (texts.getD k "", .var v)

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
private def checkVarDecls (moduleDecls locals : List Decl) (body : List BItem) (entry : Option String := none) :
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
  let some t := PTX.declTypes.lookup d.ty | throw s!"a .param of unknown type .{d.ty}"
  if t.width % 8 != 0 then throw s!"a .param of type .{d.ty}"
  pure ((i.dims.mapM id).map fun ds => t.width / 8 * d.vec * ds.foldl (· * ·) 1)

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
      let some t := PTX.declTypes.lookup d.ty | throw s!"a register of unknown type .{d.ty}"
      if d.vec != 1 || !i.dims.isEmpty then throw "not covered: a vector or array register parameter (S:4115-4118)"
      let r ← regOf k
      fr := fr ++ [(i.name, .reg k t)]
      k := k + 1
      if ret then post := post ++ [(← alone E (dstOf t.kind o), .reg r)]
      else pre := pre ++ [(r, ← alone E (srcOf t o))]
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
alike (S:26277–26280). `n` is the first id the body's register declarations take, `vnames` its variables' names in the
layout (`apart`), in order, `nb0` the first number its inner blocks take and `top` its own. It gives the body, the
numbers its statements name (`Rest.lits`), the next register id and block number, the names left and its own frame.

A direct call of a function of `C` (`callOf`) is read in place (S:26456–26459): its frame (`callFrame`), its body read
as a block of its own against its parameters and the module's names, each return a branch to the point after it, and
the results passed out there. A guarded call skips all of it where its guard fails, the guard read once (S:7741–7745)
before the call reads or writes a register. A recursive call, of a function being read around it, which inlining
cannot end (PTX allows recursion, S:48618–48620), is refused by name (`SURFACE.md`, Refusals by name), as is a guarded
`call.uni`, whose promise that its guard agrees across the warp (S:26460–26462) D-UNI does not take. A call of any other
callee is a statement (`call`). `fuel`, at least the number of `C`'s functions not being
read, bounds the nesting. -/
def readBody (E0 : Names) (V : Vars) (frames0 : List Frame) (n : Nat)
    (vnames : List String) (items : List BItem) (nb0 : Nat := 1) (C : Callees := {}) (fuel : Nat := 0)
    (top : Nat := 0) :
    DM (Body × List Nat × Nat × Nat × List String × Frame) := do
  let mut frames := frames0
  let mut blocks : List Nat := [top]
  let mut nb := nb0
  let mut next := n
  let mut vns := vnames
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
        else do
          let here := vns.take d.items.length
          vns := vns.drop d.items.length
          pure ((d.items.zip here).filterMap fun (i, x) => (V.vars.find? (·.name == x)).map fun v => (i.name, .var v))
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
      let (b, ls, k, nb', _, _) ←
        readBody E0 V [[], fr, C.module] k [] F.body (nb + 1) { C with inside := f :: C.inside } fuel' nb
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
    vns, frames.headD [])

/-- A body's variable declarations, laid out with the module's: not its registers, nor its calls' `.param` variables
(`Bind.frame`). -/
def bodyVars (items : List BItem) : List Decl :=
  items.filterMap fun | .decl d => if d.space != "reg" && d.space != "param" then some d else none | _ => none

/-! ## A kernel -/

/-- Whether a statement of `ss` pairs CTAs: one naming `.cta_group::2`, a copy included (S:22391–22392). Each CTA then
needs its peer, the CTA whose rank differs in the last bit (S:41076–41077; `checkCluster`). -/
def needsPeers (ss : List Stmt) : Bool := ss.any (·.ctaGroup == some "cta_group::2")

/-- **The kernel decode** (`Kernel.lean`): a kernel's text read with no launch. The kernel is the `.entry` named
`name`, or with no name the module's one `.entry`; each `.entry` "defines a kernel entry point" (S:48474), the others
other kernels. Its variables are laid out (`PTX.buildLayout`, `Vars.of`), the entry's parameters and variables before
the module's, a `.shared` one only where a statement names it (`namedOf`). So the `.extern .shared` array a statement
names sits after the static `.shared` variables with no bytes of its own; the launch gives its bytes
(`KDecoded.vars`). `buildLayout` does not cover any other named `.extern .shared` declaration. The code gives the
fixed special registers its first register slots, in order of use. The entry's body is a block inside its
parameters', inside the module's, and the module's functions it calls are read in place (`readBody`), their bodies
counted among its statements wherever the decode reads them. It is read with no cluster shape, which the launch gives
(`KLaunch.cluster`). A kernel whose directives and pairing admit no launch is refused, so no claim about its launches is
vacuous for them. Its least launch, which fails their checks (`checkCluster`, `PTX.checkLaunchDirectives`) only if every
launch does, finds it: one cluster of the `.reqnctapercluster` shape, else of two CTAs where the kernel pairs them
(`needsPeers`), else of one, in blocks of the `.reqntid` shape, else of one thread. Not covered: a module-level
`.param` variable (S:3084–3087); a function defined twice, or declaring a variable in its body. Refused: a module not
beginning with `.version` and `.target` (S:1890–1891); a target `targetsOf` refuses; several `.entry` declarations and no name; a `setmaxnreg.inc` no
release can serve (`registerPool`). The module's `.const` variables (S:3007–3025) are laid out nowhere: `ld.const` is
refused (`ld`), and a word naming one names nothing, so is not covered. -/
def decodeKernelText (text : String) (name : Option String := none) : Except String KDecoded := do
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
  PTX.checkEntryDirectives dirs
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
  -- a kernel whose directives and pairing admit no launch is refused: its least launch (the module doc) is checked as
  -- `KLaunch.Admits` checks each launch against them
  let cluster := (dirs.findSome? fun | .reqnctapercluster e => some e | _ => none).getD
    (if peers then (2, 1, 1) else (1, 1, 1))
  checkCluster peers cluster
  let _ ← (PTX.checkLaunchDirectives dirs
      { grid := cluster, block := (dirs.findSome? fun | .reqntid e => some e | _ => none).getD (1, 1, 1),
        cluster := some cluster }).mapError
    (s!"refused: a kernel whose directives admit no launch, its least failing: {·}")
  let declarations := tops.filterMap fun | .decl d => some d | _ => none
  if declarations.any (·.space == "param") then throw "not covered: a .param variable outside an .entry (S:3084-3087)"
  if declarations.any (·.space == "reg") then throw "refused: a .reg at module scope (ptxas: \"not allowed with ABI\")"
  checkVarDecls declarations ps body (some entry)
  let modDecls := declarations.filter (·.space != "const")
  let (texts, decls) ← varsOf (modDecls ++ ps ++ bodyVars body)
  let names := apart texts
  let formals := called.flatMap fun f => (f.rets ++ f.ps).flatMap (·.items.map (·.name))
  let named ← namedOf texts decls (entry :: formals) (body ++ calls)
  let ext := decls.flatMap fun d =>
    if d.linkage == .extern then d.items.filter (named.contains ·.varId) else []
  let layout ← PTX.buildLayout (decls.drop modDecls.length ++ decls.take modDecls.length) named
  let V ← Vars.of names layout
  let used := launchedUsedOf (body ++ calls)
  let (sreg, initial) := launchedSlots used
  let E : Names := { name := fun _ => none, sreg }
  let nm := (modDecls.map (·.items.length)).sum
  let module := frameOf V texts names (List.range nm)
  let frames := [[], frameOf V texts names (List.range' nm ps.length), module]
  let ((b, _, _, _, _, _), st) ← (readBody E V frames initial.regs.length (names.toList.drop (nm + ps.length)) body 1
    { funcs, module } funcs.length).run initial
  let (body, _) ← codeOf [b]
  pure { body, sregs := used, V, ext := ext.head?.map fun i => names.getD i.varId "", dirs, peers, paired,
         warned := st.warned }

/-- **The claim about a kernel**, one form for every kernel: its text decodes, its contract admits a launch, and every
launch its contract admits is safe (`Prog.Safe`) and has a complete run (`Realizable`). A contract states only what the
host establishes about the launch (its sizes, grid, parameter words, buffers and initial memory), never a property of
the program's runs or code (`Tests/ContractLint.lean` checks the kernels'). What a kernel computes is stated beside its
claim. -/
def KernelClaim (text : String) (Contract : KLaunch → KDecoded → Prop) : Prop :=
  ∃ d, decodeKernelText text = .ok d ∧ (∃ ℓ, Contract ℓ d) ∧
    ∀ ℓ, Contract ℓ d → (ℓ.prog d).Safe ∧ Realizable (ℓ.prog d)

/-! ## A litmus file -/

/-- The words of a litmus file's header line. -/
def words (raw : String) : List String :=
  ((raw.replace "\t" " ").splitOn " ").map (·.trimAscii.toString) |>.filter (· != "")

/-- A litmus file's line as its reader takes it: none for a blank line or a comment, else whether it is indented (a
thread body's) and its text. -/
def lineOf (raw : String) : Option (Bool × String) :=
  let line := raw.trimAscii.toString
  if line.isEmpty || line.startsWith "#" then none else some (raw.startsWith " " || raw.startsWith "\t", line)

/-- A litmus file as read (the runner's format, `Tools/Runner.lean`'s module doc): its header in the launch's terms
(`PTX.LitmusFile`, which holds its variables but no thread bodies), its register declarations and its threads'
bodies. -/
structure LRead where
  L : PTX.LitmusFile
  regs : List Decl
  bodies : List (List BItem)

/-- The tokens of a line, or the error. -/
def toks (s : String) : Except String (List Tok) := match lex s with
  | some ts => pure ts
  | none => throw s!"lex: {s}"

def readHeader (src : String) : Except String LRead := do
  let mut grid := (1, 1, 1)
  let mut block := 1
  let mut cluster := (1, 1, 1)
  let mut arch : Option Nat := none
  let mut dirs : Array PTX.EntryDir := #[]
  let mut threads : Array PTX.LitmusThread := #[]
  let mut bodies : Array (List BItem) := #[]   -- in thread order, in step with `threads`
  let mut cur : Option (Nat × Nat × Array String) := none
  let mut decls : Array (Bool × Decl) := #[]   -- `decl` (`false`) and `local` (`true`) variables, in order
  let mut regs : Array Decl := #[]
  let mut later : Array (Array String → Except String PTX.TmapDecl) := #[]
  -- the current thread's indented lines read as a body, in step with `threads`
  let close : Nat × Nat × Array String → Except String (PTX.LitmusThread × List BItem) := fun (c, t, ls) => do
    let ts ← toks ("\n".intercalate ls.toList)
    let (b, r) ← bodyOf (ts ++ [.punct '}'])   -- a thread's body ends with its lines
    if !r.isEmpty then throw "a thread body's unmatched }"
    pure ({ cta := c, tid := t }, b)
  for raw in src.splitOn "\n" do
    let some (indented, line) := lineOf raw | continue
    if indented then
      match cur with
      | some (c, t, ls) => cur := some (c, t, ls.push line)
      | none => throw s!"indented line outside thread: `{line}`"
      continue
    if let some th := cur then let (t, b) ← close th; threads := threads.push t; bodies := bodies.push b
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
    | "tensormap" :: _ => later := later.push fun names => do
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
        let ty ← scalarOf (tyS.drop 1).toString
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
        let (some vid, some tid) := (names.idxOf? v, names.idxOf? t) | throw bad
        pure { varId := vid, tensor := tid, ty, dims, strides, box, steps, im2col, span, atom }
    | _ => throw s!"unknown litmus line `{line}`"
  if let some th := cur then let (t, b) ← close th; threads := threads.push t; bodies := bodies.push b
  let headerDecls := decls.toList
  let (locals, moduleDecls) := headerDecls.partition (·.1)
  checkVarDecls (moduleDecls.map (·.2)) (regs.toList ++ locals.map (·.2)) bodies.toList.flatten
  let (names, vds) ← varsOf (headerDecls.map (·.2))
  let vars := (vds.zip (headerDecls.map (·.1))).map fun (v, local?) => (local?, v)
  pure ⟨{ varNames := names, grid, block, cluster, arch, vars, dirs := dirs.toList, threads := threads.toList,
          tmaps := ← later.toList.mapM (· names) }, regs.toList, bodies.toList⟩

/-- The litmus file format gives each thread four implicit register declarations `%r<32>`, `%rd<32>`, `%p<16>`
and `%f<16>`. Their lengths are part of the format. Their names expand from zero (S:4283–4298). -/
def litmusRegDecls : List Decl :=
  [("%r", "b32", 32), ("%rd", "b64", 32), ("%p", "pred", 16), ("%f", "f32", 16)].map fun (x, ty, n) =>
    { space := "reg", ty, items := (List.range n).map fun j => { name := s!"{x}{j}", ranged := true } }

/-- A litmus file decoded: its program with its variables, its header as read (`PTX.LitmusFile`, with the header's
names as written), the numbers its program names, 0 first and each once (the checker's values, `Runner.searchOf`), and
what it read with a warning (`Warned`). -/
structure LitmusRead where
  d : Decoded
  V : Vars
  L : PTX.LitmusFile
  lits : List Nat
  warned : Warned

/-- A litmus text decoded. The runner's kernel is one block, inside the module's. The kernel's block holds the `local`
declarations, the runner's registers and every thread body, so a body's top-level declarations are in scope in the
bodies after it; the module's block holds the `decl` ones. A `thread c t` line's thread is at `pos grid c` in the grid
(`x` fastest) and at `(t, 0, 0)` in its CTA. A thread's warpgroup is the threads the file places in its CTA's aligned
group of `wgThreads` threads. The launch's cluster is one `checkCluster` admits, as a kernel's is. The program stands
for a module whose address size is 64: a litmus file has no module directives, so `decodeKernelText`'s check
(S:48416–48426) does not apply, and the front end's generic windows are 64-bit (`cvta`, `sharedGeneric`). Likewise it
stands for a target `checkTarget` accepts, above sm_75 (`arch a` is the target `sm_a`, `readHeader`). Its `arch` line
names the device, which fixes only an MMA's arithmetic (`Env.arch`, D15). Its grid's `%gridid` is 0, one launch's
(`KLaunch.gridid`). -/
def readLitmus (text : String) : Except String LitmusRead := do
  let ⟨L, lregs, bodies⟩ ← readHeader text
  let (cfg, cdims) ← L.buildLaunch
  let nh := L.varNames.size
  let (btexts, bdecls) ← varsOf (bodies.flatMap bodyVars) nh
  let texts := L.varNames ++ btexts
  let names := apart texts
  let used := launchedUsedOf bodies.flatten
  let (sreg, initial) := launchedSlots used
  let (top, n) ← (litmusRegDecls ++ lregs).foldlM (fun (acc, n) d => do
    let rs ← regNamesOf d n
    pure (acc ++ rs, n + rs.length)) (([] : Frame), initial.regs.length)
  Frame.once top
  let mod := L.vars.filterMap fun (local?, d) => if local? then none else some d
  let ent := (L.vars.filterMap fun (local?, d) => if local? then some d else none) ++ bdecls
  let regNames := (litmusRegDecls ++ lregs).flatMap (·.items.map (·.name))
  let layout ← PTX.buildLayout (ent ++ mod) (← namedOf texts (mod ++ ent) regNames bodies.flatten)
  let V ← Vars.of names layout
  let K : Clusters := ⟨cfg.grid, cdims⟩
  let stmts := bodies.flatten.filterMap fun | .stmt s => some s | _ => none
  registerPool L.dirs (some (PTX.vol cfg.block)) stmts
  let paired ← kernelGroup stmts
  checkCluster (needsPeers stmts) cdims
  let E : Names := { name := fun _ => none, sreg }
  -- each header variable, whether a `local` line declares it (in the kernel's block) or a `decl` line (the module's)
  let inKernel := L.vars.flatMap fun (local?, d) => d.items.map fun _ => local?
  let modFrame := frameOf V texts names (inKernel.findIdxs (!·))
  let kernel := frameOf V texts names (inKernel.findIdxs id) ++ top
  let step := fun (acc : List Body × List Nat × Nat × Nat × List String × Frame) (b : List BItem) => do
    let (bs, ls, k, nb, vns, f) := acc
    let (b, ls', k, nb, vns, f) ← readBody E V [f, modFrame] k vns b nb
    pure (bs ++ [b], ls ++ ls', k, nb, vns, f)
  let ((bs, lits, _, _, _, _), st) ← ((bodies.foldlM step ([], [], n, 1, names.toList.drop nh, kernel) : DM _)).run initial
  let (code, starts) ← codeOf bs
  let places := L.threads.map fun t => (t.cta, t.tid)
  let ctas := (places.map (·.1)).eraseDups
  let maps ← L.tmaps.mapM fun d => tmapOf V names d
  if (maps.map (·.1)).eraseDups.length != maps.length then throw "not covered: two tensor maps for one variable"
  let arch := L.arch.getD Env.b300
  for (_, i) in code do
    if let .mmaSync m k a b acc sat .. := i then
      if (Numerics.Key.sync a b acc m k sat arch).check.toOption.isNone then
        throw s!"refused: mma.sync path unmeasured on arch {arch} (D15; S:34102-34310)"
  let threads := (places.zip starts).map fun ((cta, tid), e) =>
    let here := places.filter (·.1 == cta)
    let warps := (here.map (·.2 / 32)).eraseDups.length
    let cluSize := (places.filter fun th => K.clu th.1 == K.clu cta).length
    let wgLanes := ((here.filter (·.2 / wgThreads == tid / wgThreads)).map fun th => 2 ^ (th.2 % wgThreads)).sum
    let env := threadEnv K cfg.block 0 cta tid code e used (V.locateIn K cta tid)
      arch maps mapOfBits paired warps cluSize wgLanes
    { cta, env : Thr }
  let bytes := V.vars.flatMap fun v => match v.space with
    | .shared => ctas.flatMap fun k => (List.range v.size).map fun b => (Loc.byte v.name (some (k, none)) b, none)
    | .local => places.flatMap fun (c, t) => (List.range v.size).map fun b => (Loc.byte v.name (some (c, some t)) b, none)
    | _ => (List.range v.size).map fun b => (Loc.byte v.name none b,
      match (L.tmaps.zip maps).find? (names[·.1.varId]? == some v.name) with
      | some (_, _, m) => if b < 128 then some (bits (mapBits m) (8 * b) 8) else some (v.initByte b)
      | none => some (v.initByte b))
  pure ⟨{ threads, bytes, clusters := K }, V, L,
    (0 :: lits).eraseDups, st.warned⟩

end Lachesis.Front
