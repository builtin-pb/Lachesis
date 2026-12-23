import Front.Kit

/-!
# Retry loops, and a body's code

This module recognizes retry loops over the decoded lines and assembles a program's code (`codeOf`). Recognizing them
rests on the front end's one premise about code patterns: a recognized loop carries nothing (`SURFACE.md`, Premises).
It reads what each statement decodes to (`Out`), not a typed copy of PTX. A body is its statements' readings in
order, each label standing before a statement; a block leaves no trace (S:26278–26280). A loop is:
* a label `L`, then register statements (`pre`): unguarded, each read as register computations only (`regLine`:
  `Instr.alu`, `unpack`, `mapa`). A computation left open on every operand (`AluOp.any`) is not one, as it need not
  compute alike in each iteration; one open on some (a zero divisor's, `AluOp.unspec`) is taken once;
* the poll, unguarded: a query (`Out.query`) after its register lines, or one `Instr.ld` into one register or one
  `Instr.atom` `.cas`, with the lines that extend what it reads to a wider register (S:17946–17949). A CAS always has
  the compare and replacement operands (`atom`, S:27240–27299);
* the loop's body, its register computations after the poll (`AluOp`, but `any`);
* the branch back: `@p bra L` or `@!p bra L`, or the exit forward and then the branch back, `@p bra X; bra L; X:`,
  where the poll or the body writes `p`.

No label stands inside, and the loop carries nothing: every register an iteration reads is written earlier in that
iteration or nowhere in it. So every attempt repeats one read, on operands every iteration computes alike, and whether
it is the last is a function of the value read. The step takes the loop as one instruction (`Instr.waitLoop`, `spin`,
`casSpin`), after the lines that run once before it, `pre` and a query's own. A compare-and-swap loop is taken so where
an attempt that repeats swaps nothing by its text (`Instr.casSpin`): the values it exchanges are one operand; or its
comparand is a literal on which its body, reading no register from before it, leaves the loop; or its body is one test
against its comparand, passed by equality. A query no loop claims is its lines and a one-shot `Instr.test`,
relaxed (D-Q1).
-/

namespace Lachesis.Front

/-- The operands and destinations of a register line, an instruction whose only effect is to write the destinations
from the operands. -/
def regLine : Instr Reg → Option (List (Src Reg) × List Reg)
  | .alu (.any ..) .. => none
  | .alu _ d xs => some (xs, [d])
  | .mapa d a b => some ([a, b], [d])
  | .unpack _ ds a => some ([a], ds)
  | _ => none

/-- One statement's reading with its guard. -/
abbrev Stm := Guard Reg × Out

/-- The loop headed at statement `s` of a body, if any: the lines it runs (the hoisted lines, then the loop) and the
number of statements it takes. `lbl` gives a label's statement, and `labelled` whether a label stands before a
statement. -/
def loopAt (code : Array Stm) (lbl : String → Option Nat) (labelled : Nat → Bool) (s : Nat) :
    Option (List (Instr Reg) × Nat) := do
  let at? := fun q => if q != s && labelled q then none else code[q]?
  let lines? := fun q => match at? q with
    | some (none, .ins is) => if is.all (regLine · |>.isSome) then some is else none
    | _ => none
  let run := fun q => (List.range' q (code.size - q)).takeWhile (lines? · |>.isSome)
  let ls := fun (qs : List Nat) => (qs.filterMap lines?).flatten
  let pre := run s
  let pp := s + pre.length
  let post := run (pp + 1)
  let pb := pp + 1 + post.length
  -- the branch back: its predicate, whether the loop repeats while it is true, its statements
  let back : Option (Reg × Bool × Nat) := match at? pb with
    | some (some (p, pos), .bra t) =>
      if lbl t == some s then some (p, pos, 1)
      else match at? (pb + 1) with
        | some (none, .bra t') => if lbl t' == some s && lbl t == some (pb + 2) then some (p, !pos, 2) else none
        | _ => none
    | _ => none
  let some (p, rep, nb) := back | none
  -- the poll's own register lines, its operands, the register it writes, the lines that extend that, and the loop
  let some (qs, reads, d, ext, loop) := (match at? pp with
    | some (none, .query qs o sc d a ph x h) =>
      if qs.all (regLine · |>.isSome) then
        some (qs, a :: x :: h.toList, d, [], fun body => some (Instr.waitLoop o sc d a ph x body p rep h)) else none
    | some (none, .ins (.ld o sp k [d] a :: ext)) => some ([], [a], d, ext, fun body => some (.spin o sp k d a body p rep))
    | some (none, .ins (.atom o sp k .cas d a [b, c] :: ext)) => some ([], [a, b, c], d, ext, fun body =>
      if b == c || (match b, body with
        | .imm m, _ => (Cond.loop noLaunch {} d body p rep).any fun (e : Cond) => e.eval (.num m) == some true
        | _, [(.setp t w sg, _, xs)] => xs == [Src.reg d, b] && (Cond.cmp t w sg 0 rep).eval (.num 0) == some true
        | _, _ => false) then some (.casSpin o sp k d a [b, c] body p rep) else none)
    | _ => none) | none
  let some body := (ext ++ ls post).mapM (fun | .alu o r xs => some (o, r, xs) | _ => none) | none
  let rw := fun is => (is.filterMap regLine).map fun (xs, ds) => (xs.filterMap Src.reg?, ds)
  let iter := rw (ls pre ++ qs) ++ (reads.filterMap Src.reg?, [d]) :: rw (ext ++ ls post)
  let ws := iter.flatMap (·.2)
  let (ok, _) := iter.foldl (fun (ok, w) (rs, xs) => (ok && rs.all (fun r => w.contains r || !ws.contains r), xs ++ w))
    (true, [])
  guard (ok && (d :: body.map (·.2.1)).contains p)
  pure (ls pre ++ qs ++ [← loop body], pre.length + 1 + post.length + nb)

/-- A line before labels are placed: an instruction, a branch to a label, an indexed branch through a table. -/
inductive Line
  | ins (g : Guard Reg) (i : Instr Reg)
  | bra (g : Guard Reg) (l : String)
  | brx (g : Guard Reg) (idx : Reg) (table : String)

/-- A body's lines, and the index of each statement's first line. A loop becomes its hoisted lines and its one
instruction, a query no loop claims a one-shot test, relaxed (D-Q1), and a return, in an entry's body, an exit
(S:26558). `labels` gives each label's statement. -/
def bodyLines (code : Array Stm) (labels : List (String × Nat)) : Except String (List Line × Array Nat) := do
  let lbl := fun l => labels.lookup l
  let labelled := fun q => labels.any (·.2 == q)
  let mut out : Array Line := #[]
  let mut pos : Array Nat := #[]
  let mut pc := 0
  for _ in [0:code.size] do
    let some (g, o) := code[pc]? | break
    -- A back edge needs a label. Skip scanning the remaining instructions at each unlabelled pc.
    match if labelled pc then loopAt code lbl labelled pc else none with
    | some (is, k) =>
      pos := pos ++ (List.replicate k out.size).toArray
      out := out ++ (is.map (Line.ins none)).toArray
      pc := pc + k
    | none =>
      pos := pos.push out.size
      out := out ++ (match o with
        | .ins is => is.map (Line.ins g)
        | .bra l => [Line.bra g l]
        | .brx i t => [Line.brx g i t]
        | .query qs _ sc d a ph x h => (qs ++ [Instr.test sc d a ph x h]).map (Line.ins g)
        | .ret => [Line.ins g .exit]).toArray
      pc := pc + 1
  pure (out.toList, pos)

/-- A body as read: its statements' readings, each label's statement, and its `.branchtargets` tables
(S:48777–48784). -/
structure Body where
  code : Array Stm
  labels : List (String × Nat)
  tables : List (String × List String)

/-- The program's code and each body's entry. Each body's lines are followed by an `exit`. Labels, each declared once
in the program (the runner emits every thread in one block), are resolved to their lines. -/
def codeOf (bodies : List Body) : Except String (List (Guard Reg × Instr Reg) × List Nat) := do
  let names := bodies.flatMap fun b => b.labels.map (·.1) ++ b.tables.map (·.1)
  if names.eraseDups.length != names.length then throw "a label declared twice"
  let mut parts : Array (List Line × Nat) := #[]
  let mut labels : List (String × Nat) := []
  let mut n := 0
  for b in bodies do
    let (lines, pos) ← bodyLines b.code b.labels
    labels := labels ++ b.labels.map fun (l, q) => (l, n + pos.getD q lines.length)
    parts := parts.push (lines, n)
    n := n + lines.length + 1
  let tables := bodies.flatMap (·.tables)
  let place := fun (l : String) => match labels.lookup l with
    | some t => pure t
    | none => throw s!"a branch to {l}, not a label of the program"
  let code ← parts.toList.flatMapM fun (lines, _) => do
    let ls ← lines.mapM fun
      | .ins g i => pure (g, i)
      | .bra g l => do pure (g, Instr.bra (← place l))
      | .brx g idx t => match tables.lookup t with
        | some ts => do pure (g, Instr.brx idx (← ts.mapM place))
        | none => throw s!"an indexed branch through {t}, not a .branchtargets table of the program"
    pure (ls ++ [(none, .exit)])
  pure (code, parts.toList.map (·.2))

end Lachesis.Front
