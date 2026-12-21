import Front.Kit

/-!
# Retry loops, and a body's code

This module recognizes retry loops over the decoded lines and assembles a program's code (`codeOf`). Recognizing them
rests on the front end's one premise about code patterns: a recognized loop carries nothing (`SURFACE.md`, Premises).
It reads what each statement decodes to (`Out`), not a typed copy of PTX. A body is its statements' readings in
order, each label standing before a statement; a block leaves no trace (S:26278–26280). A loop is:
* a label `L`, then register statements (`pre`): unguarded, each read as register computations only (`regLine`:
  `Instr.alu`, `unpack`, `mapa`). A value the model leaves open (`havoc`) is not one: it need not compute alike in
  each iteration;
* the poll, unguarded: a query (`Out.query`) after its register lines, one `Instr.ld` into one register, or one
  `Instr.atom` `.cas`. A signed
  load into a wider register fails `loopAt`'s exit check. The comparison reads the wider register, so it cannot
  compare at the poll's width (`ld`, `setp`, S:17946–17949, S:15697–15784). A CAS always has the compare and
  replacement operands (`atom`, S:27240–27299);
* register statements (`post`), which hold the exit;
* the branch back: `@p bra L` or `@!p bra L`, or the exit forward and then the branch back, `@p bra X; bra L; X:`.

No label stands inside, and the loop carries nothing: every register an iteration reads is written earlier in that
iteration or nowhere in it, and the iteration writes the branch's predicate. So every attempt repeats one read, on
operands every iteration computes alike. A wait's post lines cannot overwrite its query's operands; the step checks the
exit in the thread state (`Instr.waitLoop`, S:29882–29891).
The step takes the loop as one instruction (`Instr.waitLoop`, `spin`, `casSpin`), after the lines that compute alike
and run once before it: `pre`, a query's own lines, and `early`, a polled read's post lines that read nothing the poll
writes and write nothing it reads or writes. A query no loop claims is its lines and a one-shot `Instr.test`, relaxed
(D-Q1).
-/

namespace Lachesis.Front

/-- The operands and destinations of a register line, an instruction whose only effect is to write the destinations
from the operands. -/
def regLine : Instr Reg → Option (List (Src Reg) × List Reg)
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
    Except String (Option (List (Instr Reg) × Nat)) := do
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
  -- The poll's own register lines, the poll, the register it writes and its operands. Any extension after a load is
  -- to a wider register, so the exit cannot pass the width test below (`ld` and `setp`).
  let poll : Option (List (Instr Reg) × Instr Reg × Reg × List (Src Reg)) := match at? pp with
    | some (none, .query qs o sc d a ph x h) =>
      if qs.all (regLine · |>.isSome) then some (qs, .waitLoop o sc d a ph x [] d false h, d, a :: x :: h.toList)
      else none
    | some (none, .ins (i@(.ld _ _ _ [d] a) :: _)) => some ([], i, d, [a])
    | some (none, .ins [i@(.atom _ _ _ .cas d a xs)]) => some ([], i, d, a :: xs)
    | _ => none
  let (some (p, rep, nb), some (qs, pi, d, reads)) := (back, poll) | return none
  let pr := reads.filterMap Src.reg?
  let rwl := fun is => (is.filterMap regLine).map fun (xs, ds) => (xs.filterMap Src.reg?, ds)
  let rw := fun ss => rwl (ls ss)
  let iter := rwl (ls pre ++ qs) ++ (pr, [d]) :: rw post
  let ws := iter.flatMap (·.2)
  let (ok, w) := iter.foldl (fun (ok, w) (rs, xs) => (ok && rs.all (fun r => w.contains r || !ws.contains r), xs ++ w))
    (true, [])
  if !(ok && w.contains p) then return none
  let isWait := pi matches .waitLoop ..
  let (early, exit) := post.span fun q => !isWait && (rw [q]).all fun (rs, ds) =>
    rs.all (· != d) && ds.all fun r => r != d && !pr.contains r
  let some body := (ls exit).mapM (fun | .alu o r xs => some (o, r, xs) | _ => none) | return none
  let hs := ls pre ++ qs ++ ls early
  let n := pre.length + 1 + post.length + nb
  -- a polled read's exit: one `setp` of the value read `d` against `x`, on the read's `8 * k` bits
  let test (k : Nat) : Except String (Cmp × Bool × Src Reg) := do
    if let [(.setp t wd sg, q, [.reg d', x])] := body then
      if q == p && d' == d && x != .reg d && wd == 8 * k then return (t, sg, x)
    throw "refused: a polling loop whose exit is other than one setp of the value read against another operand (`Cond.cmp`)"
  match pi with
  | .ld o sp k _ a =>
    let (t, sg, x) ← test k
    pure (some (hs ++ [.spin o sp k d a t sg x p rep], n))
  | .atom o sp k _ _ a [b, c] =>
    let (t, sg, x) ← test k
    let exitsOn := fun (m v : Nat) => (Cond.cmp t (8 * k) sg v rep).eval (.num m) == some true
    let still := b == c || match b, x with
      | .imm m, .imm v => exitsOn m v
      | _, _ => b == x && exitsOn 0 0
    if !still then
      throw "refused: a compare-and-swap loop whose iteration that repeats may swap (`Instr.casSpin`'s premise)"
    pure (some (hs ++ [.casSpin o sp k d a [b, c] t sg x p rep], n))
  | .waitLoop o sc _ a ph x _ _ _ h =>
    let writes := d :: body.map (·.2.1)
    if !writes.contains p || writes.any pr.contains then return none
    pure (some (hs ++ [.waitLoop o sc d a ph x body p rep h], n))
  | _ => pure none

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
    match ← (if labelled pc then loopAt code lbl labelled pc else pure none) with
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
