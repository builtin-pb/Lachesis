import Tools.Search
import Front.Litmus

/-!
# A litmus file's verdict

The runner turns a litmus file into a verdict and a mark. The front end reads the file (`Front.readLitmus`). The launch
gives each location its initial value and home CTA (`launch`), and the values tried are the file's own (`domOf`). The
search (`Search.lean`) reports what it found, which is read as a verdict (`Verdict`) and marked against the file's
expectation (`Mark`, `judge`). `Main.lean` runs this over files (`lake exe evtchk FILE...`, from `Lachesis/`); decided
programs read `verdictOf`. The runner is untrusted: a verdict that something does not happen rests on the search alone.

## The file format

A litmus test is a file `litmus/<topic>/<name>.litmus` at the repository root, one directive per line. A line starting
with `#` is a comment, and the lines of a thread's body are indented (`Front.readHeader`). The front end reads the
program, which stands for a module whose address size is 64, since a litmus file has no module directives
(`Front.readLitmus`). The checker reads the outcome and its expectations: the `expect`, `program`, `reads`, `final` and
`values` lines (`testOf`).
- `name NAME`, `records TEXT` (the hardware records, `T<n>`, and index lines), `status TEXT` (the evidence's status,
  with machines: `PTX` where the expectation comes from PTX's text, else the codes of `hardware/INDEX.md`, such as `HW+`
  and `HW0`), `note TEXT` (any number): kept, not read.
- `expect allowed|forbidden|bad [KIND, …]|unseen [departs ID…]`: the outcome's expectation, as the hardware records or
  PTX's text give it. `allowed`: a machine showed the outcome. `forbidden`: PTX forbids it. `bad`: a machine broke the
  program, or PTX clearly calls it racy, faulting or undefined; the kinds in brackets, if any, are the faults the
  verdict must show, each a name it prints (`faultKinds`), as in `expect bad [hang]`, taken from PTX's text, never from
  a model's verdict. `unseen`: never observed, where PTX's text is open either way,
  or silent and the hardware test's positive control fired. The departures named after `departs` are those that give
  the expectation up, each a departure's ID (`D<n>` or `D-<NAME>`) with an entry in the build's `Lachesis/SURFACE.md`
  (`isDeparture`); otherwise `evtchk` marks the file `NOTCOV`. The runner cannot check that a departure explains a
  loss, so naming one changes no mark: a decided loss on the `expect` line keeps its `FAIL`, and its verdict says
  `departs D-UNF (may explain, not checked)` where the line names D-UNF and the program has an unfused operation
  (`markOf`). A departure named in a file that passes is reported `stale`.
- `program clean|bad [KIND, …]` (optional): the program's verdict over all its runs. It is written only where PTX's
  text decides it, with its reason and `S:` lines in a `note`, never from a model's verdict: `bad` when some run has a
  data race (S:7116–7119) or another fault PTX names, with its kinds as `expect bad` takes them, `clean` when none
  does. `expect bad` already states `program bad`.
- `grid X Y Z`, `block N`, `cluster X Y Z`, `arch N`: the launch (defaults 1, 1, 1; `grid N` and `cluster N` are
  `N 1 1`), its clusters blocks of CTAs tiling the grid (`Front.Clusters`), and the device's architecture (default 103,
  the B300's, `Env.b300`, D15). A cluster of one CTA means no cluster dimension (`Front.readLitmus`).
- `decl PTX`: a module-scope variable declaration, such as `decl .global .u32 x;`. A global's bytes start as its
  initializer's, else 0; a shared or `.local` variable's are leftover contents (S:2915, S:4177–4179; `Decoded.bytes`).
- `local PTX`: a declaration inside the kernel, a register or a variable, such as `local .shared .b64 bar;`. The
  registers `%r<32>` and `%f<16>` (32 bits), `%rd<32>` (64 bits) and `%p<16>` (predicates) are declared already.
- `directive PTX`: an entry directive, such as `directive .explicitcluster`.
- `launch DEVICE [after LAUNCH…] [early LAUNCH…]` (any number, before its threads): starts a launch of a program of several
  (`HostProgram`), numbered from 0 in file order: the `thread` lines after it, up to the next, are its threads. It runs
  on device `DEVICE`; it starts once the launches named after `after` complete (S:7284–7300), and may
  start before those named after `early` do, on its device (`griddepcontrol.launch_dependents`), its
  `griddepcontrol.wait` then waiting for them (S:28635–28647). The CTAs
  of all launches are numbered in the one grid. With no such line the file is one launch.
- `alias NEW OLD`: `.global` variable `NEW` names variable `OLD`'s bytes at another address (`HostProgram.mapped`,
  S:6841–6843), as a peer's buffer mapped here; a `final` line names `OLD`. A `NEW` of several `alias` lines is a multimem
  address of all their variables, one in each memory (S:6846–6852): only `multimem` instructions may access it.
- `thread CTA TID`: starts a thread, run by the thread of the grid's CTA `CTA` (numbered `x` fastest, `Front.pos`; in a
  one-dimensional grid `%ctaid.x = CTA`) with `%tid.x = TID`. Its body is the indented lines after it, plain PTX,
  labels included. A place given twice is an error. Threads are numbered from 0 in file order. The launch's threads are
  the listed ones (`Prog.Launch`): a place no `thread` line names runs no thread and takes part in no rendezvous, while
  a listed thread whose body is only `exit` is launched and exits, so a rendezvous needing it hangs (D-EX). No hardware
  record tells the two apart: lanes never launched act as exited ones (`hardware/index/collectives-warp.md:7`). A
  hardware test's thread that exits at once is listed with its `exit`, as the test launched it.
- `reads I V…`: thread `I`'s memory loads and atomics answer `V…` in program order, one answer per instruction (a
  recognized loop's read is its exiting one; a vector load's answer is its elements' values, little-endian,
  `Search.outcome`); `_` is any value. A thread without `reads` may read anything.
- `final SYM[+OFF][:BYTES] = V`: the final value of a variable's bytes (offset 0 and 4 bytes by default).
- `tensormap MAP = TENSOR .TYPE dims {N…} strides {S…} box {B…} steps {Q…} swizzle none|32|64|128 [atom 32|64]`:
  the launch places a tensor map at `.param` variable `MAP`'s generic address (`Env.tmap`, `Front.tmapOf`; the host's
  map, S:5520–5526) over `.global` variable `TENSOR`: its element type (`.b4x16` for 4-bit elements, `.b4x16_p64`
  for those padded in shared memory), each dimension's size in elements, the byte strides of dimensions 1 and up, the box
  and the traversal steps per dimension, and the swizzle span and atom (16 where none is given). `MAP`'s first 128 bytes
  hold the map's bits (`Front.mapBits`), and the launch reads any 128 bytes as the map they encode (`Env.mapOf`,
  `Front.mapOfBits`).
- `values V…`: additional values for the search to try (`domOf`).
-/

namespace Lachesis.Runner

open Front

/-! ## The outcome and its expectations

The lines the front end skips (`Front.readHeader`), read here: what the test expects (`expect`, `program`) and the
outcome it asks about (`reads`, `final`, `values`). -/

/-- The fault kinds a verdict names (`verdictOfFound`): the checker's (`Check.Wit.faults`), a hang and an undefined
program. -/
def faultKinds : List String :=
  ["race", "lifetime", "window", "invalid", "leftover", "leak", "try_cancel", "hang", "undefined"]

#guard faultKinds.all fun k => ["hang", "undefined"].contains k ||
  ((include_str "Check.lean").splitOn s!"then [\"{k}\"]").length > 1

/-- A `bad` line's fault kinds as written after it: none, or `[KIND, …]`. -/
def kindsText (ks : List String) : String := if ks.isEmpty then "" else s!" [{", ".intercalate ks}]"

/-- An outcome's expectation (the `expect` line); `bad` with the fault kinds it names (`shows`), none where any fault
will do. -/
inductive LitmusExpect
  | allowed | forbidden | bad (kinds : List String) | unseen
  deriving DecidableEq, Repr, Inhabited

def LitmusExpect.print : LitmusExpect → String
  | .allowed => "allowed" | .forbidden => "forbidden" | .bad ks => "bad" ++ kindsText ks | .unseen => "unseen"

def LitmusExpect.all : List LitmusExpect := [.allowed, .forbidden, .bad [], .unseen]

/-- A whole-program verdict, optional; `bad` with the fault kinds it names, as `LitmusExpect.bad`. -/
inductive LitmusProgVerdict
  | clean | bad (kinds : List String)
  deriving DecidableEq, Repr, Inhabited

def LitmusProgVerdict.print : LitmusProgVerdict → String
  | .clean => "clean" | .bad ks => "bad" ++ kindsText ks

def LitmusProgVerdict.all : List LitmusProgVerdict := [.clean, .bad []]

/-- The fault kinds a `bad` expectation names, the program's (`expect bad`'s and `program bad`'s): what the verdict
must show where the mark reads the program's verdict (`needsProg`). -/
def kindsOf (e : LitmusExpect) (p : Option LitmusProgVerdict) : List String :=
  ((match e with | .bad ks => ks | _ => []) ++ match p with | some (.bad ks) => ks | _ => []).eraseDups

/-! `find? (·.print == w)` takes the first match: each list's spellings are distinct, and each list holds every value of
its type, `bad` naming no kinds; the kinds are read after the word (`readKinds`). -/

#guard (LitmusExpect.all.map (·.print)).Nodup
#guard (LitmusProgVerdict.all.map (·.print)).Nodup

theorem expect_all (e : LitmusExpect) : e ∈ LitmusExpect.all ∨ ∃ ks, e = .bad ks := by
  cases e <;> simp [LitmusExpect.all]

theorem verdict_all (v : LitmusProgVerdict) : v ∈ LitmusProgVerdict.all ∨ ∃ ks, v = .bad ks := by
  cases v <;> simp [LitmusProgVerdict.all]

/-- The fault kinds `[KIND, …]` opening the words `ws` after a `bad`, each one of `faultKinds` and none twice, and the
words after them; none where `ws` does not open with `[`. -/
def readKinds (ws : List String) : Except String (List String × List String) :=
  if !(ws.head?.any (·.startsWith "[")) then pure ([], ws) else
  match ws.findIdx? (·.endsWith "]") with
  | none => throw s!"unclosed fault kinds `{" ".intercalate ws}`"
  | some n =>
    let text := " ".intercalate (ws.take (n + 1))
    let ks := ((text.drop 1).dropEnd 1).toString.splitOn "," |>.map (·.trimAscii.toString)
    if ks.all faultKinds.contains && ks.eraseDups.length == ks.length then pure (ks, ws.drop (n + 1))
    else throw s!"bad fault kinds `{text}`: each one of {faultKinds}, none twice"

/-- A litmus file's header lines, the unindented ones (`Front.lineOf`), each with its words. -/
def headerLines (text : String) : List (String × List String) :=
  (text.splitOn "\n").filterMap fun raw => match lineOf raw with
    | some (false, line) => some (line, words raw)
    | _ => none

/-- The `expect` line, with the departures it names, and the `program` line, each line's last winning (by default
`unseen` with none, and none): what marks a file the front end refuses (`judgeRefused`) and one it reads (`testOf`). -/
def expectLines (text : String) : Except String (LitmusExpect × List String × Option LitmusProgVerdict) :=
  (headerLines text).foldlM (fun (e, ds, p) (line, ws) => match ws with
    | "expect" :: w :: rest => do
      let some x := LitmusExpect.all.find? (·.print == w) | throw s!"bad expect {w}"
      let (x, rest) ← if x == .bad [] then (fun (ks, r) => (.bad ks, r)) <$> readKinds rest else pure (x, rest)
      match rest with
      | [] => pure (x, [], p)
      | "departs" :: d :: ds => pure (x, d :: ds, p)
      | _ => throw s!"unknown litmus line `{line}`"
    | "program" :: w :: rest => do
      let some x := LitmusProgVerdict.all.find? (·.print == w) | throw s!"bad program {w}"
      match x, ← readKinds rest with
      | .bad _, (ks, []) => pure (e, ds, some (.bad ks))
      | .clean, ([], []) => pure (e, ds, some .clean)
      | _, _ => throw s!"unknown litmus line `{line}`"
    | "expect" :: _ | "program" :: _ => throw s!"unknown litmus line `{line}`"
    | _ => pure (e, ds, p)) (.unseen, [], none)

/-- `SURFACE.md`'s lines, embedded when this module is compiled. Lake does not track a file `include_str` reads, so
`evtchk` sees an edit to `SURFACE.md` only after `Tools.Runner` is rebuilt. -/
private def surfaceLines : List String := (include_str "../SURFACE.md").splitOn "\n"

/-- A departure ID (`D<n>` or `D-<NAME>`) with an entry in the build's `SURFACE.md`: a line opening `**ID**` or
`**ID,`, after an optional `- `. -/
def isDeparture (id : String) : Bool :=
  let shaped := match id.toList with
    | 'D' :: '-' :: n => !n.isEmpty && n.all fun c => c.isUpper || c.isDigit
    | 'D' :: n => !n.isEmpty && n.all Char.isDigit
    | _ => false
  shaped && surfaceLines.any fun l =>
    ["", "- "].any fun b => l.startsWith s!"{b}**{id}**" || l.startsWith s!"{b}**{id},"

private def unfusedDeparture : String := "D-UNF"

#guard isDeparture unfusedDeparture
#guard ((include_str "../Front/Compute.lean").splitOn "\n").any
  (·.startsWith s!"Departure from PTX (premise, looser): {unfusedDeparture}.")

/-- A file's expectations as `evtchk` prints them: the expectation, its departures, the `program` line. -/
def expectText (e : LitmusExpect) (ds : List String) (p : Option LitmusProgVerdict) : String :=
  e.print ++ (if ds.isEmpty then "" else s!",departs {" ".intercalate ds}") ++
    (match p with | some p => s!",program {p.print}" | none => "")

/-- A `final SYM[+OFF][:BYTES] = V` line's cell as written (`rest`, the text after `final`): its variable's name,
offset, size (4 where none is given) and value. -/
def cellOf (rest : String) : Except String (String × Nat × Nat × Nat) := do
  let [l, r] := rest.splitOn "=" | throw s!"bad final `{rest}`"
  let (l, bytes) ← match (l.trimAscii.toString).splitOn ":" with
    | [a, b] => do pure (a, ← natOf b.trimAscii.toString)
    | [a] => pure (a, 4)
    | _ => throw s!"bad final `{rest}`"
  let (sym, off) ← match l.splitOn "+" with
    | [a, o] => do pure (a.trimAscii.toString, ← natOf o.trimAscii.toString)
    | [a] => pure (a.trimAscii.toString, 0)
    | _ => throw s!"bad final `{rest}`"
  pure (sym, off, bytes, ← natOf r.trimAscii.toString)

/-- A final cell resolved in the program read (`cellOf`): 1, 2, 4 or 8 bytes of a header variable at an offset aligned
to the size, in significance order, a shared one's instance the single CTA's; and the value. -/
def finalOf (R : LitmusRead) : String × Nat × Nat × Nat → Except String (List Loc × Nat)
  | (sym, off, bytes, val) => do
  if !(R.L.vars.any (·.2.items.any (·.name == sym))) then throw s!"unknown final variable `{sym}`"
  if !([1, 2, 4, 8].contains bytes) || off % bytes != 0 then throw s!"a final of {bytes} bytes at {sym}+{off}"
  let some v := R.V.vars.find? (·.name == sym) | throw s!"final: {sym}, not of the .global, .shared, .param or .local space"
  if v.space == .local then throw s!"a final of thread-local {sym}"
  if off + bytes > v.size then throw s!"a final past {sym}"
  let place ← if v.space != .shared then pure none else match (R.d.threads.map (·.cta)).eraseDups with
    | [k] => pure (some (k, none))
    | _ => throw s!"a final of shared {sym} with several CTAs"
  pure ((List.range bytes).map fun i => Loc.byte v.name place (off + i), val)

/-- A litmus file as the checker reads it: the front end's reading (`Front.readLitmus`), its expectations and the
departures giving them up (`expectLines`), its `reads` lines and extra `values`, in file order, and its `final` cells
(`finalOf`). -/
structure Test where
  R : LitmusRead
  expect : LitmusExpect
  departs : List String
  program : Option LitmusProgVerdict
  reads : List (Nat × List (Option Nat))
  values : List Nat
  finals : List (List Loc × Nat)

/-- A litmus text read for the checker: its expectations, its `reads`, `values` and `final` lines as written, then the
front end's reading, in which the final cells are resolved; a malformed line is reported before a program the front
end refuses. -/
def testOf (text : String) : Except String Test := do
  let (expect, departs, program) ← expectLines text
  let (reads, values, cells) ← (headerLines text).foldlM (fun (rs, vs, cs) (line, ws) => match ws with
    | "reads" :: i :: as => do
      pure (rs ++ [(← natOf i, ← as.mapM fun a => if a == "_" then pure none else some <$> natOf a)], vs, cs)
    | ["reads"] => throw s!"unknown litmus line `{line}`"
    | "values" :: xs => do pure (rs, vs ++ (← xs.mapM natOf), cs)
    | "final" :: _ => do pure (rs, vs, cs ++ [← cellOf (line.drop "final".length).toString.trimAscii.toString])
    | _ => pure (rs, vs, cs)) ([], [], [])
  let R ← readLitmus text
  pure { R, expect, departs, program, reads, values, finals := ← cells.mapM (finalOf R) }

/-- The warnings a decode gives (`Front.Warned`), each after a tab, one for each kind it read at least once. `evtchk`
prints them once per file (on a kernel's line, a litmus file's verdict or its `AUDIT` line).
`verdictOf` and `summary` carry none, so a decided program about a program read with a warning rests on its premise. -/
def warnings (w : Front.Warned) : String :=
  (if w.unfused == 0 then "" else s!"\twarning: {w.unfused} floating-point add, sub or mul without a rounding " ++
    s!"modifier read as unfused .rn ({unfusedDeparture}, S:11662-11667). Verdicts apply to the unfused program. " ++
    "T958 tested --fmad=false, -O0 and -G on scalar .f32. In T1555's sm_100a probe, ptxas 12.9.41, 12.9.86 " ++
    "and 13.0.88 fused a packed .f32x2 mul/sub with --fmad=false even with explicit .rn (a compiler bug).") ++
  (if w.uni == 0 then "" else s!"\twarning: {w.uni} unguarded bra.uni read as bra, exactly (S:26346-26353: .uni " ++
    "promises the guard and target the same in every active thread of the warp, which holds of an unguarded branch " ++
    "to a label)") ++
  (if w.guardedUni == 0 then "" else s!"\twarning: {w.guardedUni} guarded bra.uni read as bra on a premise " ++
    "(S:26346-26347: .uni promises the guard the same in every active thread of the warp; D-UNI); ptxas exploits " ++
    "the promise where a guard diverges (T1286), so what is decided holds where each guarded bra.uni's guard agrees " ++
    "across its warp: write bra to get what it states")

/-! ## Verdicts and marks -/

/-- A program's verdict: decided, bad (with its faults, a hang among them), the outcome admitted. -/
structure Verdict where
  decided : Bool
  bad : Bool
  admits : Bool
  faults : List String
  deriving Repr

/-- A file's mark (`markOf`). -/
inductive Mark | pass | miss | fail | refusedPass | refusedMiss
  deriving DecidableEq, Repr

def Mark.name : Mark → String
  | .pass => "PASS" | .miss => "MISS" | .fail => "FAIL" | .refusedPass => "REFUSED" | .refusedMiss => "REFUSED-MISS"

/-- The worse of two parts' marks (`markOf`). -/
def Mark.both : Mark → Mark → Mark
  | .fail, _ | _, .fail => .fail
  | .miss, _ | _, .miss => .miss
  | m, _ => m

/-- Whether a verdict shows the fault kinds `ks` a `bad` line names: it is bad, each kind among its faults. -/
def Verdict.shows (v : Verdict) (ks : List String) : Bool := v.bad && ks.all v.faults.contains

/-- When each expectation passes. `allowed`: the outcome is admitted (faulting or not), the program is judged to hang,
or the program is refused. `forbidden`: no admitted realization has the outcome; otherwise a completeness `MISS`, a
refusal included. `bad`: the program is bad with every fault kind the line names (`Verdict.shows`), or refused.
`unseen`: always. A `program` line is scored as well: `program bad` passes as `expect bad` does and fails otherwise;
`program clean` passes when the program is clean and is a `MISS` when bad or refused. A test's mark is the worse of its
parts, and an undecided verdict is a failure. A program the front end refuses is therefore `REFUSED`, or `REFUSED-MISS`
under `forbidden` or `program clean`. -/
def judgeRefused (e : LitmusExpect) (p : Option LitmusProgVerdict) : Mark :=
  if e == .forbidden || p == some .clean then .refusedMiss else .refusedPass

/-- A decoded program's verdict's mark (a program the front end refuses is marked by `judgeRefused`; one the checker's
premises refuse is an undecided search, `Search.lean`). -/
def judge (e : LitmusExpect) (p : Option LitmusProgVerdict) (v : Verdict) : Mark :=
  if !v.decided then .fail else
  let outcome : Mark := match e with
    | .allowed => if v.admits || v.faults.contains "hang" then .pass else .fail
    | .forbidden => if v.admits then .miss else .pass
    | .bad ks => if v.shows ks then .pass else .fail
    | .unseen => .pass
  let program : Mark := match p with
    | none => .pass
    | some (.bad ks) => if v.shows ks then .pass else .fail
    | some .clean => if v.bad then .miss else .pass
  outcome.both program


/-! ## Launching a decoded program -/

/-- The lines a line may be followed by: a branch's target (or `.branchtargets` targets), and the next line unless the
line is an unguarded `bra` or `exit`, which never fails; a failed line falls through (`Fails`). -/
def succs (code : List (Guard Reg × Instr Reg)) (k : Nat) : List Nat := match code[k]? with
  | some (g, .bra t) => if g.isSome then [k + 1, t] else [t]
  | some (_, .brx _ ts) => (k + 1) :: ts
  | some (g, .exit) => if g.isSome then [k + 1] else []
  | some _ => [k + 1]
  | none => []

/-- The lines reachable from `start`. -/
def reachFrom (code : List (Guard Reg × Instr Reg)) (start : List Nat) : List Nat := Id.run do
  let mut seen : Array Bool := Array.replicate code.length false
  let mut work := start
  let edges := ((List.range code.length).map fun k => (succs code k).length).sum
  for _ in List.range (start.length + edges) do
    match work with
    | [] => pure ()
    | k :: rest =>
      work := rest
      if k < code.length && !seen[k]! then
        seen := seen.set! k true
        work := succs code k ++ work
  return (List.range code.length).filter (seen[·]!)

/-- A thread's lines reachable from its entry that meet (`Instr.mask`). -/
def meetLines (th : Thr) : List Nat :=
  (reachFrom th.env.code [th.env.entry]).filter fun k => (th.env.code[k]?).any fun (_, i) => i.mask.isSome

/-- How many meetings a thread's runs within `fuel` steps make at most: its reachable lines that meet, or `fuel` when
one of them lies on a cycle (a thread numbers its meetings at run time, `TState.meets`). -/
def meetBound (fuel : Nat) (th : Thr) : Nat :=
  let code := th.env.code
  let ks := meetLines th
  if ks.any fun k => (reachFrom code (succs code k)).contains k then fuel else ks.length

/-- Every location a decoded program's runs within `fuel` steps can touch but a Tensor Memory cell and a warp's
instance (numbered past them, `launch`): its bytes; for a CTA barrier line it reaches, the
words its name can take (an immediate's, or any of the 16 for a register, on the values `vs`), for a cluster barrier
line, its rounds up to the bound; each CTA's or pair's Tensor Memory allocators; each warpgroup's `setmaxnreg` word. -/
def locsOf (d : Decoded) (fuel : Nat) (vs : List Nat) : List Front.Loc :=
  let keyed := d.threads.flatMap fun th =>
    let n := meetBound fuel th
    let lineLocs : Instr Reg → List Front.Loc
      | .bar b .. => (full :: vs ++ List.range 16).filterMap fun v =>
          (({ regs := fun _ => some v } : TState Reg).barId th.env b).map th.env.bar
      | .cluArrive _ => (List.range n).map th.env.round
      | _ => []
    (meetLines th).flatMap fun k => (th.env.code[k]?).elim [] (lineLocs ·.2)
  let allocs := d.threads.filterMap (·.env.alloc)
  let wgs := d.threads.filterMap (·.env.wg)
  let hands := d.threads.filterMap (·.env.pair.map (·.hand))
  (d.bytes.map (·.1) ++ keyed.eraseDups ++ allocs ++ wgs ++ hands).eraseDups

/-- The number of the first warp instance (`launch`), past every Tensor Memory cell's. -/
def meetBase : Nat := 2 ^ 32

/-- The CTA, warp and membermask of the warp instance numbered `i` (`launch`). -/
def instOf (i : Nat) : Nat × Nat × Nat :=
  let j := (i % aliasBase - meetBase) / 2 ^ 32
  (j / 2 ^ 19, j / 2 ^ 14 % 32, (i % aliasBase - meetBase) % 2 ^ 32)

/-- The launch: each location's initial value (`Front.Loc.init`; a global byte's is its initializer's,
`Decoded.bytes`), its home CTA (`Front.Loc.home`) and its state space (`Front.Vars.spaceOf`). The Tensor Memory cells and
the warps' instances, too many to list, are numbered arithmetically past the other locations (`locsOf`), the instances
from `meetBase` by CTA, warp, count and membermask, and only those a run touches enter its program (`Launch.prog`). The other locations are numbered by their first place in `locsOf`, looked up in a table
built once (`num`), since an MMA locates thousands of bytes. The clusters `absent` never start: their threads run
nothing (their code is empty, `Prog.Scheduled`). A success may cancel those and the clusters `free` lists
(`Launch.free`). -/
def launch (d : Decoded) (V : Vars) (fuel : Nat) (vs : List Nat) (absent free : List Nat := []) :
    Lachesis.Launch Reg × (Front.Loc → Nat) × List Front.Loc :=
  let ls := locsOf d fuel vs
  let nLs := ls.length
  let tmemBase := nLs + 1
  let num : Std.HashMap Front.Loc Nat := ls.zipIdx.foldl (fun m (l, i) => m.insertIfNew l i) {}
  let idx : Front.Loc → Nat := fun
    | .cell c ln col => tmemBase + (c * 128 + ln) * 512 + col
    | .meet c w m n => meetBase + ((c * 32 + w) * 2 ^ 14 + n) * 2 ^ 32 + m
    | l => match d.host.bind (·.mapped) with
      | some f => aliasBase * (f l).2 + num.getD (f l).1 nLs
      | none => num.getD l nLs
  let locArr := ls.toArray
  let locOf : Nat → Option Front.Loc := fun i =>
    let i := i % aliasBase
    if i ≤ nLs then locArr[i]? else
    if meetBase ≤ i then
      let (c, w, m) := instOf i
      some (.meet c w m ((i - meetBase) / 2 ^ 32 % 2 ^ 14)) else
    let j := i - tmemBase
    some (.cell (j / (128 * 512)) (j / 512 % 128) (j % 512))
  let envs := d.threads.map fun th =>
    ({ code := if absent.contains (d.clusters.clu th.cta) then [] else th.env.code, entry := th.env.entry, initial := th.env.initial, tid := th.env.tid, window := th.env.window,
       locate := fun sp k a => (th.env.locate sp k a).bind fun l => match l with
         | .cell .. | .heap .. => some (idx l)
         | l => (num.get? l).map fun _ => idx l,
       multi := th.env.multi.map fun at_ k a => (at_ k a).map idx,
       mapa := th.env.mapa, ctaSize := th.env.ctaSize,
       cluSize := th.env.cluSize, leader := th.env.leader, policy := th.env.policy, bar := fun b => idx (th.env.bar b), round := fun m => idx (th.env.round m),
       meet := fun m n => idx (th.env.meet m n), arch := th.env.arch,
       alloc := th.env.alloc.map idx, tmap := th.env.tmap, param := th.env.param, mapOf := th.env.mapOf, wg := th.env.wg.map idx,
       wgLanes := th.env.wgLanes,
       pair := th.env.pair.map fun p => ⟨fun i => ((locOf i).bind p.peer).map idx, idx p.hand⟩ } : Env Reg Nat)
  let initOf : Nat → Lachesis.Val := fun i => match locOf i with
    | some l => l.init
        (fun v b => match d.bytes.lookup (Front.Loc.byte v none b) with
          | some none => .leftover
          | i => .num (i.join.getD 0))
        (fun _ _ => .leftover)
    | none => .num 0
  let homeOf : Nat → Nat := fun i => ((locOf i).map (·.home)).getD 0
  let inSpace := fun (sp : Space) => (ls.filter (V.spaceOf · == sp)).map idx
  let host : HostProgram Nat Nat := match d.host with
    | some ⟨launch, device, prereqs, inFlight, mapped⟩ =>
      ⟨launch, device, prereqs, inFlight, mapped.map fun _ i => (i % aliasBase, i / aliasBase)⟩
    | none => {}
  ({ envs, ctas := d.threads.map (·.cta), init := initOf, home := homeOf, shared := inSpace .shared,
     param := inSpace .param, locals := inSpace .local, tmem := fun i => nLs < i % aliasBase && i % aliasBase < meetBase, clu := d.clusters.clu, mem := fun i => match locOf i with
       | some (.byte ..) | some (.heap ..) => true
       | _ => false, unnumbered := (· == nLs), answer := Front.clcAnswer d.clusters, absent, free,
     several := d.host.isSome, host }, idx, ls)

/-- The numbers the file's statements name, each literal at every width it may be read at (`Front.litAt`), and 0. -/
def litsOf (L : LitmusFile) : List Nat :=
  0 :: (bodyWords (L.threads.flatMap (·.2))).eraseDups.flatMap fun w =>
    ([.u 16, .u 32, .u 64, .f Float.f16 1, .f Float.f32 1, .f Float.f64 1] : List PTX.Ty).filterMap fun t =>
      match litAt t w with | some (.ok n) => some n | _ => none

/-- The general search domain (what a line may be told and pick): the program's literals (`litsOf`), its variables' initial words, the file's
`values`, the values its `reads` and `final` lines name, and where it has an `activemask`, each set of a warp's launched
lanes (S:28517–28524). `searchOf` adds a `try_cancel`'s successes. -/
def domOf (T : Test) : List Nat :=
  let (d, V) := (T.R.d, T.R.V)
  let masks := if d.threads.any (fun th => th.env.code.any fun (_, i) => i matches .activemask _) then
      let warps := (d.threads.map fun th => (th.cta, th.env.tid / 32)).eraseDups
      warps.flatMap fun w => ((d.threads.filter fun th => (th.cta, th.env.tid / 32) == w).map (·.env.tid % 32)).sublists.map
        fun ls => ls.foldl (fun a l => a + 2 ^ l) 0
    else []
  (litsOf T.R.L ++ (V.vars.flatMap (·.init)).map Fin.val ++ T.values ++ masks ++ T.reads.flatMap (·.2.filterMap id) ++
    T.finals.map (·.2)).eraseDups

/-- The threads that reach an instruction `p` holds of. -/
def reachers (d : Decoded) (p : Instr Reg → Bool) : List Thr :=
  d.threads.filter fun th => (reachFrom th.env.code [th.env.entry]).any fun n => th.env.code[n]?.any fun (_, i) => p i

/-- The program at each choice of the cache policies tried (`Env.policy`), a search each (`searchOf`). Where a thread
reaches a `createpolicy`, `cachePolicies` and the values of `dom`, all of them, or all but one, left out for a hint that names
it; no other program reads a policy but `cachePolicies`. -/
def policies (d : Decoded) (dom : List Nat) : List Decoded :=
  if (reachers d (· matches .createPolicy ..)).isEmpty then [d] else
    (dom :: (dom.filter (!cachePolicies.contains ·)).map dom.erase).map fun ps => { d with threads := d.threads.map fun th =>
      { th with env := { th.env with policy := (cachePolicies ++ ps).contains } } }

/-- A choice of leaders: the place of the leader (`Env.leader`) under a membermask in a warp, by CTA, warp and mask, 0
under any other. -/
abbrev Leaders := List ((Nat × Nat × Nat) × Nat)

/-- The program where the leaders are `ks`. -/
def led (d : Decoded) (ks : Leaders) : Decoded :=
  { d with threads := d.threads.map fun th => { th with env := { th.env with
      leader := fun m => (ks.lookup (th.cta, th.env.tid / 32, m)).getD 0 } } }

/-- The choices of leaders left to try after a search with `ks` in which the masks at the words `ms` elected
(`Found.elected`): with the lowest lane leading under each new mask before one, each other lane it names leading there. A
mask the program computes is so tried like one it writes out, and each choice once. -/
def ledNext (d : Decoded) (ks : Leaders) (ms : List Nat) : List Leaders :=
  let new := (ms.map instOf).eraseDups.filter fun w => (ks.lookup w).isNone
  new.zipIdx.flatMap fun ((c, w, m), i) =>
    let n := ((d.threads.find? fun th => (th.cta, th.env.tid / 32) == (c, w)).map (·.env.peers m)).getD 0
    ((List.range n).drop 1).map fun k => ks ++ (new.take i).map (·, 0) ++ [((c, w, m), k)]

/-- The clusters holding a thread that reaches a `try_cancel`. -/
def claimers (d : Decoded) : List Nat := (reachers d (· matches .tryCancel ..)).map (d.clusters.clu ·.cta)

/-- Where a program has a `try_cancel`, the sets of clusters that may never start, a search each (`searchOf`): every set
of the clusters holding its threads (a cluster holding none may be cancelled in any, `Launch.free`) but those where, for
some cluster in it, no other cluster of its launch requests, so that no request cancels it (no complete run,
`Prog.Complete`); with no `try_cancel`, the empty set alone. -/
def absentSets (d : Decoded) : List (List Nat) :=
  let claims := claimers d
  if claims.isEmpty then [[]] else
    let launch := d.host.elim (fun _ => 0) (·.launch)
    (d.threads.map (d.clusters.clu ·.cta)).eraseDups.sublists.filter fun s =>
      s.all fun c => claims.any fun k => !s.contains k && launch k == launch c

/-- The success naming the first CTA of cluster `k`, CTA `k` of a grid `grid` (`Front.Clusters` names a cluster by its
first CTA), its open bits 0: what `Front.clcAnswer` reads as cancelling `k`. -/
def clcSuccess (grid : Nat × Nat × Nat) (k : Nat) : Nat :=
  let (x, y, z) := Front.pos grid k
  2 ^ Front.clcSuccess + x * 2 ^ (clcField .x).1 + y * 2 ^ (clcField .y).1 + z * 2 ^ (clcField .z).1

/-- The verdict of a search: its faults, a hang, an undefined program (`Prog.Undefined`: a line fails in an admitted
execution, such as one reading a never-written register, D82); an undefined program behaves arbitrarily from
there, so it admits every outcome. Decided when the search searched everything (`Found.why`); what each part of a
verdict leaves open is `outcomeOpen` and `programOpen`. -/
def verdictOfFound (r : Found Reg) : Verdict :=
  let fs := r.faults ++ (if r.hangs then ["hang"] else []) ++ (if r.undefined then ["undefined"] else [])
  { decided := r.why.isNone, bad := !fs.isEmpty, admits := r.admits || r.undefined, faults := fs }

/-- What a search leaves open; verdicts read it only here. A witness found decides however the search ended; its
absence decides only after a search of everything. A search falls short of everything when it ends at a bound (`fuel`
steps: "run bound"; `maxProgs` programs: "program bound"; `64 * maxProgs` speculations: "speculation bound"), at an
unrecognized loop, at a program the checker refuses or whose premises fail, or at a time limit (`evtchk --time`: "time
limit: search stopped at N s after K programs") (`Found.gap`). It also falls short when it tries an open value over the
written values only (`Found.opened`, and `Found.untried` while the outcome is not admitted), gives a racy read's bytes
one source (`Found.torn`), leaves out what a stall search would regrow (`Found.unwalked`), limits a large read-source
product (`Found.sourceSample`), holds a poll's rounds
(`Found.polled`), finds no complete run (`Found.unrun`) or stops at its caller's need (`Found.stopped`). For the
program's verdict alone, a stall search undecided, not run or not reached in time also leaves it open (`Found.stall`).
Without a time limit, time ends a run with no verdict printed. The outcome is open unless admitted (an undefined run
admits it), after any of these but whether a run hangs (`Found.stall`). -/
def outcomeOpen (r : Found Reg) : Bool :=
  !(verdictOfFound r).admits && (r.gap.isSome || r.unwalked || r.sourceSample || r.opened || r.untried || r.torn ||
    r.polled || r.unrun || r.stopped)

/-- The program's verdict, as a `bad` line naming the fault kinds `ks` reads it (none for `program clean`), is open
unless it shows them (`Verdict.shows`: a fault, a hang or an undefined run found, of each kind named), after any early
end (`outcomeOpen`), an open stall search included. -/
def programOpen (ks : List String) (r : Found Reg) : Bool :=
  !(verdictOfFound r).shows ks && (r.why.isSome || r.stopped)

/-- A test's mark needs the program's verdict: a `bad` expectation or a `program` line. -/
def needsProg (e : LitmusExpect) (p : Option LitmusProgVerdict) : Bool := e matches .bad _ || p.isSome

/-- Whether the stall searches can bear on a test's mark (`searchOf`'s `progress`). They can in four cases. The mark
needs the program's verdict and nothing found has decided it (a fault, a hang or an undefined run, of each kind the
`bad` lines name, `kindsOf`; once that is found, a hang adds nothing the mark reads). The expectation is `allowed`,
the outcome is not admitted and no hang was found: such an outcome still passes if the program may hang (`judge`),
which the stall searches decide. The expectation is `forbidden` and the outcome not admitted: the programs they regrow
may reach it (`Found.unwalked`). No complete run was found (`Found.unrun`): a hang is then the reason a decided mark
needs. -/
def progOf (e : LitmusExpect) (p : Option LitmusProgVerdict) (r : Found Reg) : Bool :=
  let v := verdictOfFound r
  needsProg e p && !v.shows (kindsOf e p) || e == .allowed && !v.admits && !r.hangs ||
    e == .forbidden && !v.admits || r.unrun

/-- Whether what was found decides the test's mark (`markOf`), so that the search may stop. Where the mark reads
whether the program is bad (a `bad` expectation or a `program` line), a fault, a hang or an undefined run must be found,
of each kind the `bad` lines name (`kindsOf`). And the outcome must be admitted, or under `allowed` a hang found
(`judge`), except under `bad`, whose mark does not read the outcome; its line then reads "outcome not found" where the
search stopped first (`outcomeOpen`). -/
def needOf (e : LitmusExpect) (p : Option LitmusProgVerdict) (r : Found Reg) : Bool :=
  let v := verdictOfFound r
  (e matches .bad _ || v.admits || e == .allowed && r.hangs) && (!needsProg e p || v.shows (kindsOf e p))

/-- The waits each lane of a paired allocator instruction tries, in order (`Search.peerWaits`). Waiting comes first
where the search seeks a hang (the full search, or a mark that reads the program's verdict). Running on comes first
where only an `allowed` outcome's mark may read a hang (`judge`: a hang keeps an outcome not admitted). Running on is
tried alone where no hang bears on the mark: a wait changes no outcome and no fault, only whether a run can hang, and
the stall search then says so (`Found.stall`). -/
def waitsOf (full : Bool) (e : LitmusExpect) (p : Option LitmusProgVerdict) : List Bool :=
  if full || needsProg e p then [true, false] else if e == .allowed then [false, true] else [false]

/-- A decoded test's search (`Search.grow`: `fuel` steps a thread, `maxProgs` programs) under the checker's premises.
Its stall searches run only where `progress` holds of what was found (by default always). It stops once what it found
meets `need` (by default never: the full search) or where `tick` gives a reason (by default never). A paired lane tries
`waits` (`waitsOf`; by default the full search's). -/
def searchOf {m : Type → Type} [Monad m] (T : Test) (fuel maxProgs : Nat)
    (progress : Found Reg → Bool := fun _ => true) (need : Found Reg → Bool := fun _ => false)
    (tick : Found Reg → m (Option String) := fun _ => pure none) (waits : List Bool := [true, false]) :
    m (Found Reg) := do
  let V := T.R.V
  let d := T.R.d
  let grid := d.clusters.grid
  let held := (d.threads.map (d.clusters.clu ·.cta)).eraseDups
  let prem := fun (P : Check.Prog) => P.wf && P.srcOk && P.unitOk && P.blkOk
  -- A final cell can constrain part of a 64-bit load of leftover contents (T651).
  let placed := (T.finals.filterMap fun
    | (.byte _ _ off :: _, v) => some (v * 256 ^ (off % 8))
    | _ => none).eraseDups
  -- one search per choice of cache policies (`policies`), of clusters that never start (`absentSets`) and of leaders
  -- (`ledNext`), what they find joined (`Found.join`); a gap in one (a bound) leaves the next searched, since a later set
  -- may hold the witness, and a time limit stops each at once
  let mut res : Found Reg := {}
  for (d, absent) in (policies d (domOf T)).product (absentSets d) do
    let free := if (claimers d).isEmpty then [] else
      absent ++ (List.range (PTX.vol grid)).filter fun c => d.clusters.clu c == c && !held.contains c
    let dom := (domOf T ++ free.map (clcSuccess grid)).eraseDups
    let mut todo : List Leaders := [[]]
    while !todo.isEmpty && !res.stopped do
      let ks := todo.headD []
      todo := todo.tail
      let (La, idx, _) := launch (led d ks) V fuel dom absent free
      let La := { La with leftoverWords := placed.filter (!dom.contains ·), waits }
      let fin := T.finals.map fun (ls, v) => (ls.map idx, v)
      let acc := res
      let mut r ← Lachesis.grow La dom T.reads fin fuel maxProgs prem (fun r => progress (acc.join r))
        (fun r => need (acc.join r)) (fun r => tick (acc.join r))
      -- Retry admitted racy realizations only when the ordinary search could not give this allowed outcome.
      let acc := res.join r
      if T.expect == .allowed && r.torn && r.gap.isNone &&
          !acc.stopped && !acc.admits && !acc.undefined && !acc.hangs then
        let mixed ← Lachesis.grow La dom T.reads fin fuel maxProgs prem (fun r => progress (acc.join r))
          (fun r => need (acc.join r)) (fun r => tick (acc.join r)) (mix := true)
        r := r.join mixed
      res := res.join r
      todo := ledNext d ks r.elected ++ todo
  pure res

/-- A decoded test's search as `evtchk` runs it (`Main.lean`). It stops once it has found what the test's mark needs
(`needOf`), runs the stall searches only where they can bear on the mark (`progOf`) and tries a paired lane's wait as
the mark needs it (`waitsOf`). With `full` it is the full search: every stall search run, every wait tried, no stop at
the mark's need. It also stops where `tick` gives a reason (`evtchk --time`). -/
def runOf {m : Type → Type} [Monad m] (full : Bool) (T : Test) (fuel maxProgs : Nat)
    (tick : Found Reg → m (Option String) := fun _ => pure none) : m (Found Reg) :=
  searchOf T fuel maxProgs (fun r => full || progOf T.expect T.program r)
    (if full then fun _ => false else needOf T.expect T.program) tick (waitsOf full T.expect T.program)

/-- A litmus text's verdict through the checker (`fuel` 400 steps, `progs` programs), and the search's gap if it stopped
short; not the decode's warnings (`warnings`). -/
def verdictOf (text : String) (progs : Nat := 64) : Except String (Verdict × Option String) := do
  let r := Id.run (searchOf (← testOf text) 400 progs)
  pure (verdictOfFound r, r.why)

/-- A program's faults and whether its outcome is admitted, when the search is exhaustive within its bounds (what a
decided program states); not the decode's warnings (`warnings`). -/
def summary (text : String) (progs : Nat := 64) : Option (List String × Bool) :=
  match verdictOf text progs with
  | .ok (v, none) => some (v.faults, v.admits)
  | _ => none

/-- A search's mark and verdict text. `allowed` and `forbidden` read `outcomeOpen`; `bad` and a `program` line read
`programOpen`, each for the fault kinds it names. `bad` asks for a witness, so a retained unchecked fault, hang or
undefined run suffices, one of each kind named. `unseen` asserts
no outcome, so it reads only whether the search has a gap (`Found.gap`), not a stop at what it needs (`needOf`); with a
`program` line, though, a checked fault, hang or undefined run (`badChecked`) lets that line decide despite a gap. An
open part reads "no fault found" or "outcome not found". Under `allowed`, an admitted outcome or a hang decides
(`judge`). A search stopped at what the mark needs says so.

The departures the `expect` line names (`expectLines`) change no mark, since the runner cannot check that one explains a
loss. The verdict says `departs D-UNF (may explain, not checked)` where the part the line states (the outcome's, or
under `bad` the program's) is a decided loss, a `FAIL`, the line names D-UNF and the program has an unfused operation
(`Warned.unfused`). D-UNF is looser: it can lose an `allowed` fused outcome or a `bad` run needing contraction, and
never adds an outcome. A departure named in a file that passes is called stale. The `program` line is judged
independently, and the worse mark wins (`Mark.both`). -/
def markOf (T : Test) (r : Found Reg)
    (badChecked : Bool := false) : Mark × String :=
  let e := T.expect
  let p := T.program
  let v := verdictOfFound r
  let outOpen := match e with
    | .allowed => outcomeOpen r && !r.hangs
    | .forbidden => outcomeOpen r
    | .unseen => r.gap.isSome && !(p.isSome && badChecked)
    | .bad _ => false
  let progOpen := programOpen (match p with | some (.bad ks) => ks | _ => []) r
  let expectOpen := match e with | .bad ks => programOpen ks r | _ => outOpen
  let expectation := judge e none { v with decided := !expectOpen }
  let departs := expectation == .fail && !expectOpen && T.departs.contains unfusedDeparture && T.R.warned.unfused > 0
  let program := if p.isNone then .pass else judge .unseen p { v with decided := !progOpen }
  let m := expectation.both program
  (m, (if expectOpen || p.isSome && progOpen then "UNDECIDED " else "") ++
    (if v.bad then "bad " ++ toString v.faults else if progOpen then "no fault found" else "clean") ++
    (if v.admits then ", outcome admitted" else if outcomeOpen r then ", outcome not found" else ", outcome forbidden") ++
    (if r.stopped then ", search stopped at the witness" else "") ++
    (if departs then s!", departs {unfusedDeparture} (may explain, not checked)" else "") ++
    (if !T.departs.isEmpty && m == .pass then
      s!", departs {" ".intercalate T.departs} stale" else ""))

/-- The mark and verdict `evtchk` prints for a search: `markOf`'s, and in parentheses why the search is not exhaustive
(`Found.why`). -/
def reportOf (T : Test) (r : Found Reg) (badChecked : Bool := false) : Mark × String :=
  let (m, v) := markOf T r badChecked
  (m, v ++ (r.why.map (s!" ({·})")).getD "")

end Lachesis.Runner
