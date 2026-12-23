import Tools.Runner
import Tools.Audit
import Tools.Cert

/-!
# `lake exe evtchk FILE.litmus|FILE.ptx...`

The checker's command line. It reads each file with the front end and prints one line per file. Like the rest of the
checker it is untrusted: a verdict that something does not happen rests on the search alone, while a part of a verdict
marked `checked` holds of the model by the proved check (`Tools/Cert.lean`).

* **A litmus file** is read by `Runner.testOf`, which also reads its outcome and expectations. Its line is
  `MARK  file  expect  verdict  execs N  programs N  T ms  CHECK  details`, then, where the check confirmed a race, its
  first racing pair (each event's thread and instruction). The verdict's text, what it leaves undecided and, in
  parentheses, why the search is not exhaustive are `Runner.reportOf`'s. A construct the front end refuses by name
  marks the file by its expectation (`Runner.judgeRefused`). One it does not cover marks the file `NOTCOV`, and so does
  an expectation naming a departure with no entry in the build's `Lachesis/SURFACE.md` (`Runner.isDeparture`). A named
  departure changes no mark; a loss it may explain is annotated so, not checked (`Runner.markOf`).
* **The search** is `Runner.runOf`'s (`Search.grow`). It stops once it has found what the file's mark needs
  (`Runner.needOf`). It runs the stall searches only where the mark reads the program's verdict and nothing found has
  decided it, where a hang may still keep an `allowed` outcome no run has shown, where a `forbidden` outcome may yet be
  found by them, or where no complete run was found (`Runner.progOf`, `Found.unwalked`, `Found.unrun`). It tries a
  paired lane's wait only where a hang may bear on the mark (`Runner.waitsOf`). `--full` searches on, runs every stall search and tries every wait, as decided programs do.
  `--time S` ends the search after `S` seconds, and the verdict says so.
* **The check** re-runs the runs the search found and judges them by the model's definitions, before the mark (below).
  Each part of the verdict a run shows (the outcome, each fault, a hang, an undefined program) comes out `checked` (a
  theorem of the model: `Cert.admits` or `Cert.not_safe`), `unchecked` (kept, with the reason) or `refused` (dropped
  from the verdict, with what failed on each run). The mark reads what is left.
* **A kernel** (`.ptx`) is not run. Its line says whether it decodes (`DECODED`) or why not (`NOTCOV`, `REFUSED`); the
  front end stops at the first statement it does not read.
* **The model's hash** ends every line: `model HASH`, of the `Model/` and `Front/` sources `evtchk` was built from
  (`modelHash`), and, where it runs in a package folder whose own sources differ, `(not the sources here, HASH)`.
  `--version` prints it alone.

`--audit` runs the full search and audits every program it judged against the model's definitions (`Tools/Audit.lean`),
printing an `AUDIT` line per file and a `DIS` line per disagreement. A file whose decode read floating-point operations
without a rounding modifier, or `bra.uni`, ends its line, the `AUDIT` line too, with warnings (`Runner.warnings`; D-UNF,
D-UNI).
-/

open Lachesis Lachesis.Front Lachesis.Runner

/-- A hash of the sources in `Model/` and `Front/` under the package folder `dir`. -/
def modelHash (dir : System.FilePath) : IO String := do
  let files := (← (dir / "Model").walkDir) ++ (← (dir / "Front").walkDir)
  let files := (files.filter (·.extension == some "lean")).qsort (·.toString < ·.toString)
  let h ← files.foldlM (fun h f => return mixHash h (hash (← IO.FS.readFile f))) 0
  return h.toUInt32.toBitVec.toHex

/-- `modelHash` of the sources this build is of; a change to one rebuilds it (`needs` in `lakefile.toml`). -/
def builtFrom : String := by_elab do
  let some dir := (System.FilePath.mk (← Lean.getFileName)).parent.bind (·.parent) | failure
  return Lean.toExpr (← modelHash dir)

/-- A kernel's line: `DECODED`, with its decode's warnings (`warnings`), or why not, refused by name or not covered. -/
def kernelLine (text : String) : String :=
  match decodeKernelText text with
  | .ok d => "DECODED" ++ warnings d.warned
  | .error w => (if w.startsWith "refused" then "REFUSED\t" else "NOTCOV\t") ++ w

/-! ## The check of each run found (`Tools/Cert.lean`)

Each run the search hands over (`Found.runs`) is re-run and judged by the model's own definitions (`Cert.admits`,
`Cert.not_safe`) on the program it is a run of (`Found.Run.prog`), for at most 60 s a run (`--check-s`). Each part of
the verdict (the outcome, each fault, a hang, an undefined program) has up to `Found.perClaim` runs, in the order found,
with runs already run through the check for another part first, since they cost nothing. A part stands on the first of
its runs the check accepts, else on the first it does not decide. A run past its time ends the walk: one past its time
for an earlier part ends this part's walk before its other runs are tried.

* A part whose every run is refused supports nothing. It leaves the verdict, the search's judgment there becomes a gap
  (`Found.gap`), and what is left decides the mark (`reportOf`, computed once).
* A part the check does not decide keeps its place and says why (`unchecked`: past its time, a stuck step the check does
  not decide, cells the search's program trims, or no run handed over).

The line's CHECK column says `checked` where every part is checked, `refused` where one fell (the details name the
parts that failed), else `unchecked`. -/

/-- What the check says of one claim. -/
inductive Said
  | checked
  | unchecked (why : String)
  | refused (why : String)

/-- An event with value `v` read (`Op.withVal`). -/
def Ev.withVal' {L : Type} (v : Val) : Ev L → Ev L
  | .acc ⟨fp, a⟩ => .acc ⟨fp, a.withVal v⟩
  | e => e

/-- Whether the re-run touches a location the launch merges, which the run's program does not stand for. The extra
location stands for every location the run's program does not keep. `some true`, refused as a run the search's program
is not: an event other than a grant or a free touches the extra location, or an event or a final cell touches a
location the launch does not number (`Launch.unnumbered`). `some false`, which the check does not decide: only grants
and frees touch the extra location, at the cells the search's program trims (`Launch.trim`; a grant or free:
`Launch.spanUnits`). `none`: no event touches it. -/
def merges (x : Found.Run Reg) (runs : RTh x → List (StepOut (RLoc x))) : Option Bool :=
  let extra := fun (l : RLoc x) => l.val == x.keep.length
  let unnum := fun (l : RLoc x) => !extra l && x.La.unnumbered (x.back l)
  let evs := (FinEnum.toList (RTh x)).flatMap fun t => (runs t).flatMap fun r =>
    r.own.flatten.map (fun e => ((x.La.spanUnits (Ev.mapL x.back e)).isSome, e.fp)) ++ r.unit.flatten.map ((false, ·.fp))
  if x.finals.any (·.1.any x.La.unnumbered) ||
    evs.any fun (sp, fp) => fp.any unnum || !sp && fp.any extra then some true
  else if evs.any (·.2.any extra) then some false else none

/-- The outcome over the re-run, as the runner reads a `reads` line (`Search.outcome`, over the records the check
re-ran, renumbered as `Launch.prog` numbers them): each answer is the event at its position, with the value the line
gives; `none` where the line does not fit the runs. -/
def answersOf (x : Found.Run Reg) (reads : List (Nat × List (Option Nat))) (runs : RTh x → List (StepOut (RLoc x))) :
    Option (List ((RTh x × Nat × Nat × Nat) × Ev (RLoc x))) := do
  let runsN : List (List (StepOut Nat)) := (List.finRange x.La.envs.length).map fun t => (runs t).map fun r =>
    ⟨r.own.map (·.map (Ev.mapL x.back)), r.unit.map (·.map (Access.mapL x.back))⟩
  let (Q, abs, _) := x.La.prog runsN []
  let outs ← outcome x.La.mem runsN abs reads []
  let nm := Launch.names runsN Q.locs
  outs.mapM fun
    | .rd e v => match nm[e]? with
      | some (.own t i k j) => if h : t < x.La.envs.length then
          (ownAt runs ⟨t, h⟩ i k j).map fun ev => ((⟨t, h⟩, i, k, j), Ev.withVal' (.num v) ev) else none
      | _ => none
    | .fin .. => none

/-- The check of found run `x` and its claims `cs`, each with the part of the verdict it is for. The run is re-run and
judged once (`Cert.Witness.judge`, or `Cert.Witness.failed` for later effects), and each claim is decided on that judgment, a fault's name included
(`Cert.verdict`'s faults). Also the first racing pair's places: each event's thread and the pc of the step whose record
holds it. -/
def checkRun (d : Decoded) (reads : List (Nat × List (Option Nat))) (cs : List (String × Found.Claim))
    (x : Found.Run Reg) : List (String × Said) × List String :=
  let P := x.progOn x.host d
  let w := x.witness
  let T := w.tab P
  let runs := Cert.runsIn T
  let xs := w.xs runs
  let ps := Cert.positions xs runs
  let all := fun (s : Said) => (cs.map fun (k, _) => (k, s), [])
  if !x.later.isEmpty then
    (cs.map fun (k, c) => (k, match c with
      | .stuck t =>
        if h : t < x.La.envs.length then
          match w.failed P ⟨t, h⟩ (fun u => x.later.getD u.val []) with
          | none => .refused "failure or later effects do not check"
          | some issued => match merges x issued with
            | some true => .refused "a location the launch merges"
            | some false => .unchecked "a grant's or free's cells the search's program trims"
            | none => .checked
        else .refused "no such thread"
      | _ => .refused "later effects only witness a failure"), [])
  else if !Cert.ran T then all (.refused "a step the program does not take") else
  match merges x runs with
  | some true => all (.refused "a location the launch merges")
  | some false => all (.unchecked "a grant's or free's cells the search's program trims")
  | none =>
  let j := w.judge P
  -- why the base fails (`Cert.Witness.base`'s parts), and then why the runs' execution is not admitted
  let baseWhy : Option String :=
    if !decide ps.Nodup then some "an event twice"
    else if !decide (Cert.evOk P runs xs ps (Cert.positions_pos xs runs)) then some "an event not the runs'"
    else if !Cert.named ps w then some "a name the runs lack"
    else if !Cert.metB (Cert.meets P runs ps) then some "a meeting's instance not its offers (Met)"
    else if !Cert.schedB P runs (Cert.issues runs ps) then some "not scheduled"
    else none
  let why := baseWhy <|> if !j.verdict.1 then some "not admitted" else none
  -- an instruction's opcode, as its constructor's name
  let opAt := fun (t : RTh x) (s : TState Reg) => ((P.env t).code[s.pc]?).map fun (_, i) =>
    ((toString (repr i)).takeWhile (!Char.isWhitespace ·)).toString.splitOn "." |>.getLast!
  let said := cs.map fun (k, c) => (k, match c with
    | .outcome => match answersOf x reads runs with
      | none => .refused "the reads line does not fit the re-run"
      | some ans =>
        if j.outcome P w ans (x.finals.map fun (ls, v) => (ls.map x.loc, v)) then .checked
        else .refused (why.getD (if !j.complete then "not complete" else "an answer or a final cell differs"))
    | .fault f =>
      if j.bad P w (if f == "lifetime" || f == "leak" then .faulty else .wrong) && j.verdict.2.2.2.1.contains f
      then .checked else .refused (why.getD s!"no {f}")
    | .stuck t =>
      if h : t < x.La.envs.length then
        if j.bad P w (.stuck ⟨t, h⟩) then .checked else match why with
          | some why => .refused why
          | none =>
            let at_ := (Cert.runIn T ⟨t, h⟩).bind fun (_, s) => ((P.env ⟨t, h⟩).code[s.pc]?).map (s, ·.2)
            let ins := (at_.bind fun (s, _) => opAt ⟨t, h⟩ s).getD "?"
            -- an exited thread is not stuck (`Prog.Stuck`), and an instruction of one choice is decided
            -- (`Cert.stuckAt`): its step is taken
            match at_ with
            | none => .refused "the thread has exited"
            | some (_, i) => if (Cert.onlyChoice i).isSome then .refused s!"a step the thread takes, at {ins}"
                else .unchecked s!"a stuck step the check does not decide, at {ins}"
      else .refused "no such thread"
    | .hang done vals out =>
      -- the extra location's initial value is done too (`Exec.HangAt`: every one is), which the search's program lacks
      if j.bad P w (.hang (.init (Fin.last _) :: done.map x.name) (vals.map fun (n, v) => (x.name n, v))
          (out.filterMap fun t => if h : t < x.La.envs.length then some ⟨t, h⟩ else none)) then .checked
      else .refused (baseWhy.getD "the hang's conditions"))
  let placeOf := fun (n : Name (RTh x) (RLoc x)) => match n with
    | .own t i .. | .unit t i .. =>
      match (Cert.runOf (P.env t) (P.env t).start ((w.steps t).take i)).map Prod.snd with
      | some s => s!"thread {t.val} instruction {s.pc} ({(opAt t s).getD "?"})"
      | none => s!"thread {t.val} step {i}"
    | .init _ => "init"
  let races := if said.any fun (k, s) => k == "race" && s matches .checked then
    (j.verdict.2.2.2.2.take 1).map fun (a, b) => s!"{placeOf a} / {placeOf b}" else []
  (said, races)

def main (args : List String) : IO UInt32 := do
  let mut fuel := 400
  let mut maxProgs := 64
  -- `--full`: search on past the witnesses a mark needs (`Runner.needOf`), every stall search run
  let mut full := false
  -- `--audit`: the full search, then every program it judged audited against the model's definitions
  -- (`Tools/Audit.lean`), at most `--audit-cands` candidates and stall candidates a program, until `--audit-ms`
  -- milliseconds from the file's start (what is left counted unfinished)
  let mut audit := false
  let mut auditK := 2000
  let mut auditMs := 600000
  -- `--time S`: the search ends after `S` seconds with what it found, its verdict open where it reads what is
  -- unsearched (`Runner.runOf`'s `tick`)
  let mut secs : Option Nat := none
  -- `--check-s S`: each run's check stops after `S` seconds (by default 60), `unchecked` past it
  let mut checkS := 60
  -- a search left running past its time
  let mut left := false
  let mut version := false
  let mut files : List String := []
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--fuel" :: n :: r => fuel := n.toNat?.getD fuel; rest := r
    | "--progs" :: n :: r => maxProgs := n.toNat?.getD maxProgs; rest := r
    | "--full" :: r => full := true; rest := r
    | "--audit" :: r => audit := true; rest := r
    | "--audit-cands" :: n :: r => auditK := n.toNat?.getD auditK; rest := r
    | "--audit-ms" :: n :: r => auditMs := n.toNat?.getD auditMs; rest := r
    | "--time" :: n :: r => secs := n.toNat?; rest := r
    | "--check-s" :: n :: r => checkS := n.toNat?.getD checkS; rest := r
    | "--version" :: _ => version := true; rest := []
    | f :: r => files := files ++ [f]; rest := r
    | [] => rest := []
  -- outside a package folder there are no sources to compare with
  let here ← try modelHash "." catch _ => pure builtFrom
  let model := s!"model {builtFrom}" ++ if here == builtFrom then "" else s!" (not the sources here, {here})"
  let out ← IO.getStdout
  if version then
    out.putStrLn model
    return 0
  let say := fun (line : String) => do
    out.putStrLn s!"{line}\t{model}"
    out.flush
  for f in files do
    let text ← IO.FS.readFile f
    if f.endsWith ".ptx" then
      let l := kernelLine text
      say s!"{(l.splitOn "\t").headD ""}\t{f}\t-\t{((l.splitOn "\t").drop 1).headD ""}"
      continue
    let t0 ← IO.monoMsNow
    if let .ok (_, ds, _) := expectLines text then
      if let bad@(_ :: _) := ds.filter (!isDeparture ·) then
        say s!"NOTCOV\t{f}\t-\tnot covered\tdeparts {" ".intercalate bad}: no departure entry in Lachesis/SURFACE.md"
        continue
    match testOf text with
    | .error w =>
      match expectLines text with
      | .error _ => say s!"NOTCOV\t{f}\t-\tnot covered\t{w}"
      | .ok (e, ds, p) =>
        let ex := expectText e ds p
        if w.startsWith "refused" then say s!"{(judgeRefused e p).name}\t{f}\t{ex}\trefused\t{w}"
        else say s!"NOTCOV\t{f}\t{ex}\tnot covered\t{w}"
    | .ok T =>
      let ex := expectText T.expect T.departs T.program
      if audit then
        let r := Id.run (runOf true T fuel maxProgs)
        let t ← Audit.auditProgs r.judged auditK 50000 (t0 + auditMs)
        let dt := (← IO.monoMsNow) - t0
        say (s!"AUDIT\t{f}\tprograms {t.programs}\tno-outcome {t.noOuts}\tcandidates {t.cands}\t" ++
          s!"agreed {t.agreed}\tundecided {t.undecided}\tleftover {t.leftover}\tunfinished {t.unfinished}\t" ++
          s!"capped {t.capped}\tstalls {t.stalls}\tstall-agreed {t.stallAgreed}\t" ++
          s!"stall-agreed-on-values {t.stallAgreedOnValues}\tstall-undecided {t.stallUndecided}\t" ++
          s!"stall-leftover {t.stallLeftover}\tstall-open {t.stallOpen}\tstall-capped {t.stallCapped}\t" ++
          s!"stall-unfinished {t.stallUnfinished}\tsub-candidates {t.subCands}\tsub-agreed {t.subAgreed}\t" ++
          s!"sub-undecided {t.subUndecided}\tsub-leftover {t.subLeftover}\tsub-unfinished {t.subUnfinished}\t" ++
          s!"sub-capped {t.subCapped}\tdisagreements {t.lines.length}\tgap {r.why}\t{dt} ms" ++ warnings T.R.warned)
        for l in t.lines do say s!"DIS\t{f}\t{l}"
        continue
      let r ← match secs with
        | none => pure (Id.run (runOf full T fuel maxProgs))
        | some s =>
          -- the search on its own thread, what it found kept at each `tick` (`Search.grow`), which ends it past the time;
          -- a judgment still running then is left, and what was kept is the verdict
          let why := fun (r : Found Reg) => s!"time limit: search stopped at {s} s after {r.programs} programs"
          let kept ← IO.mkRef ({} : Found Reg)
          let tick : Found Reg → IO (Option String) := fun r => do
            kept.set r
            return if (← IO.monoMsNow) ≥ t0 + 1000 * s then some (why r) else none
          let task ← IO.asTask (runOf full T fuel maxProgs tick) .dedicated
          while !(← IO.hasFinished task) && (← IO.monoMsNow) < t0 + 1000 * s + 1000 do IO.sleep 50
          match if (← IO.hasFinished task) then some task.get else none with
          | some (.ok r) => pure r
          | _ =>
            left := true
            let r ← kept.get
            pure { r with gap := some (why r) }
      -- the check first: each part of the verdict a run found decides, on the runs handed over for it in the order
      -- found (`Found.perClaim`), those already run first, the first the check accepts, else the first it does not
      -- decide (a run past its time ends the walk); each run checked once, on every part it claims
      let parts : List String := (if (verdictOfFound r).admits then ["outcome"] else []) ++ r.faults ++
        (if r.hangs then ["hang"] else []) ++ (if r.undefined then ["undefined"] else [])
      let mut done : Std.HashMap Nat (List (String × Said × Nat)) := {}
      let mut late : Std.HashSet Nat := {}
      let mut said : List (String × Said × Nat) := []
      let mut races : List String := []
      for k in parts do
        let ns := ((r.runs.zipIdx.filter (·.1.1.any (·.part == k))).map (·.2)).take Found.perClaim
        let ns := ns.filter done.contains ++ ns.filter (!done.contains ·)
        let mut got : Option (Said × Nat) := none
        let mut open_ : Option String := none
        let mut whys : List String := []
        let mut spent := 0
        for n in ns do
          if let some (cs, x) := (if done.contains n then none else r.runs[n]?) then
            let mine : List (String × Found.Claim) := parts.filterMap fun k' => (cs.find? (·.part == k')).map (k', ·)
            let t1 ← IO.monoMsNow
            let task := Task.spawn (prio := .dedicated) fun _ => checkRun T.R.d T.reads mine x
            while !(← IO.hasFinished task) && (← IO.monoMsNow) < t1 + 1000 * checkS do IO.sleep 10
            let ms := (← IO.monoMsNow) - t1
            if ← IO.hasFinished task then
              done := done.insert n (task.get.1.map fun (k', s) => (k', s, ms))
              if races.isEmpty then races := task.get.2
            else
              left := true
              late := late.insert n
              done := done.insert n (mine.map fun (k', _) => (k', .unchecked s!"past {checkS} s", ms))
          match ((done.get? n).getD []).lookup k with
          | some (.checked, ms) => got := some (.checked, spent + ms); break
          | some (.refused why, ms) => whys := whys ++ [why]; spent := spent + ms
          | some (.unchecked why, ms) =>
            open_ := open_ <|> some why; spent := spent + ms
            if late.contains n then break
          | none => pure ()
        said := said ++ [(k, match got, open_ with
          | some (s, ms), _ => (s, ms)
          -- runs refused beside one the check does not decide: their reasons stay with it
          | none, some w => (.unchecked (if whys.isEmpty then w else
              s!"{w}; {whys.length} run(s) refused: {"; ".intercalate whys.eraseDups}"), spent)
          | none, none =>
            if ns.isEmpty then (.unchecked (if k == "outcome" && r.undefined then
              "admitted as the program is undefined" else "no run handed over"), 0)
            else (.refused ("; ".intercalate whys.eraseDups ++ s!", {ns.length} of {ns.length} runs"), spent))]
      -- an outcome with no run of its own is admitted as the program is undefined (a stuck prefix, `verdictOfFound`):
      -- it leaves with that part
      if said.any (fun (k, s, _) => k == "undefined" && s matches .refused _) then
        said := said.map fun (k, s, ms) => if k == "outcome" && !r.runs.any (·.1.any (·.part == "outcome")) then
          (k, .refused "admitted as the program is undefined, which fell", ms) else (k, s, ms)
      -- a part whose every run handed over is refused supports nothing: it leaves the verdict, and the search, whose
      -- judgment of it the model does not bear out, decides nothing there (`Found.gap`); what is left decides the mark
      let gone := (said.filter (·.2.1 matches .refused _)).map (·.1)
      let r := if gone.isEmpty then r else
        { r with admits := r.admits && !gone.contains "outcome", faults := r.faults.filter (!gone.contains ·),
                 hangs := r.hangs && !gone.contains "hang", undefined := r.undefined && !gone.contains "undefined",
                 gap := r.gap <|> some s!"the check refused every run handed over for {gone}",
                 -- what the search stopped at may be what fell: the gap leaves the verdict open, not a witness
                 stopped := false }
      let badChecked := said.any fun (k, s, _) => k != "outcome" && s matches .checked
      let (m, verdict) := reportOf T r badChecked
      let dt := (← IO.monoMsNow) - t0
      let word := if said.isEmpty then "-"
        else if said.any (·.2.1 matches .refused _) then "refused"
        else if said.any (·.2.1 matches .unchecked _) then "unchecked" else "checked"
      let detail := ", ".intercalate (said.map fun (k, s, ms) => match s with
        | .checked => s!"{k} checked {ms} ms"
        | .unchecked why => s!"{k} unchecked ({why}) {ms} ms"
        | .refused why => s!"{k} refused ({why}), dropped {ms} ms")
      say (s!"{m.name}\t{f}\t{ex}\t{verdict}\texecs {r.execs}\tprograms {r.programs}\t{dt} ms\t{word}\t{detail}" ++
        (if races.isEmpty then "" else s!"\trace {races.headD ""}") ++ warnings T.R.warned)
  if left then IO.Process.exit 0
  return 0
