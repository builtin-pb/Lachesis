import Tools.Issued
import Tools.Operands
import Front.Litmus
import Tools.Check
import Tools.ApproxCheck

/-!
# The search over a program's runs

The search behind `evtchk` and behind the programs decided in Lean (`grow`). It is untrusted tooling. A verdict that
nothing was found (`clean`, `forbidden`) rests on this search and its bounds alone (`Found.why`). A run it found counts
as `checked` only once it passes the proved check in `Tools/Cert.lean`.

* **Growing an execution.** The search grows one execution at a time through the model's thread step. `propose`
  offers each step's choices (`choices`) and keeps only the records the step gives (`propose_sound`). Runs compare by
  shape (`shape`), their records with the values read erased (`StepOut.erase`), so no bookkeeping key is needed.
* **Judging a program.** One run per thread becomes a program of numbered events and locations (`Launch.prog`), which
  the checker on events judges (`Check.lean`).
* **What it found** is a `Found`: what the search decided, why it is not exhaustive if it is not, and the first runs
  of each thing it claims (`Found.perClaim`). A run (`Found.Run`) holds each thread's steps, with the choices taken, and
  the realization over the events' positions. The runner hands it to the check.
-/

namespace Lachesis

open Check (Layout Real Wit Out NatIds)

set_option linter.unusedSectionVars false

variable {R L : Type}

/-! ## Erasing what a run read -/

/-- An event with the value it read erased. A meeting's instance stays, tabulated once as its lanes' offers: otherwise
compiled code recomputes the instance's lookup at each lane, and shapes are compared lane by lane. -/
def Ev.erase : Ev L → Ev L
  | .acc ⟨fp, a⟩ => .acc ⟨fp, a.withVal (.num 0)⟩
  | .meet m o i => let a := Array.ofFn i; .meet m o fun k => a.getD k.val none
  | e => e

/-- A record with the values it read erased (a meeting's instance stays). -/
def StepOut.erase (r : StepOut L) : StepOut L :=
  ⟨r.own.map (·.map Ev.erase), r.unit.map (·.map fun a => ⟨a.fp, a.op.withVal (.num 0)⟩)⟩

variable [DecidableEq L]

/-- A run's shape: its records with their values read erased. -/
def shape (r : List (StepOut L)) : List (StepOut L) := r.map StepOut.erase

variable [DecidableEq R]

/-! ## What a search found -/

instance : Repr Check.Prog := ⟨fun P _ => s!"<a program of {P.n} events>"⟩
instance : Repr Out := ⟨fun o _ => match o with | .rd i v => s!"rd {i} {v}" | .fin ls v => s!"fin {ls} {v}"⟩

/-- A launch on numbered locations: each thread's environment and CTA, each location's initial value, home CTA and
state space, and each CTA's cluster. -/
structure Launch (R : Type) where
  envs : List (Env R Nat)
  ctas : List Nat
  init : Nat → Val
  home : Nat → Nat := fun _ => 0
  shared : List Nat
  param : List Nat := []
  locals : List Nat := []
  /-- The Tensor Memory cells. -/
  tmem : Nat → Bool := fun _ => false
  /-- Each CTA's cluster, named by its first CTA (`Front.Clusters.clu`). -/
  clu : Nat → Nat := id
  /-- The memory words: an outcome's reads are loads and atomics of memory, not a barrier's arrivals. Every other
  location but a Tensor Memory cell (`tmem`) is a barrier word (`.res`). -/
  mem : Nat → Bool := fun _ => true
  /-- A location the launch does not number (an instance past `Runner.meetBound`). -/
  unnumbered : Nat → Bool := fun _ => false
  /-- What a `try_cancel`'s response says (`Prog.answer`). -/
  answer : Nat → Option (Option Nat) := fun _ => none
  /-- What the host fixes of the launches, and whether the file says it (`Decoded.host`). -/
  host : HostProgram Nat Nat := {}
  several : Bool := false
  /-- The clusters that never start in this search (`Runner.searchOf`). Their threads' code is empty, and a complete
  program cancels each of them (`Prog.Complete`). -/
  absent : List Nat := []
  /-- The clusters a success may cancel: the absent ones and those with no thread. -/
  free : List Nat := []
  /-- Extra word proposals for 64-bit loads of leftover bytes (`Runner.searchOf`). -/
  leftoverWords : List Nat := []
  /-- The waits each lane of a paired allocator instruction tries, in order (`peerWaits`, `Runner.waitsOf`). The
  default, as in the full search, waits first and then runs on. -/
  waits : List Bool := [true, false]

/-- A location at address `v` of its byte `l` where the host maps the byte at several (`HostProgram.mapped`) is numbered
`v * aliasBase + l`, past every other number. -/
def aliasBase : Nat := 2 ^ 60

/-- The byte a location names. -/
def Launch.byte (La : Launch R) (l : Nat) : Nat := if La.host.mapped.isNone then l else l % aliasBase

/-- The bytes a footprint names, and the locations it names them by. -/
def Launch.names' (La : Launch R) (fp : List Nat) : List Nat :=
  if La.host.mapped.isNone then fp else fp ++ fp.map (· % aliasBase)

/-- A step as the search takes it: what its line was told and what it picked, what the check re-runs
(`Tools/Cert.lean`). -/
abbrev Taken : Type := Told × Pick

/-- A line told and picking nothing: 0 for each. -/
def idle : Taken := (.all, .all)

/-- How a thread goes on past a line that no pick gives a step (`Fails`), as the check takes it (`Cert.failAt`). Without
`fill` the line does nothing, and leaves the registers `regs`, which it writes, with these numbers (`Fails.error`). With
`fill`, numbers for the registers never written, it takes that step on them, and leaves the registers `regs` without a
number (`Fails.unset`). -/
structure Cross (R : Type) where
  regs : List (R × Option Nat) := []
  fill : Option (List (R × Nat) × Taken) := none

/-- What a thread does next: a step, which may say that its line failed, or a line without one. -/
abbrev LaterPick (R : Type) := Taken ⊕ Cross R

/-- What a run the search found claims, as the check takes it (`Tools/Cert.lean`): the outcome, which the check reads
off the run it re-runs from the file's `reads` and `final` lines; a fault, by its name (`Wit.faults`); thread `t` left
where no step is valid; or a hang at the events `done`, each waiting event's condition tried on the values `vals`,
the clusters of the threads `out` not held. -/
inductive Found.Claim
  | outcome
  | fault (name : String)
  | stuck (t : Nat)
  | hang (done : List (Name Nat Nat)) (vals : List (Name Nat Nat × Val)) (out : List Nat)

/-- The part of a verdict a claim is for (`Runner.verdictOfFound`'s): the outcome, a fault by its name, a hang, an
undefined program. -/
def Found.Claim.part : Found.Claim → String
  | .outcome => "outcome"
  | .fault f => f
  | .stuck _ => "undefined"
  | .hang .. => "hang"

/-- How many runs of each claim the search hands over: the first it finds. A hang's run on its whole steps and the run
cut at its waits count as two (`GS.hangRuns`). The check tries them in order (`Tools/Main.lean`). -/
def Found.perClaim : Nat := 3

/-- A run the search found, handed to the check (`Tools/Cert.lean`): the launch searched, the locations its program
keeps (`Launch.kept`; a location is numbered by its index there), each thread's steps, and the realization's
reads-from (write, location, read), coherence and Fence-SC order over the events' positions (`Name`). -/
structure Found.Run (R : Type) where
  La : Launch R
  /-- The final cells as the runner numbers them from the file (`Runner.searchOf`), passed through unchanged. -/
  finals : List (List Nat × Nat)
  keep : List Nat
  steps : List (List (LaterPick R))
  rf : List (Name Nat Nat × Nat × Name Nat Nat)
  co : List (Name Nat Nat × Name Nat Nat)
  sc : List (Name Nat Nat × Name Nat Nat)

/-- What the search found over a program's runs and executions. -/
structure Found (R : Type) where
  /-- An admitted execution has the outcome. `faults` names the faults admitted executions show, and `hangs` says a
  hang was found. -/
  admits : Bool := false
  faults : List String := []
  hangs : Bool := false
  /-- An admitted execution has a line that fails (`Prog.Undefined`): a program grown to a stuck thread has an admitted
  realization that is an execution of its runs (`GS.runsOn`). -/
  undefined : Bool := false
  /-- Executions found: runs with an admitted realization that is an execution of them. -/
  execs : Nat := 0
  /-- Programs judged (`grow`). -/
  programs : Nat := 0
  /-- Why the search is not exhaustive, if it is not. -/
  gap : Option String := none
  /-- Why some program's stall search is open: it was undecided (`Prog.hangs`); it was not run because it no longer
  bears on the caller (`grow`'s `progress`, for a mark that needs no program verdict or already has one); or it needs a
  paired lane's wait the search does not try (`peerWaits`, `Launch.waits`). Only whether a run hangs is open: what a
  stall search not run leaves open of the outcome is `unwalked`. -/
  stall : Option String := none
  /-- Some program's stall searches were not run, so what their realizations regrow (a wait whose condition read another
  value) was not tried. An outcome only those programs reach is not found: it stays open unless admitted. -/
  unwalked : Bool := false
  /-- A run the search explored computes a value the model leaves open, and the search tried only some of its values
  (the written ones; for an approximate result, nearby and written words) or not every combination of them. A witness
  it finds decides; its absence does not. The open values are an approximate result's candidate set
  (`ApproxCheck.approxChoices`) and these values open over more than one bit (`choices`): `AluOp.any` (D-FL); a zero
  divisor's quotient or remainder, or a rounded floating-point result with a NaN element (`AluOp.unspec`, D-FL); an
  MMA's word on a nonfinite or non-numeric input; an `ldmatrix`'s or `tcgen05.ld`'s registers on leftover contents,
  where not every combination is tried; an `mbarrier.arrive`'s returned state where the code reads its destination; a
  `createpolicy` result where a line other than a hint's policy check reads it (D-POL); a `try_cancel` response's open
  bits and a number read from contents nobody wrote, where they reach an instruction's decision (`GS.openMasks`) or a
  race's (`Check.Prog.sameOpen`); and a read's
  value out of thin air (D-NTA), where a value no write gives, speculated, comes back to the read from another thread
  (`grow`). Or no value was found on which a step exists (`unexplored`), an approximate result's or a poll's. -/
  opened : Bool := false
  /-- Past a failure, a register a later line reads took only some values, or a line's successors are not all known
  (`Fails`, `GT.failing`), in a program whose effects past it some record reads (`GS.supplies`). This bears only on
  whether the program is undefined, so an undefined run found decides. -/
  pastOpen : Bool := false
  /-- An admitted realization's outcome may hold on a choice of open bits (`GS.openMasks`) that the search did
  not try (`Check.Prog.untried`): the outcome stays open unless admitted. -/
  untried : Bool := false
  /-- An admitted racy realization has a read whose bytes may mix into a value not tried (`Check.Wit.tears`). -/
  torn : Bool := false
  /-- For some searched coherence order, the product of the reads' source choices was sampled, not enumerated in full
  (`Check.Prog.Sampled`). -/
  sourceSample : Bool := false
  /-- Some program was grown with a thread held at a poll that writes back what it read (`GS.polled`). -/
  polled : Bool := false
  /-- The search stopped once what it found met its caller's need (`grow`'s `need`). What it found is a witness the
  full search also finds; the rest, a later bound included, is unsearched. -/
  stopped : Bool := false
  /-- The words of the meetings at which an `elect.sync` ran (`Env.meet`): `Runner.searchOf` tries each leader there. -/
  elected : List Nat := []
  /-- The programs judged, in order, each with its outcome's conditions if its runs give them. The audit reads them
  (`Tools/Audit.lean`). -/
  judged : List (Check.Prog × Option (List Out)) := []
  /-- The runs found, each with what it claims: the first `Found.perClaim` runs of each claim (`grow`). The check
  re-runs them. -/
  runs : List (List Found.Claim × Found.Run R) := []

/-- How many more runs claiming part `k` the search hands over (`Found.perClaim`). -/
def Found.room (r : Found R) (k : String) : Nat :=
  Found.perClaim - (r.runs.filter (·.1.any (·.part == k))).length

/-- The search found no complete run: no admitted execution of its runs (`execs`, which counts a stuck thread's prefix
too) and no hang. A `clean` or `forbidden` verdict rests on what the runs found do, so with none found it decides
neither: a hung program, for one, also has no admitted execution, and `clean, outcome forbidden` would misread it. A
hang found is bad, and is taken as the reason no run completes. -/
def Found.unrun (r : Found R) : Bool := r.execs == 0 && !r.hangs

/-- Why a search is not exhaustive, if it is not, a stop at its caller's need (`stopped`) aside: the first that applies
of its gap, an open value, values past a failure while no undefined run is found (`pastOpen`), a poll's rounds held
(`polled`), an open stall search, and no complete run found (`unrun`).
The sampled source products and the torn reads not tried are reported alongside. -/
def Found.why (r : Found R) : Option String :=
  let why := r.gap <|> (if r.opened || r.untried && !r.admits && !r.undefined then
      some "an open value tried over the written values only" else none) <|>
    (if r.pastOpen && !r.undefined then some "values past a failure tried in part" else none) <|>
    (if r.polled then some "a poll that writes back what it read: one round between changes of memory" else none) <|>
    r.stall <|> (if r.unrun then some "no complete run found" else none)
  let sourceLimit := if r.sourceSample then
    some s!"read source products above {Check.Prog.sourceProductLimit} choices sampled by equal ranks, sampled enumeration tried at most {Check.Prog.readSourceLimit} complete reads-from assignments per affected coherence order" else none
  let torn := if r.torn && !r.admits && !r.undefined then some "a racy read's bytes from two writes not tried" else none
  let reasons := [why, sourceLimit, torn].filterMap id
  if reasons.isEmpty then none else some (", ".intercalate reasons)

/-- What two searches of one program found together (`Runner.searchOf` runs one per launch and set of clusters that never start):
each judgment either found, the counts added, and the first gap and open stall search. -/
def Found.join (a b : Found R) : Found R :=
  { admits := a.admits || b.admits, faults := (a.faults ++ b.faults).eraseDups, hangs := a.hangs || b.hangs,
    undefined := a.undefined || b.undefined, execs := a.execs + b.execs, programs := a.programs + b.programs,
    gap := a.gap <|> b.gap, stall := a.stall <|> b.stall, unwalked := a.unwalked || b.unwalked, opened := a.opened || b.opened,
    pastOpen := a.pastOpen || b.pastOpen, untried := a.untried || b.untried, torn := a.torn || b.torn,
    sourceSample := a.sourceSample || b.sourceSample, polled := a.polled || b.polled, stopped := a.stopped || b.stopped, judged := a.judged ++ b.judged,
    elected := (a.elected ++ b.elected).eraseDups, runs := a.runs ++ b.runs }


/-- The registers the code reads from each instruction's entry state, through its guards and operands. -/
def codeRegs (code : List (Guard R × Instr R)) : List R :=
  (code.flatMap fun (g, i) => (Guard.srcs g ++ i.srcs).filterMap Src.reg?).eraseDups

/-- The lines a thread at line `k` of code `code` may reach, over-approximated: those from `k` on, or from the earliest line
a branch among them goes back to. -/
def linesFrom (code : List (Guard R × Instr R)) (k : Nat) : List (Guard R × Instr R) := Id.run do
  let mut lo := k
  for _ in [0:code.length + 1] do
    match ((code.drop lo).flatMap fun (_, i) => match i with | .bra t => [t] | .brx _ ts => ts | _ => []).min? with
    | some b => if b < lo then lo := b else break
    | none => break
  return code.drop lo

/-- The registers code `code` may read from line `k` on (`linesFrom`, `codeRegs`). -/
def readsFrom (code : List (Guard R × Instr R)) (k : Nat) : List R := codeRegs (linesFrom code k)

/-- Two states are equal for loop detection: equal on every field, with registers compared only at `rs`, those the
code reads (`codeRegs`), since no other register changes what follows. -/
def TState.same (rs : List R) (a b : TState R) : Bool :=
  a.pc == b.pc && rs.all (fun r => a.regs r == b.regs r) && a.meets == b.meets &&
    a.clu == b.clu


/-! ## Proposing choices -/

/-- A record's events in order, each with the name its place gives it (thread `t`'s record `i`): its own, stage by
stage, then each unit's, unit by unit, with its unit's number, then the line's failure, so that a record that fails for
want of a value it has not yet read keeps its places once it has it. A position `j` names one; a copy's source is its
position in its unit's list. -/
def StepOut.named (r : StepOut L) (t i : Nat) : List (Name Nat Nat × ((Nat × Ev L) ⊕ (Nat × (Access L Nat .unit)))) :=
  let own := r.own.zipIdx.flatMap fun (es, k) => es.zipIdx.map fun (e, j) => (Name.own t i k j, Sum.inl (k, e))
  let (fail, own) := own.partition fun (_, x) => x matches .inl (_, .fail)
  own ++ (r.unit.zipIdx.flatMap fun (bs, u) => bs.zipIdx.map fun (b, j) => (Name.unit t i u j, Sum.inr (u, b))) ++ fail

/-- A record's events in order (`StepOut.named`). -/
def StepOut.items (r : StepOut L) : List ((Nat × Ev L) ⊕ (Nat × (Access L Nat .unit))) := (r.named 0 0).map (·.2)

def readChoices (k : Nat) (ask' : Option Val) (dom : List Nat) : List (Val × Nat) :=
  (match ask' with | some v => [v] | none => dom.map Val.num).flatMap fun (v : Val) =>
    (match v with | .num n => [n % 2 ^ (8 * k)] | _ => dom).map fun n => (v, n)

/-- Proposals from each slot's candidates: the `k`th gives every slot its `k`th candidate (cycling, `d` for a slot
with none). This is not every combination, which an MMA's or a `tcgen05.ld`'s many values would make too many, so a
run that needs two slots' values in another combination is not tried. -/
def cycle {α : Type} (d : α) (cs : List (List α)) : List (List α) :=
  (List.range (max 1 ((cs.map List.length).max?.getD 0))).map fun k => cs.map fun c => c.getD (k % c.length) d

/-- The values tried for a register value the model leaves open over `w` bits (an MMA's open word): 0,
1 and the program's values that fit, not every value (`Found.opened`). -/
def written (dom : List Nat) (w : Nat) : List Nat := (0 :: 1 :: dom).eraseDups.filter fun n => decide (n < 2 ^ w)

/-- An MMA's proposals (`choices`), one pair per unit (one per CTA it spans, `Env.sides`): the values of the unit's
reads (`Env.mmaReads`, `ask'` by unit and read) and D's values. Each read takes the value given, else the first program value, as when the step
is first proposed only for its items (`GS.attempt`). This is the search's own cut: an MMA's run shape does not depend on
what it reads, and trying each of thousands of cells with each program value would make thousands of proposals. D's
values follow from the reads (`Mma.outs`); an open one tries 0, 1 and the program values, and the open words and the
units are combined by `cycle`. The record's events are the issues, one per unit, then each unit's reads and its write.
The flag says whether some word is open (`Found.opened`). -/
def mmaChoices (env : Env R L) (x : Mma) (ask' : Nat → Nat → Option Val) (dom : List Nat) :
    List (List (List Val × List Nat)) × Bool :=
  match x.arith env.arch, env.sides with
  | some f, some ss =>
    let k := ss.length
    let us := (List.range k).map fun h => ((env.mmaReads x ss h).map fun rs =>
      let vs := (List.range rs.length).map fun j => (ask' h j).getD (.num (dom.headD 0))
      [(vs, x.outs f vs k h)]).getD []
    (cycle ([], []) (us.map fun outs => outs.flatMap fun (vs, es) =>
      (cycle 0 (es.map fun e => (e.map ([·])).getD (written dom 32))).map (vs, ·)),
     us.any fun outs => outs.any fun (_, es) => es.any Option.isNone)
  | _, _ => ([], false)

/-- Whether a register of `ds`, written at `s.pc`, may be read later. The straight-line tail after `s.pc` is scanned
while it holds only a fixed set of instructions that do not branch and write no register but an `alu`'s or
`clcQuery`'s destination, which then counts as unknown. A line whose guard is known false is skipped, and a known
`exit` or `trap` ends the tail. Where the tail meets any other instruction, a read by any line of the code counts. -/
def tailLive (env : Env R L) (s : TState R) (ds : List R) : R → Bool :=
  let (_, reach, _, ok) := (env.code.drop (s.pc + 1)).foldl (fun (dirty, acc, done, ok) (g, inst) =>
    if done || !ok then (dirty, acc, done, ok)
    else if (Guard.srcs g).all (·.reg?.all (!dirty.contains ·)) && g.eval env s == some false then
      (dirty, acc, false, true)
    else if !(inst matches .alu .. | .clcQuery .. | .st .. | .fence _ | .barWarp _ | .bar _ _ .sync | .bar _ _ .arrive
        | .tcWait _ | .dealloc .. | .exit | .trap)
    then (dirty, acc, false, false)
    else
      let fixedTrue := (Guard.srcs g).all (·.reg?.all (!dirty.contains ·)) && g.eval env s == some true
      let dirty' := match inst with | .alu _ d _ | .clcQuery d .. => d :: dirty | _ => dirty
      (dirty', (g, inst) :: acc, fixedTrue && (inst matches .exit | .trap), true)) (ds, [], false, true)
  let lines := if ok then reach else env.code
  fun d => lines.any fun (g, inst) => (Guard.srcs g ++ inst.srcs).any (·.reg? == some d)

/-- A `tcgen05.ld`'s proposals for its cell reads (`choices`), `p` for each register of `ds` (`Env.tcCells`): each
read's values (`readChoices`), combined by `cycle`, not in every combination. A read for a register nothing reads later
(`tailLive`) takes one value. The flag says whether that leaves a combination of the realization's values untried
(`Found.opened`): two or more live reads on values it leaves open (leftover contents, each tried with every program
value). With no value given, as when the step is first proposed for its items (`GS.attempt`), the reads are combined
the same way, unflagged. -/
def tcLdChoices (live : R → Bool) (ds : List R) (p : Nat) (ask' : Nat → Option Val) (dom : List Nat) :
    List (List (Val × Nat)) × Bool :=
  let js := (List.range (ds.length * p)).map fun j => (j, ds[j / p]?.any live)
  let cs := js.map fun (j, lv) => let c := readChoices 4 (ask' j) dom; if lv then c else c.take 1
  (cycle (.num 0, 0) cs,
   (js.filter fun (j, lv) => lv && (ask' j).isSome && (readChoices 4 (ask' j) dom).length > 1).length > 1)

/-- An `ldmatrix`'s proposals for its register reads (`choices`). Each 32-bit destination register `m` has two 2-byte
reads, `2·m` and `2·m + 1`. A live register tries every pair of their candidates (from `dom16`) where a
half has one candidate or there are at most 36 pairs. Otherwise, both halves open (`Loaded 2`), it tries each 32-bit
value of `0 :: dom` split into its halves, dropping the other cross-half pairs. The registers are combined by `cycle`,
flagged (`Found.opened`) when two or more live registers have several proposals or a live register drops pairs. A
register nothing reads later (`tailLive`) takes one proposal, which leaves nothing open. -/
def ldMatrixChoices (env : Env R L) (s : TState R) (ds : List R) (ask' : Nat → Option Val) (dom : List Nat) :
    List (List (Val × Nat)) × Bool :=
  let live := tailLive env s ds
  let ws := (0 :: dom).eraseDups
  let dom16 := (ws.flatMap fun v => [bits v 0 16, bits v 16 16]).eraseDups
  let regs : List (List (List (Val × Nat)) × Bool × Bool) := ds.zipIdx.map fun (d, m) =>
    let lv := live d
    match ask' (2 * m), ask' (2 * m + 1) with
    | none, none =>
      ((if lv then ws else [0]).map fun w =>
        [(.num (bits w 0 16), bits w 0 16), (.num (bits w 16 16), bits w 16 16)], false, false)
    | lo?, hi? =>
      let c0 := readChoices 2 lo? dom16
      let c1 := readChoices 2 hi? dom16
      if !lv then ([[c0.headD (.num 0, 0), c1.headD (.num 0, 0)]], false, false)
      else if c0.length ≤ 1 || c1.length ≤ 1 || c0.length * c1.length ≤ 36 then
        let ps := c0.flatMap fun a => c1.map fun b => [a, b]
        (ps, false, ps.length > 1)
      else
        let v0 := lo?.getD (.num 0)
        let v1 := hi?.getD (.num 0)
        ((ws.map fun w => [(v0, bits w 0 16), (v1, bits w 16 16)]).eraseDups, true, true)
  ((cycle [] (regs.map (·.1))).map List.flatten,
   regs.any (·.2.1) || (regs.filter (·.2.2)).length > 1)

/-- An `mma.sync`'s proposals for its `D` elements (`choices`): those `mmaSyncOuts` gives at the lane's meeting,
whose instance is `ins`. An open element (D37) tries 0, 1 and each program value cut to the element's width (each 16-bit half where D is
`.f16`), `dom` reversed so that `final` outcomes come first; the four are combined by `cycle` and flagged
(`Found.opened`). Zeros stand in where a lane that supplies an operand has not met, proposed again once it has, or is
absent, where the step faults whatever they are. -/
def mmaSyncChoices (env : Env R L) (s : TState R) (m k : Nat) (a b acc : Numerics.Elt) (sat : Bool) (cs : List (Src R))
    (ins : Offers) (dom : List Nat) : List (List Nat) × Bool :=
  let x := Numerics.Key.sync a b acc m k sat env.arch
  match x.check.toOption.map fun f => mmaSyncOuts env m x (f [] []) (cs.map (s.num env)) ins with
  | none => ([], false)
  | some none => ([List.replicate (m / 4) 0], false)
  | some (some es) =>
    let w := acc.bits
    let raw := dom.reverse.flatMap fun v => (List.range (max 32 w / w)).map fun j => bits v (w * j) w
    ((cycle 0 (es.map fun e => (e.map ([·])).getD (raw ++ [0, 1]).eraseDups)), es.any Option.isNone)

/-- `multimem.ld_reduce`'s proposals (`choices`), each its reads' values and the register's. A read takes the value given
(`ask'`), else the first program value, as an MMA's does (`mmaChoices`). For each element the reduction of its own reads,
or for a sum the values the model gives (`Reduction.gives`) that lie next to one another about the exact sum, at most
eight steps (`Float.Fmt.ord`) either way, and the program's; the elements combined in full up to 256 combinations, else by
`cycle`. The flag says whether a value the model gives may be left out: more steps, a zero's other sign, a sum that is no
number, or a combination. -/
def reduceChoices (env : Env R L) (s : TState R) (k m : Nat) (o : Reduction) (a : Src R) (ask' : Nat → Option Val) (dom : List Nat) :
    List (List (Val × Nat) × Nat) × Bool :=
  let one : List Nat → List Nat × Bool := fun xs => match o with
    | .int o => ([xs.tail.foldl (fun a b => o.apply [a, b]) (xs.headD 0)], false)
    | .sum f _ =>
      let near := fun (d : Int) => (f.round .rn false false (xs.foldl (fun s y => s.add .rn (f.ex false y)) (.num false 0 1 0))).map fun c =>
        let z := f.ord c + d
        z.natAbs + if z < 0 then f.signMaskNat else 0
      let side := fun (sg : Int) => ((List.range 8).filterMap fun i => near (sg * (i + 1))).takeWhile (o.gives xs)
      let ns := (near 0).toList ++ side 1 ++ side (-1)
      ((ns ++ dom.map (· % 2 ^ f.bits)).eraseDups.filter (o.gives xs),
        ns.isEmpty || (side 1).length = 8 || (side (-1)).length = 8 || ns.any (f.ord · = 0))
  let mems := (env.multi.filter fun f => (f 1 (s.num env a)).isSome).length
  let cs := cycle (.num 0, 0) ((List.range (mems * m)).map fun j =>
    (readChoices k (some ((ask' j).getD (.num (dom.headD 0)))) dom).map fun (v, n) => (v, v.loaded k n))
  let out := cs.map fun c =>
    let es := (List.range m).map fun i => one ((c.zipIdx.filter (·.2 % m = i)).map (·.1.2))
    let full := (es.map (·.1.length)).prod ≤ 256
    let rs := if full then (es.map (·.1)).foldr (fun c acc => c.flatMap fun r => acc.map (r :: ·)) [[]] else cycle 0 (es.map (·.1))
    (rs.map fun rs => (c, rs.foldr (fun r x => r + 2 ^ (8 * k) * x) 0), !full || es.any (·.2))
  (out.flatMap (·.1), out.any (·.2))

/-- The waits the search tries for a lane of a paired allocator instruction (`Env.peerWait`), a choice the model
gives each such lane: those the caller asks for, in its order (`Launch.waits`, `Runner.waitsOf`). An unpaired lane runs
on. Each lane tried doubles the programs, so a caller not seeking a hang tries none, and `grow` then keeps the stall
search open (`Found.stall`).

A wait changes no outcome and no fault, only whether a run can hang (argued, not proved). The waiting step's state and
other events are those of the step that does not wait (`dealloc_nowait_step` in `Tests/Pair.lean`). The wait is one
blocking read of the pair's allocators, an object in the `.res` space: it never races (`Exec.AtomicWith`), never reads
leftover contents, is never remote (`Exec.Remote`), and answers when it returns (`Exec.WaitsSatisfied`). Every admission
axiom and fault (`Exec.NoThinAir`, `Exec.BaseOrBefore`, `Exec.RaceAt`) uses the orders it adds (`Exec.Enables`,
`Exec.Dep`, causality through it) only negated. So an admitted execution of a waiting run, the wait taken out, is one
of the run that runs on, with its outcome and its faults, and a caller not seeking a hang need try no wait. -/
def peerWaits (env : Env R L) (waits : List Bool) : List Bool := if env.pair.isSome then waits else [false]

/-- What a value a line is told by is called while the search does not know it (`slots`): an arrival count no word holds. -/
private def mark (n : Nat) : Val := .arrived (2 ^ 64 + n)

/-- The told values of a line, own read `j` numbered `2 * j` and unit `u`'s read `j` `2 * pair u j + 1` (`mark`). -/
abbrev Slots := Std.HashMap Nat Val

/-- What the search proposes for instruction `i`'s step: what the line is told (`Told`) and what it picks (`Pick`). A
read takes the value known (`known`), else each program value (`dom`); a 64-bit load that reads leftover contents also
tries the caller's extra words (`leftoverWords`). An `mbarrier.arrive`'s returned state, where some line reads its
destination, tries the B300's encoding (the pending count's two's complement `2^20 - pending` at bits 43–62, T1404,
T1417), then 0 and each program value shifted to each byte and to each bit position below 64 that a program value names,
flagged (`Found.opened`); otherwise it is 0. `blk` is the wait a paired allocator instruction's lane takes (`peerWaits`).
The flag returned says whether a value the model leaves
open over more than one bit was tried only at the written values (`written`, `Found.opened`). -/
def choices (env : Env R L) (s : TState R) (syncs : BarId → Nat) (known : Slots) (ins : Option Offers)
    (blk : Bool) (dom : List Nat) (i : Instr R) (leftoverWords : List Nat := []) (concrete : Bool := false) :
    List (Told × Pick) × Bool :=
  -- one proposal on what is known, the numbers picked given
  let on := fun (num : Nat → Nat) => (all, ({ num, approx := fun _ _ _ => none } : Pick))
  -- one that also tells the line's own reads from the `n`th, or its unit's, these values, and picks these numbers
  let reads := fun (n : Nat) (cs : List (Val × Nat)) =>
    let a := cs.toArray
    (({ all with own := fun j => if j < n then all.own j else ((a[j - n]?).map (·.1)).getD (all.own j) } : Told), (on fun j => ((a[j]?).map (·.2)).getD 0).2)
  let nums := fun (l : List Nat) => let a := l.toArray; on fun j => a.getD j 0
  match i with
  -- the launch's policies among the listed constants and the program's values (`Runner.policies`), the rest open where a
  -- line other than a hint's policy check reads the destination (a created policy passes every such check)
  | .createPolicy d _ => (((cachePolicies ++ dom).eraseDups.filter env.policy).map fun n => nums [n],
      (codeRegs (env.code.filter fun (_, j) => !(j matches .policy _))).contains d)
  -- `AluOp.apply`'s value, then 0, 1 and the program's values the model admits (`AluOp.gives`); a 1-bit open value is
  -- tried in full
  | .alu o _ srcs =>
    let xs := srcs.map (s.num env)
    (((o.apply xs :: 0 :: 1 :: dom).eraseDups.filter (o.gives xs)).map fun n => nums [n], (o.unspec xs).isSome && !(o matches .any 1 _))
  | .ld _ _ k ds _ | .ldNc k ds _ => (((List.range ds.length).foldr (fun j acc =>
      let vs := if k == 8 && known.get? (2 * j) == some .leftover then dom ++ leftoverWords else dom
      (readChoices k (own' j) vs).flatMap fun c => acc.map (c :: ·)) [[]]).map (reads 0), false)
  | .atom _ _ k .. => ((readChoices k (own' 0) dom).map fun c => reads 0 [c], false)
  | .multimem k m a (.ldReduce _ o _) => let (cs, o) := reduceChoices env s k m o a own' dom; (cs.map fun (c, x) => reads 0 (c ++ [(.num 0, x)]), o)
  | .arrive _ _ d .. =>
    if (codeRegs env.code).contains d then
      let bits := (List.range 8).map (8 * ·) ++ dom.filter (· < 64)
      let hw := match all.own 0 with | .mbar m => [(2 ^ 20 - m.pending) * 2 ^ 43] | _ => []
      ((hw ++ (0 :: dom).flatMap fun v => bits.map (v * 2 ^ ·)).eraseDups.map fun n => nums [n], true)
    else ([nums []], false)
  | .mma k d o a aT b ix ms sc en =>
    ((env.mmaOf s k d o a aT b ix ms sc en).map (mmaChoices env · unit' dom)).elim ([], false) fun (us, o) =>
      (us.map fun us =>
        let a := (us.map fun (vs, es) => (vs.toArray, es.toArray)).toArray
        ({ all with unit := fun h j => ((a[h]?).bind (·.1[j]?)).getD (.num 0) },
          (on fun n => let (h, j) := n.unpair; ((a[h]?).bind (·.2[j]?)).getD 0).2), o)
  | .spin _ sp k d a body p pos | .casSpin _ sp k d a _ body p pos =>
    let e := Cond.loop env s d body p pos
    let r := (((e.elim [] Cond.probes) ++ dom).map (· % 2 ^ (8 * k))).find? fun r => e.any (·.eval (.num r) == some false)
    -- with no number found, whether the loop can repeat is open where its address names bytes and its operands are
    -- written, but for one comparison (`Cond.probes`) and a loop that always exits (`Cond.always`)
    let reads := (i.srcs.mapM (s.val env)).isSome && ((s.val env a).bind (env.bytes sp k k)).isSome
    ((readChoices k (own' 1) dom).flatMap fun (w, n) => r.toList.map fun r =>
        ({ all with own := fun j => if j = 1 then w else all.own j }, (nums [r, n]).2),
      r.isNone && reads && e.any (!·.always) && body.length > 1)
  -- an arrival at a CTA barrier with no value given (a first proposal, or an event not done) reads the least phase the
  -- run allows: one past each of the thread's earlier syncs at that barrier (`syncs`, `GT.syncs`), each of whose waits
  -- returned once its phase completed (an arrival without a wait may share its phase with the next). Its wait is then for
  -- the phase it joins (`Cond.past`); the attempt recomputes the record on the value the arrival read (`GS.attempt`)
  | .bar b .. =>
    let u := (own' 2).getD (.bar ⟨List.replicate (((s.barId env b).map syncs).getD 0) 0, 0, (0, none), 0⟩)
    ([({ all with own := fun j => if j = 2 then u else all.own j }, (nums []).2)], false)
  -- past the table, each target and the next line
  | .brx idx ts => ((List.range (if s.num env (.reg idx) % 2 ^ 32 < ts.length then 1 else ts.length + 1)).map fun k => nums [k], false)
  | .activemask _ => ((2 ^ env.lane.val :: dom).map fun n => nums [n], false)
  -- a corner or bound result with a `Holds` proof (Tools/ApproxCheck.lean); a defined input with no proposal stays open
  | .approx g ftz _ srcs =>
    match srcs.mapM (s.val env) with
    | some xs => if xs.length == g.arity then
        let (cs, o) := ApproxCheck.approxChoices g ftz xs dom
        (cs.map fun c => (all, { num := fun _ => 0, approx := fun g' f' xs' =>
          if h : (g, ftz, xs) = (g', f', xs') then some (by cases h; exact c) else none }), o)
      else ([], false)
    | none => ([], false)
  -- the value the map's edit writes: the litmus launch's bits (`Front.mapBits`) of the edit of the map it reads, or,
  -- where the launch reads none or the edit gives none, 0 and the program's values (`dom`), flagged
  | .tmapReplace _ _ f v =>
    match all.own 0 with
    | .num k => match (env.mapOf k).bind (·.set f (s.num env v)) with
      | some m => ([nums [Front.mapBits m]], false)
      | none => ((0 :: dom).eraseDups.map fun n => nums [n], true)
    | _ => ([nums []], false)
  -- the responses tried are 0 and the program's values (`Runner.searchOf` adds the successes naming the clusters it
  -- leaves free), each with its bits outside D75's fields as the value gives them; `GS.attempt` keeps those the search's
  -- launch gives (`Launch.responds`). This is a cut of the responses. `GS.openMasks` follows the untried choices:
  -- `Found.opened` where they reach a decision, `Found.untried` where they may meet the outcome.
  | .tryCancel .. => ((0 :: dom).eraseDups.map fun r => nums [r], false)
  -- its CTA's first call, or a repeated one (`GS.attempt` keeps one first)
  | .launchDependents => ([nums [1], nums [0]], false)
  | .cpReduce .. => (((unit' 0 0).elim (dom.map .num) ([·])).map fun v =>
      ({ all with unit := fun u j => if u = 0 ∧ j = 0 then v else all.unit u j }, (nums []).2), false)
  | .alloc _ n =>
    -- the performing lane's bases (`Env.leads`), among the size-aligned ones that fit the allocators read (all of them
    -- before that, or where none fits): the least, which every B300 grant took, alone (17,760 of 17,760 requests, T835)
    -- and in pairs (2,960 of 2,960, T842; also T773, T779), other allocator histories being open; and each other base
    -- whose address (its first column) the program names (`dom`). This restricts the model's choice (D-TA) as `dom`
    -- restricts values read: a program bad only at another base is missed. A pair's odd lane is told its base (own
    -- read 7, one more): before it has read it, base 0 and each base the program names
    if env.leads then
      (((nUnits (s.num env n)).map fun k =>
        let bases := (List.range (16 / k)).map (· * k)
        if env.side == 1 then
          match own' 7 with
            | some _ => [nums [0, blk.toNat]]
            | none => (bases.filter fun b => b == 0 || dom.contains (32 * b)).map fun b =>
              ({ all with own := fun j => if j = 7 then .num (b + 1) else all.own j }, (nums [0, blk.toNat]).2)
        else
          let fit := bases.filter fun b => (own' 2).all fun v => (Cond.room k).eval v != some true || v.fits b k
          (fit.take 1 ++ fit.filter fun b => dom.contains (32 * b)).eraseDups.map fun b => nums [b, blk.toNat]).getD [], false)
    else ([nums []], false)
  | .relinquish | .dealloc .. => ([nums [blk.toNat]], false)
  | .tcLd _ pk ds .. =>
    let (cs, o) := tcLdChoices (tailLive env s ds) ds (if pk then 2 else 1) (unit' 0) dom
    (cs.map fun cs => let a := cs.toArray
      ({ all with unit := fun u j => if u = 0 then ((a[j]?).map (·.1)).getD (.num 0) else all.unit u j }, (nums (cs.map (·.2))).2), o)
  | .ldmatrix _ ds _ => let (cs, o) := ldMatrixChoices env s ds (fun j => own' (2 + j)) dom; (cs.map (reads 2), o)
  | .mmaSync m k a b acc sat _ _ _ cs => let (cs, o) := mmaSyncChoices env s m k a b acc sat cs all.ins dom; (cs.map nums, o)
  | _ => ([nums []], false)
where
  told' (n : Nat) : Option Val := if concrete then (known.get? n).filter (· != .leftover) else known.get? n
  own' (j : Nat) : Option Val := told' (2 * j)
  unit' (u j : Nat) : Option Val := told' (2 * Nat.pair u j + 1)
  all : Told := { own := fun j => (own' j).getD (.num 0), unit := fun u j => (unit' u j).getD (.num 0), ins := ins.getD fun _ => none }

/-- The values `supplied` gives a record's items, by the reads of the line that are told them: the line is run on marks
(`mark`), and each item that shows one names its read. A copy through a map in memory shows its other reads only once it
has the map, so a record that fails is run once more. -/
private def slots (env : Env R L) (s : TState R) (syncs : BarId → Nat) (supplied : Nat → Option Val) (ins : Option Offers)
    (blk : Bool) (dom : List Nat) (g : Guard R) (i : Instr R) : Slots := Id.run do
  let mut known : Slots := {}
  for _ in [0:2] do
    let some (told, pick) := (choices env s syncs known ins blk dom i).1.head? | return known
    let told : Told := { told with
      own := fun j => if known.contains (2 * j) then told.own j else mark (2 * j)
      unit := fun u j => let n := 2 * Nat.pair u j + 1; if known.contains n then told.unit u j else mark n }
    let some (r, _) := step env s told pick g i | return known
    for (it, j) in r.items.zipIdx do
      let v? : Option Val := match it with | .inl (_, .acc a) => a.op.rv? | .inr (_, a) => a.op.rv? | _ => none
      if let (some (.arrived n), some v) := (v?, supplied j) then
        if 2 ^ 64 ≤ n then known := known.insertIfNew (n - 2 ^ 64) v
    if !r.fails then return known
  return known

/-- The steps proposed at the pc (`choices`), each with what it was told and picked, those that fail among them
(`StepOut.fails`), and whether one leaves a value open, tried only at the written values. `supplied` gives the record's
items' values read, by position (`StepOut.items`), and `ins` the meeting's instance. When a replay needs concrete reads
(`concrete`), a leftover read ranges over numbers; the extra word proposals for a leftover load still follow the
original read's marker. -/
def propose (env : Env R L) (s : TState R) (syncs : BarId → Nat) (supplied : Nat → Option Val) (ins : Option Offers)
    (dom : List Nat) (leftoverWords : List Nat := []) (concrete : Bool := false) (waits : List Bool := [true, false]) :
    List (Taken × StepOut L × TState R) × Bool :=
  match env.code[s.pc]? with
  | some (g, i) =>
    let c := if g.eval env s == some true then
        let blks := match i with
          | .relinquish | .dealloc .. => peerWaits env waits
          | .alloc .. => if env.pair.isSome && env.leads && env.side == 0 then [false, true] else [false]
          | _ => [false]
        blks.foldl (fun (cs, o) blk =>
          let (cs', o') := choices env s syncs (slots env s syncs supplied ins blk dom g i) ins blk dom i leftoverWords concrete
          (cs ++ cs', o || o')) ([], false)
      else ([idle], false)
    (c.1.filterMap fun c => (step env s c.1 c.2 g i).map (c, ·), c.2)
  | none => ([], false)

/-- Whether an open step with no proposal is unexplored, not known to be stuck. Two kinds count: an `.approx`, whose open
flag asks for readable operands of the right arity, every proposed pick having a result on them; and a polling loop's,
whose flag says that no number was found on which it repeats. Other open flags describe sampling even when the step
faults; for example, `.alu` can flag a zero divisor alongside an unread operand. -/
private def unexplored (env : Env R L) (s : TState R) (opened : Bool) : Bool :=
  opened && match env.code[s.pc]? with
    | some (_, .approx ..) | some (_, .spin ..) | some (_, .casSpin ..) => true
    | _ => false

/-- Every proposed step is a step of the thread relation. -/
theorem propose_sound {env : Env R L} {s s' : TState R} {r : StepOut L} {p : Taken} {syncs : BarId → Nat}
    {supplied : Nat → Option Val} {ins : Option Offers} {dom leftoverWords : List Nat} {concrete : Bool}
    {waits : List Bool} (h : (p, r, s') ∈ (propose env s syncs supplied ins dom leftoverWords concrete waits).1) :
    Valid env s r s' := by
  unfold propose at h; unfold Valid
  rcases hc : env.code[s.pc]? with _ | ⟨g, i⟩ <;> rw [hc] at h
  · simp at h
  · obtain ⟨c, -, hs⟩ := List.mem_filterMap.1 h
    obtain ⟨⟨r', s''⟩, hx, he⟩ := Option.map_eq_some_iff.1 hs
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl, rfl⟩ := he
    exact ⟨_, _, hx⟩

/-! ## Replaying a failure

Both search and certificate use these tests. The soundness proofs are in `Tools/Cert.lean`. -/

namespace Cert

/-- The step from `s` on what is told and picked: `step` itself on the line at `s`'s pc. -/
def stepAt (env : Env R L) (s : TState R) (p : Taken) : Option (StepOut L × TState R) :=
  (env.code[s.pc]?).bind fun (g, i) => step env s p.1 p.2 g i

/-- No pick gives a step at `s`, whatever is told. The check sees an unwritten register in the guard or in an enabled
instruction's operands (D82, `Instr.step_none_of_unread`), and any other failure of an instruction no pick can
leave without a step (`Instr.picky`), which it tries on one pick. Other failures of the rest, such as an address of a `spin`
that reaches nothing, remain `unchecked` (`Tools/README.md`). -/
def stuckAt (env : Env R L) (s : TState R) : Bool :=
  match env.code[s.pc]? with
  | some (g, i) => (g.eval env s).isNone || g.eval env s == some true &&
      ((i.srcs.mapM (s.val env)).isNone || !i.picky && (Instr.step env s idle.1 idle.2 i).isNone)
  | none => false

/-- `s` with the numbers `ns` in registers never written (`Fails.unset`). -/
def filled (s : TState R) (ns : List (R × Nat)) : TState R :=
  { s with regs := fun d => (s.regs d).or ((ns.find? (·.1 == d)).map (·.2)) }

/-- Pick `p`, leaving the registers line `i` writes with the numbers `regs` if it fails (`TState.past`). -/
def leaving (i : Instr R) (regs : List (R × Option Nat)) (p : Pick) : Pick :=
  { p with num := fun n => match i.dsts[n]? with
    | some d => ((regs.find? (·.1 == d)).bind (·.2)).getD 0
    | none => p.num n }

/-- The record and the state of the line at `s` that no pick gives a step, going on as `c` says (`Fails`). -/
def failAt (env : Env R L) (s : TState R) (c : Cross R) : Option (StepOut L × TState R) := do
  let (_, i) ← env.code[s.pc]?
  guard (stuckAt env s)
  match c.fill with
  | none => pure (.fail ⟨[], []⟩, s.past env i (leaving i c.regs idle.2))
  | some (ns, p) =>
    let (r, b) ← stepAt env (filled s ns) p
    let left : R → Option Nat := fun d => if c.regs.any (·.1 == d) then none else b.regs d
    pure (r.fail, { b with regs := fun d => if d ∈ i.dsts then left d else s.regs d })

/-- The record of a line that failed and did nothing else. -/
def bare (r : StepOut L) : Bool := r.unit.isEmpty && match r.own with | [[.fail]] => true | _ => false

/-- The check sees that the line at `s` fails and does nothing else: no pick gives it a step, or it says so itself with
nothing told (a `brx.idx` past its table). -/
def fallen (env : Env R L) (s : TState R) : Bool := stuckAt env s || (stepAt env s idle).any (bare ·.1)

/-- The plainest way past the line that fails at `s` (`fallen`), with 0 in each register it writes. -/
def stop (env : Env R L) (s : TState R) : LaterPick R := if stuckAt env s then .inr {} else .inl idle

/-- What a thread issues next: a step, or a line that fails. -/
def issueAt (env : Env R L) (s : TState R) : LaterPick R → Option (StepOut L × TState R)
  | .inl p => stepAt env s p
  | .inr c => failAt env s c

end Cert

/-! ## Programs of runs, judged by `Check.lean` -/

/-- How many events a record holds. -/
def StepOut.size {L : Type} (r : StepOut L) : Nat := (r.own.map List.length).sum + (r.unit.map List.length).sum


/-! ### Renaming locations -/

section Rename

variable {L' : Type} (f : L → L')

def Ev.mapL : Ev L → Ev L'
  | .acc ⟨fp, a⟩ => .acc ⟨fp.map f, a⟩
  | .fence x => .fence x
  | .issue c => .issue c
  | .commitGroup b => .commitGroup b
  | .launchDependents b => .launchDependents b
  | .asyncWait d => .asyncWait d
  | .meet m o i => .meet (f m) o i
  | .exit => .exit
  | .fail => .fail

def Access.mapL {R : Type} {p : Perf} (a : Access L R p) : Access L' R p := ⟨a.fp.map f, a.op⟩

end Rename

/-- A location's state space as the launch lays it out (`Launch.prog`'s layout, `Found.Run.prog`). -/
def Launch.space (La : Launch R) (l : Nat) : Space :=
  if La.shared.contains l then .shared else if La.param.contains l then .param else if La.locals.contains l then .local
  else if La.tmem l then .tmem else if !La.mem l then .res else .global

/-- A location's slice width (`Space.bits`): a Tensor Memory cell's, else a byte's, as every other space's. -/
def Launch.bits (La : Launch R) (l : Nat) : Nat := (La.space l).bits

/-- Thread `t`'s launch (`Exec.launchOf`). -/
def Launch.launchTh (La : Launch R) (t : Nat) : Nat := La.host.launch (La.clu (La.ctas.getD t 0))

/-- Whether thread `t`'s launch gives response `r` (`Prog.Scheduled`'s first two conjuncts): a failure, or a success
that names a free cluster of that launch (`Launch.free`). -/
def Launch.responds (La : Launch R) (t r : Nat) : Bool := match La.answer r with
  | some none => true
  | some (some c) => La.free.contains c && La.host.launch c == La.launchTh t
  | none => false

/-- Each record's cancellation in runs `runs` (thread, record, cluster): its issues' responses that cancel a cluster
(`Prog.Cancels`), one per record. -/
def Launch.cancels (La : Launch R) (runs : List (List (StepOut Nat))) : List (Nat × Nat × Nat) :=
  runs.zipIdx.flatMap fun (rs, t) => rs.zipIdx.filterMap fun (r, i) =>
    ((r.own.head?.getD []).findSome? fun | .issue (.tryCancel x) => (La.answer x).join | _ => none).map (t, i, ·)

/-- Runs `runs` are scheduled (`Prog.Scheduled`; the absent clusters' threads run nothing, and the responses are the
launch's, `responds`): no cluster is cancelled twice, and, where `complete`, every absent cluster is cancelled
(`Prog.Complete`). -/
def Launch.scheduled (La : Launch R) (runs : List (List (StepOut Nat))) (complete : Bool) : Bool :=
  let cs := (La.cancels runs).map (·.2.2)
  cs.Nodup && (!complete || La.absent.all cs.contains)

/-- Every meeting of runs `runs` reads an instance that holds every offer made at its location (`Prog.Met`, one
direction). An instance formed with the lanes present at a deadlock (`GS.stall`) fails this once a later lane offers
there. The converse is not checked: a growth that passed a deadlock may end before a mate's record of the instance it
was given. The check (`Tools/Cert.lean`) asks both directions and refuses such a run, so for a hang the search also
hands over, after its whole steps, its steps cut at each thread's wait (`GS.hangRuns`). -/
def Launch.met (La : Launch R) (runs : List (List (StepOut Nat))) : Bool :=
  let ms := runs.zipIdx.flatMap fun (rs, t) => (rs.flatMap (·.own.flatten)).filterMap fun
    | .meet m o i => (La.envs[t]?).map fun env => (env.lane, m, o, i)
    | _ => none
  ms.all fun (_, m, _, i) => ms.all fun (q, m', o, _) => m' != m || i q == some o

/-- The events done `D` of a stall of program `P` hold, for each absent cluster, a request that cancelled it.
`Prog.Hangs` asks that each thread whose events are all done has exited or a done request cancelled its cluster; in
`GS.performs` an absent cluster's threads, their code empty, end at their start, so this asks for the cancellation. -/
def Launch.cancelsDone (La : Launch R) (P : Check.Prog) (D : List Bool) : Bool :=
  La.absent.all fun c => P.rng.any fun e => D.getD e true && match P.ev e with
    | .own _ _ _ (.issue (.tryCancel x)) => (La.answer x).join == some c
    | _ => false

/-- The units of a Tensor Memory grant or free (`Step.tcStep`, `Env.span`), an allocator update on cells; `none` for
any other event. -/
def Launch.spanUnits (La : Launch R) : Ev Nat → Option Nat
  | .acc ⟨fp, .rmw _ (.alloc _ k) _ _⟩ | .acc ⟨fp, .rmw _ (.dealloc _ _ k) _ _⟩ => if fp.any La.tmem then some k else none
  | _ => none

/-- A grant's or free's first cell and its last unit's first cell, both lane 0's (a span's first `32·k` cells are lane
0's, `Env.span`). Two spans have the same two cells only where they are one span (one base, one extent), and two that
overlap both cover the later first cell. -/
def Launch.heads (La : Launch R) (e : Ev Nat) : List Nat :=
  match La.spanUnits e, e with
  | some k, .acc ⟨fp, _⟩ => [fp[0]?, fp[32 * (k - 1)]?].filterMap id
  | _, _ => []

/-- A grant's or free's footprint, trimmed to the cells the program keeps (`kept`, `Launch.kept`). So spans of different
extents keep different footprints (`SameFp`, `AtomicWith`), overlapping spans share a cell, and each span keeps every
kept cell it covers (`GS.real` reads its footprint as the program's locations it covers). The other cells only spans
touch are dropped: each kept one multiplies the coherence orders a realization enumerates, and 128 lanes of up to 512
columns would number 65,536 cells a grant. This is the checker's own cut, as `dom` cuts values read: spans of different
extents may leave the dropped cells in states the kept ones do not show. -/
def Launch.trimSpan (La : Launch R) (kept : Std.HashSet Nat) (e : Ev Nat) : Ev Nat :=
  match La.spanUnits e, e with
  | some _, .acc ⟨fp, a⟩ => .acc ⟨fp.filter kept.contains, a⟩
  | _, e => e

/-- The locations the program of runs `runs` keeps (`Launch.prog`, which numbers them in this order), to which it trims
each grant's or free's footprint (`Launch.trim`): those the other events and the final cells (`finals`) touch; each
span's first cell that none of these touches, which stands for the cells only spans touch, so that a read of a span
meets their state (`Exec.Returns`); each span's two `Launch.heads`; and the pair counterpart (`Pair.peer`) of each. A
paired operation's unit in the peer CTA names its cells through their counterparts in the issuer's CTA (`Side.tm`),
which no event touches where the disable-output-lane mask leaves the issuer's lane unwritten (`Mma.on`), and a paired
span's heads lie in the even CTA. So each kept cell a span covers is in its trimmed footprint, as `GS.real` reads it. -/
def Launch.kept (La : Launch R) (runs : List (List (StepOut Nat))) (finals : List (List Nat × Nat)) : List Nat :=
  let peers := fun (ls : List Nat) => ls ++ ls.filterMap fun l => La.envs.findSome? fun e => e.pair.bind (·.peer l)
  let touched := peers ((runs.flatMap (·.flatMap fun r => r.items.flatMap (Sum.elim
    (fun (_, e) => if (La.spanUnits e).isSome then [] else La.names' e.fp) fun (_, a) => La.names' a.fp))) ++ finals.flatMap (·.1))
  let ts : Std.HashSet Nat := touched.foldl (·.insert ·) {}
  (touched ++ peers (runs.flatMap (·.flatMap fun r => r.own.flatten.flatMap fun e =>
    La.heads e ++ (if (La.spanUnits e).isSome then (e.fp.find? (!ts.contains ·)).toList else [])))).mergeSort.eraseReps

/-- Runs `runs` with each grant's or free's footprint trimmed (`Launch.trimSpan`) to `kept` (`Launch.kept`). -/
def Launch.trim (La : Launch R) (kept : List Nat) (runs : List (List (StepOut Nat))) :
    List (List (StepOut Nat)) :=
  let kept : Std.HashSet Nat := kept.foldl (·.insert ·) {}
  runs.map (·.map fun r => { r with own := r.own.map (·.map (La.trimSpan kept)) })

/-- The numbered program of one run per thread, with each event's number and each location's. The program keeps only
the locations `Launch.kept` gives, renumbered in order, a grant's or free's cells trimmed to them (`Launch.trim`). -/
def Launch.prog (La : Launch R) (runs : List (List (StepOut Nat))) (finals : List (List Nat × Nat)) :
    Check.Prog × (Nat → Nat → Nat → Nat) × (Nat → Nat) :=
  let keep := La.kept runs finals
  let runs := La.trim keep runs
  let nKeep := keep.length
  let ixMap : Std.HashMap Nat Nat := keep.zipIdx.foldl (fun m (l, i) => m.insert l i) {}
  let ix : Nat → Nat := fun l => ixMap.getD l nKeep
  let sizes := runs.map fun rs => (rs.map StepOut.size).sum
  -- `abs t i j`: the locations' initial values, the runs of the threads before `t`, the records before `i`, then `j`
  let bases := (sizes.scanl (· + ·) nKeep).toArray
  let offs := (runs.map fun rs => (rs.scanl (fun a r => a + r.size) 0).toArray).toArray
  let abs : Nat → Nat → Nat → Nat := fun t i j =>
    bases.getD (min t runs.length) 0 + ((offs[t]?).map fun a => a.getD (min i (a.size - 1)) 0).getD 0 + j
  let evs : List (Event NatIds Nat) := (List.range runs.length).flatMap fun t =>
    let rs := runs.getD t []
    (List.range rs.length).flatMap fun i =>
      let r := rs.getD i ⟨[], []⟩
      let n := ((r.own.flatten).filter fun e => !(e matches .fail)).length
      r.items.map fun
        | .inl (k, e) => .own t i k ((e.mapL La.byte).mapL ix)
        | .inr (u, b) => .unit (abs t i u) (match (b.mapL La.byte).mapL ix with
          | ⟨fp, .copy s⟩ => ⟨fp, .copy (abs t i (n + ((r.unit.take u).map List.length).sum + s))⟩
          | b' => b')
  (({ evs := (keep.zipIdx.map (fun (l, k) => (Event.init k (La.init l) : Event NatIds Nat)) ++ evs).toArray,
      locs := nKeep, ctas := La.ctas.toArray, tids := (La.envs.map (·.tid)).toArray, clu := La.clu,
      home := (keep.map La.home).toArray,
      shared := (keep.zipIdx.filter fun (l, _) => La.space l == .shared).map (·.2),
      param := (keep.zipIdx.filter fun (l, _) => La.space l == .param).map (·.2),
      locals := (keep.zipIdx.filter fun (l, _) => La.space l == .local).map (·.2),
      res := (keep.zipIdx.filter fun (l, _) => La.space l == .res).map (·.2),
      tmem := (keep.zipIdx.filter fun (l, _) => La.space l == .tmem).map (·.2),
      answer := La.answer, host := La.host,
      vias := if La.host.mapped.isNone then #[] else (List.replicate nKeep none ++ runs.flatMap fun (rs : List (StepOut Nat)) => rs.flatMap fun (r : StepOut Nat) =>
        r.items.map fun it => La.host.address (Sum.elim (fun (e : Nat × Ev Nat) => e.2.fp) (fun (a : Nat × Access Nat Nat .unit) => a.2.fp) it)).toArray } : Layout).prog, abs, ix)

/-- Each event of the numbered program of runs `runs` with `locs` locations (`Launch.prog`'s order) by its position
(`Name`): a location's initial value by the location, a thread's event by thread, record, stage or unit, and index. -/
def Launch.names (runs : List (List (StepOut Nat))) (locs : Nat) : Array (Name Nat Nat) :=
  ((List.range locs).map Name.init ++ runs.zipIdx.flatMap fun ((rs, t) : List (StepOut Nat) × Nat) =>
    rs.zipIdx.flatMap fun ((r, i) : StepOut Nat × Nat) => (r.named t i).map Prod.fst).toArray

/-- Each pair of a sequence's elements in its order. -/
def pairsOf (xs : List Nat) : List (Nat × Nat) := xs.zipIdx.flatMap fun (a, i) => (xs.drop (i + 1)).map (a, ·)

/-- Realization `W` of program `Q`, handed over with each thread's steps (`Found.Run`). `Q` is the numbered program of
runs `runs` (`Launch.prog`) or its events done (`Check.Prog.sub`); its event `e` is that program's event `ev[e]`. -/
def Found.Run.of (La : Launch R) (runs : List (List (StepOut Nat))) (finals : List (List Nat × Nat)) (Q : Check.Prog)
    (ev : List Nat) (W : Wit) (steps : List (List (LaterPick R))) : Found.Run R :=
  let nm := Launch.names runs Q.locs
  let nameOf := fun e => nm.getD (ev.getD e e) (.init 0)
  { La, finals, keep := La.kept runs finals, steps,
    rf := Q.rng.flatMap fun b => if Q.reads b && !Q.isInit b then
      (Real.srcs Q W.R b).map fun (l, w) => (nameOf w, l, nameOf b) else [],
    co := (W.R.co.toList.flatMap pairsOf).eraseDups.map fun (a, b) => (nameOf a, nameOf b),
    sc := (pairsOf W.R.sc).map fun (a, b) => (nameOf a, nameOf b) }

/-- The outcome's conditions over a program: thread `t`'s memory loads and atomics read `pat` in program order, one
answer per instruction (a recognized loop's read is its exiting one; a vector load's answer is its elements' values,
little-endian), and each final cell holds its value. -/
def outcome (mem : Nat → Bool) (runs : List (List (StepOut Nat))) (abs : Nat → Nat → Nat → Nat)
    (reads : List (Nat × List (Option Nat))) (finals : List (List Nat × Nat)) : Option (List Out) := do
  let rd ← reads.mapM fun (t, pat) => do
    let answers : List (List (Nat × Nat × Nat)) := (runs.getD t []).zipIdx.filterMap fun (r, i) =>
      let its := r.items.zipIdx
      let spins := its.filterMap fun (x, j) => match x with
        | .inl (_, .acc ⟨fp, .read _ (.wait (.exits ..)) _⟩)
        | .inl (_, .acc ⟨fp, .rmw _ _ (some (.wait (.exits ..))) _⟩) =>
          if fp.any mem then some (abs t i j, 0, 8 * fp.length) else none
        | _ => none
      let lds := its.filterMap fun (x, j) => match x with
        | .inl (_, .acc ⟨fp, .read _ .ret _⟩) | .inl (_, .acc ⟨fp, .nc _⟩) =>
          if fp.any mem then some (abs t i j, 8 * fp.length) else none
        | .inl (_, .acc ⟨fp, .rmw _ u (some .ret) _⟩) | .inl (_, .acc ⟨fp, .rmw _ u none _⟩) =>
          if (u matches .atom .. | .cas ..) && fp.any mem then some (abs t i j, 8 * fp.length) else none
        | _ => none
      let offs := (lds.foldl (fun (acc, o) (e, b) => (acc ++ [(e, o, b)], o + b)) (([] : List (Nat × Nat × Nat)), 0)).1
      if !spins.isEmpty then some spins else if lds.isEmpty then none else some offs
    if answers.length != pat.length then none
    pure ((answers.zip pat).flatMap fun (es, o) => match o, es with
      | none, _ => []
      | some v, [(e, _, _)] => [Out.rd e v]
      | some v, es => es.map fun (e, off, b) => Out.rd e (v / 2 ^ off % 2 ^ b))
  pure (rd.flatten ++ finals.map fun (l, v) => Out.fin l v)

/-! ## Growing one execution (`grow`)

This is the search `evtchk` runs. Like a stateless model checker, it grows one execution at a time from the initial
state, so it never guesses a value read or a meeting's instance and never forms a product of the lanes' runs.

* **A step** runs `propose` (`choices` through the model's `step`, so `propose_sound` holds of it) first with no value
  given, which yields the record's items and their footprints (`StepOut.items`), then again with each read's value. A
  read takes the value the latest writes at its bytes give (`GW.assemble`, as `Real.assembleOf`), its own record's
  earlier items included, or the realization's value when the growth replays one (below). A choice no write fixes (an
  allocation's base, an open register value, leftover contents) branches over `choices`' proposals, depth first.
* **A meeting** is formed, never guessed. A lane whose next record meets at `m` waits there. Once every thread of its
  warp that the line's membermask names is at `m`, has exited or is stuck, they step on the instance of their offers (`GS.fire`). When lanes wait at meetings that never complete (two lanes at
  different meetings) and nothing else can move, a meeting forms with the lanes present, so that the lanes' later
  events, which `Exec.HangAt`'s waits read, enter the program. That program is judged by the stall search alone, except
  that a lane the meeting leaves stuck has its prefix (`ended`) judged as any stuck thread's is.
* **The first stuck thread** (one with no valid step) splits the growth: one copy ends there and is grown first, and
  the other goes on. In the ended copy, a thread inside a record (a rendezvous whose arrival is in memory and whose wait
  is not answered) completes it where memory answers the wait; a stuck thread does nothing, and no record begins.
  `Prog.Undefined`'s runs consist of whole records, and completing the record puts in the program the arrival another
  thread's record read. The ended copy is a program judged: `Prog.Undefined` holds where an admitted realization is an
  execution of its runs (`GS.runsOn`), the stuck thread's line failing at their end (`Cert.stop`). A later stuck thread's
  prefix can show it too. Where `Cert.stuckAt` decides the failure, other growths go on past it (`GT.failing`): the line
  is a record of the thread as any other, issuing what `Fails` says. Multiple threads can fail, including on speculated
  paths. Such a growth can witness undefinedness only.
  Its realization must replay every failure. Once a thread has failed, every thread may stop anywhere
  (`Prog.Issued`), so where none moves without forcing a read or forming a meeting missing lanes, or a
  loop comes back with memory unchanged, a copy ends there (`ended`).
* **A blocking read** (`Op.blocks`) whose value does not answer leaves its thread waiting: the record's earlier items
  are in memory (a rendezvous's arrival before its wait), and the rest wait until the latest value answers. Threads
  step lowest first. When none can, the waiting read that began first is forced: its value is left to the step's
  proposals (`choices`), so the program holds the wait, and only where no proposal gives a step does it take its
  latest value. The program so grown is judged as any program is, by its realizations and its stall search. Where
  lanes also wait at a meeting, that meeting formed with the lanes present is grown as well, since a forced value may
  bring a lane to it from another line, where it faults.
* **Programs.** A finished execution is a program, judged by `Check.lean` alone (`Prog.Admitted`, `Wit.faults`,
  `Prog.holds`, `Prog.hangs`). An admitted realization is an execution of the program when each thread's records,
  re-stepped on its values, give the program's records back (`GS.runsOn`, `Prog.Executes`). Every other reads-from comes
  from the judge. Each admitted realization's values are replayed: the execution is regrown with them, each value used
  while the thread's records keep the program's footprints (so a meeting that a value shifts is matched by location, not
  by step index), and the programs so grown are judged in turn. So a later write's value reaches a read (load
  buffering) through a realization.
* **Speculation** reaches writes that no program grown so far makes, as in a cycle of reads-from that feeds control
  flow or a written value, which the model admits. Each judged program is regrown with each read that took a number
  taking each other value that one more write of a program value would give it (`placed`: `dom`'s values at each width
  the program writes there, at each aligned offset). Reads of one thread tested together are speculated together
  (`GS.alters`). A program so grown is judged where its writes can give that value, or where it differs in an event or
  in a value a read looks at (`GS.differs`). Not speculated: a read of a parameter's bytes, which no instruction writes
  (D-PWIN), and a read the program was grown speculating, at a value none of its writes gives.

**What it does not try.** Values outside `placed`'s: a value composed of several writes' values, except through a
realization (so not one more write over a speculated value no write gives); a value computed from another, as `2p`
from `p`, except through a realization, such as one of a program grown speculating a read (never for a parameter's
bytes); a vector store's element written alone over the old value; and values not built from `dom`. Nor does it try
the open values `choices` does not propose; `Found.opened` reports where they are read. Past a failure, a register the
failed line writes takes no number but 0, 1 and `dom`'s, and a register never written that it reads those and the values
of the thread's other registers (`GT.failing`, `Fails`' latitude, `SURFACE.md`'s D-UB), which `Found.pastOpen` reports
where a record reads what follows on the values tried: a value not tried that would send a store past the failure to a
location some record reads, or end a thread a launch waits for, or one that a cycle out of thin air would need there, is
missed. Out of thin air (D-NTA), a cycle that carries a value no
write gives is reported (`Found.opened`) where it closes at a load on a value reached from a fresh one in three rounds,
but one through a read-modify-write's read or one that fixes its own value by arithmetic, as `x = 10 - x`, is not.
-/

/-- A position in the runs: thread, record, item (`StepOut.items`). -/
abbrev Pos := Nat × Nat × Nat

/-- A write of a grown execution: its position (`none`: a location's initial value), footprint and value. -/
structure GW where
  src : Option Pos
  fp : List Nat
  v : Val

/-- A record's item (`StepOut.items`): an own event with its stage, or a unit's work with its unit's number. -/
abbrev Item := (Nat × Ev Nat) ⊕ (Nat × (Access Nat Nat .unit))

instance : Inhabited Item := ⟨.inr (0, ⟨[], .write .weak 0⟩)⟩

/-- The bytes the item accesses, whichever of their addresses it names them at (`aliasBase`; one access, one mapping).
-/
def Item.fp (it : Item) : List Nat :=
  let fp := Sum.elim (fun (e : Nat × Ev Nat) => e.2.fp) (fun (a : Nat × Access Nat Nat .unit) => a.2.fp) it
  if fp.head?.any (aliasBase ≤ ·) then fp.map (· % aliasBase) else fp

/-- The item reads; `choices` takes its value at the item's position (`ask'`). -/
def Item.reads : Item → Bool
  | .inl (_, .acc a) => a.op.reads
  | .inr (_, a) => a.op.reads
  | _ => false

/-- The item writes. -/
def Item.writes : Item → Bool
  | .inl (_, .acc a) => a.op.writes
  | .inr (_, a) => a.op.writes
  | _ => false

/-- The item updates data (`Upd.atom`, `Upd.cas`): the value it writes combines what it reads with its operands. -/
def Item.updates : Item → Bool
  | .inl (_, .acc ⟨_, .rmw _ (.atom ..) _ _⟩) | .inr (_, ⟨_, .rmw _ (.atom ..) _ _⟩)
  | .inl (_, .acc ⟨_, .rmw _ (.cas ..) _ _⟩) | .inr (_, ⟨_, .rmw _ (.cas ..) _ _⟩) => true
  | _ => false

/-- The item's blocking access (`Op.blocks`). -/
def Item.wait? : Item → Option (Op Empty .thread)
  | .inl (_, .acc ⟨_, a⟩) => if a.blocks then some a else none
  | _ => none

/-- The launches an item waits for, by its own: a start's prerequisites, and those in flight at a `griddepcontrol.wait`
(`Exec.WaitsFor`). -/
def Item.launches {Clu : Type} (h : HostProgram Clu Nat) : Item → Option (Nat → List Nat)
  | .inl (_, .asyncWait .start) => some h.prereqs
  | .inl (_, .asyncWait .grid) => some h.inFlight
  | _ => none

/-- The value the item writes, having read `v`, with `src` giving a copy's source reads (as `Check.wvOf`). -/
def Item.wv (v : Val) (src : Nat → Val) : Item → Option Val
  | .inl (_, .acc ⟨_, .write _ n⟩) | .inr (_, ⟨_, .write _ n⟩) => some (.num n)
  | .inl (_, .acc ⟨_, .fresh c⟩) => some (.mbar (MbState.fresh c.1))
  | .inl (_, .acc ⟨_, .rmw _ u _ _⟩) | .inr (_, ⟨_, .rmw _ u _ _⟩) => some (Check.updVal u v)
  | .inr (_, ⟨_, .copy s⟩) => some (src s)
  | _ => none

/-- The value a read of footprint `fp` takes from the writes `ws` its locations last got, in order (as
`Real.assembleOf`; `fill` for an operand's read). -/
def GW.assemble (bits : Nat → Nat) (fp : List Nat) (ws : List GW) (fill : Bool := false) : Val :=
  match ws.find? (·.v.obj) with
  | some w => w.v
  | none =>
    let big := ws.foldl
      (fun m u => match u.src with
        | some p => if m.contains p || (u.fp.drop 32).isEmpty then m else
          m.insert p (u.fp.zipIdx.foldl (fun h (x, j) => h.insertIfNew x j) ({} : Std.HashMap Nat Nat))
        | none => m) ({} : Std.HashMap Pos (Std.HashMap Nat Nat))
    let pos (u : GW) (l : Nat) : Nat := match u.src.bind big.get? with
      | some h => match h.get? l with | some j => j | none => u.fp.length
      | none => u.fp.idxOf l
    let parts := (fp.zip ws).map fun (l, w) => (bits l, w.v.part (bits l) (pos w l))
    if parts.all (·.2.isSome) || fill && parts.any (·.2.isSome) then
      .num (parts.foldr (fun (b, x) acc => x.getD (2 ^ b - 1) + 2 ^ b * acc) 0)
    else .leftover

/-- A thread of a grown execution: its state and records, and its next record, taken in part. For that record it holds
the values fixed for its items (`vals`, `choices`' `ask'`) and their sources (`srcs`), the instance it met (`inst`),
how many of its items are in memory (`held`), and the meeting it waits at (`at?`: the location and the offer its
proposals make there, its own first). A waiting thread holds the memory version at which its blocking read last failed
to answer (`blocked`) and when it began waiting (`since`). For an unrecognized loop it holds the states it passed since
memory's bytes last changed (`seen`, at the count `seenAt` of `GS.news`) and the writes made by then (`seenVer`, of
`GS.ver`). It also records whether no step is valid (`stuck`) and whether its records keep the replayed program's
(`track`). -/
structure GT (R : Type) where
  s : TState R
  recs : Array (StepOut Nat) := #[]
  /-- Each record's items' sources, byte by byte (`none`: the initial value), where a read took the latest writes. -/
  rfs : Array (Array (List (Option Pos))) := #[]
  /-- Each record's items' values read (`none`: the item reads nothing), and the state it stepped from. -/
  rvs : Array (Array (Option Val)) := #[]
  sts : Array (TState R) := #[]
  vals : Array (Option Val) := #[]
  srcs : Array (List (Option Pos)) := #[]
  inst : Option Offers := none
  held : Nat := 0
  at? : Option (Nat × Offer) := none
  blocked : Option Nat := none
  /-- While `blocked`, the record's items as last proposed on `vals` (`GS.attempt`): the proposal's inputs are unchanged
  until the thread steps, so they are not proposed again at each change of memory. -/
  its : Array Item := #[]
  since : Nat := 0
  seen : List (TState R) := []
  seenAt : Nat := 0
  seenVer : Nat := 0
  stuck : Bool := false
  /-- Positions of records of lines that failed, each with how the thread went on (`Cert.issueAt`). -/
  past : List (Nat × LaterPick R) := []
  /-- The thread's line fails on registers never written, and it takes the line's step on these numbers in them
  (`Fails.unset`). -/
  fill : Option (List (R × Nat)) := none
  track : Bool := true

instance : Inhabited (GT R) := ⟨{ s := {} }⟩

/-- How many of the thread's first `k` records sync at CTA barrier `id`: those waiting at the barrier's word for a
phase (`Step.barEvs`). Each is past a phase that completed, which `choices` uses for an arrival's first proposal. -/
def GT.syncs (env : Env R Nat) (gt : GT R) (k : Nat) (id : BarId) : Nat :=
  ((gt.recs.toList.take k).filter fun r => r.own.any fun es => es.any fun e => match e with
    | .acc ⟨[l], .read _ (.wait (.past _)) _⟩ => l == env.bar id
    | _ => false).length

/-- A grown execution: its threads, each location's latest write, every write so far, how many writes entered memory
(`ver`) and how many of them changed its bytes (`news`), whether a step left a value open (`Found.opened`), and
whether the growth ended here (`ended`, a prefix stopped at a failure or past one, `Prog.Undefined`). -/
structure GS (R : Type) where
  th : Array (GT R)
  mem : Std.HashMap Nat GW := {}
  ws : Array GW := #[]
  ver : Nat := 0
  news : Nat := 0
  opened : Bool := false
  /-- Values past a failure tried only in part (`Found.pastOpen`). -/
  pastOpen : Bool := false
  ended : Bool := false
  /-- A thread was held at a poll that writes back what it read (`GS.next`, `Found.polled`). `held`: the growth ended
  there with nothing else to move, so it is no program. -/
  polled : Bool := false
  held : Bool := false
  /-- A meeting formed without all its lanes, passing a deadlock: the program is for the stall search alone, unless it
  is `ended` and its meetings read their instances (`Launch.met`). -/
  stall : Bool := false
  /-- The threads waiting at a joint stop, before any read there is forced. -/
  parked : List Nat := []
  /-- The speculated reads it was grown from (thread, record, item, value), which the replays of its realizations that
  only explore keep (`grow`). -/
  spec : List (Nat × Nat × Nat × Val) := []
  /-- Each location's writes in the order they entered memory, the `fence.sc`s in order, and whether every value read
  came from memory, not from a replayed realization, so that these and the reads' sources realize the program. -/
  co : Std.HashMap Nat (Array Pos) := {}
  scs : Array Pos := #[]
  known : Bool := true

instance : Inhabited (GS R) := ⟨{ th := #[] }⟩

/-- A program to replay: its runs and the values its realization reads, by thread, record and item. -/
structure Replay (R : Type) where
  threads : Array (GT R)
  val : Nat → Nat → Nat → Option Val
  /-- The speculated reads' values (thread, record, item, value), kept by the programs grown from them (`GS.spec`). -/
  spec : List (Nat × Nat × Nat × Val) := []

/-- Replay `rp` with the speculated values `σ` (thread, record, item, value) read where they speculate; the programs
it grows keep them (`GS.spec`). -/
def Replay.keeping (rp : Replay R) (σ : List (Nat × Nat × Nat × Val)) : Replay R :=
  { rp with spec := σ, val := fun t i j =>
      ((σ.find? fun (t', i', j', _) => t' == t && i' == i && j' == j).map (·.2.2.2)) <|> rp.val t i j }

/-- What a thread's attempt to step did. -/
inductive Att (R : Type)
  | steps (alts : List (GS R))
  | waits (g : GS R)
  | gap (why : String)

section Grow

variable (La : Launch R) (dom : List Nat)

def GS.look (g : GS R) (fp : List Nat) (fill : Bool := false) : Val :=
  GW.assemble La.bits fp (fp.map fun l => (g.mem.get? l).getD ⟨none, [l], La.init l⟩) fill

def GS.srcsOf (g : GS R) (fp : List Nat) : List (Option Pos) := fp.map fun l => (g.mem.get? l).bind (·.src)

/-- Commit items `j ∈ [a, b)` of `its`, record `i` of thread `t`: each write enters memory and coherence, its value
computed from the values read `vals` (a copy's source is its position among its unit's items, `StepOut.items`), and a
`fence.sc` enters the Fence-SC order. -/
def GS.commit (g : GS R) (t i : Nat) (its : Array Item) (a b : Nat) (vals : Array (Option Val)) : GS R :=
  (List.range (b - a)).foldl (fun g k =>
    let j := a + k
    match its[j]? with
    | some (.inl (_, .fence (.thread .sc _))) => { g with scs := g.scs.push (t, i, j) }
    | some it =>
      let unit := its.findIdx fun x => match x, it with | .inr (u, _), .inr (u', _) => u == u' | _, _ => false
      match Item.wv ((vals[j]?).join.getD (.num 0)) (fun s => (vals[unit + s]?).join.getD (.num 0)) it with
      | some w =>
        let fp := Item.fp it
        -- whether the write leaves memory's bytes as they were (`news`): a number, each slice the latest write's there
        let big := fp.foldl (fun m l => match (g.mem.get? l).bind fun x => x.src.map (·, x.fp) with
          | some (p, ufp) => if m.contains p || (ufp.drop 32).isEmpty then m else
            m.insert p (ufp.zipIdx.foldl (fun h (y, idx) => h.insertIfNew y idx) ({} : Std.HashMap Nat Nat))
          | none => m) ({} : Std.HashMap Pos (Std.HashMap Nat Nat))
        let same := fp.zipIdx.all fun (l, k) =>
          let bw := La.bits l
          (w.part bw k).isSome && ((g.mem.get? l).map fun x =>
            let pos := match x.src.bind big.get? with
              | some h => match h.get? l with | some j => j | none => x.fp.length
              | none => x.fp.idxOf l
            x.v.part bw pos == w.part bw k).getD false
        { g with mem := fp.foldl (fun m l => m.insert l ⟨some (t, i, j), fp, w⟩) g.mem, ver := g.ver + 1,
                 news := if same then g.news else g.news + 1,
                 ws := g.ws.push ⟨some (t, i, j), fp, w⟩,
                 co := fp.foldl (fun c l => c.insert l (((c.get? l).getD #[]).push (t, i, j))) g.co }
      | none => g
    | none => g) g

def GS.exited (g : GS R) (t : Nat) : Bool := match La.envs[t]?, g.th[t]? with
  | some env, some gt => (env.code[gt.s.pc]?).isNone
  | _, _ => true

/-- The `launch_dependents` of thread `t`'s CTA so far, each first or repeated (`Exec.Triggers`). -/
def GS.calls (g : GS R) (t : Nat) : List Bool := (g.th.toList.zip La.ctas).flatMap fun (gt, c) =>
  if c != La.ctas.getD t 0 then [] else gt.recs.toList.flatMap fun r => r.own.flatten.filterMap fun
    | .launchDependents b => some b
    | _ => none

/-- `Exec.LetsGo`. -/
def GS.letsGo (g : GS R) (t : Nat) : Bool := (g.calls La t).contains true || g.exited La t && (g.calls La t).isEmpty

/-- Thread `t`'s item `it` waits for a launch with a thread not yet exited (`Exec.GridsEnded`; an absent cluster's
threads count as exited, and a complete program cancels it), or starts before one that has not let it. -/
def GS.launchHeld (g : GS R) (t : Nat) (it : Item) : Bool := (it.launches La.host).any fun f =>
  (List.range La.envs.length).any fun t' => (f (La.launchTh t)).contains (La.launchTh t') && !g.exited La t' ||
    (it matches .inl (_, .asyncWait .start)) && (La.host.inFlight (La.launchTh t)).contains (La.launchTh t') && !g.letsGo La t'

/-- A hang found at the events done `D` of program `P` of runs `runs`, with waiting events `waits` and realization `W`
of the events done (`Prog.sub`), handed to the check with each thread's steps (`Found.Claim.hang`). Each waiting event
is tried on the values of `Prog.lastVals`. -/
def Found.hangRun (La : Launch R) (runs : List (List (StepOut Nat))) (finals : List (List Nat × Nat)) (P : Check.Prog)
    (D : List Bool) (waits : List (Nat × Nat)) (W : Wit) (steps : List (List (LaterPick R))) :
    List Found.Claim × Found.Run R :=
  let nm := Launch.names runs P.locs
  let ev := P.rng.filter (D.getD · true)
  let Q := P.sub D
  let nameOf := fun e => nm.getD e (.init 0)
  ([.hang (ev.map nameOf) (((waits.filter (P.G.blocks ·.2)).map (·.2)).flatMap fun b => (P.lastVals Q W b).map (nameOf b, ·)) ((waits.filter (·.2 == P.n)).map (·.1))],
    Found.Run.of La runs finals Q ev W steps)


end Grow

section Grow

variable (La : Launch R) (dom : List Nat)

/-- Some launch waits for thread `t`'s to end (`Exec.WaitsFor`), so `t`'s exit alone lets another thread go on
(`Exec.GridsEnded`), past a failure too. -/
private def Launch.awaited (La : Launch R) (t : Nat) : Bool := (List.range La.envs.length).any fun u =>
  (La.host.prereqs (La.launchTh u) ++ La.host.inFlight (La.launchTh u)).contains (La.launchTh t)

/-- A record can supply another by writing a byte, offering to a meeting or letting a launch start.
See `Prog.Stuck.cut` in `Proofs/Kit/FaultReach.lean`. -/
private def StepOut.supplies (r : StepOut Nat) : Bool :=
  r.items.any fun it => Item.writes it || (it matches .inl (_, .meet ..) | .inl (_, .launchDependents _))

/-- Avoid branching if the thread is done, or if its only remaining step reads and supplies nothing. The search already
keeps the stopped prefix. -/
private def lastSilent (env : Env R Nat) (s : TState R) : Bool := (env.code[s.pc]?).isNone ||
  (Cert.stepAt env s idle).any fun (r, u) => !r.fails && !r.supplies && !r.items.any Item.reads && (env.code[u.pc]?).isNone

/-- The ways a thread goes on past the line that fails at `s` by the steps `ps` that say so, or, with none, because no
pick gives it one: with 0, 1, `dom`'s values and the register's own in each register the line writes that a line from
there may read, the registers together (`cycle`). The flag says that some register was read. -/
private def ways (env : Env R Nat) (dom : List Nat) (s : TState R) (ps : List (Option Taken)) : List (LaterPick R) × Bool := Id.run do
  let some (_, i) := env.code[s.pc]? | return ([], false)
  let ds := i.dsts.eraseDups
  let mut out : List (LaterPick R) := []
  let mut opened := false
  let mut seen : List Nat := []
  for p in ps do
    let past : List (R × Option Nat) → LaterPick R := fun regs => match p with
      | none => .inr { regs }
      | some p => .inl (p.1, Cert.leaving i regs p.2)
    let some (_, u) := Cert.issueAt env s (past []) | continue
    if seen.contains u.pc then continue
    seen := u.pc :: seen
    let live := if u.pc < env.code.length then readsFrom env.code u.pc else []
    opened := opened || ds.any live.contains
    out := out ++ (cycle none (ds.map fun d => if live.contains d then
      (s.regs d :: (0 :: 1 :: dom).map some).eraseDups.filter Option.isSome else [some 0])).map fun vs => past (ds.zip vs)
  return (out, opened)

/-- The ways a thread goes on past the line that fails at its state and does nothing else (`Cert.fallen`).
* As `ways` has them, on each step proposed.
* Where registers were never written, by the line's step with a value tried in each: `dom`'s, the values of the thread's
  registers (an address it computed) and the indices of the branch table, again one in all of them, and a different one in each. The registers the line writes
  are then left without a number. A step that emits something is taken as any other (`GT.fill`, `GS.attempt`).

Neither is every value nor every combination, so the flag returned says values are left open (`Found.pastOpen`). A way
after which the thread can only end (`lastSilent`) is left out unless a launch waits for that end (`awaited`). -/
private def GT.failing (gt : GT R) (awaited : Bool) (env : Env R Nat) (dom : List Nat) : List (GT R) × Bool := Id.run do
  let some (g, i) := env.code[gt.s.pc]? | return ([], false)
  if !Cert.fallen env gt.s then return ([], false)
  let table := match i with | .brx _ ts => List.range ts.length | _ => []
  let mut out : List (GT R) := []
  let (crossings, o) := if i.holds then ([], false) else ways env dom gt.s
    (if Cert.stuckAt env gt.s then [none] else (propose env gt.s (fun _ => 0) (fun _ => none) none dom).1.map (some ·.1))
  let mut opened := o
  let mut crossings := crossings
  let unset := ((Guard.srcs g ++ i.srcs).filterMap Src.reg?).eraseDups.filter fun d => (gt.s.regs d).isNone
  if !unset.isEmpty then
    opened := true
    let tried := (0 :: 1 :: dom ++ (codeRegs env.code).filterMap gt.s.regs ++ table).eraseDups
    -- one number in all of them, then a different one in each
    let lists := cycle 0 (unset.map fun _ => tried) ++
      (if unset.length < 2 then [] else cycle 0 (unset.zipIdx.map fun (_, j) => tried.rotateLeft j))
    for ns in lists.map unset.zip do
      -- a step that emits nothing by each number it picks (a `brx.idx` past its table: each target)
      for (p, r, _) in (propose env (Cert.filled gt.s ns) (gt.syncs env gt.recs.size) (fun _ => none) none dom).1 do
        if r.items.isEmpty || Cert.bare r then crossings := crossings ++ [.inr { regs := i.dsts.map (·, none), fill := some (ns, p) }]
        else
          out := out ++ [{ gt with fill := some ns }]
          break
  for c in crossings do
    let some (r, u) := Cert.issueAt env gt.s c | continue
    if !awaited && lastSilent env u then continue
    if out.any (fun h : GT R => h.fill.isNone && TState.same (codeRegs env.code) u h.s) then continue
    out := out ++ [{ s := u, recs := gt.recs.push r, rfs := gt.rfs.push (r.items.toArray.map fun _ => []),
                     rvs := gt.rvs.push (r.items.toArray.map fun _ => none), sts := gt.sts.push gt.s, seen := gt.s :: gt.seen,
                     seenAt := gt.seenAt, seenVer := gt.seenVer, past := (gt.recs.size, c) :: gt.past, track := gt.track }]
  return (out, opened)

/-- A growth with a failure already crossed can witness only `Prog.Undefined`. -/
def GS.past (g : GS R) : Bool := g.th.any (!·.past.isEmpty)

/-- A growth with a thread stuck, or past a failure, is no complete run of the threads, whatever the others do next. -/
def GS.failed (g : GS R) : Bool := g.past || g.th.any (·.stuck)

/-- The locations record `r` reads. -/
def StepOut.readLocs (r : StepOut Nat) : Std.HashSet Nat :=
  (r.items.filter Item.reads).foldl (fun s it => (Item.fp it).foldl (·.insert ·) s) {}

/-- How many records read each location (`StepOut.readLocs`), the most over programs `gs`. -/
def readers (gs : List (GS R)) : Std.HashMap Nat Nat :=
  gs.foldl (fun m g => (g.th.toList.foldl (fun c gt => gt.recs.foldl (fun c r =>
    r.readLocs.fold (fun c l => c.insert l (c.getD l 0 + 1)) c) c)
    ({} : Std.HashMap Nat Nat)).fold (fun m l n => m.insert l (max n (m.getD l 0))) m) {}

/-- A line that failed on open values, or a record past a failure, can supply a record by a write that another thread or
an asynchronous unit reads, or an offer at a meeting another thread is at. Its own thread's other reads come before it
or after the failure (`Exec.ScPerLoc`). Without either, the values past it bear on
nothing (`Found.pastOpen`), and unless it ends a thread a launch waits for (`GS.endsPast`), the growth stopping at the
failure already tried its prefix. -/
private def GS.supplies (g : GS R) : Bool :=
  let reads := g.th.toList.map fun gt => gt.recs.toList.foldl (fun (own, unit) r => r.items.foldl (fun (own, unit) it =>
    if !Item.reads it then (own, unit) else match it with
      | .inl _ => ((Item.fp it).foldl (·.insert ·) own, unit)
      | .inr _ => (own, (Item.fp it).foldl (·.insert ·) unit)) (own, unit)) (({} : Std.HashSet Nat), ({} : Std.HashSet Nat))
  let meets := fun (rs : List (StepOut Nat)) => rs.flatMap fun r => r.own.flatten.filterMap fun | .meet l .. => some l | _ => none
  let met := g.th.toList.map fun gt => meets gt.recs.toList
  -- the record of a line whose own step fails holds no value tried
  g.th.toList.zipIdx.any fun (gt, t) => gt.past.getLast?.any fun (q, c) =>
    let rs := gt.recs.toList.drop (if c.isLeft then q + 1 else q)
    rs.any (fun r => r.items.any fun it => Item.writes it && (Item.fp it).any fun l =>
        reads.zipIdx.any fun ((own, unit), u) => unit.contains l || u != t && own.contains l) ||
      (meets rs).any fun l => met.zipIdx.any fun (ls, u) => u != t && ls.contains l

/-- Whether the numbers a line that failed left open (record `q`'s) decide a guard or a branch table later on the path the
thread took, before a line that writes or meets. They are followed through registers and the bytes the thread stores and
loads back. A computation that gives one result on a few unlike numbers in the open registers is not open. -/
private def GT.decides (env : Env R Nat) (gt : GT R) (q : Nat) (c : LaterPick R) : Bool := Id.run do
  let mut rs : List R := []
  let mut ls : List Nat := []
  for k in [q:gt.recs.size + 1] do
    let s := (gt.sts[k]?).getD gt.s
    let some (g, i) := env.code[s.pc]? | return false
    let r := (gt.recs[k]?).getD ⟨[], []⟩
    let wrote := (r.items.filter Item.writes).flatMap Item.fp
    let live := fun (a : Src R) => a.reg?.any rs.contains
    if k = q then
      rs := i.dsts
      ls := if c.isLeft then [] else wrote
    else
      if ((Guard.srcs g).any live || i matches .brx .. && i.srcs.any live) &&
          (linesFrom env.code s.pc).any (fun (_, i) => i.mask.isSome || !(i matches .ld .. | .ldNc .. | .alu .. | .approx .. | .unpack ..
            | .bra _ | .brx .. | .fence _ | .spin .. | .waitLoop .. | .test .. | .mapa .. | .exit | .trap)) then return true
      let held := i.srcs.any live
      let now := match i with
        -- one number in all the open registers, and a different one in each
        | .alu o _ xs => held && (([0, 1, 2 ^ 31, 2 ^ 32 - 1] ++ xs.map (s.num env)).flatMap fun n => [0, 1].map fun d =>
            o.apply (xs.map fun x => if live x then n + d * (x.reg?.elim 0 rs.idxOf) else s.num env x)).eraseDups.length != 1
        | _ => held || (r.items.filter Item.reads).any fun it => (Item.fp it).any ls.contains
      rs := (if now then i.dsts else []) ++ rs.filter (!i.dsts.contains ·)
      if held then ls := ls ++ wrote
  return false

/-- Another number past a failure may supply where the one tried does not (`GT.decides`). -/
private def GS.maySupply (g : GS R) : Bool := g.th.toList.zipIdx.any fun (gt, t) =>
  (La.envs[t]?).any fun env => gt.past.any fun (q, c) => gt.decides env q c

/-- A thread stopped at a line that failed after it had read something (`GS.attempt`): no other growth stops there. The
growth that ends there at once may lack a write the thread read (a replay's), so the one where the others go on counts too. -/
private def GS.halted (g : GS R) : Bool := g.th.any fun gt => gt.stuck && gt.past.any (·.1 + 1 == gt.recs.size)

/-- A thread of the growth may wait for good: it is no stopped prefix, and each line that failed has a step of its own that
says so, as runs ask, with a wait in its record or an earlier one, since a failure is not done (`Prog.Hangs`). -/
private def GS.mayHang (g : GS R) : Bool := !g.ended && g.th.all fun gt => gt.past.all fun (q, c) =>
  c.isLeft && (gt.recs.toList.take (q + 1)).any fun r => r.items.any fun it => (Item.wait? it).isSome

/-- A thread some launch waits for has exited past a failure. -/
private def GS.endsPast (g : GS R) : Bool :=
  g.th.toList.zipIdx.any fun (gt, t) => !gt.past.isEmpty && g.exited La t && La.awaited t

/-- Thread `t`'s attempt to step. With `force`, a waiting read whose latest value does not answer is forced: its value
is left to the step's proposals, and only where none gives a step does it take its latest value. -/
def GS.attempt (rp : Option (Replay R)) (g : GS R) (t : Nat) (force : Bool) : Att R := Id.run do
  let some env := La.envs[t]? | return .gap "no thread"
  let some gt := g.th[t]? | return .gap "no thread"
  let dom' := if dom.isEmpty then [0] else dom
  -- the first thread with no valid step: one copy ends there (`ended`: its prefix, with the records begun completed,
  -- is judged, `Prog.Undefined`; a later stuck thread's prefix can show it too). That copy is grown first, so a bound
  -- or gap the other copy meets as it goes on loses no undefined prefix
  let g₁ := { g with th := g.th.set! t { gt with stuck := true } }
  -- a line that fails is taken on numbers in its registers never written (`GT.fill`)
  let from' := gt.fill.elim gt.s (Cert.filled gt.s)
  let noStep := fun opened =>
    if gt.fill.isSome then Att.steps [] else
    -- a thread whose step the search did not find stops too, for what the others do; no claim rests on where it stops
    -- (`stuckAt`)
    let g₁ := { g₁ with opened := g.opened || unexplored env gt.s opened }
    let stopped := if g.th.any (·.stuck) then [g₁] else [{ g₁ with ended := true }, g₁]
    let (more, o) := if g.ended then ([], false) else gt.failing (La.awaited t) env dom'
    -- a growth past a meeting formed without its lanes is for the stall search alone (`GS.stall`): its values open
    -- no verdict
    Att.steps (stopped ++ more.map fun u => { g with th := g.th.set! t u, pastOpen := g.pastOpen || o && !g.stall })
  let syncs := gt.syncs env gt.recs.size
  let propsOn := fun (vals : Array (Option Val)) =>
    propose env from' syncs (fun j => (vals[j]?).join) gt.inst dom' La.leftoverWords (waits := La.waits)
  -- a thread blocked at a read takes the items it was last proposed (`GT.its`)
  let (props, opened) := if gt.blocked.isSome && !gt.its.isEmpty then ([], false) else
    let (ps, opened) := propsOn gt.vals
    (ps.map (·.2), opened)
  let its ← if gt.blocked.isSome && !gt.its.isEmpty then pure gt.its else
    -- a line that fails and does nothing else has no record of its own
    match props.head? with
    | none => return noStep opened
    | some (r0, _) => if gt.fill.isNone && Cert.bare r0 then return noStep opened else pure r0.items.toArray
  -- a meeting not yet formed: wait at it, with the offer made there, which no pick changes
  if gt.inst.isNone then
    if let some at' := props.head?.bind fun (r, _) =>
        r.items.findSome? fun (x : Item) => match x with | .inl (_, .meet m o _) => some (m, o) | _ => none then
      return .waits { g with th := g.th.set! t { gt with at? := some at' } }
  -- the replayed program's values for this record, where the thread keeps the program's footprints
  let i := gt.recs.size
  let hint : Nat → Option Val := match rp with
    | some rp =>
      if gt.track && (((rp.threads[t]?).bind (·.recs[i]?)).map fun r => r.items.map Item.fp) == some (its.toList.map Item.fp)
      then rp.val t i else fun _ => none
    | none => fun _ => none
  let mut vals := gt.vals ++ Array.replicate (its.size - gt.vals.size) none
  let mut srcs := gt.srcs ++ Array.replicate (its.size - gt.srcs.size) []
  let mut known := g.known
  -- memory with the record's earlier items. The record is recomputed on the values fixed so far before a blocking
  -- item is tested or a write made: its condition may read them (a CTA barrier's wait is for the phase its arrival
  -- read), and so may its footprint (a grant's cells are at the base the allocator's value read gives)
  let mut h := g
  let mut its := its
  let mut dirty := false
  let mut forced : Option (Nat × Val) := none
  let mut start := gt.held
  let mut again := true
  while again do
    again := false
    for j in [start:its.size] do
      if dirty && ((Item.wait? its[j]!).isSome || Item.writes its[j]!) then
        if let some (_, r, _) := (propsOn vals).1.head? then
          its := r.items.toArray
        dirty := false
      let it := its[j]!
      if !force && g.launchHeld La t it then
        let since := if gt.blocked.isSome then gt.since else h.ver
        return .waits { h with th := h.th.set! t { gt with vals, srcs, held := j, blocked := some h.ver, since, its } }
      if Item.reads it && (vals[j]!).isNone then
        let v := (hint j).getD (h.look La (Item.fp it) (it matches .inr _))
        if (hint j).isSome then known := false else srcs := srcs.set! j (h.srcsOf (Item.fp it))
        dirty := true
        match Item.wait? it with
        | some a =>
          if (hint j).isNone && !(a.withVal v).answers then
            if force then
              -- forced: the value is left to `choices` (one that answers), so the program holds the wait
              forced := some (j, v)
              known := false
              srcs := srcs.set! j []
              break
            let since := if gt.blocked.isSome then gt.since else h.ver
            let gt' := { gt with vals := vals, srcs := srcs, held := j, blocked := some h.ver, since := since, its := its }
            return .waits { h with th := h.th.set! t gt', known := known }
          -- a grant's base is chosen on the value read
          if a.writes then
            if let some (_, r, _) := (propsOn (vals.set! j (some v))).1.head? then
              its := r.items.toArray
            dirty := false
        | none => pure ()
        vals := vals.set! j (some v)
      h := GS.commit La h t i its j (j + 1) vals
    -- a read can lengthen its record, whose later items its value places (a tile copy's map, `Instr.cpBulk`): the
    -- record recomputed on the values read goes on from the first item whose footprint differs, no later one having
    -- written (a second destination's read of the map comes after the first's unit)
    if dirty && forced.isNone then
      if let some (_, r, _) := (propsOn vals).1.head? then
        let keep := ((its.toList.zip r.items).takeWhile fun (a, b) => Item.fp a == Item.fp b).length
        if its.size < r.items.length && (its.toList.drop keep).all (!Item.writes ·) then
          start := keep
          its := r.items.toArray
          vals := vals.take keep ++ Array.replicate (its.size - keep) none
          srcs := srcs.take keep ++ Array.replicate (its.size - keep) []
          again := true
  let (cs, o) := propsOn vals
  -- a forced wait no value of `dom` answers takes its latest value
  let (cs, o, vals₁) := match forced with
    | some (j, v) =>
      if cs.isEmpty then
        let vals' := vals.set! j (some v)
        let (cs', o') := propsOn vals'
        (cs', o', vals')
      else (cs, o, vals)
    | none => (cs, o, vals)
  if cs.isEmpty then return noStep o
  -- `Prog.Scheduled` excludes two records cancelling one cluster in every extension of this prefix.
  let response := fun (r : StepOut Nat) => (r.own.head?.getD []).findSome? fun
    | .issue (.tryCancel x) => some x
    | _ => none
  let cs := if cs.any (fun (_, r, _) => (response r).isSome) then
      let taken := (La.cancels (g.th.toList.map (·.recs.toList))).map (·.2.2)
      let cs := cs.filter fun (_, r, _) => (response r).all fun x =>
        La.responds t x && (La.answer x).join.all (!taken.contains ·)
      -- A bound can still stop the search before the failure alternatives.
      let (success, fail) := cs.partition fun (_, r, _) => ((response r).bind fun x => (La.answer x).join).isSome
      success ++ fail
    else cs
  -- one call of a CTA is the first, whichever: a call after it is repeated, and one that no other thread of the CTA
  -- can come before is first
  let cs := if !cs.any (fun (_, r, _) => r.own.any (·.any (· matches .launchDependents _))) then cs else
    let first := (g.calls La t).contains true
    let other := (List.range La.envs.length).any fun u => u != t && La.ctas.getD u 0 == La.ctas.getD t 0 && !g.exited La u &&
      (La.envs[u]?).any (·.code.any (·.2 matches .launchDependents))
    cs.filter fun (_, r, _) => r.own.all (·.all fun | .launchDependents b => if first then !b else b || other | _ => true)
  -- the value a record's own access read at item `j` (a forced wait's, `choices`')
  let valsOf : StepOut Nat → Array (Option Val) := fun r => match forced with
    | some (j, _) => if (vals₁[j]?).join.isSome then vals₁ else
        vals₁.set! j ((r.items[j]?).bind fun (it : Item) => match it with | .inl (_, .acc ⟨_, a⟩) => a.rv? | _ => none)
    | none => vals₁
  -- a replay takes the replayed program's own record where a choice gives it (an open value no read fixes)
  let cs := match rp, gt.track with
    | some rp, true => match (rp.threads[t]?).bind (·.recs[i]?) with
      | some r₀ => let m := cs.filter fun (x : Taken × StepOut Nat × TState R) => x.2.1.erase == r₀.erase || (x.2.1.fail).erase == r₀.erase; if m.isEmpty then cs else m
      | none => cs
    | _, _ => cs
  -- what a step leads to: the state after it; where its line fails, by its own word or on numbers in registers never
  -- written (`GT.fill`), each way the thread goes on, and the same record with the thread stopped after it
  let ends := fun ((p, r, s') : Taken × StepOut Nat × TState R) =>
    let cross := fun (c : LaterPick R) => (Cert.issueAt env gt.s c).map fun (r', u) => (r, r', u, (i, c) :: gt.past, false)
    match gt.fill with
    | some ns => (cross (.inr { regs := (((env.code[gt.s.pc]?).map (·.2.dsts)).getD []).map (·, none), fill := some (ns, p) })).toList
    | none => if !r.fails then [(r, r, s', gt.past, false)] else
      let ws := (ways env dom' gt.s [some p]).1.filterMap cross
      (ws.take 1).map (fun (r, r', u, past, _) => (r, r', u, past, true)) ++ ws
  let pastOpen := g.pastOpen || !g.stall && cs.any fun (p, r, _) => gt.fill.isNone && r.fails && (ways env dom' gt.s [some p]).2
  return .steps ((cs.flatMap ends).flatMap fun (r₀, r, s', past, stops) =>
    let vs := valsOf r₀
    let vs := vs ++ Array.replicate (r.items.length - vs.size) none
    let its' := r.items.toArray
    -- a read that the record taken places elsewhere than the proposal its value was read on (an allocation's base,
    -- `choices`) takes its sources where it reads, in memory as its record's earlier items leave it
    let srcs := srcs.mapIdx fun j ss => match its[j]?, its'[j]? with
      | some x, some y => if ss.isEmpty || Item.fp x == Item.fp y then ss
        else (GS.commit La g t i its' gt.held j vs).srcsOf (Item.fp y)
      | _, _ => ss
    let g' := GS.commit La g t i its' gt.held its'.size vs
    let tr := gt.track && match rp with
      | some rp => ((rp.threads[t]?).bind (·.recs[i]?)).map (·.items.map Item.fp) == some (r.items.map Item.fp)
      | none => true
    let (seen, at', av) := if g'.news == gt.seenAt then (gt.s :: gt.seen, gt.seenAt, gt.seenVer) else ([], g'.news, g'.ver)
    let gt' : GT R := { s := s', recs := gt.recs.push r, rfs := gt.rfs.push srcs, rvs := gt.rvs.push vs, sts := gt.sts.push gt.s,
                        seen, seenAt := at', seenVer := av, stuck := stops, past, track := tr }
    let g' := { g' with th := g'.th.set! t gt', opened := g.opened || o, pastOpen, known }
    if stops && !g.th.any (·.stuck) then [{ g' with ended := true }, g'] else [g'])

/-- The lane of each thread. -/
def laneOf (t : Nat) : Nat := ((La.envs[t]?).map (·.lane.val)).getD 0

/-- The meeting at `m` of the threads of `w` waiting there: its instance is their offers. -/
def GS.fire (g : GS R) (w : List Nat) (m : Nat) : GS R :=
  let here := w.filter fun u => ((g.th[u]?).bind (·.at?)).map (·.1) == some m
  let offers := here.foldl (fun a u => a.set! (laneOf La u) (((g.th[u]?).bind (·.at?)).map (·.2))) (Array.replicate 32 none)
  let ins : Offers := fun q => offers.getD q.val none
  { g with th := here.foldl (fun th u => th.modify u fun gu => { gu with at? := none, inst := some ins }) g.th }

/-- Thread `t`'s meeting is complete: every thread of its warp (`w`) that its line's membermask names waits at it, has
exited or is stuck. -/
def GS.ready (g : GS R) (w : List Nat) (t : Nat) : Option Nat :=
  match (g.th[t]?).bind (·.at?) with
  | some (m, _) =>
    let mask := ((La.envs[t]?).bind fun env => (g.th[t]?).bind fun gt => ((env.code[gt.s.pc]?).bind (·.2.mask)).bind (gt.s.val env)).getD full
    if w.all fun u => !mask.testBit (laneOf La u) || g.exited La u ||
        ((g.th[u]?).map fun gu => gu.stuck || gu.at?.map (·.1) == some m).getD true then some m else none
  | none => none

/-- One move of the scheduler, or `none` once every thread has exited or is stuck. The lowest thread that can step
does. When none can, a complete meeting forms; else the waiting read that began first is forced (`GS.attempt`); else,
at a deadlock (lanes wait at meetings that never complete), a meeting forms with the lanes present, so that the lanes'
later events, which the stall search reads (`Exec.HangAt`'s waits), enter the program. Once a thread has failed
(`GS.failed`), a copy also ends at each of these, and where a loop comes back (below): the others may wait there for what
the failed thread would have done, and `Prog.Undefined` lets them stop before they do. In a stopped prefix (`ended`) only
a thread inside a record steps, and it is never forced.

A thread back at a state it passed, with no write since that changed memory's bytes (`news`), waits for one that does.
With no write at all in between, this holds a poll by loads; where nothing else can move and such a poll is held, the
growth stops with a gap. Where writes did pass (a poll that writes back what it read, such as `atom.add …, 0`), the
growth is marked (`polled`), and the cut rests on that mark alone. The rounds not taken, more of them between two
changes of memory, add writes later in program order than the kept round's, which a realization may let a read take
or a race reach where the kept round's writes do not; so the verdict says it did not try them (`Found.polled`). Where
only such polls are held and nothing else can move (a replayed round wrote back an older value as the latest), the
growth ends as no program (`held`), under the same mark. -/
def GS.next (rp : Option (Replay R)) (fuel : Nat) (warps : Array (List Nat)) (g : GS R) : Option (Att R) := Id.run do
  let n := La.envs.length
  -- a stuck thread's prefix: a thread inside a record, not stuck, completes it where memory answers its wait, and
  -- one whose warp meeting has formed takes its record, with the offer the other lanes' records name (`Prog.Met`).
  -- None begins another
  if g.ended then
    for t in [0:n] do
      let gt := g.th[t]!
      if gt.stuck || gt.blocked.isNone && gt.inst.isNone || gt.blocked == some g.ver then continue
      return some (g.attempt La dom rp t false)
    return none
  if g.held || !g.parked.isEmpty then return none
  let rs := fun (t : Nat) => ((La.envs[t]?).map (codeRegs ·.code)).getD []
  let live := fun (t : Nat) (gt : GT R) => !g.exited La t && !gt.stuck && gt.at?.isNone
  let spins := fun (t : Nat) (gt : GT R) => gt.seenAt == g.news && gt.seen.any (TState.same (rs t) · gt.s)
  let pol := (List.range n).any fun t => let gt := g.th[t]!; gt.seenVer != g.ver && live t gt && spins t gt
  let g := if pol then { g with polled := true } else g
  for t in [0:n] do
    let gt := g.th[t]!
    let ready := (gt.its[gt.held]?).any fun it => (Item.launches La.host it).isSome && !g.launchHeld La t it
    if !live t gt || gt.blocked == some g.ver && !ready || spins t gt then continue
    if gt.recs.size ≥ fuel then return some (.gap "run bound")
    match g.attempt La dom rp t false with
    | .waits g' => return some ((g'.ready La (warps.getD t []) t).elim (.waits g') fun m => .steps [g'.fire La (warps.getD t []) m])
    | a => return some a
  for t in [0:n] do
    if let some m := g.ready La (warps.getD t []) t then return some (.steps [g.fire La (warps.getD t []) m])
  let ends := if g.failed then [{ g with ended := true }] else []
  -- the waiting reads, in the order they began waiting
  let ws := (List.range n).filter fun t => let gt := g.th[t]!; live t gt && gt.blocked.isSome
  let first := fun (l : List Nat) => l.foldl (fun b t => match b with
    | some u => if (g.th[t]!).since < (g.th[u]!).since then some t else some u
    | none => some t) none
  -- a meeting that never completes, formed with the lanes present: a program for the stall search alone
  let stalled := ((List.range n).findSome? fun t => (g.th[t]!).at?.map fun (m, _) =>
    { g.fire La (warps.getD t []) m with stall := true }).toList
  if let some t := first ws then
    -- A stop at a grant is judged before the grant is forced: a stall search over all cuts takes long to reach it.
    let atGrant := ws.any fun u =>
      let gt := g.th[u]!
      (gt.its[gt.held]?.bind Item.wait?).any (· matches .rmw _ (.alloc ..) _ _)
    let stops := if g.known && rp.isNone && atGrant &&
        (List.range n).all (fun u => ws.contains u || g.exited La u) then [{ g with parked := ws }] else []
    -- the forced read, and as well the waiting meeting formed: a forced value may bring a lane to that meeting from
    -- another line, where it faults, while the lanes present wait there for good (`Exec.HangAt`)
    match g.attempt La dom rp t true with
    | .waits g' =>
      return some (.steps (ends ++ (g'.ready La (warps.getD t []) t).elim g' (g'.fire La (warps.getD t []) ·) :: stalled))
    | .steps gs => return some (.steps (ends ++ stops ++ gs ++ stalled))
    | a => return some a
  let held := fun (t : Nat) => let gt := g.th[t]!; live t gt && spins t gt
  -- after a failure, a state passed again with memory unchanged repeats what follows it: the growth ends (`ended`)
  if g.failed && (List.range n).any held then return some (.steps ends)
  if (List.range n).any held then
    if (List.range n).all fun t => !held t || (g.th[t]!).seenVer != g.ver then return some (.steps [{ g with held := true }])
    return some (.gap "an unrecognized loop comes back to a state with nothing new in memory")
  if stalled.isEmpty then return none
  return some (.steps (ends ++ stalled))

/-- The initial growth: each thread at its start, memory initial. -/
def GS.init : GS R := { th := (La.envs.map fun env => ({ s := env.start } : GT R)).toArray }

/-- A growth run on until it ends (`.inl`, a program) or branches over a choice no write fixes (`.inr`, the
alternatives), or why it stopped short. -/
def GS.run (rp : Option (Replay R)) (warps : Array (List Nat)) (fuel : Nat) (g : GS R) : Except String (GS R ⊕ List (GS R)) :=
  Id.run do
  let mut cur := g
  for _ in [0:3 * La.envs.length * (fuel + 2) + 100] do
    match cur.next La dom rp fuel warps with
    | none => return .ok (.inl cur)
    | some (.steps [g']) => cur := g'
    | some (.steps gs) => return .ok (.inr gs)
    | some (.waits g') => cur := g'
    | some (.gap w) => return .error w
  return .error "run bound"

/-- The executions grown from the initial state, depth first over the choices no write fixes (at most `maxLeaves`
branches taken, and as many past a failure), replaying `rp`'s values where given: the finished ones, why the growth
stopped short if it did, whether a step left a value open, and whether values past a failure are open
(`Found.pastOpen`), as where the branches past one run out (those can witness only `Prog.Undefined`), a growth for the
stall search alone aside (`GS.stall`). -/
def growAll (rp : Option (Replay R)) (warps : Array (List Nat)) (fuel maxLeaves : Nat) :
    List (GS R) × Option String × Bool × Bool := Id.run do
  let mut stack : List (GS R) := [{ GS.init La with spec := (rp.map (·.spec)).getD [] }]
  let mut leaves : List (GS R) := []
  let mut taken := (0, 0)
  let mut cut := false
  while true do
    let g :: rest := stack | break
    if (if g.past then taken.2 else taken.1) > maxLeaves then
      if !g.past then break
      cut := cut || !g.stall
      stack := rest
      continue
    stack := rest
    taken := if g.past then (taken.1, taken.2 + 1) else (taken.1 + 1, taken.2)
    match g.run La dom rp warps fuel with
    | .ok (.inl g') => leaves := leaves ++ [g']
    | .ok (.inr gs) => stack := gs ++ stack
    | .error w => return (leaves, some w, leaves.any (·.opened), cut)
  let opened := leaves.any (·.opened)
  let pastOpen := cut || leaves.any fun g => g.pastOpen && (g.supplies || g.maySupply La)
  if !stack.isEmpty then return (leaves, some "program bound", opened, pastOpen)
  return (leaves, none, opened, pastOpen)

/-- Thread `t`'s records `[i, k)` re-stepped from state `s`, record `q`'s items reading `val q`, each meeting on the
instance its record holds. Returns each end state in which every step gives back its record as `view` shows it (by
default `StepOut.erase`: the same events, writing the same values), with the steps taken (`propose`'s choices) and the
state after each. There are several where a value stands for many (leftover contents), and none where the records are
not given back. -/
def GS.restep (g : GS R) (t i k : Nat) (s : TState R) (val : Nat → Nat → Option Val)
    (view : StepOut Nat → StepOut Nat := StepOut.erase) (concrete : Bool := false) :
    List (TState R × Array (LaterPick R) × Array (TState R)) := Id.run do
  let some env := La.envs[t]? | return []
  let some gt := g.th[t]? | return []
  let dom' := if dom.isEmpty then [0] else dom
  let mut ss : List (TState R × Array (LaterPick R) × Array (TState R)) := [(s, #[], #[])]
  for q in [i:k] do
    let some r := gt.recs[q]? | return []
    let ins : Option Offers := r.items.findSome? fun (x : Item) => match x with | .inl (_, .meet _ _ i) => some i | _ => none
    let e := view r
    ss := ss.flatMap fun (s, ps, xs) =>
      if let some (_, c) := gt.past.find? (·.1 == q) then
        let again := fun s => (propose env s (gt.syncs env q) (val q) ins dom' La.leftoverWords concrete).1
        let cs : List (LaterPick R) := match c with
          | .inl was => (again s).map fun (p, _) => .inl (p.1, { p.2 with num := fun n => if n = 0 then p.2.num 0 else was.2.num n })
          | .inr { regs, fill := some (ns, _) } => (again (Cert.filled s ns)).map fun (p, _) => .inr { regs, fill := some (ns, p) }
          | c => [c]
        cs.filterMap fun c => (Cert.issueAt env s c).bind fun (r', u) =>
          if view r' == e then some (u, ps.push c, xs.push u) else none
      else (propose env s (gt.syncs env q) (val q) ins dom' La.leftoverWords concrete).1.filterMap fun (p, r', s') =>
        if view r' == e then some (s', ps.push (.inl p), xs.push s') else none
  return ss

/-- State `s` of thread `t` is where its grown run ended: both exited, or equal (`TState.same`). -/
def GS.endsAt (g : GS R) (t : Nat) (s : TState R) : Bool := match La.envs[t]?, g.th[t]? with
  | some env, some gt =>
    (env.code[s.pc]?).isNone && (env.code[gt.s.pc]?).isNone ||
      TState.same (codeRegs env.code) s gt.s
  | _, _ => true

/-- Update `u` with the values it writes erased: a data update's operands (`Upd`). -/
def Upd.hide : Upd → Upd
  | .atom o xs k => .atom o (xs.map fun _ => 0) k
  | .cas xs k stay => .cas (xs.map fun _ => 0) k stay
  | u => u

/-- Access `a` with the values it writes erased where no read looks (`seen` false at every location it writes): a
store's value, a data update's operands (`Upd.hide`). -/
def Access.hide {Q : Type} {p : Perf} (seen : Nat → Bool) (a : Access Nat Q p) : Access Nat Q p :=
  if a.fp.any fun l => seen (l % aliasBase) then a else match a.op with
  | .write s _ => ⟨a.fp, .write s 0⟩
  | .rmw s u b v => ⟨a.fp, .rmw s u.hide b v⟩
  | _ => a

/-- Record `r` with its values read erased (`StepOut.erase`), and the values it stores where no read of another record
looks (`Access.hide`; `rd`, `readers`). The record's own reads do not count, since they precede its writes. -/
def StepOut.hide (rd : Std.HashMap Nat Nat) (r : StepOut Nat) : StepOut Nat :=
  let own := r.readLocs
  let seen := fun l => rd.getD l 0 > (if own.contains l then 1 else 0)
  let e := r.erase
  ⟨e.own.map (·.map fun | .acc a => .acc (a.hide seen) | x => x), e.unit.map (·.map (·.hide seen))⟩

/-- What values read change in a thread's run (`GS.alters`): nothing; only the states between its records and values
written where no read looks (with the states after each record, on each path that ends where the run ended); or its
records or where it ends. -/
inductive Alt (R : Type) | same | states (xss : List (Array (TState R))) | path

/-- What thread `t`'s run becomes from the first read of `σ` on (`restep`), when each read `σ` names (record, item)
takes its value there and every other read the value it read. Values written where no read of another record looks
are not counted (`StepOut.hide`). `.same`: every state it passes is `TState.same`, so nothing it does later can
differ. `.states`: its records and where it ends (`endsAt`) are kept but not every state, so a value a later read
takes may combine with these to change them (two reads tested together, as `(a & b) != 0` does). `.path`: otherwise;
another program may grow. A value written where no read looks reaches no thread except through such a combination,
so no program is grown for it. -/
def GS.alters (g : GS R) (rd : Std.HashMap Nat Nat) (t : Nat) (σ : List (Nat × Nat × Val)) : Alt R := Id.run do
  let some env := La.envs[t]? | return .same
  let some gt := g.th[t]? | return .same
  let i := ((σ.map (·.1)).min?).getD gt.recs.size
  let val := fun q x => ((σ.find? fun (q', x', _) => q' == q && x' == x).map (·.2.2)) <|> ((gt.rvs[q]?).bind (·[x]?)).join
  let ends := (g.restep La dom t i gt.recs.size ((gt.sts[i]?).getD gt.s) val (StepOut.hide rd)).filter
    (g.endsAt La t ·.1)
  let rs := codeRegs env.code
  if ends.any fun (_, _, xs) => xs.toList.zipIdx.all fun (s, k) => TState.same rs s ((gt.sts[i + k + 1]?).getD gt.s) then
    return .same
  return if ends.isEmpty then .path else .states (ends.map (·.2.2))

/-- The number handed over for read `e` of realization `W` of program `P` where its value holds leftover bytes, a
slice of which returns any value (`Exec.Returns`). It is an outcome condition's number where one names the read and
agrees with the read's given slices (`Wit.meets`); else each slice is its source's (`Space.bits` wide,
`Real.assembleOf`), and a leftover slice is 0. -/
def Check.Wit.number (W : Wit) (P : Check.Prog) (out : List Out) (e : Nat) : Val :=
  let src := Wit.srcs P W e
  match out.findSome? fun | .rd i v => if i == e && Wit.meets P W src v then some v else none | _ => none with
  | some v => .num v
  | none =>
    let big := Real.fpBig P src
    .num (src.foldr (fun (l, w) acc => let b := (P.space l).bits
      ((Wit.wval W w).part b (Real.lookupPos P big w l)).getD 0 + 2 ^ b * acc) 0)

/-- A thread of code `env` at state `s` has not exited and `propose` finds no step for it on `dom`'s values, or only that
its line fails and does nothing else: stuck
(`Prog.Stuck`) as far as the proposals show. -/
def stuckAt (dom : List Nat) (env : Env R Nat) (s : TState R) : Bool :=
  let (ps, opened) := propose env s (fun _ => 0) (fun _ => none) none (if dom.isEmpty then [0] else dom)
  (env.code[s.pc]?).isSome && ps.all (fun (_, r, _) => Cert.bare r) && !unexplored env s opened

/-- Whether read `e` has free slices in realization `W` (`Wit.freeOf`): leftover contents, or a copy's slice taken
from them (`Real.assembleOf`). An operand's read (`isAccess`) is never open: it holds its unit's filled value. A
response word is chosen at the request, so all its readers keep that choice; `GS.openMasks` tracks where the other
choices matter. -/
def Check.Wit.openAt (W : Wit) (P : Check.Prog) (e : Nat) : Bool :=
  !P.isAccess e && Wit.freeOf P W (Wit.srcs P W e) (W.rval e)

/-- Whether realization `W` of the grown program `g` (numbered `abs`, as `P` numbers it) is an execution of its runs
(`Prog.Executes`). Its meetings must read the instances read off the runs (`Launch.met`), and each thread's records,
re-stepped from its start on `W`'s values, must give back its records (`restep`). A thread that ended stuck must end
stuck (`stuckAt`); any other must end exited, or anywhere in a stuck thread's prefix (`ended`), since
`Prog.Undefined` asks nothing of the other threads' states. A read `W` leaves open (`Wit.openAt`) takes the run's value
where that is leftover contents or a number agreeing with its given slices (`Wit.meets`). A read of leftover contents
takes `num`'s number first (`Wit.number`), then each program value (`propose`). The registers and path may differ
from the growth's. Returns, for each thread, the first such re-stepping's picks for the check (`Found.Run`) and its
states after each step for the open-bit scan (`GS.openMasks`). -/
def GS.runsOn (g : GS R) (P : Check.Prog) (abs : Nat → Nat → Nat → Nat) (W : Wit) (num : Nat → Val) :
    Option (List (List (LaterPick R) × Array (TState R))) :=
  if !La.met (g.th.toList.map (·.recs.toList)) then none else
  (List.range La.envs.length).mapM fun t => match La.envs[t]?, g.th[t]? with
    | some env, some gt =>
      let read := fun i j => ((gt.rvs[i]?).bind (·[j]?)).join.map fun p =>
        let e := abs t i j
        let ok := match p with | .num n => Wit.meets P W (Wit.srcs P W e) n | v => v == .leftover
        if W.openAt P e && ok then p else Wit.rval W e
      let lo := (List.range gt.recs.size).any fun i =>
        (List.range (((gt.rvs[i]?).map (·.size)).getD 0)).any fun j => read i j == some .leftover
      (if lo then [true, false] else [false]).findSome? fun pick =>
        let val := fun i j => (read i j).map fun v => if pick && v == .leftover then num (abs t i j) else v
        ((g.restep La dom t 0 gt.recs.size env.start val (concrete := true)).find? fun (s, _) =>
          if gt.stuck then gt.past.any (·.1 + 1 == gt.recs.size) || stuckAt dom env s else g.ended || (env.code[s.pc]?).isNone).map fun (_, picks, states) =>
            (picks.toList, states)
    | _, _ => some ([], #[])

/-- What realization `W` of the events done `D` of program `P` (numbered as `Prog.sub D` numbers them; `[]`: all of
it) reads at event `e`: `none` where `e` is not done. A realization of the whole program gives leftover contents
where it leaves the value open (`Wit.openAt`), so a replay tries each value there. -/
def Check.Wit.doneVal (W : Wit) (P : Check.Prog) (D : List Bool) (e : Nat) : Option Val :=
  if D.isEmpty then some (if W.openAt P e then .leftover else W.rval e)
  else if D.getD e true then some (W.rval ((P.rng.filter fun e => D.getD e true).idxOf e)) else none

/-- Thread `t`'s first record of the grown program `g` (numbered `abs`) with an event not done at the events done `D`,
where it waits; the number of its records if there is none. -/
def GS.waitAt (g : GS R) (abs : Nat → Nat → Nat → Nat) (D : List Bool) (t : Nat) : Nat :=
  let recs := ((g.th[t]?).map (·.recs)).getD #[]
  ((List.range recs.size).find? fun i =>
    !(List.range (((recs[i]?).map StepOut.size).getD 0)).all fun j => D.getD (abs t i j) true).getD recs.size

/-- The stall search's test of a stall of the grown program `g` (numbered `abs`, as `P` numbers it). The realization
`W` of the events done `D` (numbered as `Prog.sub D` numbers them) must let each thread take its path through its
records (`restep` from its start), before its wait and after it, each done read taking `W`'s value
(`Exec.RestrictsTo`). A thread whose records are all done must have no step left (`Prog.Hangs`: one cut short there is in
no state a run stops in). The model ties a read not done to no write, so it may take any value: the run's
own is tried, then every value of `dom`; and so for a done read of leftover contents, whose number comes first
(`Wit.number`; `propose` supplies the others). Returns each thread's steps, which the check re-runs (`Found.Run`,
`GS.hangRuns`), and its states after each step for the open-bit scan (`GS.openMasks`). A line that failed may be among them, its failure not done:
a lane waits for good at a meeting its record would fail after (`Prog.Hangs`). -/
def GS.performs (g : GS R) (P : Check.Prog) (abs : Nat → Nat → Nat → Nat) (D : List Bool) (W : Wit) :
    Option (List (List (LaterPick R) × Array (TState R))) :=
  if g.th.toList.zipIdx.any (fun (gt, t) => gt.past.any fun (q, _) =>
    D.getD (abs t q (((gt.recs[q]?).map StepOut.size).getD 1 - 1)) true) then none else
  (List.range La.envs.length).mapM fun t => match La.envs[t]?, g.th[t]? with
    | some env, some gt =>
      let k := g.waitAt abs D t
      let Q := P.sub D
      let ds := P.rng.filter (D.getD · true)
      [(true, false), (false, false), (false, true)].findSome? fun (num, free) =>
        let val := fun i j => ((gt.rvs[i]?).bind (·[j]?)).join.bind fun v =>
          let e := abs t i j
          (W.doneVal P D e).map (fun x => if num && x == .leftover then W.number Q [] (ds.idxOf e) else x) <|>
            if free then none else some v
        ((g.restep La dom t 0 gt.recs.size env.start val (concrete := true)).find? fun (s, _) =>
          k < gt.recs.size || (env.code[s.pc]?).isNone || Cert.stuckAt env s).map fun (_, picks, states) =>
            (picks.toList, states)
    | _, _ => some ([], #[])

/-- A hang's runs handed to the check (`Found.hangRun`), at most `n`: on its whole steps (`GS.performs`), then, where
they differ, on its steps cut after each thread's first record with an event not done at the events done `D`, where it
waits (`GS.waitAt`; `Prog.Hangs` asks nothing past a wait). A growth that passed a deadlock may hold records past a
wait that a mate's meeting does not name (`Launch.met`). The check takes the first run it accepts. -/
def GS.hangRuns (g : GS R) (P : Check.Prog) (abs : Nat → Nat → Nat → Nat) (finals : List (List Nat × Nat))
    (D : List Bool) (waits : List (Nat × Nat)) (W : Wit) (steps : List (List (LaterPick R))) (n : Nat) :
    List (List Found.Claim × Found.Run R) :=
  let runs := g.th.toList.map (·.recs.toList)
  let cut := steps.zipIdx.map fun (x, t) => x.take (g.waitAt abs D t + 1)
  if n == 0 then [] else
  Found.hangRun La runs finals P D waits W steps ::
    if n < 2 || cut.map List.length == steps.map List.length then [] else [Found.hangRun La runs finals P D waits W cut]

end Grow

/-- The realization the growth itself took (`GS.known`), numbered as program `P` numbers events (`abs`) and locations
(`ix`): each read's sources and each location's coherence order as the growth took them, and the `fence.sc`s in the
order they ran. A CTA barrier's wait instead reads the source the enumeration gives it (`Prog.waitSrc`): a later
phase's arrival, which the growth may have read, gives no other answer and orders the wait after more (argued at
`Prog.rfOpts`). `grow` judges this realization first, so a witness an interleaving shows is found before the
candidates are enumerated. `none` where a read took a write of a record not completed (a waiting thread's earlier
items), which the program lacks. -/
def GS.real (g : GS R) (P : Check.Prog) (abs : Nat → Nat → Nat → Nat) (ix : Nat → Nat) : Option Check.Real :=
  let num : Pos → Nat := fun (t, i, j) => abs t i j
  -- a position of the program: a record a thread completed (a waiting thread's earlier items are in memory, not in it)
  let inP : Pos → Bool := fun (t, i, _) => i < ((g.th[t]?).map (·.recs.size)).getD 0
  let srcs := g.th.toList.zipIdx.flatMap fun (gt, t) => gt.recs.toList.zipIdx.flatMap fun (r, i) =>
    let ss := (gt.rfs[i]?).getD #[]
    r.items.zipIdx.filterMap fun (it, j) => (ss[j]?).bind fun src => if src.isEmpty then none else
      -- a grant's or free's cells the program dropped (`Launch.trimSpan`) dropped here too
      some (abs t i j, ((Item.fp it).zip src).filter fun (l, _) => ix l < P.locs)
  if !srcs.all (·.2.all fun (_, o) => o.all inP) then none else
  let rf := srcs.foldl (fun rf (e, s) => rf.set! e (s.map fun (l, o) => (o.map num).getD (ix l))) (Array.replicate P.n [])
  -- a location none of the program's (`ix` past `P.locs`: a grant's or free's cell trimmed, or one only a waiting
  -- thread's earlier items wrote): skipped
  let co := g.co.fold (fun co l ws =>
      if ix l < P.locs then co.set! (ix l) (ix l :: (ws.toList.filter inP).map num) else co)
    ((List.range P.locs).map fun k => [k]).toArray
  -- a CTA barrier's wait reads its phase's completing arrival, the source the enumeration gives it (`Prog.rfOpts`)
  let rf := (List.range P.n).foldl (fun rf e => match (P.fp e).head?.bind fun l => P.waitSrc (co.getD l []) e with
    | some w => rf.set! e [w]
    | none => rf) rf
  some { rf := rf, co := co, sc := (g.scs.toList.filter inP).map num }

/-- A reached stop before forcing a grant. Supply a record for each pending wait, keeping only the
sources of the items before it. The growth's writes already stop there. Judge their realization on that
cut, with the same checks on the steps, enablers and last values as in the enumeration.
The ordinary search still runs, including where the candidate fails. -/
def GS.atGrant (g : GS R) (La : Launch R) (dom : List Nat) (finals : List (List Nat × Nat))
    (prem : Check.Prog → Bool) : Option (List Found.Claim × Found.Run R) := do
  let mut th := g.th
  for t in g.parked do
    let gt ← g.th[t]?
    let env ← La.envs[t]?
    let (_,r,_) ← (propose env gt.s (gt.syncs env gt.recs.size) (fun j => (gt.vals[j]?).join)
      gt.inst (if dom.isEmpty then [0] else dom) La.leftoverWords (waits := La.waits)).1.head?
    th := th.set! t { gt with
      recs := gt.recs.push r
      rvs := gt.rvs.push gt.vals
      rfs := gt.rfs.push (gt.srcs.extract 0 gt.held) }
  let h := { g with th }
  let runs := th.toList.map (·.recs.toList)
  guard (La.scheduled runs true && La.met runs)
  let (P, abs, ix) := La.prog runs finals
  guard (!P.refused && prem P)
  let waits := g.parked.map fun t => (t, abs t g.th[t]!.recs.size g.th[t]!.held)
  let D := P.atWaits waits
  guard (La.cancelsDone P D)
  let keep := P.rng.filter (D.getD · true)
  let Q := P.sub D
  let real ← h.real Q (fun t i j => keep.idxOf (abs t i j)) ix
  let (W,_) ← (Q.admitStep Q.tabs [] real).head?
  guard (P.stuckIn Q W waits)
  let paths ← h.performs La dom P abs D W
  pure (Found.hangRun La runs finals P D waits W (paths.map (·.1)))

/-- A replay of realization `W` of the events done `D` (numbered as `Prog.sub D` numbers them; `[]`: all of it) of
the grown program `g` (numbered `abs`, as `P` numbers it): each done read takes `W`'s value, each other read is free. -/
def GS.replay (g : GS R) (P : Check.Prog) (abs : Nat → Nat → Nat → Nat) (D : List Bool) (W : Wit) : Replay R :=
  { threads := g.th, val := fun t i j =>
      if (((g.th[t]?).bind fun gt => gt.recs[i]?).map StepOut.size).getD 0 > j then W.doneVal P D (abs t i j) else none }

/-- What a thread can tell of a value it read. A rendezvous' wait answers on its word's count and shows the thread
nothing of it (`Step.syncEvs`), and a CTA barrier's state shows its phase and the results of the phases ended
(`Step.barEvs`, `Val.result`), not the arrivals so far. -/
def told : Val → Val
  | .arrived _ => .arrived 0
  | .bar s => .bar { s with arrived := 0, form := (0, none), acc := 0 }
  | v => v

/-- Point each read an outcome condition names at a single constant program write (one that reads and copies
nothing) that supplies the requested value (`Exec.Returns`). A read that writes or blocks, or already takes that
value, is left alone. The candidate still goes through `Exec.Admitted` and thread replay, and the ordinary reads-from
search follows it. -/
def Check.Prog.aimReads (P : Check.Prog) (R : Real) (outs : List Out) : Real :=
  { R with rf := outs.foldl (fun rf out => match out with
    | .rd e v =>
      if P.writes e || P.G.blocks e then rf else
      let fp := P.fp e
      let fits := fun src => Check.Real.assembleOf P src (Check.wvOf P.G) == .num v
      let s := fp.zip (rf.getD e [])
      if !s.isEmpty && fits s then rf else
      match ((fp.head?.map P.writesTo).getD []).find? (fun w =>
        !P.isInit w && !P.reads w && (Check.Real.srcOf P w).isNone &&
        fp.all (P.inFp w) && fits (fp.map (·, w))) with
      | some w => rf.set! e (fp.map fun _ => w)
      | none => rf
    | .fin .. => rf) R.rf }

/-- Whether each byte of a read of footprint `fp` can take `v`'s from a write of the grown execution or the initial
value: what a realization in which the read takes `v` needs (`Real.assembleOf`). -/
def GS.offers (La : Launch R) (g : GS R) (fp : List Nat) (v : Val) : Bool :=
  fp.zipIdx.all fun (l, k) =>
    let b := La.bits l
    (La.init l).part b 0 == v.part b k || g.ws.any fun w => w.fp.contains l && w.v.part b (w.fp.idxOf l) == v.part b k

/-- The values a read `b` bits wide that took `w` may take from one more naturally aligned write of a program value
(`dom`) at a width the program writes there (`ws`, in bytes, `Launch.widthsAt`). First the value itself. For a
narrower write inside the read, `w` with that write's bytes replaced by the value cut to its width, at each offset a
multiple of it. For a wider write covering the read, the value's bytes at each offset a multiple of the read's width,
shifted down. -/
def placed (b w : Nat) (ws dom : List Nat) : List Nat :=
  let over := fun (lo n y : Nat) => let hi := min (lo + 8 * n) b
    w / 2 ^ hi * 2 ^ hi + y % 2 ^ (hi - lo) * 2 ^ lo + w % 2 ^ lo
  let xs := dom.map (· % 2 ^ b) ++ dom.flatMap fun u => ws.flatMap fun n =>
    if 8 * n ≤ b then (List.range (b / (8 * n))).map fun k => over (8 * n * k) n (u % 2 ^ (8 * n))
    else (List.range (8 * n / b)).map fun k => u % 2 ^ (8 * n) / 2 ^ (b * k) % 2 ^ b
  (xs.foldl (fun (seen, acc) x => if seen.contains x then (seen, acc) else (seen.insert x, acc.push x))
    (({} : Std.HashSet Nat), (#[] : Array Nat))).2.toList

/-- The windows and widths in bytes at which code `code` writes a register's value: its stores' (a vector store's
elements one access) and read-modify-writes'. -/
def writeWidths (code : List (Guard R × Instr R)) : List (Win × Nat) :=
  (code.filterMap fun (_, i) => match i with
    | .st _ w k _ vs => some (w, k * vs.length)
    | .atom _ w k .. | .red _ w k .. | .casSpin _ w k .. => some (w, k)
    | .multimem k _ _ (.st ..) | .multimem k _ _ (.red ..) => some (.sp .global, k)
    | .redAsync _ k _ _ _ mb => some (if mb.isSome then .cluster else .sp .global, k)
    | .stAsync k _ xs _ => some (.cluster, k * xs.length)
    | _ => none).eraseDups

/-- The widths among `ws` (`writeWidths`) at which a write may reach location `l` of launch `La`, over-approximated by
its state space: those of a window holding the space, generic addressing every one. -/
def Launch.widthsAt (La : Launch R) (ws : List (Win × Nat)) (l : Nat) : List Nat :=
  let sp : Space := if La.shared.contains l then .shared else if La.locals.contains l then .local
    else if La.param.contains l then .param else .global
  (ws.filter fun (w, _) => match w with | .generic => true | .cluster => sp == .shared | .sp s => sp == s).map (·.2)

/-- Whether `g'`, grown from `g` by a speculated value its writes cannot give the read (`GS.offers`), differs from `g`
in an event or in a value written where a read of either looks. It compares each thread's records after erasing the
values read and the values written where no read looks (`StepOut.hide`). Where `g'` does not differ, it has `g`'s
events, and its writes where a read looks write `g`'s values, so none gives the read its speculated value: `g'` has no
execution, and dropping it loses nothing, though its races may not be `g`'s, two of its writes where no read looks
differing where `g`'s agree (`Check.Wit.sameWrite`, D-SAME). A thread's own reads tested together are speculated
together (`GS.alters`). A value written where a read looks is kept, though the read took memory's older value in the
regrowth (a lower thread reads first): a realization of `g'` gives it. -/
def GS.differs (g g' : GS R) : Bool :=
  let rd := readers [g, g']
  let view := fun (h : GS R) => h.th.toList.map fun gt => gt.recs.toList.map (StepOut.hide rd)
  view g != view g'

/-- The bits of a `try_cancel`'s response `n` whose value does not change what it says (`Launch.answer`): the open
bits of its 16-byte opaque value (S:30373–30376). -/
def Launch.openBits (La : Launch R) (n : Nat) : Nat :=
  ((List.range 128).filter fun b => La.answer (n ^^^ 2 ^ b) == La.answer n).foldl (· + 2 ^ ·) 0

/-- A value read as a number: its number, else 0 (`openOf`), as the kernel proofs' `bytesNum` reads leftover
contents. -/
def Val.toNat : Val → Nat
  | .num n => n
  | _ => 0

/-- The open bits locations `src` read from writes whose open bits are `ws` (`GS.openMasks`), each slice at its
significance, as their values are (`Real.assembleOf`). -/
def Check.Prog.openOf (P : Check.Prog) (ws : Array Nat) (src : List (Nat × Nat)) : Nat :=
  if src.any (fun (_, w) => ws.getD w 0 != 0) then (Real.assembleOf P src (fun w => .num (ws.getD w 0))).toNat else 0

/-- Whether `e` leaves contents nobody wrote: a leftover initial value, or an `mbarrier.inval`. -/
def Check.Prog.unwritten (P : Check.Prog) (e : Nat) : Bool :=
  P.ev e matches .init _ .leftover | .own _ _ _ (.acc ⟨_, .rmw _ .inval _ _⟩)

/-- Each write's open bits in realization `rf`, at its value's significances. They start at a `try_cancel` response's
open bits (`Launch.openBits`) and at contents nobody wrote (`Val.leftover`), open in every bit, and are carried along
each thread's path (`state`): by its reads, which assemble them as they do values (`openOf`), by stores and unit copies,
by register computations (`AluOp.openBits`), and in place by `unpack` and a `query_cancel` field. An atomic update's
write is open in every bit unless it writes one number whatever it reads (`updVal`). `none` where they reach a
decision (a guard, an address, `get_first_ctaid`'s success bit, any other instruction that reads them) or the masks
still change at the bound. A polling loop whose exit is one comparison is no decision over contents nobody wrote
themselves, as it is decided on every number (`someAnswers`). Any other write with open bits to the bytes it reads
(`fp`) may answer it on a number not tried, though its source is another: unless, by the realization's causality
(`F`, where it has one), a later write to the byte comes before an earlier line of the poll's thread. An event `abs`
numbers past `P`'s, one a stall does not reach, is passed over. The pass repeats so that flows from writes in threads
visited later are followed. -/
private def GS.openMasks (La : Launch R) (g : GS R) (P : Check.Prog) (abs : Nat → Nat → Nat → Nat)
    (fp : Nat → Nat → Nat → List Nat) (F : Option Check.Facts) : Check.Real → (Nat → Nat → Option (TState R)) → Option (Array Nat) :=
  let seeds := P.rng.filterMap fun e => match P.iss e, P.ev e with
    | some (.tryCancel n), .unit _ ⟨_, .write ..⟩ => some (e, La.openBits n)
    | _, _ => if P.unwritten e then some (e, 2 ^ 64 - 1) else none
  fun rf state => Id.run do
    let mut writes := seeds.foldl (fun m (e, v) => m.set! e v) (Array.replicate P.n 0)
    if seeds.isEmpty then return some writes
    let read := Real.srcs P rf
    for _ in [0:P.n + 1] do
      let prev := writes
      for (gt, t) in g.th.toList.zipIdx do
        let some env := La.envs[t]? | continue
        let mut m : R → Nat := fun _ => 0
        for q in [0:gt.recs.size] do
          let some s := if q == 0 then some env.start else state t q | continue
          let some (gd, ins) := env.code[s.pc]? | continue
          let held := fun (a : Src R) => (a.reg?.map m).getD 0
          if (Guard.srcs gd).any (held · != 0) then return none
          if gd.eval env s != some true then continue
          -- No access at a failure. Open bits in its inputs could change the failure itself.
          if gt.past.any (·.1 == q) then
            if ins.srcs.any (held · != 0) then return none
            continue
          let r := (gt.recs[q]?).getD ⟨[], []⟩
          let rd := fun j => P.openOf writes (read (abs t q j))
          -- the update writes one number whatever it reads
          let fixed := fun e => (P.G.upd? e).any (Check.updVal · Val.leftover != Val.leftover)
          match ins with
          | .ld _ _ _ ds a | .ldNc _ ds a =>
            if held a != 0 then return none
            m := ds.zipIdx.foldl (fun m (d, j) => fun x => if x == d then rd j else m x) m
          | .st _ _ k a vs =>
            if held a != 0 then return none
            for (v, j) in vs.zipIdx do
              writes := writes.setIfInBounds (abs t q j) (bits (held v) 0 (8 * k))
          | .cpAsync .. | .cpBulk .. | .tcCp .. | .cpReduce .. =>
            if ins.srcs.any (held · != 0) then return none
            let any := (List.range r.size).any (rd · != 0)
            for j in [0:r.size] do
              let e := abs t q j
              writes := writes.setIfInBounds e (match Real.srcOf P e with
                | some src => P.openOf writes (read src)
                | none => if any && !fixed e && !P.G.obj e then 2 ^ 1024 - 1 else 0)
          | .ldmatrix _ ds a =>
            if held a != 0 then return none
            let v := if (List.range r.size).any (rd · != 0) then 2 ^ 128 - 1 else 0
            m := fun x => if ds.contains x then v else m x
          | .atom _ _ k _ _ a xs | .red _ _ k _ _ a xs =>
            if (a :: xs).any (held · != 0) then return none
            for j in [0:r.size] do
              let e := abs t q j
              writes := writes.setIfInBounds e (if rd j == 0 || fixed e then 0 else 2 ^ (8 * k) - 1)
            if let .atom _ _ _ _ d .. := ins then m := fun x => if x == d then rd 0 else m x
          | .spin _ _ _ d a body _ _ =>
            let ws := writes
            let undecided := fun w => ws.getD w 0 != 0 && (body.length > 1 || !P.unwritten w)
            -- its own events before the poll, not those of its units, which may land after it
            let earlier := (List.range q).flatMap fun p =>
              ((List.range (((gt.recs[p]?).map StepOut.size).getD 0)).map (abs t p)).filter fun e => (P.iss e).isNone
            let older := fun (F : Check.Facts) l w => (P.writesTo l).any fun w' =>
              Real.coIdx rf l w < Real.coIdx rf l w' && earlier.any fun e => e == w' || Wit.cause F w' e
            if ins.srcs.any (held · != 0) || (read (abs t q 1)).any (undecided ·.2) ||
                F.any (fun F => (fp t q 1).any fun l => (P.writesTo l).any fun w => undecided w && !older F l w) then
              return none
            m := fun x => if x == d then rd 1 else if body.any (·.2.1 == x) then (if rd 1 == 0 then 0 else 2 ^ 128 - 1) else m x
          | .alu o d xs =>
            let v := o.openBits (xs.map fun a => ((s.val env a).getD 0, held a))
            m := fun x => if x == d then v else m x
          | .unpack w ds a =>
            m := ds.zipIdx.foldl (fun m (d, k) => fun x => if x == d then bits (held a) (w * k) w else m x) m
          -- `get_first_ctaid` also reads the success bit, which decides whether it has a step (S:30500–30512).
          | .clcQuery d h ok fld =>
            if fld.isSome && bits (held h) ok 1 != 0 then return none
            let (p, n) := fld.getD (ok, 1)
            m := fun x => if x == d then bits (held h) p n else m x
          | i => if i.srcs.any (held · != 0) || (List.range r.size).any (rd · != 0) then return none
      if writes == prev then return some writes
    return none

/-- Whether a choice of open bits that the search did not try may meet outcome `os` in realization `W`, given each write's
open bits `ws` (`GS.openMasks`): the open bits reach one of the outcome's conditions, and each condition, taken alone,
holds (`holds`) or may hold with those bits otherwise (`Wit.meets`). So a condition on a bit the response fixes (a
failure's success bit; a success's success bit and its cluster), carried in place (`GS.openMasks`), is decided on the
value tried. -/
def Check.Prog.untried (P : Check.Prog) (W : Wit) (F : Facts) (ws : Array Nat) (os : List Out) : Bool :=
  os.any (fun o => P.openOf ws (P.outSrc W.R o) != 0) &&
    os.all fun o => P.holds W F o || Wit.meets P W (P.outSrc W.R o) o.val ws

/-- Whether realization `W` has no race only because `Wit.sameWrite` excuses two writes one of which carries open bits,
a `try_cancel` response's or those of contents nobody wrote (`ws`, `GS.openMasks`): a choice of them the search did not
try may make the two values differ, and the writes race (D-SAME). The race's decision is then one the open bits reach (`Found.opened`). -/
def Check.Prog.sameOpen (P : Check.Prog) (W : Wit) (F : Facts) (ws : Array Nat) : Bool :=
  ws.any (· != 0) && !Wit.race P W F &&
    Wit.raceUnless P F fun a b => Wit.sameWrite P W a b && ws.getD a 0 == 0 && ws.getD b 0 == 0

/-- The reads of a grown execution that took a number: thread, record, item, footprint and the number. -/
def GS.numReads (g : GS R) : List (Nat × Nat × Nat × List Nat × Nat) :=
  g.th.toList.zipIdx.flatMap fun (gt, t) => gt.recs.toList.zipIdx.flatMap fun (r, i) =>
    let vs := (gt.rvs[i]?).getD #[]
    r.items.zipIdx.filterMap fun (it, j) => match vs[j]? with
      | some (some (.num w)) => if Item.reads it then some (t, i, j, Item.fp it, w) else none
      | _ => none

/-- Candidate realizations, at most `limit`, that split a small read (two to eight bytes) contiguously between two
covering writes: the first bytes from one, the rest from the other (`Exec.rf`). `Exec.ScPerLoc` rules out a split
between two writes both atomic with the read. Each candidate is judged and replayed normally. -/
private def Check.Prog.tearCandidates (P : Check.Prog) (W : Wit) (limit : Nat) : List Real := Id.run do
  let mut rs := []
  for e in P.rng do
    let fp := P.fp e
    if !P.reads e || P.isInit e || P.writes e || P.G.obj e || fp.length ≤ 1 || 8 < fp.length then continue
    let ws := ((P.writersOf (fp.headD 0)).filter fun w =>
      fp.all (P.inFp w) && (Check.Wit.wval W w matches .num _)).map fun w => (w, P.atomicWith e w)
    if ws.all (·.2) then continue
    for (a, atomicA) in ws do
      for (b, atomicB) in ws do
        if a == b || atomicA && atomicB then continue
        for k in [1:fp.length] do
          if rs.length ≥ limit then return rs.reverse
          let src := List.replicate k a ++ List.replicate (fp.length - k) b
          rs := { W.R with rf := W.R.rf.set! e src } :: rs
  return rs.reverse

/-- **The grown search** (the section above). It grows programs from the initial state and judges each with
`Check.lean`, in this order. Before forcing a pending grant, if the caller wants stalls, the search also tries
the cut already reached (`GS.atGrant`). This cut does not count as an additional program toward `maxProgs`.

1. The realization the growth took (`GS.real`), each CTA barrier's wait reading its phase's completing arrival as the
   enumeration has it, then the same realization with the outcome's reads pointed at writes that give their values
   (`Check.Prog.aimReads`). What these show stands however the search ends: a fault found stands even where the
   outcome stays open.
2. Once no growth is pending, each program's admitted realizations as the enumeration reaches them (`Prog.Sampled`,
   which also reports sampled source products). Programs are taken in the order grown, so each branch's own realization
   comes before the other realizations of a program grown earlier. Each realization that is an execution of the
   program's runs (`GS.runsOn`) gives its faults and whether it holds the outcome; where a thread of it is stuck, it
   gives an undefined program and no faults, since a stuck thread's prefix is no complete run (`Prog.Complete`). Each
   realization is replayed, and the programs it grows are judged in turn. With `mix`, a racy realization also tries
   torn reads (`Check.Prog.tearCandidates`), at most 32 for each program.
3. When none is left, the next program grown has its stall searches (`Prog.hangs`); a stuck thread's prefix counts
   no hang. Each runs only where `progress` holds of what was found; otherwise `stall` says it was not run. A stall
   counts only with a realization that lets each thread take its path, before its wait and after it, and leaves no
   thread stuck or cut short (`GS.performs`: `Exec.RestrictsTo`, `Prog.Hangs`), so a program a speculated value
   reaches is searched too. Each realization of a stall's program that takes a thread off its run's path is regrown,
   which reaches orders of the writes no admitted realization of a whole program takes (a wait whose condition read
   another value). Where `progress` fails, these regrowths are not run either (`Found.unwalked`).
4. Then the program is speculated. Each read that took a number is regrown taking each other value one more write of
   a program value gives it (`placed`). Several reads of one thread are speculated together where one alone changes
   only the thread's states (`GS.alters`), pruned where no line the thread may reach reads a register they changed
   (`readsFrom`). A program so grown is judged when its writes can give the read that value (`GS.offers`), or, as a
   link of a longer cycle, when it differs from its parent in an event or in a value written where a read looks
   (`GS.differs`; a racy store the regrowth adds counts, `litmus/memory/sees-cut-missed-race-3t-bad`). This reaches a
   cycle of reads-from that feeds control flow or a written value: load buffering of values no reached program writes,
   which the model admits. A program grown otherwise is not judged: it has its parent's events and writes nothing
   differently that a read looks at. A cycle through the value closes through the programs that realize the cycle's
   other values, whose realizations regrow keeping the speculated values (argued, not proved).

Where a gap or a bound ends the search first, the programs whose stall searches it did not reach have them then.

**Bounds.** The program bound counts the programs judged (`maxProgs`); it also stops the search after `64 * maxProgs`
growths taken from the work list, a repeated program not counted, and `maxProgs` bounds each growth's branches. The
speculation bound is `64 * maxProgs` regrowths and joint speculations. A program the checker refuses, or one that fails
the caller's premise `prem`, ends the search with a gap.

**Stopping early.** The search returns, `stopped`, as soon as what it found meets `need`. Every field of `Found` but
`gap` and `stall` only grows along the search (`admits`, `undefined` and `hangs` become true, `faults` gain names,
`execs` and `programs` count up), so what a stopped search found the full search finds too (argued, not proved); a
part `need` does not ask for is unsearched. Before each program it judges, within a program's realizations after 1, 3,
7, … of them, and before each stall search, it asks the caller's `tick` (`evtchk --time`), which may end it with a reason: a gap, or, at the stall searches left after a gap, an open
stall search. By default `tick` does nothing and, in `Id`, the search runs to its end, which the decided programs
rest on. -/
def grow {m : Type → Type} [Monad m] (La : Launch R) (dom : List Nat)
    (reads : List (Nat × List (Option Nat))) (finals : List (List Nat × Nat)) (fuel maxProgs : Nat)
    (prem : Check.Prog → Bool := fun _ => true) (progress : Found R → Bool := fun _ => true)
    (need : Found R → Bool := fun _ => false) (tick : Found R → m (Option String) := fun _ => pure none)
    (mix := false) : m (Found R) := do
  let n := La.envs.length
  let ws := (La.envs.flatMap (writeWidths ·.code)).eraseDups
  let hasCancel := La.envs.any fun e => e.code.any fun (_, i) => i matches .tryCancel ..
  let hasOpen := fun (P : Check.Prog) => hasCancel || P.rng.any P.unwritten
  let warpOf := fun (t : Nat) => (La.ctas.getD t 0, ((La.envs[t]?).map (·.tid)).getD 0 / 32)
  let warps : Array (List Nat) := ((List.range n).map fun t => (List.range n).filter (warpOf · == warpOf t)).toArray
  let mut res : Found R := {}
  let mut todo : List (GS R) := [GS.init La]
  -- each judged program's admitted realizations, in the order the programs were grown, judged once no growth is pending:
  -- how many are judged, the torn-read budget left and the regrowths so far, and the judgment going on from there
  let mut later : List ((Nat × Nat × List (GS R)) ×
    (Nat → Nat → Found R → List (GS R) → Found R ⊕ (Found R × List (GS R) × Option (Nat × Nat)))) := []
  let mut pops := 0
  let mut seen : List (Bool × List (Bool × List Nat × List (StepOut Nat))) := []
  let mut seenPast := 0
  let mut pastPops := 0
  -- the programs whose stall searches ran whole with their regrowths (`grown`'s first `walked`)
  let mut walked := 0
  let mut grown : Array (GS R × Check.Prog × (Nat → Nat → Nat → Nat)) := #[]
  let mut specs := 0
  let specBound := 64 * maxProgs
  for k in [0:specBound + maxProgs + 1] do
    while res.gap.isNone && (!todo.isEmpty || !later.isEmpty) do
      if let some why ← tick { res with programs := seen.length } then
        return { res with gap := some why, programs := seen.length }
      if todo.isEmpty then
        match later with
        | [] => break
        | ((done, budget, held), f) :: rest =>
          later := rest
          match f done budget res held with
          | .inl r => return { r with programs := seen.length }
          | .inr (r, t, none) => res := r; todo := t
          | .inr (r, t, some (done', budget')) => res := r; later := ((done', budget', t), f) :: later
          continue
      let g₀ := todo.head!
      todo := todo.tail
      -- growths past a failure, which can witness only `Prog.Undefined`, have bounds of their own, which leave only
      -- that open (`Found.pastOpen`)
      if g₀.past && (pastPops ≥ 64 * maxProgs || seenPast ≥ maxProgs) then
        res := { res with pastOpen := res.pastOpen || !g₀.stall }
        continue
      let wasPast := g₀.past
      if wasPast then pastPops := pastPops + 1 else pops := pops + 1
      if pops > 64 * maxProgs then
        res := { res with gap := some "program bound" }
        break
      -- grown on until it ends or branches: each program judged as soon as it is grown
      let g ← match g₀.run La dom none warps fuel with
        | .error w =>
          res := { res with gap := some w }
          break
        | .ok (.inr gs) =>
          todo := gs ++ todo
          continue
        | .ok (.inl g) => pure g
      res := { res with elected := (g.th.toList.zip La.envs).foldl (fun ms (gt, env) => gt.recs.foldl (fun ms r =>
        r.own.flatten.foldl (fun ms e => match e with
          | .meet m o _ => if (env.code[o.site]?).any (·.2 matches .elect ..) && !ms.contains m then ms ++ [m] else ms
          | _ => ms) ms) ms) res.elected }
      if !g.parked.isEmpty then
        if wasPast then pastPops := pastPops - 1 else pops := pops - 1
        if progress res && !res.hangs then
          if let some run := g.atGrant La dom finals prem then
            res := { res with hangs := true, runs := res.runs ++ [run] }
            if need res then return { res with stopped := true, programs := seen.length }
        continue
      res := { res with opened := res.opened || g.opened, polled := res.polled || g.polled }
      if g.held || g.past && !g.supplies && !g.endsPast La && !g.halted && !g.mayHang then continue
      res := { res with pastOpen := res.pastOpen || g.pastOpen && (g.supplies || g.maySupply La) }
      let runs := g.th.toList.map (·.recs.toList)
      -- unscheduled runs are no program's (`Prog.Scheduled`). Runs that cancel a cluster twice stay so in every
      -- extension and are dropped. A complete program that leaves an absent cluster uncancelled is not complete
      -- (`Prog.Complete`; a stuck thread's prefix needs only the first condition, `Prog.Undefined`): it is
      -- replayed but not judged
      if !((La.cancels runs).map (·.2.2)).Nodup then continue
      let sched := La.scheduled runs !g.failed
      -- a stuck thread's prefix and the growth going on from it may have the same runs, and are judged apart (`ended`);
      -- so are a thread stuck on one value read and the same thread exited on another
      let key := (g.ended, g.th.toList.map fun gt => (gt.stuck, gt.past.map (·.1), shape gt.recs.toList))
      -- a program grown before counts towards no bound: a stall's realizations regrow few programs many times
      if seen.contains key then
        if wasPast then pastPops := pastPops - 1 else pops := pops - 1
        continue
      if g.past then
        if seenPast ≥ maxProgs then
          res := { res with pastOpen := res.pastOpen || !g.stall }
          continue
        seenPast := seenPast + 1
      else if seen.length - seenPast ≥ maxProgs then
        res := { res with gap := some "program bound" }
        break
      seen := seen ++ [key]
      let (P, abs, ix) := La.prog runs finals
      if P.refused then
        res := { res with gap := some "refused by the checker" }
        break
      if !prem P then
        res := { res with gap := some "a link premise fails" }
        break
      grown := grown.push (g, P, abs)
      let stall := g.stall && !(g.ended && La.met runs)
      let conds := outcome La.mem runs abs reads (finals.map fun (ls, v) => (ls.map ix, v))
      let masks := fun F R st => if hasOpen P then g.openMasks La P abs (fun t i j => P.fp (abs t i j)) F R st else some #[]
      let real := if sched && g.known && !stall || hasOpen P && !res.opened then g.real P abs ix else none
      if !res.opened && (real.any fun R => (masks none R (fun t q => g.th[t]?.bind (·.sts[q]?))).isNone) then
        res := { res with opened := true }
      if stall then continue
      if sched then res := { res with judged := res.judged ++ [(P, conds)] }
      let stuck := g.failed
      let replay := g.replay P abs []
      let found := fun (res : Found R) (W : Check.Wit) (F : Check.Facts) (paths : List (List (LaterPick R) × Array (TState R))) =>
        let ws := if res.opened then some #[] else masks (some F) W.R (fun t q => paths[t]?.bind (·.2[q - 1]?))
        let adm := !stuck && (conds.map fun cs => cs.all (P.holds W F)).getD false
        let last := fun (t : Nat) => (La.envs[t]?).bind fun env => (paths[t]?).map fun (_, xs) => (env, xs.back?.getD env.start)
        -- the thread a claim that the program is undefined names: one that failed on the way, else one that ends at a
        -- line the check sees fail, else one that ends where no step was proposed
        let failing := (g.th.toList.findIdx? fun gt => !gt.past.isEmpty) <|>
          ((List.range g.th.size).find? fun t => (g.th[t]?).any (·.stuck) && (last t).any fun (env, s) => Cert.fallen env s) <|>
          g.th.toList.findIdx? (·.stuck)
        -- a stuck thread's prefix is no complete run: it is undefined, and none of its faults is the model's
        let fs := if stuck then [] else Wit.faults P W F
        -- the first runs of each claim (`Found.room`), handed to the check; a stuck prefix claims no outcome (it is no
        -- complete run: what it admits rests on the program's being undefined, `Runner.verdictOfFound`)
        let claims := (if adm && res.room "outcome" > 0 then [Found.Claim.outcome] else []) ++
          (fs.filter (res.room · > 0)).map .fault ++
          (if stuck && res.room "undefined" > 0 then [.stuck (failing.getD 0)] else [])
        { res with execs := res.execs + 1, faults := (res.faults ++ fs).eraseDups,
                   opened := res.opened || ws.isNone || ws.any (P.sameOpen W F),
                   untried := res.untried || ws.any fun ws => P.untried W F ws (conds.getD []),
                   undefined := res.undefined || stuck, torn := res.torn || Wit.race P W F && Wit.tears P W,
                   admits := res.admits || adm,
                   runs := res.runs ++ if claims.isEmpty then [] else
                     -- where no line failed on the way, the claim's thread ends with the one that fails (`Cert.stop`)
                     let steps := (List.range paths.length).map fun t =>
                       let ps := ((paths[t]?).map (·.1)).getD []
                       match last t with
                         | some (env, s) => if stuck && !g.past && some t == failing && Cert.fallen env s then ps ++ [Cert.stop env s] else ps
                         | none => ps
                     [(claims, Found.Run.of La runs finals P P.rng W steps)] }
      -- the growth's realization (CTA waits as `rfOpts` has them) first, and its aimed variant, kept so that what they
      -- show stands however the search ends. The enumeration below skips them when it meets them again (`firsts`),
      -- unless sampled: `admitStep` gives the same `(W, F)` for the same realization, which `found` would only count
      -- and hand over again
      let mut firsts : List (Array (List Nat) × Array (List Nat) × List Nat) := []
      if sched && g.known then
        if let some R := real then
          let S := P.tabs
          for aim in [false, true] do
            let trial := if aim then P.aimReads R (conds.getD []) else R
            if aim && trial.rf == R.rf then continue
            for (W, F) in P.admitStep S [] trial do
              if let some paths := g.runsOn La dom P abs W (W.number P (conds.getD [])) then
                res := found res W F paths
                firsts := firsts ++ [(W.R.rf, W.R.co, W.R.sc)]
                if need res then return { res with stopped := true, programs := seen.length }
      -- the realizations as the fold reaches them (`Prog.Sampled`, in `Id`), once no growth is pending: past the `done`
      -- judged, as many again and one more, then the rest left for later, so that `tick` comes between them; the
      -- regrowths are held until the last (an order only)
      let rest : Nat → Nat → Found R → List (GS R) → Found R ⊕ (Found R × List (GS R) × Option (Nat × Nat)) :=
       fun done budget res todo => Id.run do
       let mut res := res
       let mut todo := todo
       let mut budget := budget
       let tabs := if mix && sched then some P.tabs else none
       let mut i := 0
       for candidate in Check.Prog.Sampled.mk P do
        i := i + 1
        if i ≤ done then continue
        if i > 2 * done + 1 then return .inr (res, todo, some (i - 1, budget))
        let some (W, F) := candidate
          | res := { res with sourceSample := true }
            continue
        let extra := if budget > 0 && Wit.race P W F then P.tearCandidates W budget else []
        budget := budget - extra.length
        for candidate in none :: extra.map some do
          let admitted := match candidate, tabs with
            | some R, some S => P.admitStep S [] R
            | none, _ => [(W, F)]
            | _, _ => []
          for (W, F) in admitted do
            -- what it gives first, so a replay cut short by a bound loses none of it
            if sched && !firsts.contains (W.R.rf, W.R.co, W.R.sc) then
              if let some paths := g.runsOn La dom P abs W (W.number P (conds.getD [])) then
                res := found res W F paths
                if need res then return .inl { res with stopped := true, programs := seen.length }
            let (gs, gap', o', p') := growAll La dom (some (replay W)) warps fuel maxProgs
            res := { res with opened := res.opened || o', pastOpen := res.pastOpen || p' }
            if let some w := gap' then
              res := { res with gap := some w }
              break
            -- a realization holding the outcome regrows first (an order only)
            todo := if (conds.map fun cs => cs.all (P.holds W F)).getD false then gs ++ todo else todo ++ gs
            -- a speculated program's realization also regrows keeping the speculated values, to explore only (its
            -- executions are decided on the realization's own values, above): so a longer cycle closes link by link
            if !g.spec.isEmpty then
              let (gs', gap'', _, _) := growAll La dom (some ((replay W).keeping g.spec)) warps fuel maxProgs
              if let some w := gap'' then
                res := { res with gap := some w }
                break
              todo := todo ++ gs'
          if res.gap.isSome then break
        if res.gap.isSome then break
       return .inr (res, todo, none)
      later := later ++ [((0, if mix && sched then 32 else 0, []), rest)]
    if res.gap.isSome then break
    let some (g, P, abs) := grown[k]? | break
    let sched := La.scheduled (g.th.toList.map (·.recs.toList)) !g.failed
    -- the next program grown: its stall searches (`Prog.stalls`), each over its realizations in order; a stuck thread's
    -- prefix (`ended`) is no complete run and counts no hang. They run only where `progress` holds of what was found,
    -- else not (`stall`). Each realization of a stall's program whose values take a thread off its run's path (another
    -- program: a wait's condition read another value) is replayed. Once a hang found makes what was found meet `need`,
    -- the search stops before the other regrowths
    if g.past && !g.mayHang then pure () else if progress res then
      match P.stalls with
      | none =>
        res := { res with unwalked := true }
        if sched && !g.ended then res := { res with stall := res.stall <|> some "stall search undecided" }
      | some ss =>
        for (D, waits) in ss do
          if let some why ← tick { res with programs := seen.length } then
            return { res with gap := some why, programs := seen.length }
          let Q := P.sub D
          let done := P.rng.filter (D.getD · true)
          let open' := hasOpen P
          let step : Found R × List (GS R) := Id.run do
            let mut res := res
            let mut todo := todo
            -- the values read, as far as the threads can tell (`told`), of the realizations replayed so far: another
            -- with the same ones regrows the same programs, as one whose arrivals at a barrier come in another order
            let mut replayed : List (List Val) := []
            for candidate in Check.Prog.Sampled.mk Q do
              let some (W, F) := candidate
                | res := { res with sourceSample := true }
                  continue
              let vals := W.vs.toList.map told
              if replayed.contains vals then continue
              if let some paths := g.performs La dom P abs D W then
                -- another number of what is open may take a thread off this run's path
                if !res.opened && open' && (g.openMasks La Q (fun t i j => done.idxOf (abs t i j)) (fun t i j => P.fp (abs t i j)) (some F) W.R
                    fun t q => paths[t]?.bind (·.2[q - 1]?)).isNone then res := { res with opened := true }
                if sched && !g.ended && La.cancelsDone P D && P.stuckIn Q W waits then
                  res := { res with hangs := true, runs := res.runs ++
                    (g.hangRuns La P abs finals D waits W (paths.map (·.1)) (res.room "hang")) }
                  if need res then return ({ res with stopped := true }, todo)
                  if res.room "hang" == 0 then replayed := vals :: replayed
                continue
              replayed := vals :: replayed
              let (gs, gap', o', p') := growAll La dom (some (g.replay P abs D W)) warps fuel maxProgs
              res := { res with opened := res.opened || o', pastOpen := res.pastOpen || p' }
              if let some w := gap' then
                res := { res with gap := some w }
                break
              todo := todo ++ gs
            return (res, todo)
          res := step.1
          todo := step.2
          if res.stopped then return { res with programs := seen.length }
          if res.gap.isSome then break
      if res.gap.isSome then break
    else
      if !res.admits && !res.unwalked && P.stalls.all (!·.isEmpty) then res := { res with unwalked := true }
      if sched && !g.ended && !res.hangs then res := { res with stall := res.stall <|> some "stall search not run" }
    walked := k + 1
    -- speculate it: each read that took a number, at each other value one more write of a program value can give it
    -- (`placed`). Where that changes only the thread's states (`GS.alters`), each later read of the thread is also
    -- tried at each such value, so reads tested together are speculated together
    let reads := g.numReads.toArray
    let rd := readers [g]
    -- (σ, the next read, the states after each record from σ's first, on each path)
    let mut work : List (List (Nat × Nat × Nat × Val) × Nat × List (Array (TState R))) := [([], 0, [])]
    let mut inert : Std.HashSet (Nat × Nat) := {}
    while res.gap.isNone && !work.isEmpty do
      let (σ, x₀, xss) := work.head!
      work := work.tail
      for x in [x₀:reads.size] do
        let (t, i, j, fp, w) := reads[x]!
        if σ.any (·.1 != t) then continue
        -- a parameter's bytes, which no instruction writes (D-PWIN, `Front.Vars.locateIn`),
        -- hold their initial value in every run
        if fp.all La.param.contains then continue
        -- a read of a whole tensor map, a tile copy's of its map in memory (`AsyncOperand.map`), `tensormap.replace`'s or
        -- `tensormap.cp_fenceproxy`'s, takes only the values the program's writes give it: one more write of a program
        -- value would rebuild a map's 128 bytes from a piece of at most 16. A cut, as `dom`'s: a map that only a write
        -- grown from the map's own value gives is missed
        let line := do let s ← (← g.th[t]?).sts[i]?; (← La.envs[t]?).code[s.pc]?
        if line.any (fun (_, ins) => ins matches .tmapReplace .. | .cpFenceProxy ..) ||
            (((g.th[t]?).bind (·.recs[i]?)).bind (·.items[j]?)).any (fun
              | .inr (_, a) => (a.op.operand? matches some (.map ..)) | _ => false) then continue
        -- a read the program was grown speculating (`GS.spec`) at a value no write of it gives (`GS.offers`): one more
        -- write over that value (`placed`) would compose several writes' values
        if g.spec.any (fun (t', i', j', _) => t' == t && i' == i && j' == j) && !g.offers La fp (.num w) then continue
        -- a read in a later record, where on every path σ changed no register the code may read from
        -- there: it is as the read alone
        if let (some i₀, some iσ, some env, some gt) :=
            ((σ.map (·.2.1)).min?, (σ.map (·.2.1)).max?, La.envs[t]?, g.th[t]?) then
          if iσ < i then
            let s' := (gt.sts[i]?).getD gt.s
            let live := readsFrom env.code s'.pc
            if xss.all fun xs => let s := (xs[i - 1 - i₀]?).getD gt.s
                TState.same [] s s' && !live.any fun r => s.regs r != s'.regs r then continue
        -- out of thin air (D-NTA): a value the program gives nowhere, speculated alone at a load (not a
        -- read-modify-write, as an atomic's or a barrier's), that another thread's write gives back closes a cycle that
        -- may carry any value, of which the search tries `placed`'s (`Found.opened`). Where another value comes back,
        -- it is speculated next, three times, so that a cycle closing on some values alone, as `x = x | 5` on 7, is
        -- found from 2
        let load := (((g.th[t]?).bind (·.recs[i]?)).bind (·.items[j]?)).any (!Item.writes ·)
        if σ.isEmpty && !res.opened && load then
          let b := (fp.map La.bits).sum
          let fresh := fun u => !(0 :: 1 :: dom).contains u && u < 2 ^ b
          let mut u? := (List.range (dom.length + 3)).find? fresh
          for _ in [0:3] do
            let some u := u? | break
            if g.offers La fp (.num u) then break
            let rp := ({ threads := g.th, val := fun _ _ _ => none } : Replay R).keeping [(t, i, j, .num u)]
            let (gs, _, _, p') := growAll La dom (some rp) warps fuel maxProgs
            res := { res with pastOpen := res.pastOpen || p' }
            let others : List (GS R) :=
              gs.map fun g' => { g' with ws := g'.ws.filter (·.src.any fun (p : Pos) => p.1 != t) }
            if others.any (·.offers La fp (.num u)) then
              res := { res with opened := true }
              break
            u? := others.findSome? fun g' => g'.ws.toList.findSome? fun (w : GW) =>
              if w.fp == fp then (match w.v with | .num v => if v != u && fresh v then some v else none | _ => none)
              else none
        for v in placed (fp.map La.bits).sum w ((fp.head?.map (La.widthsAt ws)).getD []) dom do
          if v == w || (!σ.isEmpty && inert.contains (x, v)) then continue
          let σ' := σ ++ [(t, i, j, .num v)]
          let alt := g.alters La dom rd t (σ'.map fun (_, q, y, u) => (q, y, u))
          if alt matches .same then
            -- a value that alone changes nothing (the state after each line, `GT.sts`), in a record updating no data
            -- (`Item.updates`), reaches no register a line reads and no read of another record, so it changes nothing
            -- together with others either
            if σ.isEmpty && !(((g.th[t]?).bind (·.recs[i]?)).all (·.items.any Item.updates)) then
              inert := inert.insert (x, v)
            continue
          if specs ≥ specBound then
            res := { res with gap := some "speculation bound" }
            break
          specs := specs + 1
          if let .states xss' := alt then
            work := work ++ [(σ', x + 1, xss')]
            continue
          let rp := ({ threads := g.th, val := fun _ _ _ => none } : Replay R).keeping σ'
          let (gs, gap', o', p') := growAll La dom (some rp) warps fuel maxProgs
          res := { res with opened := res.opened || o', pastOpen := res.pastOpen || p' }
          if let some why := gap' then
            res := { res with gap := some why }
            break
          -- those whose writes can give the last speculated read its value,
          -- then those differing from `g` (`GS.differs`)
          let (yes, no) := gs.partition fun g' => g'.offers La fp (.num v)
          res := { res with polled := res.polled || no.any (·.polled) }
          todo := todo ++ yes ++ no.filter g.differs
        if res.gap.isSome then break
  -- the stall searches of the programs the loop did not walk whole (it ended at a gap or a bound)
  for (g, P, abs) in grown.toList.drop walked do
    if !g.mayHang || !La.scheduled (g.th.toList.map (·.recs.toList)) !g.failed then continue
    if let some why ← tick { res with programs := seen.length } then
      return { res with stall := res.stall <|> some why, programs := seen.length }
    if progress res then
      let (sampled, hang) := P.hangs
        (fun D W => La.cancelsDone P D && (g.performs La dom P abs D W).isSome) (sample := true)
      res := { res with sourceSample := res.sourceSample || sampled }
      match hang with
      | some (some (D, waits, W)) =>
        res := { res with hangs := true, runs := res.runs ++ if res.room "hang" == 0 then [] else
          ((g.performs La dom P abs D W).map fun paths =>
            g.hangRuns La P abs finals D waits W (paths.map (·.1)) (res.room "hang")).getD [] }
      | some none => pure ()
      | none => res := { res with stall := res.stall <|> some "stall search undecided" }
    else if !res.hangs then res := { res with stall := res.stall <|> some "stall search not run" }
    if need res then return { res with stopped := true, programs := seen.length }
  -- a paired lane's wait its caller does not try (`Launch.waits`): a hang that needs it is unsearched
  let untried := !La.waits.contains true && La.envs.any fun e => e.pair.isSome &&
    e.code.any fun (_, i) => i matches .dealloc .. | .relinquish
  return { res with programs := seen.length,
                    stall := res.stall <|> if untried && !res.hangs then some "a paired lane's wait not tried" else none }

end Lachesis
