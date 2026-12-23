import Model.Step

/-!
# Programs and their judgments

A program (`Prog`) gives each thread's environment and the launch's layout. `Prog.Executes` relates an execution to the
records its threads emit. The judgments are whether the program is undefined (`Prog.Undefined`), whether it hangs
(`Prog.Hangs`), whether it is safe (`Prog.Safe`) and whether some run completes (`Realizable`). Only `Undefined` counts
effects issued past a failure, none past a `trap` or a waiting CTA barrier the thread executes (`Prog.Past`).
-/

namespace Lachesis

set_option linter.unusedSectionVars false

variable {R L : Type} [DecidableEq R]

/-- Clear the fault for later effects (`Prog.Past`, D-UB). The bit records a meeting that `meetStep`
emitted without advancing the count. Count it so the next offer has its own instance (`Prog.Met`). -/
def TState.clearFault (s : TState R) : TState R := { s with meets := s.meets + s.fault.toNat, fault := false }

/-- Whether PTX lets nothing after the instruction begin before it completes: a `trap`, which aborts execution
(S:46393–46405), and a CTA barrier's `.sync` or `.red`, which "guarantees that no new memory access is requested by this
thread before the barrier completes" (S:26714–26716). PTX says so of no other instruction that waits for other threads:
`barrier.cluster.wait` guarantees that earlier accesses of the cluster are visible once it completes (S:26921–26924), and
after a warp collective or `bar.warp.sync` the thread is "resuming execution" (S:17324–17326, S:26852–26854); neither
holds back an access independent of what came before (S:7528–7533). -/
def Instr.holds : Instr R → Bool
  | .trap => true
  | .bar _ _ f => f != .arrive
  | _ => false

/-! ## Executions of a program

An execution of records has their events, each once (`Prog.Executes`). The records are the threads' runs,
with any effects issued past a failure included when judging whether the failure can be reached (`Prog.Undefined`).

Three things are judged of a program: whether an admitted execution reaches a state where no step is valid
(`Prog.Undefined`); whether runs stopped anywhere stall (`Prog.Hangs`); and whether it is safe (`Prog.Safe`): not
undefined, every run bounded, nothing going wrong in runs stopped anywhere (`Exec.Wrong`), no complete run faulty
(`Exec.Faulty`), and no hang. -/

/-- Consecutive steps in sequential instruction order (S:7219–7222), emitting the given records. -/
def RunBy (next : TState R → StepOut L → TState R → Prop) : TState R → List (StepOut L) → TState R → Prop
  | s, [], s' => s' = s
  | s, r :: rs, s'' => ∃ s', next s r s' ∧ RunBy next s' rs s''

/-- A run of the thread relation in program order (S:7219–7222), from its first state to its last. -/
def Run (env : Env R L) := RunBy (Valid env)

/-- An event of a program's execution, named by its position: a location's initial value (each byte's, S:6873–6876);
event `j` of stage `k` of record `i` of thread `t`; or event `j` of unit `u` of record `i` of thread `t`. -/
inductive Name (Th L : Type)
  | init (l : L)
  | own (t : Th) (i k j : Nat)
  | unit (t : Th) (i u j : Nat)
  deriving DecidableEq

/-- A program: each thread's environment and CTA, each CTA's cluster, each location's initial value, the layout (each
location's space and home CTA), and what a `try_cancel`'s response says. A program of several launches (`host`) has the
threads of all of them, each launch with its own CTAs, clusters and words, over one global memory; without `host` it is
one launch's. -/
structure Prog (Th Cta Clu L R : Type) (host : HostProgram Clu L := {}) where
  env : Th → Env R L
  cta : Th → Cta
  clu : Cta → Clu
  init : L → Val
  space : L → Space
  home : L → Cta
  /-- What a `try_cancel`'s response says: PTX's "16-byte opaque value" (S:30373–30376) as the front end lays it out
  (D75, `Front.clcAnswer`). `none` means no response of this launch; `some none`, the request failed; `some (some c)`,
  it cancelled cluster `c` (S:30342–30343). There is no default: a run past a request answered `none` is not scheduled
  (`Scheduled`), so every program states its launch's responses; a decoded program's are the front end's
  (`Front.clcAnswer`, `KLaunch.prog`). -/
  answer : Nat → Option (Option Clu)

variable {Th Cta Clu : Type} [Inhabited Cta]

/-- The identities of a program's executions: a record is a thread's and its position in the thread's run. -/
abbrev ids (Th Cta Clu L : Type) (host : HostProgram Clu L := {}) [Inhabited Cta] : Ids :=
  { Th, Rec := Th × Nat, Cta, Clu, Loc := L, host }

/-- Event `j` of stage `k` of record `i` of thread `t`, if the runs have it. -/
def ownAt (runs : Th → List (StepOut L)) (t : Th) (i k j : Nat) : Option (Ev L) :=
  ((runs t)[i]?).bind fun r => (r.own[k]?).bind (·[j]?)

namespace Prog

variable {host : HostProgram Clu L} (P : Prog Th Cta Clu L R host) (runs : Th → List (StepOut L))

/-- The event at a position of the runs, naming events by position; none past the runs. Unit `u`'s issuer is its
record's `u`th event of stage 0, since a step's record with unit work begins with one issue per unit
(`Proofs/Kit/StepFacts.lean`'s `Prog.Executes.issuer`). A copy's source is its unit's event at the position it names. -/
def evAt : Name Th L → Option (Event (ids Th Cta Clu L host) (Name Th L))
  | .init l => some (.init l (P.init l))
  | .own t i k j => (ownAt runs t i k j).map (.own t (t, i) k)
  | .unit t i u j => ((runs t)[i]?).bind fun r => ((r.unit[u]?).bind (·[j]?)).map fun b =>
    .unit (.own t i 0 u) ⟨b.fp, b.op.mapR (.unit t i u)⟩

/-- An execution of the given records has their events, each once (`name`), the records in each thread's
order and the program's layout. Its reads-from and coherence are its own (S:7210–7222). -/
def Executes {E : Type} (G : Exec (ids Th Cta Clu L host) E) : Prop :=
  ∃ name : E → Name Th L, Function.Injective name ∧ (∀ n, (P.evAt runs n).isSome → ∃ e, name e = n) ∧
    (∀ e, P.evAt runs (name e) = some ((G.ev e).mapE name)) ∧ (G.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2) ∧
    G.cta = P.cta ∧ G.clu = P.clu ∧ G.space = P.space ∧ G.home = P.home ∧ G.answer = P.answer

/-- Record `i` of thread `t` cancelled the launch of cluster `c` (S:30336–30344): one of its issues is a `try_cancel`'s
whose response says so (`AsyncOp.tryCancel`, `answer`). -/
def Cancels (t : Th) (i : Nat) (c : Clu) : Prop :=
  ∃ r j, ownAt runs t i 0 j = some (.issue (.tryCancel r)) ∧ P.answer r = some (some c)

/-- **The scheduler**, read off the runs. Each response is one the launch can give (`answer`), naming a cluster of the
request's own launch, "from the same grid". A cancelled cluster "has not started running yet" (S:30336–30337), so its
threads have no record. And "no other successful response from other clusterlaunchcontrol.try_cancel operations from the
same grid will contain that id" (S:30342–30344), so no other record cancels it. Which cluster a request cancels, and
whether it fails, PTX leaves open, and so does this definition. -/
def Scheduled : Prop :=
  (∀ t i j r, ownAt runs t i 0 j = some (.issue (.tryCancel r)) → (P.answer r).isSome) ∧
  (∀ t i c, P.Cancels runs t i c → host.launch c = host.launch (P.clu (P.cta t))) ∧
  ∀ t i c, P.Cancels runs t i c →
    (∀ t' i', P.Cancels runs t' i' c → t' = t ∧ i' = i) ∧ ∀ t', P.clu (P.cta t') = c → runs t' = []

/-- **The grid ran** (S:1707–1710: a kernel "is executed as a batch of threads organized as a grid of clusters"):
each thread's run is a run of its thread relation from the initial state that has exited, unless a request cancelled
its cluster's launch (S:30336–30337), the one way a cluster of the grid does not run. -/
def Complete : Prop :=
  ∀ t, ∃ s, Run (P.env t) (P.env t).start (runs t) s ∧ (Exited (P.env t) s ∨ ∃ t' i, P.Cancels runs t' i (P.clu (P.cta t)))

/-- **The warp instances**, read off the runs: every meeting reads the instance its location names. Lane `q` offers `o`
there exactly when a thread of lane `q` has a meeting there offering `o`. In a prefix of the runs, a lane not there yet
offers nothing, but a wait that returned has counted every participant's arrival (`Step.syncEvs`). -/
def Met : Prop :=
  ∀ t i k j l x ins, ownAt runs t i k j = some (.meet l x ins) → ∀ (q : Fin 32) o, ins q = some o ↔
    ∃ t' i' k' j' y, ownAt runs t' i' k' j' = some (.meet l o y) ∧ (P.env t').lane = q

/-- **Runs of the threads** from their initial states, stopped anywhere. The meetings read the instances
of these runs (`Met`) and no thread of a cancelled cluster runs (`Scheduled`, S:30336–30337). `Hangs` and the bounds and
faults in `Safe` use these runs. `Undefined` checks `Met` and `Scheduled` on all issued records. -/
def Runs : Prop := (∀ t, ∃ s, Run (P.env t) (P.env t).start (runs t) s) ∧ P.Met runs ∧ P.Scheduled runs

/-- No valid step before exit, for example at a misaligned access (S:5611–5614) or an unset register (D82). -/
def NoStep (env : Env R L) (s : TState R) : Prop :=
  ¬Exited env s ∧ ∀ r y, ¬Valid env s r y

/-- A run leaves a thread where no step is valid, as at a `trap` (S:46393–46405). -/
def Stuck : Prop :=
  ∃ t s, Run (P.env t) (P.env t).start (runs t) s ∧ NoStep (P.env t) s

/-- The line at `s` has a step once registers never written hold numbers: with no step at `s`, only a missing number stops
it (D82). -/
def Wanting (env : Env R L) (s : TState R) : Prop :=
  ∃ regs r b, (∀ d n, s.regs d = some n → regs d = some n) ∧ Valid env { s with regs } r b

/-- **Effects past an undefined instruction**, solely for determining whether execution can reach it.
Nothing follows an instruction that holds what is after it until it completes (`Instr.holds`), where the thread executes
it, its guard holding: where it failed, it has not completed. One whose guard register was never written is a failure like any
other (D82). Past any other failure, count any recorded meeting when clearing its fault (`TState.clearFault`), fall
through or take a successor of the same line, and let each register the line writes (`Instr.dsts`) hold any number: a machine
that runs the line leaves one there. Where only a register never written stops the line (`Wanting`), it may leave none
too: ptxas gives such a register no value of its own, and each use of a copy of it another (T1000, T1001). All other state
is preserved.

Departure from PTX (choice, both): D-UB. When judging whether a thread reaches a failure, include effects issued past it,
though none past a `trap` or a waiting CTA barrier it executes. Crossing a state with no valid step (`NoStep`) adds no
event; a meeting recorded before its checks fail keeps its record, and another line of the same PTX instruction its own.
This can count dependent effects (D-NTA), such as a store guarded by a value a cycle of failures supplies. A fault
requiring the failed line's own access can still be missed. PTX: S:5611–5614, S:7474–7477, S:7506–7533, S:26714–26716,
S:46393–46405. Basis: the B300 issued the independent store before the load's first use and faulted in all 50 runs of
mlc-ai/tx-verify#9 arm 2 (`litmus/memory/lb-relaxed-gpu-load-feeds-misaligned-shared-store-two-ctas`); ptxas issues such a
store before a `shfl`, `vote`, `redux`, `ldmatrix` or `stmatrix` that uses the load, never before a waiting CTA barrier
that does (open corner in `SURFACE.md`: a collective reading a register never written); a thread that failed an assert never ran its next instruction on the B300, H200 or A100 (T1135,
`hardware/index/collectives-exit.md`), and lanes of a warp at two aligned barriers hang or fault
(`hardware/index/collectives-aligned.md`). -/
def Past (env : Env R L) (s u : TState R) : Prop :=
  u = { s.clearFault with pc := u.pc, regs := u.regs } ∧
    (u.pc = s.adv.pc ∨ ∃ a r b, a.pc = s.pc ∧ Valid env a r b ∧ u.pc = b.pc) ∧
    ∃ g i, env.code[s.pc]? = some (g, i) ∧ (i.holds → g.eval env s ≠ some true) ∧
      ∀ d, if d ∈ i.dsts then (u.regs d).isSome ∨ Wanting env s else u.regs d = s.regs d

/-- Later effects (D-UB, S:7506–7533) stop anywhere. A no-step adds no event. A meeting that reached it remains. -/
def Later (env : Env R L) (s : TState R) (rs : List (StepOut L)) : Prop :=
  ∃ z, RunBy (fun a r b => Valid env a r b ∨ NoStep env a ∧ r = ⟨[], []⟩ ∧ Past env a b) s rs z

/-- **The program is undefined** when an admitted execution reaches a thread with no valid step.
Each thread runs up to its first failure or stops earlier. Only at a failure may it have issued
later effects (`Later`, D-UB, S:7506–7533). Meetings, scheduling and memory see all issued records. -/
def Undefined : Prop :=
  ∃ runs, P.Stuck runs ∧ ∃ issued,
    (∀ t, ∃ s tail, Run (P.env t) (P.env t).start (runs t) s ∧ issued t = runs t ++ tail ∧
      (tail = [] ∨ NoStep (P.env t) s ∧ Later (P.env t) s tail)) ∧
    P.Met issued ∧ P.Scheduled issued ∧
      ∃ (E : Type) (G : Exec (ids Th Cta Clu L host) E), P.Executes issued G ∧ G.Admitted

/-- **The program hangs**: runs of its threads (`Runs`) have an execution that stops for good at the done events `D`,
the devices holding the clusters `R` (`Exec.HangAt`, which admits the done events; the execution itself need not be
admitted), and every thread whose events are all done has exited or had its cluster cancelled by a done request. So a
thread that merely stopped early, or never started, is not where a run stops for good; nor is a thread of a cluster that
a request not yet made would cancel, since a cluster not cancelled starts (D-FAIR; S:30336–30337 cancels only "a cluster
that has not started running yet"). A thread waiting forever is where a run stops, whatever follows its wait (a `trap`,
or a step never valid). A thread looping forever without waiting is not (`Exec.HangAt`, D-FAIR): `Hangs` states no
livelock, which `Safe`'s bound excludes. -/
def Hangs : Prop :=
  ∃ runs, (P.Met runs ∧ P.Scheduled runs) ∧ ∃ (E : Type) (G : Exec (ids Th Cta Clu L host) E) (D : E → Prop) (R : Clu → Prop),
    P.Executes runs G ∧ G.HangAt D R ∧
    ∀ t, ∃ s, Run (P.env t) (P.env t).start (runs t) s ∧ ((∀ e, G.thOf e = some t → D e) → Exited (P.env t) s ∨
      ∃ e t' q r, D e ∧ G.ev e = .own t' q 0 (.issue (.tryCancel r)) ∧ P.answer r = some (some (P.clu (P.cta t))))

/-- **A safe program**, under D-FAIR (`Exec.HangAt`). Nothing is undefined (`Undefined`). Some `n` bounds every admitted
execution of runs of the threads (`Runs`): each thread has made at most `n` steps, nothing has gone wrong
(`Exec.Wrong`), and, where the runs are complete, nothing is faulty (`Exec.Faulty`). The faults judged only on complete
runs are a remote access outside its CTA's lifetime and an object held at the end, since a run stopped early would show
them even where its later steps would avoid them. And the program does not hang (`Hangs`). Everything else reads runs
stopped anywhere, so a fault or hang that no complete run reaches is seen, such as one past a wait that never answers,
at a line no run passes. The bound makes a fair run end or wait. A loop that never waits and never ends, including a
loop polling another thread that the front end does not recognize as a wait (`Front/Loop.lean`), has admitted runs of
every length (a prefix of a run is one), so its program is never safe, though `Hangs` states no livelock. That a
complete run exists (`Realizable`), what it outputs, and that the program's widths are its threads' (`Launch`, which
every kernel launch meets: `Proofs/Kit/Launch.lean`) are stated beside this definition, not in it. -/
def Safe : Prop :=
  ¬P.Undefined ∧
    (∃ n, ∀ runs, P.Runs runs →
      ∀ (E : Type) (G : Exec (ids Th Cta Clu L host) E), P.Executes runs G → G.Admitted →
        (∀ t, (runs t).length ≤ n) ∧ ¬G.Wrong ∧ (P.Complete runs → ¬G.Faulty)) ∧
    ¬P.Hangs

end Prog

/-- **A complete run exists**: complete runs of the threads (`Prog.Complete`, `Prog.Runs`) with an admitted execution.
Beside `Prog.Safe`, which every execution meets, it keeps a claim about executions from holding of none. -/
def Realizable {host : HostProgram Clu L} (P : Prog Th Cta Clu L R host) : Prop :=
  ∃ runs, P.Complete runs ∧ P.Runs runs ∧
    ∃ (E : Type) (G : Exec (ids Th Cta Clu L host) E), P.Executes runs G ∧ G.Admitted

end Lachesis
