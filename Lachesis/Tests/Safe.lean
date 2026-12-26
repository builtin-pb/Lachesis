import Tools.Runner
import Proofs.Kit.Real
import Proofs.Kit.Witness
import Proofs.Kit.Round
import Proofs.Kit.Loops

/-!
# A safe program (`Prog.Safe`), decided on small programs

`Prog.Safe` (`Model/Prog.lean`): some `n` such that every admitted execution of what the threads issue, stopped anywhere,
has at most `n` steps a thread, nothing gone wrong (`Exec.Wrong`, a line that failed included), and, its runs complete,
nothing faulty (`Exec.Faulty`); and nothing hangs (`¬P.Hangs`, over runs stopped anywhere): no runs have an
execution stalled at a set `D` of the events done (`Exec.HangAt D`) in which each thread whose events are all in `D` has
exited. Each program below fails one part, or passes all.

Decided in Lean, over the model's definitions (`b3`, `b1`, `e1` and `a1` each a bad program's test as `Proofs/Kit/Witness.lean`
states it: the program, its witness `w`, its claim checked by `native_decide`):
* `loop_unbounded`: `L: bra L` has admitted executions of runs of every length (`loop_admitted`: only the initial
  value), so it is not safe;
* `lifetime_before_exit`: in any execution where a remote access's home CTA has no exit, `OutsideLifetime` holds, so every run
  of a correct program stopped after a remote store and before its peer's exit shows it: judged there, every program
  writing a peer's shared memory would be faulty (why `OutsideLifetime` and `Leak` are judged on complete runs only);
* `leak_before_dealloc`: likewise for Tensor Memory held while the allocator's last state holds a unit;
* `b3_not_safe`: lane 0 reaches a `shfl.sync` whose mate, lane 1, has exited; an exited lane
  never arrives (D-EX), so the meeting's word never counts it: the runs stopped at the shuffle (whose line fails, its
  source lane offering nothing: `B3.fails`) have an execution stalled at all but its wait (`B3.hangs`), lane 0 not
  exited, lane 1 exited;
* `b1_not_safe`: likewise at `bar.warp.sync`, followed by a store of a never-written
  register, which no step passes (`B1.stuck`): the run never completes, and the stall is found over runs stopped
  anywhere;
* `e1_not_safe`: thread 0 loads `x`, branches past `b3`'s shuffle on 1 and reaches it on
  0; thread 32 stores 1 to `x`. The run reading 0 stalls at the shuffle (`E1.hangs`); the run reading 1 completes,
  with an admitted execution (`E1.completes`);
* `a1_not_safe`, by the race, not the bound: the runs where threads 0 and 32 have stored `z` and
  thread 1 (`L: bra L`) has not started have an admitted execution (`A1.race`) in which the two stores race
  (`Exec.Race`), so `¬G.Wrong` fails;
* `peer_safe` (`peer_awaited`'s program, its `mov` folded into `mapa`'s operand): a cluster of two CTAs, one thread
  each. Rank 0 stores 0 to its shared word `s`, releases `started` at cluster scope, and polls `s` (acquire, cluster)
  until it reads 1, then exits; rank 1 polls `started` until 1, then stores 1 to rank 0's `s` through `mapa`
  (`st.relaxed.cluster.shared::cluster`). Every admitted execution of runs stopped anywhere has at most 4 steps a thread
  and nothing wrong: the plain store and the remote store are ordered through the release that rank 1's wait reads
  (`base_hand`: the wait answers on 1, which no initial byte holds); every other two accesses of a byte are of one
  thread or both strong at cluster scope (`ordered_pair`); `s`'s loads follow the plain store, so none reads leftover
  contents (`not_init_src`). Where the runs are complete, the remote store lies within CTA 0's lifetime (the plain store
  reaches it, and rank 0's wait reads it before its exit). No run stalls (`no_hang`). The hand-off the other way round
  (rank 1 stores into rank 0's `s`, then releases a flag; rank 0 polls the flag, loads `s` and exits) is not safe
  (`peer_unstarted`): no event of CTA 0 precedes the remote store, so `InLifetime`'s first conjunct fails ("the shared
  memory of the peer CTA exists before communicating with it", S:1666–1669).

The warp collectives are hand-built on the full membermask: the front end refuses a partial one, and the launch's lanes
(`Env.lanes`, `Env.peers`) name the litmus texts' participants, lanes 0 and 1.

Decided through the checker (`Runner.summary`: the faults found in admitted executions of complete runs, a hang, an
undefined program, and whether the outcome is admitted; untrusted counterparts of the model's definitions):
* `hang_no_arrival`: an mbarrier wait no arrival completes hangs, and the outcome every complete run gives is not
  admitted, so no admitted execution of a complete run exists: read over those only, a hang part would call this
  program safe;
* `hang_then_stuck`, `branch_hang`: the same wait, then a read of a never-written register (no complete run exists);
  and thread 0 loading `x`, storing and exiting on 0, taking that wait and stuck line on 1, thread 32 storing 1 to `x`
  (the hang beside an admitted complete run). Read over complete runs only, `Safe` would say nothing of either;
  `¬P.Hangs` reads runs stopped anywhere and rejects both, as `b1_not_safe` and `e1_not_safe` prove of the same
  shapes over the model;
* `undefined_operand`: a never-written register read is undefined;
* `peer_exited`: a remote store whose destination CTA may exit first is faulty at the end (`lifetime`);
* `peer_awaited`: the destination polls for the store before it exits: no fault, hang or undefined line found;
* `peer_unstarted`: rank 1 stores into rank 0's word, then releases a flag rank 0 polls: faulty (`lifetime`);
* `window_query`, `window_no_query`: one thread's program (init, arrive, a one-shot parity query, arrive) is clean on
  complete runs, and runs stopped anywhere are prefixes of each thread's run, which reach the second arrival only past
  the query: `Safe` does not reject it. Open: its fault is `UnwaitedPhase`'s reading, kept open (`window_query`). Without the
  query the second arrival faults.
-/

namespace Lachesis.SafeTests

open Lachesis Lachesis.Front Runner

set_option linter.unusedSectionVars false

/-! ## An endless branch: not bounded -/

/-- One thread whose one line branches to itself. -/
def loopEnv : Env Reg Unit := { noLaunch with code := [(none, .bra 0)] }

/-- The program of that one thread. -/
def loopProg : Prog Unit Unit Unit Unit Reg :=
  { env := fun _ => loopEnv, cta := fun _ => (), clu := fun _ => (), init := fun _ => .leftover,
    space := fun _ => .global, home := fun _ => (), answer := fun _ => none }

/-- `loopProg`'s code holds no `try_cancel`. -/
theorem loop_noCancel : ∀ t, (loopProg.env t).NoCancel := by
  intro t g a mb cm h; simp [loopProg, loopEnv] at h

/-- The branch steps from the start back to the start, emitting the empty record. -/
theorem loop_valid : Valid loopEnv loopEnv.start ⟨[], []⟩ loopEnv.start :=
  ⟨.all, .all, by rfl⟩

/-- `n` steps of the branch are a run from the start. -/
theorem loop_run (n : Nat) : Run loopEnv loopEnv.start (List.replicate n ⟨[], []⟩) loopEnv.start := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨_, loop_valid, ih⟩

/-- The runs of `n` branches. -/
def loopRuns (n : Nat) : Unit → List (StepOut Unit) := fun _ => List.replicate n ⟨[], []⟩

/-- Their records start no unit. -/
theorem loop_units (n : Nat) : ∀ t, ∀ r ∈ loopRuns n t, r.unit = [] := fun _ r hr => by
  simp only [loopRuns, List.mem_replicate] at hr
  rw [hr.2]

/-- Their records hold no event. -/
theorem loop_own (n : Nat) (t : Unit) (i k j : Nat) : ownAt (loopRuns n) t i k j = none := by
  unfold ownAt loopRuns
  rw [List.getElem?_replicate]
  split <;> rfl

/-- So each event of their executions is an initial value. -/
theorem loop_node (n : Nat) (e : Real.Node (loopRuns n)) : ∃ l, e = ⟨.init l, trivial⟩ := by
  obtain ⟨nm, h⟩ := e
  cases nm with
  | init l => exact ⟨l, rfl⟩
  | own t i k j => simp [Real.Good, loop_own] at h
  | unit _ _ _ => exact absurd h (Real.not_unit (loop_units n))

/-- The runs' execution at rank 0 (`Real.X`): only the initial value. -/
noncomputable abbrev loopX (n : Nat) := Real.X loopProg (loopRuns n) (fun _ => 0)

theorem loop_ev (n : Nat) (e : Real.Node (loopRuns n)) : ∃ l, (loopX n).ev e = .init l .leftover := by
  obtain ⟨l, rfl⟩ := loop_node n e
  exact ⟨l, rfl⟩

theorem loop_init (n : Nat) (e : Real.Node (loopRuns n)) : (loopX n).IsInit e :=
  let ⟨l, h⟩ := loop_ev n e
  ⟨l, _, h⟩

/-- **The runs of `n` branches have an admitted execution**: it holds only the initial value. -/
theorem loop_admitted (n : Nat) : loopProg.Executes (loopRuns n) (loopX n) ∧ (loopX n).Admitted := by
  refine ⟨Real.executes (P := loopProg) (fun t r hr => StepOut.Closed.of_nil (loop_units n t r hr)) _, ?_⟩
  · refine Real.admitted (fun _ => rfl) (fun e hi => absurd (loop_init n e) hi) (fun a b _ hab => ?_)
      (fun a b h => ?_) (Real.units_none (loop_units n)) (fun e h => ?_) (fun r a ha _ => ?_) (fun r _ hi => absurd (loop_init n r) hi)
    · obtain ⟨⟨⟩, rfl⟩ := loop_node n a
      obtain ⟨⟨⟩, rfl⟩ := loop_node n b
      exact absurd rfl hab
    · obtain ⟨l, hl⟩ := loop_ev n a
      obtain ⟨t, r, r', k, k', x, y, ha, -⟩ := h
      rw [hl] at ha; cases ha
    · obtain ⟨l, hl⟩ := loop_ev n e
      obtain ⟨t, r, k, s, he⟩ := h
      rw [hl] at he; cases he
    · obtain ⟨l, hl⟩ := loop_ev n r
      simp [Exec.acc?, hl] at ha

/-- Their meetings read their instances: they have none. -/
theorem loop_met (n : Nat) : loopProg.Met (loopRuns n) := fun t i k j _ _ _ h => by
  rw [loop_own] at h; cases h

/-- **`L: bra L` is not safe**: its admitted executions of runs stopped anywhere have runs of every length, so no `n`
bounds them. -/
theorem loop_unbounded : ¬loopProg.Safe := fun ⟨⟨n, h⟩, _⟩ => by
  have := (h (loopRuns (n + 1)) (Prog.runs_of loop_noCancel (fun _ => ⟨_, loop_run (n + 1)⟩) (loop_met (n + 1))).issued _ _
    (loop_admitted (n + 1)).1 (loop_admitted (n + 1)).2).1 ()
  simp [loopRuns] at this

/-! ## The two faults a stop before the end always shows -/

section Ends

variable {I : Ids} [I.One] {E : Type} {G : Exec I E}

/-- **A remote access before its home CTA's exit is outside the lifetime**: with no exit of the home CTA in the
execution, `InLifetime` has no exit to precede. -/
theorem lifetime_before_exit {y : E} {l : I.Loc} (hy : G.Remote y l)
    (hno : ∀ e, G.IsExit e → G.ctaOf e ≠ G.home l) : G.OutsideLifetime :=
  ⟨y, l, .inl hy, fun ⟨_, e, he, hc, _⟩ => hno e he hc⟩

/-- **Tensor Memory held before its `dealloc` is a leak**: the allocator's coherence-last state, an allocation
held. -/
theorem leak_before_dealloc {w : E} {ts : List TmemState} (hv : G.wv w = .tmem ts)
    (ht : ∃ t ∈ ts, ∃ k ∈ t.sizes, k ≠ 0) (hlast : ∀ w', ¬G.co w w') : G.Leak :=
  ⟨w, by simpa [hv, Val.owed] using ht, hlast⟩

end Ends

/-! ## Programs decided through the checker -/

def hangNoArrival : String :=
  "name one thread initializes an mbarrier of count 1 and waits for its phase 0, which no arrival completes\nexpect unseen\nprogram bad\ndecl .global .u32 out;\nlocal .shared .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  L0:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra L0;\n  st.global.u32 [out], 1;\nfinal out = 1\n"

def undefinedOperand : String :=
  "name a thread adds 1 to a register nothing wrote\nexpect unseen\nprogram bad\ndecl .global .u32 out;\nthread 0 0\n  add.u32 %r1, %r2, 1;\n  st.global.u32 [out], %r1;\nfinal out = 1\n"

def peerExited : String :=
  "name rank 0 stores into rank 1's shared word, which may have exited\nexpect bad\ngrid 2\ncluster 2\nlocal .shared .u32 s;\nthread 0 0\n  mov.u32 %r4, s;\n  mapa.shared::cluster.u32 %r5, %r4, 1;\n  mov.u32 %r1, 1;\n  st.shared::cluster.u32 [%r5], %r1;\nthread 1 0\n  mov.u32 %r1, 0;\n"

def peerAwaited : String :=
  "name rank 1 stores into rank 0's shared word, and rank 0 polls it until it reads the store before exiting\nexpect allowed\nprogram clean\ngrid 2\ncluster 2\ndecl .global .u32 started;\nlocal .shared .u32 s;\nthread 0 0\n  st.shared.u32 [s], 0;\n  st.release.cluster.global.u32 [started], 1;\n  L0:\n  ld.acquire.cluster.shared::cta.u32 %r0, [s];\n  setp.ne.u32 %p0, %r0, 1;\n  @%p0 bra L0;\n  exit;\nthread 1 0\n  L1:\n  ld.acquire.cluster.global.u32 %r1, [started];\n  setp.ne.u32 %p1, %r1, 1;\n  @%p1 bra L1;\n  mov.u32 %r2, s;\n  mapa.shared::cluster.u32 %r3, %r2, 0;\n  st.relaxed.cluster.shared::cluster.u32 [%r3], 1;\n"

def peerUnstarted : String :=
  "name rank 1 stores into rank 0's shared word, then releases a flag; rank 0 polls the flag, then loads the word\nexpect bad\ngrid 2\ncluster 2\ndecl .global .u32 flag;\nlocal .shared .u32 s;\nthread 0 0\n  L0:\n  ld.acquire.cluster.global.u32 %r1, [flag];\n  setp.ne.u32 %p1, %r1, 1;\n  @%p1 bra L0;\n  ld.shared.u32 %r2, [s];\nthread 1 0\n  mov.u32 %r2, s;\n  mapa.shared::cluster.u32 %r3, %r2, 0;\n  st.shared::cluster.u32 [%r3], 1;\n  st.release.cluster.global.u32 [flag], 1;\n"

def windowQuery : String :=
  "name one thread: init an mbarrier of count 1, arrive (phase 0), one parity-0 test_wait, arrive (phase 1)\nexpect unseen\ndecl .global .u32 out;\nlocal .shared .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.shared::cta.b64 %rd1, [bar];\n  mbarrier.test_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  mbarrier.arrive.shared::cta.b64 %rd2, [bar];\n  selp.u32 %r1, 1, 0, %p1;\n  st.global.u32 [out], %r1;\nfinal out = 1\n"

def windowNoQuery : String :=
  "name one thread: init an mbarrier of count 1, arrive (phase 0), arrive (phase 1) with no query between\nexpect unseen\ndecl .global .u32 out;\nlocal .shared .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  mbarrier.arrive.shared::cta.b64 %rd1, [bar];\n  mbarrier.arrive.shared::cta.b64 %rd2, [bar];\n  st.global.u32 [out], 1;\nfinal out = 1\n"

def hangThenStuck : String :=
  "name one thread waits for an mbarrier phase no arrival completes, then adds 1 to a register nothing wrote\nexpect unseen\nprogram bad\ndecl .global .u32 out;\nlocal .shared .b64 bar;\nthread 0 0\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  L0:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra L0;\n  add.u32 %r1, %r2, 1;\n  st.global.u32 [out], %r1;\nfinal out = 1\n"

def branchHang : String :=
  "name branch to a never-completed wait followed by a never-written register\nexpect unseen\nblock 64\ndecl .global .u32 x;\ndecl .global .u32 out;\nlocal .shared .b64 bar;\nthread 0 0\n  ld.relaxed.gpu.global.u32 %r0, [x];\n  setp.eq.u32 %p0, %r0, 1;\n  @%p0 bra H;\n  st.global.u32 [out], 1;\n  exit;\n  H:\n  mbarrier.init.shared::cta.b64 [bar], 1;\n  L0:\n  mbarrier.try_wait.parity.shared::cta.b64 %p1, [bar], 0;\n  @!%p1 bra L0;\n  add.u32 %r1, %r2, 1;\n  st.global.u32 [out], %r1;\nthread 0 32\n  st.relaxed.gpu.global.u32 [x], 1;\nfinal out = 1\n"

/-- A hang, and no admitted execution of a complete run: read over admitted executions of complete runs only, the hang
part would call this program safe; `¬P.Hangs` over runs stopped anywhere rejects it. -/
theorem hang_no_arrival : summary hangNoArrival = some (["hang"], false) := by native_decide

/-- A closed case: the wait's stall needs no complete run (the thread is stuck past the wait), and `Prog.Hangs` reads
runs stopped anywhere, so `Safe` rejects it; `b1_not_safe` proves the same shape over the model. -/
theorem hang_then_stuck : summary hangThenStuck = some (["hang"], false) := by native_decide

/-- A closed case: the hang, beside an admitted complete run (only the path that stores and exits completes); `Safe`
rejects it by `¬P.Hangs`, as `e1_not_safe` proves of the same shape over the model. -/
theorem branch_hang : summary branchHang = some (["hang"], true) := by native_decide

theorem undefined_operand : summary undefinedOperand = some (["undefined"], true) := by native_decide

theorem peer_exited : summary peerExited = some (["lifetime"], true) := by native_decide

theorem peer_awaited : summary peerAwaited = some ([], true) := by native_decide

/-- The store comes first and the release after it: no event of CTA 0 precedes the remote store, so it lies outside
CTA 0's lifetime (`InLifetime`, S:1666–1669). -/
theorem peer_unstarted : summary peerUnstarted = some (["lifetime"], true) := by native_decide

/-- Open (`UnwaitedPhase`'s reading, kept open): the one-shot query program is not rejected; its runs stopped anywhere reach
the second arrival only past the query. -/
theorem window_query : summary windowQuery = some ([], true) := by native_decide

theorem window_no_query : summary windowNoQuery = some (["window"], true) := by native_decide

/-! ## A warp collective whose mate has exited (`b3`): it hangs -/

namespace B3

/-- The word of the warp's instance of its first meeting (`Env.meet`), the one location (`z`, which no line accesses,
is left out). -/
inductive Loc | w
  deriving DecidableEq

instance : Inhabited Loc := ⟨.w⟩

/-- `%r1`, `%r2`, and the predicate `shfl.sync` writes where its text names none. -/
abbrev Reg := Fin 3

/-- `shfl.sync.idx.b32 %r2, %r1, 1, 31, 0x3`: the membermask names the lanes the launch holds. -/
def shfl : Instr Reg := .shfl .idx 1 2 (.reg 0) (.imm 1) (.imm 31) (.imm 3)

/-- Thread 0 (lane 0): `mov.u32 %r1, 1`, the shuffle, the end; thread 1 (lane 1): `exit`. One warp, its lanes 0 and 1
held (`wgLanes`), one CTA of one warp, one cluster of two threads, as `Prog.Launch` asks. -/
def env (t : Fin 2) : Env Reg Loc :=
  { code := if t = 0 then [(none, .alu .mov 0 [.imm 1]), (none, shfl), (none, .exit)] else [(none, .exit)],
    tid := t.val, locate := fun _ _ _ => none, wgLanes := 3, ctaSize := 32, cluSize := 2, leader := fun _ => 0, policy := cachePolicies.contains, bar := fun _ => .w,
    round := fun _ => .w, meet := fun _ _ => .w }

/-- The instance's word starts with no arrival (`Front.readLitmus`'s initial value of a meeting's word). -/
def P : Prog (Fin 2) Unit Unit Loc Reg :=
  { env, cta := fun _ => (), clu := fun _ => (), init := fun _ => .arrived 0, space := fun _ => .res,
    home := fun _ => (), answer := fun _ => none }

/-- The instance thread 0 meets: its own offer (line 1, the value 1), lane 1 absent. -/
def ins : Offers := fun q => if q = 0 then some ⟨1, 1⟩ else none

/-- What a lane is told at its meeting: the instance `ins`; its arrival reads no arrival, its wait its own one. -/
def told : Told := { Told.all with own := fun j => .arrived j, ins }

/-- The run stopped at the shuffle: thread 0's `mov` and shuffle (meeting `ins`; its arrival reads no arrival, its wait
its own one), thread 1's exit; the arrival reads the word's initial value and is coherence-after it. -/
def w : Cert.Witness (Fin 2) Loc Reg where
  steps t := if t = 0 then [.inl (.all, .all 1), .inl (told, .all)] else [.inl idle]
  rf := [(.init .w, .w, .own 0 1 0 1)]
  co := [(.init .w, .own 0 1 0 1)]
  sc := []

/-- **The shuffle fails**: `w`'s run of thread 0 holds a record that says its line failed, its source lane offering
nothing (D-SH). -/
theorem fails : ∃ rs s, Run (env 0) (env 0).start rs s ∧ ∃ r ∈ rs, r.fails = true := by
  obtain ⟨s, hs, -⟩ := Cert.run_runs (P := P) (w := w) (by native_decide) 0
  exact ⟨_, s, Cert.run_left rfl hs, by native_decide⟩

/-- **`b3` hangs** (`Prog.Hangs`, `w` checked): with all but thread 0's wait done (the word's initial value, thread 0's
meeting and arrival, thread 1's exit), the wait's count, 2 participants, fails on the one arrival its word's
coherence-last write, thread 0's own, counts (D-EX: lane 1's exit arrives nowhere); lane 1 has exited. -/
theorem hangs : P.Hangs := Cert.hangs_of (w := w) (done := [.init .w, .own 0 1 0 0, .own 0 1 0 1, .own 1 0 0 0])
  (vals := [(.own 0 1 1 0, .arrived 1)]) (by native_decide)

end B3

/-- **`b3` is not safe**: it hangs. -/
theorem b3_not_safe : ¬B3.P.Safe := fun h => h.2 B3.hangs

/-! ## A warp barrier whose mate has exited, then a line no step passes (`b1`): it hangs -/

namespace B1

/-- The word of the warp's instance of its first meeting (`Env.meet`), the one location (`z`, which the store would
write, is left out: the store never steps). -/
inductive Loc | w
  deriving DecidableEq

instance : Inhabited Loc := ⟨.w⟩

/-- `%r5`, which no line writes. -/
abbrev Reg := Fin 1

/-- Thread 0 (lane 0): `bar.warp.sync m`, on the full membermask (the litmus text's `0x3`, the lanes the launch holds:
`B3.shfl`), then `st.global.u32 [z], %r5`; thread 1 (lane 1): `exit`. One warp, its lanes 0 and 1 held (`wgLanes`), one
CTA of one warp, one cluster of two threads, as `Prog.Launch` asks. -/
def env (t : Fin 2) : Env Reg Loc :=
  { code := if t = 0 then [(none, .barWarp (.imm full)), (none, .st .weak (.sp .global) 4 (.imm 0) [.reg 0])]
      else [(none, .exit)],
    tid := t.val, locate := fun _ _ _ => none, wgLanes := 3, ctaSize := 32, cluSize := 2, leader := fun _ => 0, policy := cachePolicies.contains, bar := fun _ => .w,
    round := fun _ => .w, meet := fun _ _ => .w }

/-- The instance's word starts with no arrival (`Front.readLitmus`'s initial value of a meeting's word). -/
def P : Prog (Fin 2) Unit Unit Loc Reg :=
  { env, cta := fun _ => (), clu := fun _ => (), init := fun _ => .arrived 0, space := fun _ => .res,
    home := fun _ => (), answer := fun _ => none }

/-- The instance thread 0 meets: its own offer (line 0, the value 0), lane 1 absent. -/
def ins : Offers := fun q => if q = 0 then some ⟨0, 0⟩ else none

/-- What a lane is told at its meeting: the instance `ins`; its arrival reads no arrival, its wait its own one. -/
def told : Told := { Told.all with own := fun j => .arrived j, ins }

/-- The run stopped at the store: thread 0's barrier (meeting `ins`; its arrival reads no arrival, its wait its own
one), thread 1's exit; the arrival reads the word's initial value and is coherence-after it. -/
def w : Cert.Witness (Fin 2) Loc Reg where
  steps t := if t = 0 then [.inl (told, .all)] else [.inl idle]
  rf := [(.init .w, .w, .own 0 0 0 1)]
  co := [(.init .w, .own 0 0 0 1)]
  sc := []

/-- Thread 0 after the barrier: at the store, one meeting made. -/
def s1 : TState Reg := ({ (env 0).start with meets := 1 } : TState Reg).adv

/-- **The store has no step**: thread 0 reaches it (`w`'s run), and it reads `%r5`, which no line wrote (D82). The run
stops there for good: whatever follows the wait, the wait is where the thread waits (`Prog.Hangs`). -/
theorem stuck : (∃ rs, Run (env 0) (env 0).start rs s1) ∧ ∀ r s', ¬Valid (env 0) s1 r s' :=
  Witness.stuck_at (P := P) (w := w) (t := 0) (by native_decide) rfl rfl (by native_decide)

/-- **`b1` hangs** (`Prog.Hangs`, `w` checked): as `B3.hangs`, at the barrier's wait; the run never completes
(`stuck`). -/
theorem hangs : P.Hangs := Cert.hangs_of (w := w) (done := [.init .w, .own 0 0 0 0, .own 0 0 0 1, .own 1 0 0 0])
  (vals := [(.own 0 0 1 0, .arrived 1)]) (by native_decide)

end B1

/-- **`b1` is not safe**: it hangs, its run never completing (the store has no step, `stuck`). -/
theorem b1_not_safe : ¬B1.P.Safe := fun h => h.2 B1.hangs

/-! ## One path waits forever, the other completes (`e1`): it hangs -/

namespace E1

/-- The four bytes of `x` (global address 0) and the word of warp 0's instance of its first meeting. -/
inductive Loc | x (i : Fin 4) | w
  deriving DecidableEq

instance : Inhabited Loc := ⟨.w⟩

def locate (_ : Win) (al n : Nat) : Option Loc := if h : n % al = 0 ∧ n < 4 then some (.x ⟨n, h.2⟩) else none

def x4 : List Loc := [.x 0, .x 1, .x 2, .x 3]

/-- `%r1`, `%r2`, `%r3`, `%p2`, and the predicate `shfl.sync` writes where its text names none. -/
abbrev Reg := Fin 5

/-- The shuffle on the full membermask (the litmus text's `0x3`, the lanes the launch holds: `B3.shfl`). -/
def shfl : Instr Reg := .shfl .idx 1 4 (.reg 0) (.imm 1) (.imm 31) (.imm full)

def setp : AluOp := .setp .eq 32 false

/-- Thread 0 (tid 0): `mov.u32 %r1, 1; ld.relaxed.gpu.global.u32 %r3, [x]; setp.eq.u32 %p2, %r3, 1; @%p2 bra END;`
the shuffle, `END:` the end; thread 1 (tid 1): `exit`; thread 2 (tid 32, warp 1's lane 0):
`st.relaxed.gpu.global.u32 [x], 1`, the end. Warp 0 holds lanes 0 and 1, warp 1 lane 0 (`lanes`); one CTA of two warps,
one cluster of three threads, as `Prog.Launch` asks. -/
def env (t : Fin 3) : Env Reg Loc :=
  { code := if t = 0 then
        [(none, .alu .mov 0 [.imm 1]), (none, .ld (.strong .relaxed .gpu) (.sp .global) 4 [2] (.imm 0)),
         (none, .alu setp 3 [.reg 2, .imm 1]), (some (3, true), .bra 5), (none, shfl), (none, .exit)]
      else if t = 1 then [(none, .exit)]
      else [(none, .st (.strong .relaxed .gpu) (.sp .global) 4 (.imm 0) [.imm 1]), (none, .exit)],
    tid := if t = 2 then 32 else t.val, locate, wgLanes := 2 ^ 32 + 3, ctaSize := 64, cluSize := 3, leader := fun _ => 0, policy := cachePolicies.contains,
    bar := fun _ => .w, round := fun _ => .w, meet := fun _ _ => .w }

def init : Loc → Val
  | .x _ => .num 0
  | .w => .arrived 0

def space : Loc → Space
  | .x _ => .global
  | .w => .res

/-- `x` starts at 0 (`decl .global .u32 x;`), the instance's word with no arrival. -/
def P : Prog (Fin 3) Unit Unit Loc Reg :=
  { env, cta := fun _ => (), clu := fun _ => (), init, space, home := fun _ => (), answer := fun _ => none }

/-- The instance thread 0 meets: its own offer (line 4, the value 1), lane 1 absent. -/
def ins : Offers := fun q => if q = 0 then some ⟨4, 1⟩ else none

/-- What a lane is told at its meeting: the instance `ins`; its arrival reads no arrival, its wait its own one. -/
def told : Told := { Told.all with own := fun j => .arrived j, ins }

/-- The run reading 0: thread 0's `mov`, load, `setp`, branch not taken and shuffle (meeting `ins`, as `B3.w`), thread
1's exit, thread 2's store and exit; the load reads `x`'s initial bytes, the arrival the word's; the store is
coherence-after `x`'s. -/
def w : Cert.Witness (Fin 3) Loc Reg where
  steps t := if t = 0 then
      [.inl (.all, .all 1), .inl idle, .inl (.all, .all (setp.apply [0, 1])), .inl idle, .inl (told, .all)]
    else if t = 1 then [.inl idle] else [.inl idle, .inl idle]
  rf := x4.map (fun l => (.init l, l, .own 0 1 0 0)) ++ [(.init .w, .w, .own 0 4 0 1)]
  co := x4.map (fun l => (.init l, .own 2 0 0 0)) ++ [(.init .w, .own 0 4 0 1)]
  sc := []

/-- **The shuffle fails** on the path reading 0, as `B3.fails`. -/
theorem fails : ∃ rs s, Run (env 0) (env 0).start rs s ∧ ∃ r ∈ rs, r.fails = true := by
  obtain ⟨s, hs, -⟩ := Cert.run_runs (P := P) (w := w) (by native_decide) 0
  exact ⟨_, s, Cert.run_left rfl hs, by native_decide⟩

/-- **`e1` hangs** (`Prog.Hangs`, `w` checked): with all but thread 0's wait done (thread 0 read `x`'s initial 0 before
thread 2's store), the wait fails as `B3.hangs`'s; threads 1 and 2 have exited. The path that reads 1 completes
(`completes`); `Prog.Safe` reads runs stopped anywhere, so it sees this one. -/
theorem hangs : P.Hangs := Cert.hangs_of (w := w)
  (done := .init .w :: x4.map .init ++ [.own 0 1 0 0, .own 0 4 0 0, .own 0 4 0 1, .own 1 0 0 0, .own 2 0 0 0,
    .own 2 1 0 0]) (vals := [(.own 0 4 1 0, .arrived 1)]) (by native_decide)

/-- The run reading 1: thread 0's `mov`, load, `setp`, branch taken past the shuffle and exit, thread 1's exit, thread
2's store and exit; the load reads `x`'s bytes from the store, which is coherence-after `x`'s initial bytes. -/
def w1 : Cert.Witness (Fin 3) Loc Reg where
  steps t := if t = 0 then
      [.inl (.all, .all 1), .inl (.all (.num 1), .all), .inl (.all, .all (setp.apply [1, 1])), .inl idle, .inl idle]
    else if t = 1 then [.inl idle] else [.inl idle, .inl idle]
  rf := x4.map fun l => (.own 2 0 0 0, l, .own 0 1 0 0)
  co := x4.map fun l => (.init l, .own 2 0 0 0)
  sc := []

/-- **The path that reads 1 completes**: `w1`'s runs are complete, with an admitted execution (checked,
`Cert.admits`): the hang lies beside an admitted complete run. -/
theorem completes : ∃ runs, P.Runs runs ∧ P.Complete runs ∧
    ∃ (E : Type) (G : Exec (ids (Fin 3) Unit Unit Loc) E), P.Executes runs G ∧ G.Admitted := by
  obtain ⟨runs, hr, hc, E, G, hx, ha, -⟩ := Cert.admits (P := P) w1 [] [] (by native_decide)
  exact ⟨runs, ⟨hc.valid, hr.2⟩, hc, E, G, hx, ha⟩

end E1

/-- **`e1` is not safe**: it hangs on the path that reads 0, though the other path completes. -/
theorem e1_not_safe : ¬E1.P.Safe := fun h => h.2 E1.hangs

/-! ## A race beside a thread looping forever (`a1`): not safe by the race -/

namespace A1

/-- The four bytes of `z` (global address 0). -/
inductive Loc | z (i : Fin 4)
  deriving DecidableEq

instance : Inhabited Loc := ⟨.z 0⟩

def locate (_ : Win) (al n : Nat) : Option Loc := if h : n % al = 0 ∧ n < 4 then some (.z ⟨n, h.2⟩) else none

def z4 : List Loc := [.z 0, .z 1, .z 2, .z 3]

/-- Thread 0 (tid 0): `st.global.u32 [z], 1`, the end; thread 1 (tid 1): `L: bra L`; thread 2 (tid 32, warp 1's lane
0): `st.global.u32 [z], 2`, the end. -/
def env (t : Fin 3) : Env Unit Loc :=
  { code := if t = 0 then [(none, .st .weak (.sp .global) 4 (.imm 0) [.imm 1]), (none, .exit)]
      else if t = 1 then [(none, .bra 0)]
      else [(none, .st .weak (.sp .global) 4 (.imm 0) [.imm 2]), (none, .exit)],
    tid := if t = 2 then 32 else t.val, locate, wgLanes := 2 ^ 32 + 3, ctaSize := 64, cluSize := 3, leader := fun _ => 0, policy := cachePolicies.contains,
    bar := fun _ => .z 0, round := fun _ => .z 0, meet := fun _ _ => .z 0 }

/-- `z` starts at 0 (`decl .global .u32 z;`). -/
def P : Prog (Fin 3) Unit Unit Loc Unit :=
  { env, cta := fun _ => (), clu := fun _ => (), init := fun _ => .num 0, space := fun _ => .global,
    home := fun _ => (), answer := fun _ => none }

/-- The runs stopped after the stores: threads 0 and 2 have stored, thread 1 has not branched yet; nothing reads, and
the stores are coherence-after `z`'s initial bytes, thread 2's after thread 0's. -/
def w : Cert.Witness (Fin 3) Loc Unit where
  steps t := if t = 0 then [.inl idle] else if t = 1 then [] else [.inl idle]
  rf := []
  co := z4.flatMap (fun l => [(.init l, .own 0 0 0 0), (.init l, .own 2 0 0 0)]) ++ [(.own 0 0 0 0, .own 2 0 0 0)]
  sc := []

/-- **An admitted execution of runs of `a1` races** (`w`'s, checked): the two stores, weak writes of `z` by threads of
different warps, are unordered by causality (`Exec.Race`, decided over the audit's tables, `Audit.withTables`). -/
theorem race : ∃ runs, P.Runs runs ∧ ∃ (E : Type) (G : Exec (ids (Fin 3) Unit Unit Loc) E), P.Executes runs G ∧
    G.Admitted ∧ G.Race := by
  have hb : w.base P = true := by native_decide
  obtain ⟨hran, hr, hx⟩ := Cert.Witness.base_of hb
  exact ⟨_, ⟨fun t => (Cert.run_runs hran t).imp fun _ h => Cert.run_left (by fin_cases t <;> rfl) h.1, hr.2⟩, _, _, hx, (w.ext hb).admitted (Cert.admitted_of _ (by native_decide)),
    (w.ext hb).race (Cert.race_of _ (by native_decide))⟩

end A1

/-- **`a1` is not safe**, by its race: the runs stopped after the two stores, thread 1 not yet started on its endless
branch, have an admitted execution in which something went wrong (`Exec.Wrong`, a race). The bound (`loop_unbounded`)
is not needed. -/
theorem a1_not_safe : ¬A1.P.Safe := fun ⟨⟨_, h⟩, _⟩ =>
  have ⟨_, hr, _, _, hx, ha, hrace⟩ := A1.race
  (h _ hr.issued _ _ hx ha).2.1 (.inl hrace)

/-! ## A peer CTA's shared memory written and handed off: safe -/

namespace Peer

open Lachesis.Exec Lachesis.Witness

/-- The four bytes of `s`, in CTA 0's shared memory, and of `started`, global. -/
inductive Loc | s (i : Fin 4) | g (i : Fin 4)
  deriving DecidableEq

instance : Inhabited Loc := ⟨.g 0⟩

def s4 : List Loc := [.s 0, .s 1, .s 2, .s 3]
def g4 : List Loc := [.g 0, .g 1, .g 2, .g 3]

/-- Addresses 0–3 as CTA `c` reads them: `started` in the global window; `s` in CTA 0's shared window and in the
cluster's at CTA 0's offset (`mapa` of rank 0 keeps the offset); CTA 1's own `s`, which no line accesses, is left
out. -/
def locate (c : Fin 2) (w : Win) (al n : Nat) : Option Loc :=
  if h : n % al = 0 ∧ n < 4 then
    match w with
    | .sp .global => some (.g ⟨n, h.2⟩)
    | .sp .shared => if c = 0 then some (.s ⟨n, h.2⟩) else none
    | .cluster => some (.s ⟨n, h.2⟩)
    | _ => none
  else none

/-- `%r0` (the value polled), `%p0` (the loop's predicate), `%r3` (`mapa`'s address). -/
abbrev Reg := Fin 3

/-- The loop's exit: `setp.ne.u32 %p0, %r0, 1` false. -/
def test : Cond := .cmp .ne 32 false 1 true

/-- Rank 0: `st.shared.u32 [s], 0; st.release.cluster.global.u32 [started], 1;
L0: ld.acquire.cluster.shared::cta.u32 %r0, [s]; setp.ne.u32 %p0, %r0, 1; @%p0 bra L0;` (one recognized loop), the
end. -/
def code0 : List (Instr Reg) :=
  [.st .weak (.sp .shared) 4 (.shared 0) [.imm 0], .st (.strong .release .cluster) (.sp .global) 4 (.imm 0) [.imm 1],
   .spin (.strong .acquire .cluster) (.sp .shared) 4 0 (.shared 0) [(.setp .ne 32 false, 1, [.reg 0, .imm 1])] 1 true, .exit]

/-- Rank 1: `L1: ld.acquire.cluster.global.u32 %r1, [started]; setp.ne.u32 %p1, %r1, 1; @%p1 bra L1;`
`mapa.shared::cluster.u32 %r3, s, 0; st.relaxed.cluster.shared::cluster.u32 [%r3], 1;`, the end. -/
def code1 : List (Instr Reg) :=
  [.spin (.strong .acquire .cluster) (.sp .global) 4 0 (.imm 0) [(.setp .ne 32 false, 1, [.reg 0, .imm 1])] 1 true, .mapa 2 (.shared 0) (.imm 0),
   .st (.strong .relaxed .cluster) .cluster 4 (.reg 2) [.imm 1], .exit]

/-- One thread in each CTA of a cluster of two (`grid 2`, `cluster 2`): each warp holds lane 0 (`lanes`), each CTA one
warp, the cluster two threads, each warpgroup thread 0 (`wgLanes`), as `Prog.Launch` asks (`launch`). -/
def env (t : Fin 2) : Env Reg Loc :=
  { code := (if t = 0 then code0 else code1).map (none, ·), tid := 0, locate := locate t,
    mapa := fun a r => if r = 0 then some a else none, ctaSize := 32, cluSize := 2, leader := fun _ => 0, policy := cachePolicies.contains, wgLanes := 1,
    bar := fun _ => default, round := fun _ => default, meet := fun _ _ => default }

def init : Loc → Val
  | .s _ => .leftover
  | .g _ => .num 0

def space : Loc → Space
  | .s _ => .shared
  | .g _ => .global

/-- `s` starts with leftover contents (shared memory nothing initialized), `started` at 0; `s` is CTA 0's. -/
def P : Prog (Fin 2) (Fin 2) Unit Loc Reg :=
  { env, cta := id, clu := fun _ => (), init, space, home := fun _ => 0, answer := fun _ => none }

/-- The threads' code holds no `try_cancel`. -/
theorem noCancel : ∀ t, (P.env t).NoCancel := by
  intro t g a mb cm h; fin_cases t <;> simp [P, env, code0, code1] at h

/-- **The launch** is the one `Prog.Launch` gives. -/
theorem launch : P.Launch := by
  simp only [Prog.Launch, show ∀ t, (P.env t).pair = none from fun _ => rfl, Option.elim, true_and]
  decide

def st0 : Ev Loc := .acc ⟨s4, .write .weak 0⟩
def rel : Ev Loc := .acc ⟨g4, .write (.strong .release .cluster) 1⟩
def ld0 (u : Val) : Ev Loc := .acc ⟨s4, .read (.strong .acquire .cluster) (.test test) u⟩
def wt0 (w : Val) : Ev Loc := .acc ⟨s4, .read (.strong .acquire .cluster) (.wait test) w⟩
def ld1 (u : Val) : Ev Loc := .acc ⟨g4, .read (.strong .acquire .cluster) (.test test) u⟩
def wt1 (w : Val) : Ev Loc := .acc ⟨g4, .read (.strong .acquire .cluster) (.wait test) w⟩
def sty : Ev Loc := .acc ⟨s4, .write (.strong .relaxed .cluster) 1⟩

/-- Rank 0's complete run: the store, the release, the loop's first load and its wait, the exit. -/
def recs0 (u w : Val) : List (StepOut Loc) :=
  [⟨[[st0]], []⟩, ⟨[[rel]], []⟩, ⟨[[ld0 u], [wt0 w]], []⟩, ⟨[[.exit]], []⟩]

/-- Rank 1's complete run: the loop's first load and its wait, `mapa`, the remote store, the exit. -/
def recs1 (u w : Val) : List (StepOut Loc) :=
  [⟨[[ld1 u], [wt1 w]], []⟩, ⟨[], []⟩, ⟨[[sty]], []⟩, ⟨[[.exit]], []⟩]

theorem num_sh (t : Fin 2) (s : TState Reg) : s.num (env t) (.shared 0) = 0 := by
  fin_cases t <;> simp [TState.num, TState.val, env]

theorem bytes_sh (s : TState Reg) : (env 0).bytes (.sp .shared) 4 4 (s.num (env 0) (.shared 0)) = some s4 := by
  rw [num_sh]; rfl
theorem bytes_g (t : Fin 2) : (env t).bytes (.sp .global) 4 4 0 = some g4 := by fin_cases t <;> rfl

/-- A spin's step from `s`: the first load and the wait at `l`, the polled value `x` and the predicate set. -/
theorem valid_spin {t : Fin 2} {s s' : TState Reg} {r : StepOut Loc} {sp : Win} {a : Src Reg} {l : List Loc}
    (hc : (env t).code[s.pc]? = some (none, .spin (.strong .acquire .cluster) sp 4 0 a [(.setp .ne 32 false, 1, [.reg 0, .imm 1])] 1 true))
    (hl : (env t).bytes sp 4 4 (s.num (env t) a) = some l) (h : Valid (env t) s r s') :
    ∃ u w x, r = ⟨[[.acc ⟨l, .read (.strong .acquire .cluster) (.test test) u⟩],
      [.acc ⟨l, .read (.strong .acquire .cluster) (.wait test) w⟩]], []⟩ ∧
      s' = ((s.set 0 x).set 1 (AluOp.apply (.setp .ne 32 false) [x, 1])).adv := by
  obtain ⟨told, pick, h⟩ := valid_line hc h
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨v, hv, l', hl', h⟩ := h
  rw [← TState.num_of_val hv] at hl'
  obtain rfl := Decided.bytes_of hl' hl
  have imm : (Src.imm 1 : Src Reg).reg? ≠ some 0 := by decide
  simp [Cond.loop_cmp, iter_cmp, imm, TState.val, Option.bind_eq_some_iff] at h
  exact ⟨_, _, _, h.2.1.symm, h.2.2.symm⟩

/-- **Rank 0's runs, stopped anywhere**: a prefix of a complete one, complete where it ended, and a step from where it
stopped unless it ended. -/
theorem thread0 {rs : List (StepOut Loc)} {s : TState Reg} (g : Run (env 0) (env 0).start rs s) :
    ∃ u w, rs <+: recs0 u w ∧ (Exited (env 0) s → rs = recs0 u w) ∧
      (¬Exited (env 0) s → ∃ r s', Valid (env 0) s r s') := by
  rcases rs with _ | ⟨r1, rs⟩
  · obtain rfl : s = _ := g
    exact ⟨.num 0, .num 0, List.nil_prefix, fun hx => absurd hx (by simp [Exited, env, code0, Env.start]),
      fun _ => ⟨_, _, valid_of_step (g := none) (i := code0[0]) .all .all rfl rfl⟩⟩
  obtain ⟨s1, h1, g1⟩ := g
  obtain ⟨l, rfl, hl, rfl⟩ := valid_st (by rfl) h1
  obtain rfl := Decided.bytes_of hl (bytes_sh _)
  rcases rs with _ | ⟨r2, rs⟩
  · obtain rfl : s = _ := g1
    exact ⟨.num 0, .num 0, ⟨(recs0 (.num 0) (.num 0)).drop 1, rfl⟩,
      fun hx => absurd hx (by simp [Exited, env, code0, Env.start, TState.adv]),
      fun _ => ⟨_, _, valid_of_step (g := none) (i := code0[1]) .all .all rfl rfl⟩⟩
  obtain ⟨s2, h2, g2⟩ := g1
  obtain ⟨l, rfl, hl, rfl⟩ := valid_st (by rfl) h2
  obtain rfl := Decided.bytes_of hl (bytes_g 0)
  rcases rs with _ | ⟨r3, rs⟩
  · obtain rfl : s = _ := g2
    exact ⟨.num 0, .num 0, ⟨(recs0 (.num 0) (.num 0)).drop 2, rfl⟩,
      fun hx => absurd hx (by simp [Exited, env, code0, Env.start, TState.adv]),
      fun _ => ⟨_, _, valid_of_step (g := none) (i := code0[2]) (.all (.num 1)) .all rfl rfl⟩⟩
  obtain ⟨s3, h3, g3⟩ := g2
  obtain ⟨u, w, x, rfl, rfl⟩ := valid_spin (by rfl) (bytes_sh _) h3
  rcases rs with _ | ⟨r4, rs⟩
  · obtain rfl : s = _ := g3
    exact ⟨u, w, ⟨(recs0 u w).drop 3, rfl⟩,
      fun hx => absurd hx (by simp [Exited, env, code0, Env.start, TState.adv, TState.set]),
      fun _ => ⟨_, _, valid_of_step (g := none) (i := code0[3]) .all .all rfl rfl⟩⟩
  obtain ⟨s4', h4, g4'⟩ := g3
  obtain ⟨rfl, rfl⟩ := valid_exit (by rfl) h4
  obtain ⟨rfl, rfl⟩ := run_exited g4' (by rfl)
  exact ⟨u, w, List.prefix_refl _, fun _ => rfl, fun hx => absurd (by rfl) hx⟩

/-- The remote store's step, from any state at its line with `%r3` holding `mapa`'s address. -/
theorem valid_sty (s : TState Reg) (hpc : s.pc = 2) (hr : s.regs 2 = some 0) :
    Valid (env 1) s ⟨[[sty]], []⟩ s.adv := by
  refine valid_of_step (g := none) (i := .st (.strong .relaxed .cluster) .cluster 4 (.reg 2) [.imm 1]) .all .all
    (by rw [hpc]; rfl) ?_
  have hE : (env 1).elems .cluster 4 1 0 = some [s4] := by rw [Env.elems_one]; rfl
  rw [step_unguarded]
  simp [Instr.step, TState.val, hr, hE, sty, s4]

/-- **Rank 1's runs, stopped anywhere**, likewise. -/
theorem thread1 {rs : List (StepOut Loc)} {s : TState Reg} (g : Run (env 1) (env 1).start rs s) :
    ∃ u w, rs <+: recs1 u w ∧ (Exited (env 1) s → rs = recs1 u w) ∧
      (¬Exited (env 1) s → ∃ r s', Valid (env 1) s r s') := by
  rcases rs with _ | ⟨r1, rs⟩
  · obtain rfl : s = _ := g
    exact ⟨.num 0, .num 0, List.nil_prefix, fun hx => absurd hx (by simp [Exited, env, code1, Env.start]),
      fun _ => ⟨_, _, valid_of_step (g := none) (i := code1[0]) (.all (.num 1)) .all rfl rfl⟩⟩
  obtain ⟨s1, h1, g1⟩ := g
  obtain ⟨u, w, x, rfl, rfl⟩ := valid_spin (by rfl) (bytes_g 1) h1
  rcases rs with _ | ⟨r2, rs⟩
  · obtain rfl : s = _ := g1
    exact ⟨u, w, ⟨(recs1 u w).drop 1, rfl⟩,
      fun hx => absurd hx (by simp [Exited, env, code1, Env.start, TState.adv, TState.set]),
      fun _ => ⟨_, _, valid_of_step (g := none) (i := code1[1]) .all .all rfl rfl⟩⟩
  obtain ⟨s2, h2, g2⟩ := g1
  obtain ⟨_, _, h2⟩ := valid_line (by rfl) h2
  simp [Instr.step, TState.num, TState.val, env] at h2
  obtain ⟨rfl, rfl⟩ := h2
  rcases rs with _ | ⟨r3, rs⟩
  · obtain rfl : s = _ := g2
    exact ⟨u, w, ⟨(recs1 u w).drop 2, rfl⟩,
      fun hx => absurd hx (by simp [Exited, env, code1, Env.start, TState.adv, TState.set]),
      fun _ => ⟨_, _, valid_sty _ rfl rfl⟩⟩
  obtain ⟨s3, h3, g3⟩ := g2
  obtain ⟨l, rfl, hl, rfl⟩ := valid_st (by rfl) h3
  obtain rfl := Decided.bytes_of hl (rfl : (env 1).bytes .cluster 4 4 0 = some s4)
  rcases rs with _ | ⟨r4, rs⟩
  · obtain rfl : s = _ := g3
    exact ⟨u, w, ⟨(recs1 u w).drop 3, rfl⟩,
      fun hx => absurd hx (by simp [Exited, env, code1, Env.start, TState.adv, TState.set]),
      fun _ => ⟨_, _, valid_of_step (g := none) (i := code1[3]) .all .all rfl rfl⟩⟩
  obtain ⟨s4', h4, g4'⟩ := g3
  obtain ⟨rfl, rfl⟩ := valid_exit (by rfl) h4
  obtain ⟨rfl, rfl⟩ := run_exited g4' (by rfl)
  exact ⟨u, w, List.prefix_refl _, fun _ => rfl, fun hx => absurd (by rfl) hx⟩

theorem thread {t : Fin 2} {rs : List (StepOut Loc)} {s : TState Reg} (g : Run (P.env t) (P.env t).start rs s) :
    ∃ u w, rs <+: (if t = 0 then recs0 u w else recs1 u w) ∧
      (Exited (P.env t) s → rs = if t = 0 then recs0 u w else recs1 u w) ∧
      (¬Exited (P.env t) s → ∃ r s', Valid (P.env t) s r s') := by
  fin_cases t
  · exact thread0 g
  · exact thread1 g

/-- **Nothing is undefined**: a run stopped anywhere has a step unless it ended, and no record of it says that a line
failed. -/
theorem defined : ¬P.Undefined := by
  intro bad
  obtain ⟨runs, ⟨t, s, g, ⟨hx, hn⟩ | ⟨r, hr, hf⟩⟩, -⟩ := bad.first <;> obtain ⟨u, w, hp, -, h⟩ := thread g
  · obtain ⟨r, s', hv⟩ := h hx
    exact hn r s' hv
  · have : ∀ r ∈ (if t = 0 then recs0 u w else recs1 u w), r.fails = false := by
      split <;> simp [recs0, recs1, StepOut.fails, st0, rel, ld0, wt0, ld1, wt1, sty]
    simp [this r (hp.subset hr)] at hf

/-! ### The events of an execution of the runs -/

abbrev I : Ids := ids (Fin 2) (Fin 2) Unit Loc

/-- An event of an execution of runs that are prefixes of `recs0 u0 w0` and `recs1 u1 w1`: an initial byte or one of
the threads' events, at its position. -/
abbrev Shape {E' : Type} (u0 w0 u1 w1 : Val) (x : Event I E') : Prop :=
  (∃ l, x = .init l (init l)) ∨ x = .own 0 (0, 0) 0 st0 ∨ x = .own 0 (0, 1) 0 rel ∨ x = .own 0 (0, 2) 0 (ld0 u0) ∨
    x = .own 0 (0, 2) 1 (wt0 w0) ∨ x = .own 0 (0, 3) 0 .exit ∨ x = .own 1 (1, 0) 0 (ld1 u1) ∨
    x = .own 1 (1, 0) 1 (wt1 w1) ∨ x = .own 1 (1, 2) 0 sty ∨ x = .own 1 (1, 3) 0 .exit

theorem init_obj (l : Loc) : (init l).obj = false := by cases l <;> rfl

/-- A prefix's position is the whole run's. -/
theorem own_pre {runs : Fin 2 → List (StepOut Loc)} {R : List (StepOut Loc)} {t : Fin 2} {i k j : Nat} {y : Ev Loc}
    (h : runs t <+: R) (hy : ownAt runs t i k j = some y) :
    (R[i]?).bind (fun r => (r.own[k]?).bind (·[j]?)) = some y := by
  unfold ownAt at hy
  cases hr : (runs t)[i]? with
  | none => rw [hr] at hy; cases hy
  | some r =>
    rw [hr] at hy
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.1 hr
    rw [List.prefix_iff_getElem?.1 h i hi, he]; exact hy

/-- A position of the whole run below the prefix's length is the prefix's. -/
theorem own_of_len {runs : Fin 2 → List (StepOut Loc)} {R : List (StepOut Loc)} {t : Fin 2} {i k j : Nat} {y : Ev Loc}
    (h : runs t <+: R) (hi : i < (runs t).length) (hy : (R[i]?).bind (fun r => (r.own[k]?).bind (·[j]?)) = some y) :
    ownAt runs t i k j = some y := by
  unfold ownAt
  rw [List.prefix_iff_getElem?.1 h i hi] at hy
  rw [List.getElem?_eq_getElem hi]; exact hy

section Runs

variable {u0 w0 u1 w1 : Val} {runs : Fin 2 → List (StepOut Loc)}

theorem no_unit (h0 : runs 0 <+: recs0 u0 w0) (h1 : runs 1 <+: recs1 u1 w1) (t : Fin 2) (i : Nat) (r : StepOut Loc)
    (h : (runs t)[i]? = some r) : r.unit = [] := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have hp : ∀ R : List (StepOut Loc), (∀ r ∈ R, r.unit = []) → runs t <+: R → (runs t)[i].unit = [] :=
    fun R hR hp => hR _ (hp.subset (List.getElem_mem hi))
  fin_cases t
  · exact hp _ (by simp [recs0]) h0
  · exact hp _ (by simp [recs1]) h1

variable {E : Type} {G : Exec I E} {name : E → Name (Fin 2) Loc}
  (hn : ∀ e, P.evAt runs (name e) = some ((G.ev e).mapE name))
include hn

/-- What each event is, by its name. -/
theorem ev_cases (h0 : runs 0 <+: recs0 u0 w0) (h1 : runs 1 <+: recs1 u1 w1) (e : E) :
    (∃ l, G.ev e = .init l (init l)) ∨
    (name e = .own 0 0 0 0 ∧ G.ev e = .own 0 (0, 0) 0 st0) ∨ (name e = .own 0 1 0 0 ∧ G.ev e = .own 0 (0, 1) 0 rel) ∨
    (name e = .own 0 2 0 0 ∧ G.ev e = .own 0 (0, 2) 0 (ld0 u0)) ∨
    (name e = .own 0 2 1 0 ∧ G.ev e = .own 0 (0, 2) 1 (wt0 w0)) ∨
    (name e = .own 0 3 0 0 ∧ G.ev e = .own 0 (0, 3) 0 .exit) ∨
    (name e = .own 1 0 0 0 ∧ G.ev e = .own 1 (1, 0) 0 (ld1 u1)) ∨
    (name e = .own 1 0 1 0 ∧ G.ev e = .own 1 (1, 0) 1 (wt1 w1)) ∨
    (name e = .own 1 2 0 0 ∧ G.ev e = .own 1 (1, 2) 0 sty) ∨
    (name e = .own 1 3 0 0 ∧ G.ev e = .own 1 (1, 3) 0 .exit) := by
  rcases Prog.name_cases hn (no_unit h0 h1) e with ⟨l, -, he⟩ | ⟨t, i, k, j, y, hne, hy, he⟩
  · exact .inl ⟨l, he⟩
  · fin_cases t
    · have := own_pre h0 hy
      rcases i with _ | _ | _ | _ | i <;> rcases k with _ | _ | k <;> rcases j with _ | j <;>
        simp [recs0] at this <;> subst this <;> simp_all
    · have := own_pre h1 hy
      rcases i with _ | _ | _ | _ | i <;> rcases k with _ | _ | k <;> rcases j with _ | j <;>
        simp [recs1] at this <;> subst this <;> simp_all

/-- An event's record is within its thread's run. -/
theorem pos_of {e : E} {t : Fin 2} {i k : Nat} {x : Ev Loc} (he : G.ev e = .own t (t, i) k x) :
    i < (runs t).length := by
  have h := hn e
  rw [he] at h
  cases hne : name e with
  | init l => rw [hne] at h; simp [Prog.evAt, Event.mapE] at h
  | own t' i' k' j' =>
    rw [hne] at h
    simp only [Prog.evAt, ownAt, Event.mapE, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, hyeq⟩ := h
    simp only [Event.own.injEq, Prod.mk.injEq] at hyeq
    obtain ⟨ht, ⟨-, hi⟩, -, -⟩ := hyeq
    subst t' i'
    cases hr : (runs t)[i]? with
    | none => simp [hr] at hy
    | some r => exact (List.getElem?_eq_some_iff.1 hr).1
  | unit t' i' u j' =>
    rw [hne] at h
    simp [Prog.evAt, Event.mapE, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h

/-- The event at each position of the runs. -/
theorem exists_at (hcov : ∀ n, (P.evAt runs n).isSome → ∃ e, name e = n) {t : Fin 2} {i k j : Nat} {x : Ev Loc}
    (hx : ownAt runs t i k j = some x) : ∃ e, G.ev e = .own t (t, i) k x := by
  obtain ⟨e, he⟩ := hcov (.own t i k j) (by simp [Prog.evAt, hx])
  exact ⟨e, Prog.ev_own hn he hx⟩

end Runs

section Shape

variable {u0 w0 u1 w1 : Val} {E' : Type} {K : Exec I E'} (hs : ∀ e, Shape u0 w0 u1 w1 (K.ev e))
include hs

theorem no_unit_K : ∀ e i b, K.ev e ≠ .unit i b := fun e i b h => by
  rcases hs e with ⟨l, h'⟩ | h' | h' | h' | h' | h' | h' | h' | h' | h' <;> rw [h'] at h <;> cases h

theorem wv_obj (e : E') : (K.wv e).obj = false := by
  rcases hs e with ⟨l, h⟩ | h | h | h | h | h | h | h | h | h
  · simp [Exec.wv, h, init_obj]
  all_goals simp [Exec.wv, Exec.acc?, h, st0, Peer.rel, ld0, wt0, ld1, wt1, sty, Val.obj]

theorem blocking {b : E'} (hb : K.blocks b) :
    K.ev b = .own 0 (0, 2) 1 (wt0 w0) ∨ K.ev b = .own 1 (1, 0) 1 (wt1 w1) := by
  rcases hs b with ⟨l, h⟩ | h | h | h | h | h | h | h | h | h <;>
    simp [Exec.blocks, Exec.acc?, h, st0, Peer.rel, ld0, ld1, sty, Op.blocks] at hb ⊢

/-- The polling loops' wait answers on a number whose low byte is 1: a byte `x` it reads from `W` is 1. -/
theorem byte0 (ha : K.Admitted) {b W : E'} {t : Fin 2} {r : Fin 2 × Nat} {k : Nat} {l : Loc} {fp : List Loc} {w : Val}
    (eb : K.ev b = .own t r k (.acc ⟨l :: fp, .read (.strong .acquire .cluster) (.wait test) w⟩)) (hW : K.rf W l b)
    (hfp : (K.fp W)[0]? = some l) {x : Nat} (hx : (K.wv W).part (K.space l).bits 0 = some x) : x = 1 := by
  have hb : K.Reads b := by simp [Exec.Reads, Exec.acc?, eb, Op.reads]
  have hret := ha.wf.rv_wf b hb
  have hans := ha.blocks_answers eb (by simp [Op.blocks])
  have hrv : K.rv b = w := by simp [Exec.rv, Exec.acc?, eb, Op.rv?]
  rcases hret with ⟨ho,u,_,_,hv⟩ | ⟨_,parts⟩
  · rw [hv, wv_obj hs u] at ho; cases ho
  have := (parts W l hW).2 0 0 x (by simp [Exec.fp, eb, Ev.fp]) hfp hx
  rw [hrv] at this
  cases w with
  | num n =>
    simp [Val.part] at this
    simp [Op.answers, Peer.test, Cond.eval_cmp, Cmp.on, Cmp.test] at hans
    have hb : (K.space l).bits = 8 ∨ (K.space l).bits = 32 := by cases K.space l <;> simp [Space.bits]
    rcases hb with hb | hb <;> rw [hb] at this <;> simp [bits] at this <;> omega
  | _ => simp [Val.part] at this

/-- Two thread accesses of one footprint are morally strong when of one thread, or both strong at cluster scope (the
cluster is the program's one). -/
theorem ms_of {a b : E'} {t t' : Fin 2} {r r' : Fin 2 × Nat} {k k' : Nat} {fp : List Loc}
    {x y : Op Empty .thread} (ea : K.ev a = .own t r k (.acc ⟨fp, x⟩)) (eb : K.ev b = .own t' r' k' (.acc ⟨fp, y⟩))
    (h : t = t' ∨ (x.scope? = some .cluster ∧ y.scope? = some .cluster))
    (nx : ∀ v, x ≠ .nc v := by simp) (ny : ∀ v, y ≠ .nc v := by simp) : K.MorallyStrong a b := by
  refine ⟨?_, by rw [proxy_own ea (by simpa using nx), proxy_own eb (by simpa using ny)], fun _ _ => ⟨fun l => by simp [Exec.In, Exec.fp, ea, eb, Ev.fp], by simp⟩⟩
  rcases h with rfl | ⟨hx, hy⟩
  · exact .inl ⟨_, _, _, _, _, _, _, ea, eb⟩
  · refine .inr ⟨?_, ?_⟩ <;>
      simp [Exec.ScopeIncludes, Exec.scope?, Exec.acc?, ea, eb, hx, hy]

/-- **The hand-off**: the plain store reaches the remote store by base causality, through the release the polling
load reads (its wait answers on 1, which no initial byte holds). -/
theorem base_hand (ha : K.Admitted) (hro : K.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2) {a b y : E'}
    (ea : K.ev a = .own 0 (0, 0) 0 st0) (eb : K.ev b = .own 1 (1, 0) 1 (wt1 w1))
    (ey : K.ev y = .own 1 (1, 2) 0 sty) : K.BasePath a y := by
  obtain ⟨W, hW⟩ := ha.wf.rf_total b (.g 0) (by simp [Exec.Reads, Exec.acc?, eb, wt1, Op.reads]) (by simp [Exec.In, Exec.fp, eb, wt1, Ev.fp, g4])
  have src {v l} (hv : K.rf v l b) : K.IsInit v ∨ K.ev v = .own 0 (0, 1) 0 rel := by
    obtain ⟨hw, -, hl, hb⟩ := ha.wf.rf_wf v l b hv
    rcases hs v with ⟨_, h⟩ | h | h | h | h | h | h | h | h | h
    · exact .inl ⟨_, _, h⟩
    · simp only [Exec.In, Exec.fp, eb, wt1, Ev.fp, g4, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> simp [Exec.In, Exec.fp, h, st0, Ev.fp, s4] at hl
    · exact .inr h
    · simp [Exec.Writes, Exec.acc?, h, ld0, Op.writes] at hw
    · simp [Exec.Writes, Exec.acc?, h, wt0, Op.writes] at hw
    · simp [Exec.Writes, Exec.acc?, h] at hw
    · simp [Exec.Writes, Exec.acc?, h, ld1, Op.writes] at hw
    · simp [Exec.Writes, Exec.acc?, h, wt1, Op.writes] at hw
    · simp only [Exec.In, Exec.fp, eb, wt1, Ev.fp, g4, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> simp [Exec.In, Exec.fp, h, sty, Ev.fp, s4] at hl
    · simp [Exec.Writes, Exec.acc?, h] at hw
  have eW : K.ev W = .own 0 (0, 1) 0 rel := (src hW).resolve_left fun hi => by
    rcases hs W with ⟨l, h⟩ | h | h | h | h | h | h | h | h | h
    · obtain rfl : Loc.g 0 = l := by simpa [Exec.In, Exec.fp, h] using (ha.wf.rf_wf W _ b hW).2.2.1
      have := byte0 hs ha eb hW (by simp [Exec.fp, h]) (x := 0) (by simp [Exec.wv, h, Peer.init, Val.part, bits])
      exact absurd this (by decide)
    all_goals exact not_init_own h hi
  have hms : K.MorallyStrong W b := ms_of hs eW eb (.inr ⟨rfl, rfl⟩)
  have whole : K.ReadsFrom W b := ha.readsFrom hW hms.atomic fun _ _ hv => (src hv).imp_right fun h => .inl (ms_of hs h eb (.inr ⟨rfl, rfl⟩)).atomic
  have hsync : K.Sync W b := Sync.of_obs (.inr ⟨.single ⟨whole, .inl hms⟩, hms⟩)
    (by simp [Exec.rel, Exec.acc?, eW, Peer.rel, Op.rel])
    (heads_own eb rfl fun _ => rfl)
    (by simp [Exec.acq, Exec.acc?, eb, wt1, Op.acq]) hms (fun h => by rw [h, eb] at eW; cases eW)
  exact (CausalPo.base (CausalPo.ordinary (Prog.po_own hro ea eW (.inl (by decide))) (by simp [Exec.tcgen05, ea, st0])
    (by simp [Exec.tcgen05, eW, Peer.rel]))).trans ((Sync.base hsync (LemSync.not_restrictedFence_of_writes (ha.wf.rf_wf W _ b hW).1) (not_restrictedFence_acc eb)).trans
    (CausalPo.base (CausalPo.ordinary (Prog.po_own hro eb ey (.inl (by decide))) (by simp [Exec.tcgen05, eb, wt1])
    (by simp [Exec.tcgen05, ey, sty]))))

theorem cause_hand (ha : K.Admitted) (hro : K.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2) {a b y : E'}
    (ea : K.ev a = .own 0 (0, 0) 0 st0) (eb : K.ev b = .own 1 (1, 0) 1 (wt1 w1))
    (ey : K.ev y = .own 1 (1, 2) 0 sty) : K.Cause a y :=
  ha.base_cause (base_hand hs ha hro ea eb ey) (proxy_own ea (by simp [st0]))
    (proxy_own ey (by simp [sty]))

theorem fp_disj {a b : E'} {l : Loc} {t t' : Fin 2} {r r' : Fin 2 × Nat} {k k' : Nat} {x y : Op Empty .thread}
    (ea : K.ev a = .own t r k (.acc ⟨s4, x⟩)) (eb : K.ev b = .own t' r' k' (.acc ⟨g4, y⟩)) (hla : K.In a l)
    (hlb : K.In b l) : False := by
  simp [Exec.In, Exec.fp, ea, eb, Ev.fp, s4, g4] at hla hlb
  rcases hla with rfl | rfl | rfl | rfl <;> simp at hlb

/-- A memory access other than an initial byte and the plain store is strong at cluster scope; of `s`, it is thread
0's or the remote store. -/
theorem strong_acc {e : E'} (hm : K.IsMemOp e) (hi : ¬K.IsInit e) (hne : K.ev e ≠ .own 0 (0, 0) 0 st0) :
    ∃ t r k fp x, K.ev e = .own t r k (.acc ⟨fp, x⟩) ∧ x.scope? = some .cluster ∧
      (fp = g4 ∨ (fp = s4 ∧ (t = 0 ∨ K.ev e = .own 1 (1, 2) 0 sty))) := by
  rcases hs e with ⟨l, h⟩ | h | h | h | h | h | h | h | h | h
  · exact (hi ⟨_, _, h⟩).elim
  · exact (hne h).elim
  · exact ⟨_, _, _, _, _, h, rfl, .inl rfl⟩
  · exact ⟨_, _, _, _, _, h, rfl, .inr ⟨rfl, .inl rfl⟩⟩
  · exact ⟨_, _, _, _, _, h, rfl, .inr ⟨rfl, .inl rfl⟩⟩
  · simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, h] at hm
  · exact ⟨_, _, _, _, _, h, rfl, .inl rfl⟩
  · exact ⟨_, _, _, _, _, h, rfl, .inl rfl⟩
  · exact ⟨_, _, _, _, _, h, rfl, .inr ⟨rfl, .inr h⟩⟩
  · simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, h] at hm

/-- **Two accesses of a byte are atomic with each other or ordered**: of one thread, or both strong at cluster scope,
but for the plain store and the remote store, which the hand-off orders. -/
theorem ordered_pair (ha : K.Admitted) (hro : K.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2)
    (hwt : ∀ y, K.ev y = .own 1 (1, 2) 0 sty → ∃ b, K.ev b = .own 1 (1, 0) 1 (wt1 w1)) {a b : E'} {l : Loc}
    (ma : K.IsMemOp a) (mb : K.IsMemOp b) (ia : ¬K.IsInit a) (ib : ¬K.IsInit b) (hla : K.In a l) (hlb : K.In b l) :
    K.AtomicWith a b ∨ K.Cause a b ∨ K.Cause b a := by
  have no : ∀ {x : Op Empty .thread}, x.scope? = some .cluster → ∀ v, x ≠ .nc v := by rintro _ h v rfl; cases h
  by_cases ha0 : K.ev a = .own 0 (0, 0) 0 st0 <;> by_cases hb0 : K.ev b = .own 0 (0, 0) 0 st0
  · exact .inl (.inl (ms_of hs ha0 hb0 (.inl rfl)))
  · obtain ⟨t, r, k, fp, x, eb, hx, hfp⟩ := strong_acc hs mb ib hb0
    rcases hfp with rfl | ⟨rfl, rfl | eb'⟩
    · exact (fp_disj hs ha0 eb hla hlb).elim
    · exact .inl (.inl (ms_of hs ha0 eb (.inl rfl) (ny := no hx)))
    · obtain ⟨c, ec⟩ := hwt b eb'
      exact .inr (.inl (cause_hand hs ha hro ha0 ec eb'))
  · obtain ⟨t, r, k, fp, x, ea, hx, hfp⟩ := strong_acc hs ma ia ha0
    rcases hfp with rfl | ⟨rfl, rfl | ea'⟩
    · exact (fp_disj hs hb0 ea hlb hla).elim
    · exact .inl (.inl (ms_of hs ea hb0 (.inl rfl) (no hx)))
    · obtain ⟨c, ec⟩ := hwt a ea'
      exact .inr (.inr (cause_hand hs ha hro hb0 ec ea'))
  · obtain ⟨t, r, k, fp, x, ea, hxa, hfa⟩ := strong_acc hs ma ia ha0
    obtain ⟨t', r', k', fp', y, eb, hyb, hfb⟩ := strong_acc hs mb ib hb0
    rcases hfa with rfl | ⟨rfl, -⟩ <;> rcases hfb with rfl | ⟨rfl, -⟩
    · exact .inl (.inl (ms_of hs ea eb (.inr ⟨hxa, hyb⟩) (no hxa) (no hyb)))
    · exact (fp_disj hs eb ea hlb hla).elim
    · exact (fp_disj hs ea eb hla hlb).elim
    · exact .inl (.inl (ms_of hs ea eb (.inr ⟨hxa, hyb⟩) (no hxa) (no hyb)))

/-- The plain store precedes `s`'s loads causally (program order). -/
theorem cause_st0 (ha : K.Admitted) (hro : K.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2) {a i : E'} {k : Nat}
    {x : Op Empty .thread} (ea : K.ev a = .own 0 (0, 0) 0 st0) (ei : K.ev i = .own 0 (0, 2) k (.acc ⟨s4, x⟩))
    (nx : ∀ v, x ≠ .nc v := by simp) : K.Cause a i :=
  ha.po_acc_cause (Prog.po_own hro ea ei (.inl (by decide))) ea ei (proxy_own ea (by simp [st0]))
    (proxy_own ei (by simpa using nx))

/-- So none of them reads an initial byte of `s` (`Admitted.no_read_init`). -/
theorem not_init_src (ha : K.Admitted) (hro : K.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2) {a i w : E'} {k : Nat}
    {x : Op Empty .thread} {j : Fin 4} (ea : K.ev a = .own 0 (0, 0) 0 st0)
    (ei : K.ev i = .own 0 (0, 2) k (.acc ⟨s4, x⟩)) (hx : ∀ v, x ≠ .nc v) (hrf : K.rf w (.s j) i)
    (hw : K.IsInit w) : False :=
  ha.no_read_init hrf hw (by simp [Exec.Writes, Exec.acc?, ea, st0, Op.writes])
    (by fin_cases j <;> simp [Exec.In, Exec.fp, ea, st0, Ev.fp, s4]) (Exec.not_init_own ea)
    (by rintro rfl; rw [ei] at ea; simp [st0] at ea) (cause_st0 hs ha hro ea ei hx)

end Shape

theorem shape_of {u0 w0 u1 w1 : Val} {E : Type} {G : Exec I E} {name : E → Name (Fin 2) Loc}
    (hc : ∀ e, (∃ l, G.ev e = .init l (init l)) ∨
      (name e = .own 0 0 0 0 ∧ G.ev e = .own 0 (0, 0) 0 st0) ∨ (name e = .own 0 1 0 0 ∧ G.ev e = .own 0 (0, 1) 0 rel) ∨
      (name e = .own 0 2 0 0 ∧ G.ev e = .own 0 (0, 2) 0 (ld0 u0)) ∨
      (name e = .own 0 2 1 0 ∧ G.ev e = .own 0 (0, 2) 1 (wt0 w0)) ∨
      (name e = .own 0 3 0 0 ∧ G.ev e = .own 0 (0, 3) 0 .exit) ∨
      (name e = .own 1 0 0 0 ∧ G.ev e = .own 1 (1, 0) 0 (ld1 u1)) ∨
      (name e = .own 1 0 1 0 ∧ G.ev e = .own 1 (1, 0) 1 (wt1 w1)) ∨
      (name e = .own 1 2 0 0 ∧ G.ev e = .own 1 (1, 2) 0 sty) ∨
      (name e = .own 1 3 0 0 ∧ G.ev e = .own 1 (1, 3) 0 .exit)) (e : E) : Shape u0 w0 u1 w1 (G.ev e) := by
  rcases hc e with ⟨l, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;>
    rw [h] <;> simp [Shape]

theorem shape_sub {u0 w0 u1 w1 : Val} {E : Type} [DecidableEq E] {G : Exec I E} {D : E → Prop} {H : Exec I {e // D e}}
    (hp : G.RestrictsTo D H) (hs : ∀ e, Shape u0 w0 u1 w1 (G.ev e)) (x : {e // D e}) : Shape u0 w0 u1 w1 (H.ev x) := by
  rcases hs x.1 with ⟨l, h⟩ | h | h | h | h | h | h | h | h | h
  · exact .inl ⟨l, hp.init h⟩
  · exact .inr (.inl (hp.own h))
  · exact .inr (.inr (.inl (hp.own h)))
  · exact .inr (.inr (.inr (.inl (hp.own h))))
  · exact .inr (.inr (.inr (.inr (.inl (hp.own h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (hp.own h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (hp.own h)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (hp.own h))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (hp.own h)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (hp.own h)))))))))

/-! ### Nothing goes wrong -/

section Wrong

variable {u0 w0 u1 w1 : Val} {E' : Type} {K : Exec I E'} (hs : ∀ e, Shape u0 w0 u1 w1 (K.ev e))
  (ha : K.Admitted) (hro : K.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2)
include hs ha hro

/-- **No race** (`ordered_pair`). -/
theorem no_race (hwt : ∀ y, K.ev y = .own 1 (1, 2) 0 sty → ∃ b, K.ev b = .own 1 (1, 0) 1 (wt1 w1)) : ¬K.Race := by
  rintro ⟨l, a, b, hw, mb, ia, ib, hla, hlb, -, hat, hab, hba, -⟩
  rcases ordered_pair hs ha hro hwt (.inr hw) mb ia ib hla hlb with h | h | h
  · exact hat h
  · exact hab h
  · exact hba h

/-- **No leftover contents read**: `s`'s loads are after the plain store, which a read of `s`'s initial bytes would
read before (`Admitted.no_read_init`). -/
theorem no_leftover (hst : ∀ i, (K.ev i = .own 0 (0, 2) 0 (ld0 u0) ∨ K.ev i = .own 0 (0, 2) 1 (wt0 w0)) →
    ∃ a, K.ev a = .own 0 (0, 0) 0 st0) (i : E') : ¬K.ReadsLeftover i := by
  rintro ⟨-, w, l, hrf, hv, -⟩
  obtain ⟨-, hr, hwl, hil⟩ := ha.wf.rf_wf w l i hrf
  have hi := hr.not_init
  rcases hs w with ⟨l', ew⟩ | ew | ew | ew | ew | ew | ew | ew | ew | ew
  all_goals try (simp [Exec.wv, Exec.acc?, ew, st0, Peer.rel, ld0, wt0, ld1, wt1, sty] at hv; done)
  have hll : l = l' := by simpa [Exec.In, Exec.fp, ew] using hwl
  subst l'
  cases l with
  | g j => simp [Exec.wv, ew, Peer.init] at hv
  | s j =>
    rcases hs i with ⟨li, ei⟩ | ei | ei | ei | ei | ei | ei | ei | ei | ei
    · exact hi ⟨_, _, ei⟩
    · simp [Exec.Reads, Exec.acc?, ei, st0, Op.reads] at hr
    · simp [Exec.Reads, Exec.acc?, ei, Peer.rel, Op.reads] at hr
    · obtain ⟨a, ea⟩ := hst i (.inl ei)
      exact not_init_src hs ha hro ea ei (by simp) hrf ⟨_, _, ew⟩
    · obtain ⟨a, ea⟩ := hst i (.inr ei)
      exact not_init_src hs ha hro ea ei (by simp) hrf ⟨_, _, ew⟩
    · simp [Exec.Reads, Exec.acc?, ei] at hr
    · simp [Exec.In, Exec.fp, ei, Ev.fp, g4, ld1] at hil
    · simp [Exec.In, Exec.fp, ei, Ev.fp, g4, wt1] at hil
    · simp [Exec.Reads, Exec.acc?, ei, sty, Op.reads] at hr
    · simp [Exec.Reads, Exec.acc?, ei] at hr

/-- A read returns a number: no write here writes an object's state. -/
theorem rv_num {e : E'} (hr : K.Reads e) : ∃ n, K.rv e = .num n :=
  (ha.wf.rv_wf e hr).number fun w _ _ => wv_obj hs w

theorem not_invalid (hsp : K.space = P.space) : ¬K.Invalid := by
  rintro (⟨e, a, hae, hd⟩ | ⟨w, w', -, -, hob, -⟩ | ⟨e, l, -, hl, hsl⟩)
  · rcases hs e with ⟨l, h⟩ | h | h | h | h | h | h | h | h | h <;>
      simp [Exec.acc?, h, st0, Peer.rel, ld0, wt0, ld1, wt1, sty] at hae <;> subst hae <;> (try simp [Op.defined] at hd)
    all_goals
      obtain ⟨n, hn⟩ := rv_num hs ha hro (e := e) (by simp [Exec.Reads, Exec.acc?, h, ld0, wt0, ld1, wt1, Op.reads])
      simp [Exec.rv, Exec.acc?, h, ld0, wt0, ld1, wt1, Op.rv?] at hn
      subst hn
      simp [Val.obj, Peer.test, Cond.eval_cmp] at hd
  · simp [wv_obj hs w] at hob
  · rw [hsp] at hsl; cases l <;> simp [P, Peer.space] at hsl

theorem no_window : ¬K.UnwaitedPhase := by
  rintro ⟨a, hu, -⟩
  rcases hs a with ⟨l, h⟩ | h | h | h | h | h | h | h | h | h <;>
    simp [Exec.mbUpdate, Exec.upd?, Exec.acc?, h, st0, Peer.rel, ld0, wt0, ld1, wt1, sty] at hu

theorem no_retry_cancel : ¬K.RetryCancel := by
  rintro ⟨i₁, w, -, -, -, hu, -⟩
  rcases hs w with ⟨l, h'⟩ | h' | h' | h' | h' | h' | h' | h' | h' | h' <;> simp [Exec.issueOf, h'] at hu

theorem not_wrong (hsp : K.space = P.space)
    (hwt : ∀ y, K.ev y = .own 1 (1, 2) 0 sty → ∃ b, K.ev b = .own 1 (1, 0) 1 (wt1 w1))
    (hst : ∀ i, (K.ev i = .own 0 (0, 2) 0 (ld0 u0) ∨ K.ev i = .own 0 (0, 2) 1 (wt0 w0)) →
      ∃ a, K.ev a = .own 0 (0, 0) 0 st0) : ¬K.Wrong := by
  rintro (h | ⟨i, h⟩ | h | h | h | ⟨i, _, _, _, h⟩)
  · exact no_race hs ha hro hwt h
  · exact no_leftover hs ha hro hst i h
  · exact no_window hs ha hro h
  · exact not_invalid hs ha hro hsp h
  · exact no_retry_cancel hs ha hro h
  · rcases hs i with ⟨_, h'⟩ | h' | h' | h' | h' | h' | h' | h' | h' | h' <;> cases h.symm.trans h'

end Wrong

/-! ### Safe -/

section Names

variable {u0 w0 u1 w1 : Val} {runs : Fin 2 → List (StepOut Loc)} {E : Type} {G : Exec I E} {name : E → Name (Fin 2) Loc}
  (hn : ∀ e, P.evAt runs (name e) = some ((G.ev e).mapE name)) (h0 : runs 0 <+: recs0 u0 w0)
  (h1 : runs 1 <+: recs1 u1 w1)
include hn h0 h1

theorem name_rel {e : E} (he : G.ev e = .own 0 (0, 1) 0 rel) : name e = .own 0 1 0 0 := by
  rcases ev_cases hn h0 h1 e with ⟨l, h⟩ | ⟨hne, h⟩ | ⟨hne, h⟩ | ⟨hne, h⟩ | ⟨hne, h⟩ | ⟨hne, h⟩ | ⟨hne, h⟩ |
    ⟨hne, h⟩ | ⟨hne, h⟩ | ⟨hne, h⟩ <;> rw [he] at h <;>
    first | (simp [st0, Peer.rel, ld0, wt0, ld1, wt1, sty] at h; done) | exact hne

theorem name_sty {e : E} (he : G.ev e = .own 1 (1, 2) 0 sty) : name e = .own 1 2 0 0 := by
  rcases ev_cases hn h0 h1 e with ⟨l, h⟩ | ⟨hne, h⟩ | ⟨hne, h⟩ | ⟨hne, h⟩ | ⟨hne, h⟩ | ⟨hne, h⟩ | ⟨hne, h⟩ |
    ⟨hne, h⟩ | ⟨hne, h⟩ | ⟨hne, h⟩ <;> rw [he] at h <;>
    first | (simp [st0, Peer.rel, ld0, wt0, ld1, wt1, sty] at h; done) | exact hne

end Names

/-- Program order between two thread events: one thread, an earlier record or stage. -/
theorem po_pos {E : Type} {G : Exec I E} (hro : G.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2) {a b : E} {t t' : Fin 2}
    {r r' : Fin 2 × Nat} {k k' : Nat} {x y : Ev Loc} (hpo : G.po a b) (ha : G.ev a = .own t r k x)
    (hb : G.ev b = .own t' r' k' y) : t = t' ∧ (r.2 < r'.2 ∨ (r = r' ∧ k < k')) := by
  obtain ⟨t₀, r₀, r₀', k₀, k₀', x₀, y₀, ha', hb', h⟩ := hpo
  rw [ha] at ha'; rw [hb] at hb'
  simp only [Event.own.injEq] at ha' hb'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := ha'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hb'
  rw [hro] at h
  exact ⟨rfl, h.imp (fun h => h.2) id⟩

/-- A wait whose bytes' coherence-last write, in an admitted execution, is `c`, of its footprint, returns `c`'s value
(`HangAt`'s value), a number fitting the footprint (`Exec.Returns`'s number bound). -/
theorem last_val {E' : Type} {H : Exec I E'} (ha : H.Admitted) (hob : ∀ x, (H.wv x).obj = false) {fp : List Loc}
    {c : E'} {v : Val} (hw : H.Writes c) (hfp : H.fp c = fp)
    (hco : ∀ w', H.Writes w' → H.Overlap w' c → w' ≠ c → H.co w' c) {m k : Nat} (hm : H.wv c = .num m)
    (hk : ∀ l ∈ H.fp c, (H.space l).bits = k) (hb : m < 2 ^ (k * (H.fp c).length))
    (hret : H.Returns (fun w l => l ∈ fp ∧ H.Writes w ∧ H.In w l ∧ ∀ w', H.Writes w' → H.In w' l → ¬H.co w w') fp v) :
    v = H.wv c := by
  rw [hfp] at hk hb
  have src (l) (hl : l ∈ fp) : l ∈ fp ∧ H.Writes c ∧ H.In c l ∧ ∀ w', H.Writes w' → H.In w' l → ¬H.co c w' := by
    have hin : H.In c l := by rw [Exec.In, hfp]; exact hl
    refine ⟨hl, hw, hin, fun w' hw' hl' hco' => ?_⟩
    by_cases hne : w' = c
    · subst hne; exact ha.wf.co_irrefl _ hco'
    · exact ha.wf.co_irrefl _ (ha.wf.co_trans _ _ _ hco' (hco w' hw' ⟨l, hl', hin⟩ hne) ⟨l, hin, hin⟩)
  rcases hret with ⟨ho,x,_,_,rfl⟩ | ⟨⟨n,rfl,hnb⟩,hslice⟩
  · rw [hob x] at ho; cases ho
  rw [hm]; congr 1
  rw [width_sum hk] at hnb
  refine num_eq_of_parts (k := k) hnb hb fun i hi => ?_
  have hl : fp[i]? = some fp[i] := List.getElem?_eq_getElem hi
  have hkl : (H.space fp[i]).bits = k := hk _ (List.getElem_mem hi)
  have := (hslice c fp[i] (src _ (List.getElem_mem hi))).2 i i (bits m (k * i) k) hl (by rw [hfp]; exact hl)
    (by rw [hm, hkl, Val.part])
  rw [hkl, Val.part, Option.some.injEq] at this
  exact this

/-- **Every admitted execution of runs stopped anywhere** is bounded by 4 steps a thread, has nothing gone wrong, and,
the runs complete, no fault: the remote store lies within CTA 0's lifetime (the plain store reaches it, and it is
before CTA 0's exit, whose wait reads it). -/
theorem bounded_ok {runs : Fin 2 → List (StepOut Loc)} (hr : ∀ t, ∃ s, Run (P.env t) (P.env t).start (runs t) s)
    {E : Type} {G : Exec I E} (hx : P.Executes runs G) (ha : G.Admitted) :
    (∀ t, (runs t).length ≤ 4) ∧ ¬G.Wrong ∧ (P.Complete runs → ¬G.Faulty) := by
  obtain ⟨name, hinj, hcov, hn, hro, hcta, -, hsp, hhome, -⟩ := hx
  obtain ⟨s0, g0⟩ := hr 0
  obtain ⟨s1, g1⟩ := hr 1
  obtain ⟨u0, w0, h0, -, -⟩ := thread0 g0
  obtain ⟨u1, w1, h1, -, -⟩ := thread1 g1
  have hc := ev_cases hn h0 h1
  have hs := shape_of hc
  have hwt : ∀ y, G.ev y = .own 1 (1, 2) 0 sty → ∃ b, G.ev b = .own 1 (1, 0) 1 (wt1 w1) := fun y hy =>
    exists_at hn hcov (own_of_len h1 (j := 0) (by have := pos_of hn hy; omega) rfl)
  have hst : ∀ i, (G.ev i = .own 0 (0, 2) 0 (ld0 u0) ∨ G.ev i = .own 0 (0, 2) 1 (wt0 w0)) →
      ∃ a, G.ev a = .own 0 (0, 0) 0 st0 := fun i hi => by
    have : 2 < (runs 0).length := by rcases hi with hi | hi <;> exact pos_of hn hi
    exact exists_at hn hcov (own_of_len h0 (j := 0) (by omega) rfl)
  have hw := not_wrong hs ha hro hsp hwt hst
  refine ⟨fun t => ?_, hw, fun hcomp => ?_⟩
  · fin_cases t
    · exact h0.length_le.trans (by simp [recs0])
    · exact h1.length_le.trans (by simp [recs1])
  rintro (h | ⟨y, l, hr, hwc⟩ | ⟨w, hv, -⟩)
  · exact hw h
  · have remote := hr.resolve_right fun ⟨_, _, _, hu, _⟩ => by
      rcases hs y with ⟨l', h⟩ | h | h | h | h | h | h | h | h | h <;> simp [Exec.issueOf, h] at hu
    have hiy := remote.not_init
    obtain ⟨hmy, hly, hsl, hor⟩ := remote
    have hl0 : (runs 0).length = 4 := by
      obtain ⟨s, g, hxs⟩ := hcomp.run (Prog.not_cancels fun _ => rfl) 0; obtain ⟨u, w, -, hr', -⟩ := thread0 g; rw [hr' hxs]; rfl
    -- The remote access is the remote store.
    have ey : G.ev y = .own 1 (1, 2) 0 sty := by
      rcases hs y with ⟨l', h⟩ | h | h | h | h | h | h | h | h | h
      · exact (hiy ⟨_, _, h⟩).elim
      all_goals first
        | exact h
        | (simp [Exec.originCta, Exec.ctaOf, Exec.thOf, h, hcta, hhome, P] at hor; done)
        | (simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, h] at hmy; done)
        | (simp [Exec.In, Exec.fp, h, Ev.fp, g4, ld1, wt1] at hly
           rcases hly with rfl | rfl | rfl | rfl <;> simp [hsp, P, Peer.space] at hsl)
    obtain ⟨b1, eb1⟩ := hwt y ey
    obtain ⟨a0, ea0⟩ : ∃ e, G.ev e = .own 0 (0, 0) 0 st0 := exists_at hn hcov (own_of_len h0 (j := 0) (by omega) rfl)
    obtain ⟨b0, eb0⟩ : ∃ e, G.ev e = .own 0 (0, 2) 1 (wt0 w0) :=
      exists_at hn hcov (own_of_len h0 (j := 0) (by omega) rfl)
    obtain ⟨x0, ex0⟩ : ∃ e, G.ev e = .own 0 (0, 3) 0 .exit := exists_at hn hcov (own_of_len h0 (j := 0) (by omega) rfl)
    -- CTA 0's wait reads byte `s[0]` from the remote store.
    have hrf : G.rf y (.s 0) b0 := by
      obtain ⟨W, hW⟩ := ha.wf.rf_total b0 (.s 0) (by simp [Exec.Reads, Exec.acc?, eb0, wt0, Op.reads]) (by simp [Exec.In, Exec.fp, eb0, wt0, Ev.fp, s4])
      obtain ⟨hWw, -, hWl, -⟩ := ha.wf.rf_wf W _ b0 hW
      rcases hs W with ⟨l', h⟩ | h | h | h | h | h | h | h | h | h
      · exact (not_init_src hs ha hro (j := 0) ea0 eb0 (by simp) hW ⟨_, _, h⟩).elim
      · have := byte0 hs ha eb0 hW (by simp [Exec.fp, h, st0, Ev.fp, s4]) (x := 0)
          (by simp [Exec.wv, Exec.acc?, h, st0, Val.part, bits])
        cases this
      · exact absurd hWl (by simp [Exec.In, Exec.fp, h, Peer.rel, Ev.fp, g4])
      · exact absurd hWw (by simp [Exec.Writes, Exec.acc?, h, ld0, Op.writes])
      · exact absurd hWw (by simp [Exec.Writes, Exec.acc?, h, wt0, Op.writes])
      · exact absurd hWw (by simp [Exec.Writes, Exec.acc?, h])
      · exact absurd hWw (by simp [Exec.Writes, Exec.acc?, h, ld1, Op.writes])
      · exact absurd hWw (by simp [Exec.Writes, Exec.acc?, h, wt1, Op.writes])
      · rwa [hinj ((name_sty hn h0 h1 h).trans (name_sty hn h0 h1 ey).symm)] at hW
      · exact absurd hWw (by simp [Exec.Writes, Exec.acc?, h])
    apply hwc
    rw [show G.home l = 0 by rw [hhome]; rfl]
    refine ⟨⟨a0, ⟨_, _, _, _, ea0⟩, by simp [Exec.ctaOf, Exec.thOf, ea0, hcta, P],
      .inl (BasePath.reach (base_hand hs ha hro ea0 eb1 ey))⟩, x0, ⟨_, _, _, ex0⟩,
      by simp [Exec.ctaOf, Exec.thOf, ex0, hcta, P], .inr ?_⟩
    exact .tail (.single (.inr (.inr ⟨_, hrf⟩)))
      (.inl (.inl ⟨.inl (by simp [Exec.blocks, Exec.acc?, eb0, wt0, Op.blocks]),
        Prog.po_own hro eb0 ex0 (.inl (by decide)), .inl (by simp [Exec.acq, Exec.acc?, eb0, wt0, Op.acq])⟩))
  · exact absurd (wv_obj hs w) (by cases h : G.wv w <;> simp_all [Val.owed, Val.obj])

/-- **The hand-off stops nowhere** (`Prog.Hangs`). In a stall, the events no wait precedes are done, the release among
them (thread 0 has made at least two steps: one with all its events done has exited); thread 1's wait is no waiting
point, the release being the flag's coherence-last write in the execution of the events done (it answers on 1), so
thread 1's events are all done and it has exited, its remote store done; then thread 0's wait is the waiting point,
and the remote store is `s`'s coherence-last write (the plain store reaches it, `cause_hand`): it answers on 1. -/
theorem no_hang : ¬P.Hangs := by
  classical
  rintro ⟨runs, -, E, G, D, _, ⟨name, hinj, hcov, hn, hro, -, -, hsp, -⟩, hh, -, hth⟩
  replace hh := hh.whole
  obtain ⟨s0, g0, hx0⟩ := hth 0
  obtain ⟨s1, g1, hx1⟩ := hth 1
  obtain ⟨u0, w0, h0, hex0, go0⟩ := thread0 g0
  obtain ⟨u1, w1, h1, hex1, go1⟩ := thread1 g1
  replace hx0 := fun h => by_contra fun e => (hx0 h).elim (fun no => (go0 e).elim fun _ ⟨_, hv⟩ => no _ _ hv)
    fun ⟨_, _, _, _, _, _, ha⟩ => nomatch ha
  replace hx1 := fun h => by_contra fun e => (hx1 h).elim (fun no => (go1 e).elim fun _ ⟨_, hv⟩ => no _ _ hv)
    fun ⟨_, _, _, _, _, _, ha⟩ => nomatch ha
  have hs := shape_of (ev_cases hn h0 h1)
  obtain ⟨H, hp, ha, hl⟩ := hh.2.2.2.2
  have hsH := shape_sub hp hs
  have hroH : H.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := hp.2.1.trans hro
  -- The events no blocking event precedes are done.
  have early : ∀ e, (G.ev e = .own 0 (0, 0) 0 st0 ∨ G.ev e = .own 0 (0, 1) 0 rel ∨
      G.ev e = .own 0 (0, 2) 0 (ld0 u0) ∨ G.ev e = .own 1 (1, 0) 0 (ld1 u1)) → D e := fun e he => by
    by_contra hd
    obtain ⟨b, ⟨-, hbl, -⟩, hbe⟩ :=
      hh.held e (by rcases he with h | h | h | h <;> exact ⟨_, _, _, _, h⟩) hd
    rcases blocking hs hbl with hb | hb <;> rcases hbe with rfl | hpo <;> rcases he with h | h | h | h
    all_goals first
      | (rw [hb] at h; simp [st0, Peer.rel, ld0, ld1, wt0, wt1] at h)
      | (have := po_pos hro hpo hb h; simp at this)
  -- Thread 0 has made two steps: else its events, at most the plain store, are done and it has not exited.
  have hlen0 : 2 ≤ (runs 0).length := by
    by_contra hlt
    have := hex0 (hx0 fun e he => by
      rcases hs e with ⟨l, h⟩ | h | h | h | h | h | h | h | h | h
      · simp [Exec.thOf, h] at he
      · exact early e (.inl h)
      all_goals first
        | (simp [Exec.thOf, h] at he; done)
        | (have := pos_of hn h; omega))
    rw [this] at hlt; simp [recs0] at hlt
  obtain ⟨r, er⟩ : ∃ e, G.ev e = .own 0 (0, 1) 0 rel := exists_at hn hcov (own_of_len h0 (j := 0) (by omega) rfl)
  have dr := early r (.inr (.inl er))
  -- Thread 1's wait is no waiting point.
  have nowait1 : ∀ b, G.WaitsAt D b → G.ev b = .own 1 (1, 0) 1 (wt1 w1) → False := fun b hb eb => by
    have blocked := hl b hb trivial
    unfold Exec.Blocked at blocked
    obtain ⟨-, v, hret, hans⟩ := blocked
    let r' : {e // D e} := ⟨r, dr⟩
    have er' : H.ev r' = .own 0 (0, 1) 0 rel := hp.own er
    have wr' : H.Writes r' := by simp [Exec.Writes, Exec.acc?, er', Peer.rel, Op.writes]
    have hv := last_val (m := 1) (k := 8) ha (fun x => wv_obj hsH x) wr' (by simp [Exec.fp, er', eb, Peer.rel, wt1, Ev.fp])
      (LemLast.co_last ha wr' (Exec.not_init_own er') fun w' hw' hov hi hne => by
        exfalso
        obtain ⟨l, hl1, hl2⟩ := hov
        rcases hsH w' with ⟨l', h⟩ | h | h | h | h | h | h | h | h | h
        · exact hi ⟨_, _, h⟩
        · exact fp_disj hsH h er' hl1 hl2
        · exact hne (Subtype.ext (hinj ((name_rel hn h0 h1 (hp.own_iff.1 h)).trans (name_rel hn h0 h1 er).symm)))
        all_goals first
          | (simp [Exec.Writes, Exec.acc?, h, ld0, wt0, ld1, wt1, Op.writes] at hw'; done)
          | exact fp_disj hsH h er' hl1 hl2)
      (by simp [Exec.wv, Exec.acc?, er', Peer.rel]) (fun l _ => by rw [hp.2.2.2.2.1, hsp]; cases l <;> rfl)
      (by simp [Exec.fp, er', Peer.rel, Ev.fp, g4]) hret
    rw [show H.wv r' = .num 1 by simp [Exec.wv, Exec.acc?, er', Peer.rel]] at hv
    subst hv
    simp [Exec.acc?, eb, wt1, Op.withVal, Op.answers, Peer.test, Cond.eval_cmp, Cmp.on, Cmp.test] at hans
  -- So thread 1's events are all done, and it has exited.
  have hd1 : ∀ e, G.thOf e = some 1 → D e := fun e he => by
    by_contra hd
    have hth : G.IsThread e := by
      rcases hs e with ⟨l, h⟩ | h | h | h | h | h | h | h | h | h
      · simp [Exec.thOf, h] at he
      all_goals exact ⟨_, _, _, _, h⟩
    obtain ⟨b, hwb, hbe⟩ := hh.held e hth hd
    rcases blocking hs hwb.2.1 with hb | hb
    · have : G.thOf b = G.thOf e := by
        rcases hbe with rfl | ⟨t, r, r', k, k', x, y, hb', he', -⟩
        · rfl
        · simp [Exec.thOf, hb', he']
      rw [he] at this; simp [Exec.thOf, hb] at this
    · exact nowait1 b hwb hb
  have hr1 := hex1 (hx1 hd1)
  obtain ⟨y, ey⟩ : ∃ e, G.ev e = .own 1 (1, 2) 0 sty :=
    exists_at hn hcov (own_of_len h1 (j := 0) (by rw [hr1]; simp [recs1]) rfl)
  obtain ⟨b1, eb1⟩ : ∃ e, G.ev e = .own 1 (1, 0) 1 (wt1 w1) :=
    exists_at hn hcov (own_of_len h1 (j := 0) (by rw [hr1]; simp [recs1]) rfl)
  have dy := hd1 y (by simp [Exec.thOf, ey])
  have db1 := hd1 b1 (by simp [Exec.thOf, eb1])
  -- Where a thread waits is thread 0's wait.
  obtain ⟨e0, he0, hd0⟩ := hh.2.2.2.1
  obtain ⟨b, hb, -⟩ := hh.held e0 he0 hd0
  have eb : G.ev b = .own 0 (0, 2) 1 (wt0 w0) := by
    rcases blocking hs hb.2.1 with h | h
    · exact h
    · exact (nowait1 b hb h).elim
  have blocked := hl b hb trivial
  unfold Exec.Blocked at blocked
  obtain ⟨-, v, hret, hans⟩ := blocked
  -- In the execution of the events done, the remote store is `s`'s coherence-last write: the wait reads 1.
  let y' : {e // D e} := ⟨y, dy⟩
  let b1' : {e // D e} := ⟨b1, db1⟩
  have ey' : H.ev y' = .own 1 (1, 2) 0 sty := hp.own ey
  have eb1' : H.ev b1' = .own 1 (1, 0) 1 (wt1 w1) := hp.own eb1
  have wy' : H.Writes y' := by simp [Exec.Writes, Exec.acc?, ey', sty, Op.writes]
  have hv := last_val (m := 1) (k := 8) ha (fun x => wv_obj hsH x) wy' (by simp [Exec.fp, ey', eb, sty, wt0, Ev.fp])
    (LemLast.co_last ha wy' (Exec.not_init_own ey') fun w' hw' hov hi hne => by
      obtain ⟨l, hl1, hl2⟩ := hov
      rcases hsH w' with ⟨l', h⟩ | h | h | h | h | h | h | h | h | h
      · exact (hi ⟨_, _, h⟩).elim
      · exact cause_hand hsH ha hroH h eb1' ey'
      · exact (fp_disj hsH ey' h hl2 hl1).elim
      all_goals first
        | (simp [Exec.Writes, Exec.acc?, h, ld0, wt0, ld1, wt1, Op.writes] at hw'; done)
        | exact (hne (Subtype.ext (hinj ((name_sty hn h0 h1 (hp.own_iff.1 h)).trans
            (name_sty hn h0 h1 ey).symm)))).elim)
    (by simp [Exec.wv, Exec.acc?, ey', sty]) (fun l _ => by rw [hp.2.2.2.2.1, hsp]; cases l <;> rfl)
    (by simp [Exec.fp, ey', sty, Ev.fp, s4]) hret
  rw [show H.wv y' = .num 1 by simp [Exec.wv, Exec.acc?, ey', sty]] at hv
  subst hv
  simp [Exec.acc?, eb, wt0, Op.withVal, Op.answers, Peer.test, Cond.eval_cmp, Cmp.on, Cmp.test] at hans


end Peer

/-- **The peer hand-off is safe**: a remote store into a peer CTA's shared memory, after a release the storing thread's
polling acquire reads, the peer polling its word for the store before it exits. -/
theorem peer_safe : Peer.P.Safe :=
  Prog.safe_of Peer.defined ⟨4, fun _ ⟨hr, _⟩ _ _ hx ha _ => Peer.bounded_ok hr hx ha⟩ Peer.no_hang

end Lachesis.SafeTests

#print axioms Lachesis.SafeTests.loop_unbounded
#print axioms Lachesis.SafeTests.lifetime_before_exit
#print axioms Lachesis.SafeTests.leak_before_dealloc
#print axioms Lachesis.SafeTests.hang_no_arrival
#print axioms Lachesis.SafeTests.hang_then_stuck
#print axioms Lachesis.SafeTests.branch_hang
#print axioms Lachesis.SafeTests.undefined_operand
#print axioms Lachesis.SafeTests.peer_exited
#print axioms Lachesis.SafeTests.peer_awaited
#print axioms Lachesis.SafeTests.peer_unstarted
#print axioms Lachesis.SafeTests.window_query
#print axioms Lachesis.SafeTests.window_no_query
#print axioms Lachesis.SafeTests.B3.fails
#print axioms Lachesis.SafeTests.B3.hangs
#print axioms Lachesis.SafeTests.b3_not_safe
#print axioms Lachesis.SafeTests.b1_not_safe
#print axioms Lachesis.SafeTests.B1.stuck
#print axioms Lachesis.SafeTests.B1.hangs
#print axioms Lachesis.SafeTests.E1.fails
#print axioms Lachesis.SafeTests.E1.hangs
#print axioms Lachesis.SafeTests.e1_not_safe
#print axioms Lachesis.SafeTests.E1.completes
#print axioms Lachesis.SafeTests.a1_not_safe
#print axioms Lachesis.SafeTests.A1.race
#print axioms Lachesis.SafeTests.Peer.launch
#print axioms Lachesis.SafeTests.peer_safe
