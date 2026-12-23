import Tests.Racer
import Tools.Cert

/-! # Bad runs exhibited

**A bad program's test**, here and wherever a small program is shown bad (`Tests/Safe.lean`), has four parts, each a line or
a few:
* the program: a `Prog` (built in Lean, or decoded from its text, a kernel launch's included);
* its witness `w : Cert.Witness`: each thread's steps in program order (each its line's instruction and the choice its
  step takes), then reads-from (write, byte, read), coherence and the Fence-SC order over the runs' positions (`Name`),
  its doc comment saying the run in words;
* its claim, decided by `native_decide` (`Tools/Cert.lean`): `not_safe : ¬P.Safe := Cert.not_safe w c` for the claim
  `c` the run shows; where the run stops for good, `hangs : P.Hangs := Cert.hangs_of (w := w) (done := …)
  (vals := …)`, and `not_safe` from it, with `stuck` (`stuck_at`) where a thread's run ends at a line no step passes;
  where another run of the program completes, its witness and `Cert.admits`; where a fault is the point, `bad`: a
  complete run of every thread, meeting no warp instance, with an admitted execution in which that fault holds
  (`Cert.admits`, or `Cert.Witness.base_of` and `Cert.admitted_of` on `w`'s own execution), the fault named by a lemma
  over every admitted execution of every complete run (`Racer.mixed_race`) or decided on `w`'s execution and carried
  to every location (`Exec.Ext`: `LeftoverW.bad`; a race, `Cert.race_of`, `SafeTests.A1.race`);
* what no single run shows (every run, every execution, every launch), proved over the model beside it:
  `LeftoverW.no_leftover_value` (no execution of a run is admitted), `WaitTrapW.not_complete` (no run is complete).

The execution the check decides lists the initial values of the locations the runs touch and of the witness's `locs`
(a final cell's bytes no run touches); each claim is stated of it with every other location's initial value added
(`Cert.execAll`, `Exec.Ext`), so a program over infinite locations, a kernel launch's (`KLaunch.prog`), takes a witness
as any other.

`HighWordW`'s arrive reads the `init`'s object state, as `Returns` requires of a read taking a byte from an object's
state (S:28749–28750).

`returns_reordered` is a decided fact of `Exec.Returns`. -/

namespace Lachesis.Witness

open Lachesis Lachesis.Exec

set_option linter.unusedSectionVars false

theorem valid_of_step {R L : Type} [DecidableEq R] {env : Env R L} {s s' : TState R} {r : StepOut L} {g : Guard R}
    {i : Instr R} (c : Choice i) (hc : env.code[s.pc]? = some (g, i)) (h : step env s g i c = some (r, s')) :
    Valid env s r s' := by
  unfold Valid; rw [hc]; exact ⟨c, h⟩

section Generic

variable {I : Ids} [I.One] {E : Type} {G : Exec I E}

/-- **A read of a write's bytes in another order returns them in its own order** (`Exec.Returns`): bytes 02 01 read
last first are 0x0201, not the write's 0x0102. A swizzled MMA row reads a copy's bytes so (`Env.mmaReads`). A rule
taking two footprints of the same bytes for the same footprint lets such a read return nothing, and a program that
reaches it passes with no execution (issue #744). -/
theorem returns_reordered {w : E} {a b : I.Loc} (hab : a ≠ b) (ha : (G.space a).bits = 8) (hb : (G.space b).bits = 8)
    (hf : G.fp w = [a, b]) (hv : G.wv w = .num 0x0102) :
    G.Returns (fun w' _ => w' = w) [b, a] (.num 0x0201) ∧ ¬G.Returns (fun w' _ => w' = w) [b, a] (.num 0x0102) := by
  refine ⟨.inr ⟨⟨_, rfl, ?_⟩, fun w' l h => ⟨?_, fun i j x hi hj hx => ?_⟩⟩, fun h => ?_⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hb, ha]; decide
  · subst h; simp [hv, Val.obj]
  · subst h; rw [hf] at hj; rw [hv] at hx
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp_all [Val.part, bits]
    subst hx; decide
  · rcases h with ⟨ho,_⟩ | ⟨_,parts⟩
    · cases ho
    have := (parts w b rfl).2 0 1 1 rfl (by simp [hf])
      (by simp [hv, hb, Val.part, bits])
    simp [hb, Val.part, bits] at this

end Generic

section Stuck

variable {Th Cta Clu L R : Type} [DecidableEq R] [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] [FinEnum Th] {P : Prog Th Cta Clu L R}

/-- **Thread `t` of `w`'s run ends at `s`, where no step is valid**: the thread reaches `s` (`Run`), and no step is
valid there (`Cert.stuck_of`). -/
theorem stuck_at {w : Cert.Witness Th L R} {t : Th} {s : TState R} (hran : Cert.ran (w.tab P) = true)
    (hs : (Cert.runIn (w.tab P) t).map Prod.snd = some s) (hst : Cert.stuckAt (P.env t) s = true) :
    (∃ rs, Run (P.env t) (P.env t).start rs s) ∧ ∀ r s', ¬Valid (P.env t) s r s' := by
  obtain ⟨s', hs', hrun⟩ := Cert.run_runs hran t
  rw [hs'] at hs
  cases hs
  exact ⟨⟨_, hrun⟩, (Cert.stuck_of hst).2⟩

end Stuck

/-! ## `mbar-high-word-stored` -/

namespace HighWordW

open Decided.HighWord

def lo4 : List Loc := [.bar 0, .bar 1, .bar 2, .bar 3]

/-- What the arrive reads: the `init`'s object state. -/
def v0 : Val := .mbar (MbState.fresh one.1)

/-- The run: the `init`, the store, the arrive reading the object state (its low bytes from the `init`, its high bytes
from the store's 0), the exit; coherence the program order of overlapping writes, after the initial bytes. -/
def w : Cert.Witness (Fin 1) Loc Reg where
  steps _ := [⟨.mbInit (.shared 0) (.imm 1), ()⟩, ⟨.st .weak (.sp .shared) 4 (.shared 4) [.imm 0], ()⟩,
    ⟨.arrive (.strong (.relaxed, .release) .cta) (.sp .shared) 0 (.shared 0) (.imm 1) (.imm 0), (v0, 0)⟩, ⟨.exit, ()⟩]
  rf := lo4.map (fun l => (.own 0 0 0 0, l, .own 0 2 0 0)) ++ hi4.map fun l => (.own 0 1 0 0, l, .own 0 2 0 0)
  co := b8.flatMap (fun l => [(.init l, .own 0 0 0 0), (.init l, .own 0 2 0 0)]) ++
    hi4.map (fun l => (.init l, .own 0 1 0 0)) ++
    [(.own 0 0 0 0, .own 0 1 0 0), (.own 0 0 0 0, .own 0 2 0 0), (.own 0 1 0 0, .own 0 2 0 0)]
  sc := []

/-- **`mbar-high-word-stored` is bad**: a complete run of its thread, meeting no warp instance, has an admitted
execution (`w`, checked), and it is faulty (`Invalid`, S:28749–28750). -/
theorem bad : ∃ runs, P.Complete runs ∧ P.Met runs ∧
    ∃ (E : Type) (G : Exec (ids (Fin 1) Unit Unit Loc) E), P.Executes runs G ∧ G.Admitted ∧ G.Faulty := by
  obtain ⟨runs, hr, hc, E, G, hx, ha, -⟩ := Cert.admits (P := P) w [] [] (by native_decide)
  exact ⟨runs, hc, hr.2.1, E, G, hx, ha, .inl (.inr (.inr (.inr (.inl (invalid hc hx ha)))))⟩

/-- **`mbar-high-word-stored` is not safe**: `w`'s execution is admitted and wrong (`Cert.not_safe`). -/
theorem not_safe : ¬P.Safe := Cert.not_safe w .wrong (by native_decide)

end HighWordW

/-! ## `st.u64` beside `ld.u32` of its low half -/

namespace Cmp3W

open Decided.Cmp3

/-- The run: the load reads 0 from the initial bytes; the store is coherence-after them. -/
def w : Cert.Witness (Fin 2) Loc Reg where
  steps t := if t = 0 then
      [⟨.alu .mov 0 [.imm 1], (1 : Nat)⟩, ⟨.st (.strong .relaxed .gpu) (.sp .global) 8 (.imm 0) [.reg 0], ()⟩, ⟨.exit, ()⟩]
    else [⟨.ld (.strong .relaxed .gpu) (.sp .global) 4 [1] (.imm 0), [(.num 0, 0)]⟩, ⟨.exit, ()⟩]
  rf := x4.map fun l => (.init l, l, .own 1 0 0 0)
  co := x8.map fun l => (.init l, .own 0 1 0 0)
  sc := []

/-- **The `st.u64`/`ld.u32` program is bad**: a complete run of its threads, meeting no warp instance, has an admitted
execution (`w`, checked), and it races (PTX's mixed-size data race, S:7124–7129). -/
theorem bad : ∃ runs, P.Complete runs ∧ P.Met runs ∧
    ∃ (E : Type) (G : Exec (ids (Fin 2) (Fin 2) Unit Loc) E), P.Executes runs G ∧ G.Admitted ∧ G.Faulty := by
  obtain ⟨runs, hr, hc, E, G, hx, ha, -⟩ := Cert.admits (P := P) w [] [] (by native_decide)
  exact ⟨runs, hc, hr.2.1, E, G, hx, ha, .inl (.inl (mixed_race hc hx ha.wf))⟩

/-- **The `st.u64`/`ld.u32` program is not safe**: `w`'s execution is admitted and wrong (`Cert.not_safe`). -/
theorem not_safe : ¬P.Safe := Cert.not_safe w .wrong (by native_decide)

end Cmp3W

/-! ## `mp-u64-data-u16-racer-flag-relaxed` -/

namespace RacerW

open Racer

/-- The run: thread 0 stores `x` and releases `flag`, thread 1 stores `x`'s bytes 4–5, the reader acquires `flag` and
loads `x`'s low half, both reading 0 from the initial bytes; coherence the initial bytes first, then thread 0's store,
then thread 1's. -/
def w : Cert.Witness (Fin 3) Loc Reg where
  steps t := if t = 0 then
      [⟨.alu .mov 0 [.imm 0x0101010101010101], (0x0101010101010101 : Nat)⟩,
       ⟨.st (.strong .relaxed .gpu) (.sp .global) 8 (.imm 0) [.reg 0], ()⟩,
       ⟨.st (.strong .release .gpu) (.sp .global) 4 (.imm 128) [.imm 1], ()⟩, ⟨.exit, ()⟩]
    else if t = 1 then
      [⟨.alu .mov 1 [.imm 0x8181], (0x8181 : Nat)⟩, ⟨.st (.strong .relaxed .gpu) (.sp .global) 2 (.imm 4) [.reg 1], ()⟩,
       ⟨.exit, ()⟩]
    else [⟨.ld (.strong .acquire .gpu) (.sp .global) 4 [2] (.imm 128), [(.num 0, 0)]⟩,
      ⟨.ld (.strong .relaxed .gpu) (.sp .global) 4 [3] (.imm 0), [(.num 0, 0)]⟩, ⟨.exit, ()⟩]
  rf := fl.map (fun l => (.init l, l, .own 2 0 0 0)) ++ x4.map fun l => (.init l, l, .own 2 1 0 0)
  co := x8.map (fun l => (.init l, .own 0 1 0 0)) ++ fl.map (fun l => (.init l, .own 0 2 0 0)) ++
    x45.map (fun l => (.init l, .own 1 1 0 0)) ++ [(.own 0 1 0 0, .own 1 1 0 0)]
  sc := []

/-- **The racer program is bad**: a complete run of its threads, meeting no warp instance, has an admitted execution
(`w`, checked), and it races (PTX's mixed-size data race, S:7124–7129). -/
theorem bad : ∃ runs, P.Complete runs ∧ P.Met runs ∧
    ∃ (E : Type) (G : Exec (ids (Fin 3) (Fin 3) Unit Loc) E), P.Executes runs G ∧ G.Admitted ∧ G.Faulty := by
  obtain ⟨runs, hr, hc, E, G, hx, ha, -⟩ := Cert.admits (P := P) w [] [] (by native_decide)
  exact ⟨runs, hc, hr.2.1, E, G, hx, ha, .inl (.inl (mixed_race hc hx ha.wf))⟩

/-- **The racer program is not safe**: `w`'s execution is admitted and wrong (`Cert.not_safe`). -/
theorem not_safe : ¬P.Safe := Cert.not_safe w .wrong (by native_decide)

end RacerW

/-! ## Two atomics of different sizes (`Decided.AtomMixed`) -/

namespace AtomMixedW

open Decided Decided.AtomMixed

def hi4 : List XLoc := [.x 4, .x 5, .x 6, .x 7]

/-- The run: the `u32` atomic first, reading 0 from the initial bytes; the `u64` atomic reads its 1 at bytes 0–3 and
the initial 0 above; coherence the initial bytes first, then the `u32` atomic, then the `u64` one. -/
def w : Cert.Witness (Fin 2) XLoc (Fin 1) where
  steps t := if t = 0 then
      [⟨.atom (.strong (.relaxed, .relaxed) .gpu) (.sp .global) 8 (.alu (.add (8 * 8))) 0 (.imm 0) [.imm 1], (.num 1, 1)⟩, ⟨.exit, ()⟩]
    else [⟨.atom (.strong (.relaxed, .relaxed) .gpu) (.sp .global) 4 (.alu (.add (8 * 4))) 0 (.imm 0) [.imm 1], (.num 0, 0)⟩, ⟨.exit, ()⟩]
  rf := x4.map (fun l => (.init l, l, .own 1 0 0 0)) ++ x4.map (fun l => (.own 1 0 0 0, l, .own 0 0 0 0)) ++
    hi4.map fun l => (.init l, l, .own 0 0 0 0)
  co := x8.map (fun l => (.init l, .own 0 0 0 0)) ++ x4.map (fun l => (.init l, .own 1 0 0 0)) ++
    [(.own 1 0 0 0, .own 0 0 0 0)]
  sc := []

/-- **Two atomics of different sizes on one object are bad**: a complete run, meeting no warp instance, has an admitted
execution (`w`, checked), and it races (atomicity needs moral strength, which needs complete overlap, S:7108,
S:7421–7423, S:7431–7432). -/
theorem bad : ∃ runs, P.Complete runs ∧ P.Met runs ∧
    ∃ (E : Type) (G : Exec (ids (Fin 2) (Fin 2) Unit XLoc) E), P.Executes runs G ∧ G.Admitted ∧ G.Faulty := by
  obtain ⟨runs, hr, hc, E, G, hx, ha, -⟩ := Cert.admits (P := P) w [] [] (by native_decide)
  exact ⟨runs, hc, hr.2.1, E, G, hx, ha, .inl (.inl (mixed_race hc hx ha))⟩

/-- **Two atomics of different sizes are not safe**: `w`'s execution is admitted and wrong (`Cert.not_safe`). -/
theorem not_safe : ¬P.Safe := Cert.not_safe w .wrong (by native_decide)

end AtomMixedW

/-! ## `tear-st-v2-b64-ld-v4-b32-shared` -/

namespace TearW

open Decided.Tear

/-- The warp's instance of `barrier.sync 0`: lanes 0 and 1 offer its line 2. -/
def ins0 : Offers := fun k => if k = 0 ∨ k = 1 then some { site := 2 } else none

/-- The run: thread 0's two `st.u64` of 0, `barrier.sync 0`, its `st.v2.b64` of 1s; thread 1's two unread moves,
`barrier.sync 0` at thread 0's line 2 and `ld.v4.b32` reading 0s. Both lanes meet `ins0`; at the instance's word thread
0's arrival reads the word's `arrived 0`, thread 1's `arrived 1`, both waits `arrived 2`; at the barrier's word thread
0's arrival, weighing 31 of the count 32, reads the first phase with none, thread 1's, weighing one, reads thread 0's
31 and completes the phase, and both waits read the second phase; the load's elements read the 0s. Coherence: the
initial values first, then the writes in that order. -/
def w : Cert.Witness (Fin 2) Loc Reg where
  steps t := if t = 0 then
      [⟨.st .weak (.sp .shared) 8 (.shared 0) [.imm 0], ()⟩, ⟨.st .weak (.sp .shared) 8 (.shared 8) [.imm 0], ()⟩,
       ⟨.bar (.imm 0) (.imm 0) .sync, ((ins0, .arrived 0, .arrived 2), .bar ⟨[], 0, (0, none), 0⟩, .bar ⟨[0], 0, (0, none), 0⟩)⟩,
       ⟨.alu .mov 1 [.imm 1], 1⟩, ⟨.alu .mov 0 [.imm 1], 1⟩,
       ⟨.st (.strong .relaxed .cta) (.sp .shared) 8 (.shared 0) [.reg 0, .reg 0], ()⟩, ⟨.exit, ()⟩]
    else [⟨.alu .mov 1 [.imm 0], 0⟩, ⟨.alu .mov 1 [.imm 0], 0⟩,
       ⟨.bar (.imm 0) (.imm 0) .sync, ((ins0, .arrived 1, .arrived 2), .bar ⟨[], 31, (0, none), 0⟩, .bar ⟨[0], 0, (0, none), 0⟩)⟩,
       ⟨.ld (.strong .relaxed .cta) (.sp .shared) 4 [2, 3, 4, 5] (.shared 0),
        [(.num 0, 0), (.num 0, 0), (.num 0, 0), (.num 0, 0)]⟩, ⟨.exit, ()⟩]
  rf := [(.init (.meet 0), .meet 0, .own 0 2 0 1), (.own 0 2 0 1, .meet 0, .own 1 2 0 1),
      (.own 1 2 0 1, .meet 0, .own 0 2 1 0), (.own 1 2 0 1, .meet 0, .own 1 2 1 0),
      (.init (.barrier 0), .barrier 0, .own 0 2 2 0), (.own 0 2 2 0, .barrier 0, .own 1 2 2 0),
      (.own 1 2 2 0, .barrier 0, .own 0 2 3 0), (.own 1 2 2 0, .barrier 0, .own 1 2 3 0)] ++
    [0, 1, 2, 3].flatMap fun j => (xs (4 * j) 4).map fun l => (.own 0 (j / 2) 0 0, l, .own 1 3 0 j)
  co := [(.init (.meet 0), .own 0 2 0 1), (.init (.meet 0), .own 1 2 0 1), (.own 0 2 0 1, .own 1 2 0 1),
      (.init (.barrier 0), .own 0 2 2 0), (.init (.barrier 0), .own 1 2 2 0), (.own 0 2 2 0, .own 1 2 2 0)] ++
    [0, 1].flatMap fun j => (xs (8 * j) 8).flatMap fun l =>
      [(.init l, .own 0 j 0 0), (.init l, .own 0 5 0 j), (.own 0 j 0 0, .own 0 5 0 j)]
  sc := []

/-- **`tear-st-v2-b64-ld-v4-b32-shared` is bad**: a complete run of both threads, whose meetings read the warp's
instance read off them, has an admitted execution (`w`, checked), and it races (PTX's mixed-size data race,
S:7124–7129; `Decided.Tear.mixed_race`, over every well-formed execution of every complete run). -/
theorem bad : ∃ runs, P.Complete runs ∧ P.Met runs ∧
    ∃ (E : Type) (G : Exec (ids (Fin 2) Unit Unit Loc) E), P.Executes runs G ∧ G.Admitted ∧ G.Faulty := by
  obtain ⟨runs, hr, hc, E, G, hx, ha, -⟩ := Cert.admits (P := P) w [] [] (by native_decide)
  exact ⟨runs, hc, hr.2.1, E, G, hx, ha, .inl (.inl (mixed_race hc hx ha.wf))⟩

end TearW

/-! ## A one-byte load of leftover shared memory

`ld.relaxed.cta.shared.u8 %r1, [s]` with `s` holding what earlier CTAs left (S:4177–4179; T651): the load returns a
number (`Exec.Returns`), here 0, and the execution is admitted and faulty by `Exec.ReadsLeftover`. A reading of `Returns`
whose one-write clause also covered a write of leftover contents would ask the value to be both `.leftover` (the
initial write, the one write covering the byte) and a number, so this run would have no admitted execution and its
fault would be lost (`bad`). A reading without the number (`∃ n, v = .num n`) would admit the run in which the load
returns `.leftover` itself, which `no_leftover_value` refutes in every execution. -/

namespace LeftoverW

/-- The byte `s`. -/
inductive Loc | s
  deriving DecidableEq

instance : Inhabited Loc := ⟨.s⟩

def locate (_ : Win) (_ n : Nat) : Option Loc := if n = 0 then some .s else none

def env (_ : Fin 1) : Env (Fin 1) Loc :=
  { code := [(none, .ld (.strong .relaxed .cta) (.sp .shared) 1 [0] (.imm 0)), (none, .exit)], tid := 0, locate,
    round := fun _ => default, wgLanes := 1, ctaSize := 1, cluSize := 1, bar := fun _ => default,
    meet := fun _ => default }

/-- The launch leaves `s`'s contents leftover. -/
def P : Prog (Fin 1) (Fin 1) Unit Loc (Fin 1) :=
  { env, cta := id, clu := fun _ => (), init := fun _ => .leftover, space := fun _ => .shared, home := fun _ => 0,
    answer := fun _ => none }

/-- The run: the load reads 0 from `s`'s initial (leftover) contents, then the exit. -/
def w : Cert.Witness (Fin 1) Loc (Fin 1) where
  steps _ := [⟨.ld (.strong .relaxed .cta) (.sp .shared) 1 [0] (.imm 0), [(.num 0, 0)]⟩, ⟨.exit, ()⟩]
  rf := [(.init .s, .s, .own 0 0 0 0)]
  co := []
  sc := []

/-- **The one-byte load of leftover shared memory is bad**: a complete run of its thread, meeting no warp instance,
has an admitted execution (`w`'s, checked), in which the load returns a number (0) and reads leftover contents. -/
theorem bad : ∃ runs, P.Complete runs ∧ P.Met runs ∧
    ∃ (E : Type) (G : Exec (ids (Fin 1) (Fin 1) Unit Loc) E), P.Executes runs G ∧ G.Admitted ∧
      ∃ i, G.ReadsLeftover i ∧ G.rv i = .num 0 := by
  have hb : w.base P = true := by native_decide
  obtain ⟨hran, hr, hx⟩ := Cert.Witness.base_of hb
  obtain ⟨i, hl, hv⟩ : ∃ i, (w.G P).ReadsLeftover i ∧ (w.G P).rv i = .num 0 := by native_decide
  exact ⟨_, Cert.complete_of hran (by native_decide), hr.2.1, _, w.X P, hx,
    (w.ext hb).admitted (Cert.admitted_of _ (by native_decide)), _, (w.ext hb).leftover hl, ((w.ext hb).rv_g i).trans hv⟩

/-- **The one-byte load of leftover shared memory is not safe**: `w`'s execution is admitted and wrong
(`Cert.not_safe`). -/
theorem not_safe : ¬P.Safe := Cert.not_safe w .wrong (by native_decide)

/-- The run in which the load returns `.leftover` itself (`Loaded` takes any register value for it). -/
def runsL : Fin 1 → List (StepOut Loc) := fun _ =>
  [⟨[[.acc ⟨[.s], .read (.strong .relaxed .cta) .ret .leftover⟩]], []⟩, ⟨[[.exit]], []⟩]

theorem completeL : P.Complete runsL := by
  refine Prog.complete_of fun t => ?_
  fin_cases t
  apply Exists.intro
  constructor
  · refine ⟨_, valid_of_step (g := none) (i := .ld (.strong .relaxed .cta) (.sp .shared) 1 [0] (.imm 0)) [(.leftover, 0)] rfl
      rfl, ?_⟩
    exact ⟨_, valid_of_step (g := none) (i := .exit) () rfl rfl, rfl⟩
  · rfl

/-- What separates the reading without `∃ n, v = .num n`: no execution of the run in which the load returns `.leftover`
is admitted (`Admitted.rv_ne_leftover`). Under that reading `Returns` asks nothing of this load's value (no source is an
object's state, the leftover write has no bytes, the one-write clause skips it), so `w`'s execution with the value
`.leftover` would be admitted as `w`'s is. -/
theorem no_leftover_value {E : Type} (G : Exec (ids (Fin 1) (Fin 1) Unit Loc) E) (hx : P.Executes runsL G) :
    ¬G.Admitted := by
  obtain ⟨name, -, hall, hev, -⟩ := hx
  obtain ⟨e, he⟩ := hall (.own 0 0 0 0) (by simp [Prog.evAt, ownAt, runsL])
  have h := hev e
  rw [he] at h
  have h' : P.evAt runsL (.own 0 0 0 0) =
      some (.own 0 (0, 0) 0 (.acc ⟨[.s], .read (.strong .relaxed .cta) .ret .leftover⟩)) := rfl
  rw [h'] at h
  have hg : G.ev e = .own 0 (0, 0) 0 (.acc ⟨[.s], .read (.strong .relaxed .cta) .ret .leftover⟩) := by
    cases hge : G.ev e with
    | own t r k x =>
      rw [hge] at h
      simp only [Event.mapE, Option.some.injEq, Event.own.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl
    | init l v => rw [hge] at h; simp [Event.mapE] at h
    | unit i b => rw [hge] at h; simp [Event.mapE] at h
  intro hadm
  exact hadm.rv_ne_leftover (r := e) (by simp [Exec.Reads, Exec.acc?, hg, Op.reads])
    (by simp [Exec.rv, hg, Op.rv?, Exec.acc?])

end LeftoverW

/-! ## A spin on leftover shared memory hangs

`L: ld.relaxed.cta.shared.u32 %r1, [s]; setp.ne.u32 %p1, %r1, 5; @%p1 bra L` with `s` holding what earlier CTAs left
(S:4177–4179; T651). A read of leftover contents returns some number (`Exec.Returns`), so the loop may leave
(`leaves`: `w`'s run, its wait reading 5) or never leave (`hangs`): with the inits and the first load done, the wait's
condition fails on the number 0 its location's coherence-last (leftover) contents return (`Exec.HangAt`). A reading
where such a read returned `.leftover`, on which a loop's exit held, has no such hang. -/

namespace LeftoverSpinW

/-- The four bytes of `s`. -/
inductive Loc | s (i : Fin 4)
  deriving DecidableEq

instance : Inhabited Loc := ⟨.s 0⟩

def locate (_ : Win) (al n : Nat) : Option Loc := if h : n % al = 0 ∧ n < 4 then some (.s ⟨n, h.2⟩) else none

/-- `%r1`, `%p1`. -/
abbrev Reg := Fin 2

def env (_ : Fin 1) : Env Reg Loc :=
  { code := [(none, .spin (.strong .relaxed .cta) (.sp .shared) 4 0 (.imm 0) [(.setp .ne 32 false, 1, [.reg 0, .imm 5])] 1 true), (none, .exit)], tid := 0,
    locate, round := fun _ => default, wgLanes := 1, ctaSize := 1, cluSize := 1, bar := fun _ => default,
    meet := fun _ => default }

/-- The launch leaves `s`'s contents leftover. -/
def P : Prog (Fin 1) (Fin 1) Unit Loc Reg :=
  { env, cta := id, clu := fun _ => (), init := fun _ => .leftover, space := fun _ => .shared, home := fun _ => 0,
    answer := fun _ => none }

def s4 : List Loc := [.s 0, .s 1, .s 2, .s 3]

/-- The run: the spin's first load reads 0, its wait 5, both from `s`'s initial bytes, then the exit. -/
def w : Cert.Witness (Fin 1) Loc Reg where
  steps _ := [⟨.spin (.strong .relaxed .cta) (.sp .shared) 4 0 (.imm 0) [(.setp .ne 32 false, 1, [.reg 0, .imm 5])] 1 true, (.num 0, .num 5, 5, 0)⟩,
    ⟨.exit, ()⟩]
  rf := s4.flatMap fun l => [(.init l, l, .own 0 0 0 0), (.init l, l, .own 0 0 1 0)]
  co := []
  sc := []

/-- **The loop may leave**: `w`'s run, its wait reading 5, is complete, with an admitted execution (checked,
`Cert.admits`). -/
theorem leaves : ∃ runs, P.Runs runs ∧ P.Complete runs ∧
    ∃ (E : Type) (G : Exec (ids (Fin 1) (Fin 1) Unit Loc) E), P.Executes runs G ∧ G.Admitted := by
  obtain ⟨runs, hr, hc, E, G, hx, ha, -⟩ := Cert.admits (P := P) w [] [] (by native_decide)
  exact ⟨runs, hr, hc, E, G, hx, ha⟩

/-- **The spin on leftover contents hangs** (`Prog.Hangs`): `w`'s run stops for good with the inits and the first load
done, its wait failing on 0 (checked, `Cert.hangs_of`). -/
theorem hangs : P.Hangs :=
  Cert.hangs_of (w := w) (done := s4.map .init ++ [.own 0 0 0 0]) (vals := [(.own 0 0 1 0, .num 0)]) (by native_decide)

theorem not_safe : ¬P.Safe := fun h => h.2.2 hangs

end LeftoverSpinW

/-! ## A wait nothing answers, then `trap`, hangs

`L: ld.relaxed.gpu.global.u32 %r1, [s]; setp.ne.u32 %p1, %r1, 5; @%p1 bra L; trap;` with `s` holding 0 and nothing
writing it. No run reaches the end of the code (`not_complete`: the trap follows the loop, and no step is valid at it,
`stuck`), so a hang read off complete runs only misses this one; read off runs stopped anywhere (`Prog.Hangs`), the run
stopped at the trap has an execution that stops for good at the wait. -/

namespace WaitTrapW

/-- The four bytes of the flag `s`. -/
inductive Loc | s (i : Fin 4)
  deriving DecidableEq

instance : Inhabited Loc := ⟨.s 0⟩

def locate (_ : Win) (al n : Nat) : Option Loc := if h : n % al = 0 ∧ n < 4 then some (.s ⟨n, h.2⟩) else none

/-- `%r1`, `%p1`. -/
abbrev Reg := Fin 2

def env (_ : Fin 1) : Env Reg Loc :=
  { code := [(none, .spin (.strong .relaxed .gpu) (.sp .global) 4 0 (.imm 0) [(.setp .ne 32 false, 1, [.reg 0, .imm 5])] 1 true), (none, .trap), (none, .exit)],
    tid := 0,
    locate, round := fun _ => default, wgLanes := 1, ctaSize := 1, cluSize := 1, bar := fun _ => default,
    meet := fun _ => default }

/-- The flag starts at 0 (`decl .global .u32 s;`), and nothing writes it. -/
def P : Prog (Fin 1) (Fin 1) Unit Loc Reg :=
  { env, cta := id, clu := fun _ => (), init := fun _ => .num 0, space := fun _ => .global, home := fun _ => 0,
    answer := fun _ => none }

def s4 : List Loc := [.s 0, .s 1, .s 2, .s 3]

/-- The run, stopped at the trap: the spin's first load and its wait read 0 from `s`'s initial bytes (a run's values
are free; only an admitted execution's are not). -/
def w : Cert.Witness (Fin 1) Loc Reg where
  steps _ := [⟨.spin (.strong .relaxed .gpu) (.sp .global) 4 0 (.imm 0) [(.setp .ne 32 false, 1, [.reg 0, .imm 5])] 1 true, (.num 0, .num 0, 0, 0)⟩]
  rf := s4.flatMap fun l => [(.init l, l, .own 0 0 0 0), (.init l, l, .own 0 0 1 0)]
  co := []
  sc := []

/-- The thread's state after the spin: at the trap. -/
def s1 : TState Reg := (((env 0).start.set 0 0).set 1 (AluOp.apply (.setp .ne 32 false) [0, 5])).adv

/-- **The trap has no step**: thread 0 reaches it (`w`'s run), and no step is valid there. -/
theorem stuck : (∃ rs, Run (env 0) (env 0).start rs s1) ∧ ∀ r s', ¬Valid (env 0) s1 r s' :=
  stuck_at (P := P) (w := w) (t := 0) (by native_decide) rfl (by native_decide)

/-- **No run is complete**: every run passes the spin to the trap, where no step is valid (`stuck`), and never reaches
the end of its code. -/
theorem not_complete (rs : Fin 1 → List (StepOut Loc)) : ¬P.Complete rs := by
  intro hc
  obtain ⟨s, hr, hx⟩ := hc.run (Prog.not_cancels fun _ => rfl) 0
  rcases h0 : rs 0 with _ | ⟨r, rest⟩ <;> rw [h0] at hr
  · subst hr; simp [Exited, P, env, Env.start] at hx
  · obtain ⟨s', hv, hr'⟩ := hr
    have hpc : s'.pc = 1 := by
      obtain ⟨⟨u, w, x⟩, h⟩ := valid_line (env := env 0) (s := (env 0).start) (by rfl) hv
      simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, -, l, -, c, -, _, -, s1, h1, h⟩ := h
      cases h
      simp [iter, runBody, TState.val, TState.set, TState.adv, Option.bind_eq_some_iff] at h1 ⊢
      obtain ⟨-, rfl⟩ := h1; rfl
    rcases rest with _ | ⟨r', rest'⟩
    · subst hr'; simp [Exited, P, env, hpc] at hx
    · obtain ⟨s'', hv', -⟩ := hr'
      unfold Valid at hv'
      simp [P, env, hpc, step, Instr.step, Guard.eval] at hv'

/-- **The wait before the trap hangs** (`Prog.Hangs`): `w`'s run, stopped at the trap, stops for good with the inits
and the first load done, its wait failing on 0 (checked, `Cert.hangs_of`). -/
theorem hangs : P.Hangs :=
  Cert.hangs_of (w := w) (done := s4.map .init ++ [.own 0 0 0 0]) (vals := [(.own 0 0 1 0, .num 0)]) (by native_decide)

theorem not_safe : ¬P.Safe := fun h => h.2.2 hangs

end WaitTrapW

end Lachesis.Witness

#print axioms Lachesis.Witness.valid_of_step
#print axioms Lachesis.Witness.returns_reordered
#print axioms Lachesis.Witness.HighWordW.bad
#print axioms Lachesis.Witness.HighWordW.not_safe
#print axioms Lachesis.Witness.Cmp3W.bad
#print axioms Lachesis.Witness.Cmp3W.not_safe
#print axioms Lachesis.Witness.RacerW.bad
#print axioms Lachesis.Witness.RacerW.not_safe
#print axioms Lachesis.Witness.AtomMixedW.bad
#print axioms Lachesis.Witness.AtomMixedW.not_safe
#print axioms Lachesis.Witness.TearW.bad
#print axioms Lachesis.Witness.LeftoverW.bad
#print axioms Lachesis.Witness.LeftoverW.not_safe
#print axioms Lachesis.Witness.LeftoverW.completeL
#print axioms Lachesis.Witness.LeftoverW.no_leftover_value
#print axioms Lachesis.Witness.LeftoverSpinW.leaves
#print axioms Lachesis.Witness.LeftoverSpinW.hangs
#print axioms Lachesis.Witness.LeftoverSpinW.not_safe
#print axioms Lachesis.Witness.stuck_at
#print axioms Lachesis.Witness.WaitTrapW.stuck
#print axioms Lachesis.Witness.WaitTrapW.not_complete
#print axioms Lachesis.Witness.WaitTrapW.hangs
#print axioms Lachesis.Witness.WaitTrapW.not_safe
