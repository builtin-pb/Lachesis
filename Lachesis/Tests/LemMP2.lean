import Proofs.Kit.LemSync
import Proofs.Kit.LemLast
import Mathlib.Tactic.FinCases

/-! # Two producers, one consumer through an mbarrier of count 2

`LemMP2.lean` restated on the model: the pattern `mb_count` exists for, a phase completed by several arrivals. One CTA,
three threads. Thread 0 initializes `bar` with count 2, then all three meet at `barrier.sync 0`; threads 0 and 1 each
store 1 to their own slot (`d 0`, `d 1`) and arrive on `bar` with `.release`; thread 2 polls `try_wait.parity.acquire`
on phase 0 in a retry loop (`Instr.waitLoop`), then loads both slots. Locations are bytes: each slot is a `.u32`'s
four, `bar` an mbarrier object's eight (S:28760–28774).

Every admitted execution of every complete run, no line of it having failed, is race-free, and both loads read 1
(`two_producers`): the wait returns only once both arrivals completed the phase (S:28996–29002, `mb_handoff`), and each releasing arrive's prior
accesses are visible to the acquiring wait (S:29956–29960, S:29935–29947, S:7265–7280). A claim over
`P.exec runs rf co` is one over every `G` with `P.Executes runs G`, and an event is found by its name.

28 theorems: `bytes_eq`, `thread0`, `thread1`, `thread2`, `mem_bar8`, `mem_d4`, `strong`, `round_one`,
`round_sync`, `init_cause`, `slot_cause`, `race_free`, `loads` and `two_producers` are restated under their names;
`writer_of` is `writer` (the writes of a byte, by name). Left out, each naming a check-only objects (`runs₀`, `info₀`,
`names`, `Name.part`, `partOf`, `Prog.fpList`, `Part.strip`, `InOf`, `memOf`, `OverlapOf`, `atomicOf`, `strongOf`,
`SameFpOf`, `Prog.mem_names`), the deciders and their bridge: `bounds₀`, `names_complete`, `writers_round`,
`writers_bar`, `writers_d0`, `writers_d1`, `pairs_ok`, `strong₀`, `bar_readers₀`, `one₀`, `strip_eq`, `part_named`,
`in_fp`. Their facts are decided event by event instead, as `Clean.lean` does: `touch` (what each event touches) and
`writer` carry the writers' lists, the overlapping pairs `race_free` splits on, the barrier word's one location
(`round_one`) and `bar`'s readers (`slot_cause`); `strong` carries `strong₀`. Added here: `no_unit`, `d_bar`, `d_d`,
`touch`, `init_ev`, `init_wv`, `writer`, `load_value`. -/

namespace Lachesis.LemMP2

open Lachesis Lachesis.Exec Lachesis.LemSync Lachesis.LemLast

/-- The program's locations: the two slots' bytes, `bar`'s eight, each CTA barrier's word and each meeting instance of
the warp (one location each). -/
inductive Loc
  | d (k : Nat) (i : Fin 4)
  | bar (i : Fin 8)
  | barrier (b : BarId)
  | meet (k : Nat)
  deriving DecidableEq

instance : Inhabited Loc := ⟨.bar 0⟩

/-- The byte address `n` names where it is aligned to `al` (S:5611–5614): `d 0` at addresses 0–3, `d 1` at 4–7, `bar`
at 8–15, byte `i` at address `+ i`. -/
def locate (al n : Nat) : Option Loc :=
  if n % al ≠ 0 then none
  else if h : n < 8 then some (.d (n / 4) ⟨n % 4, Nat.mod_lt _ (by decide)⟩)
  else if h' : 8 ≤ n ∧ n < 16 then some (.bar ⟨n - 8, by omega⟩) else none

/-- Slot `k`'s bytes and `bar`'s, in order of significance. -/
def d4 (k : Nat) : List Loc := [.d k 0, .d k 1, .d k 2, .d k 3]
def bar8 : List Loc := [.bar 0, .bar 1, .bar 2, .bar 3, .bar 4, .bar 5, .bar 6, .bar 7]

abbrev Reg := Fin 3

def code0 : List (Instr Reg) :=
  [.mbInit (.imm 8) (.imm 2), .bar (.imm 0) (.imm 0) .sync, .st .weak (.sp .shared) 4 (.imm 0) [.imm 1],
   .arrive (.strong (.relaxed, .release) .cta) (.sp .shared) 0 (.imm 8) (.imm 1) (.imm 0), .exit]

def code1 : List (Instr Reg) :=
  [.bar (.imm 0) (.imm 0) .sync, .st .weak (.sp .shared) 4 (.imm 4) [.imm 1],
   .arrive (.strong (.relaxed, .release) .cta) (.sp .shared) 0 (.imm 8) (.imm 1) (.imm 0), .exit]

def code2 : List (Instr Reg) :=
  [.bar (.imm 0) (.imm 0) .sync, .waitLoop .acquire .cta 0 (.imm 8) .parity (.imm 0) [] 0 false,
   .ld .weak (.sp .shared) 4 [1] (.imm 0), .ld .weak (.sp .shared) 4 [2] (.imm 4), .exit]

def env (t : Fin 3) : Env Reg Loc :=
  { code := (if t = 0 then code0 else if t = 1 then code1 else code2).map (none, ·), tid := t,
    locate := fun _ => locate, round := fun _ => default, wgLanes := 7, ctaSize := 32, cluSize := 3, leader := fun _ => 0, policy := cachePolicies.contains, bar := .barrier,
    meet := fun _ => .meet }

/-- Initial values: the slots and `bar` hold leftover contents (S:4177–4179); a CTA barrier its first phase, and a
meeting instance, no arrivals. -/
def init : Loc → Val
  | .d _ _ | .bar _ => .leftover
  | .barrier _ => .bar ⟨[], 0, (0, none), 0⟩
  | .meet .. => .arrived 0

def P : Prog (Fin 3) Unit Unit Loc Reg :=
  { env, cta := fun _ => (), clu := fun _ => (), init, space := fun _ => .shared, home := fun _ => (),
    answer := fun _ => none }

/-! ## The thread halves -/

/-- A lane's `bar.sync 0` at line `pc`: its warp's rendezvous (`told`: the instance it meets, what its arrival and its
wait at the instance's word read), then its arrival at the barrier's word with its weight `wt` (`weight`: thread 0, the
warp's lowest lane, 30, the others one) of the CTA's 32 (its one warp), and its wait for the phase it joined (reading
`u`, `w`). -/
def bar (pc : Nat) (told : Told) (u w : Val) (wt : Nat) : StepOut Loc :=
  ⟨[[.meet (.meet 0) { site := pc } told.ins,
      .acc ⟨[.meet 0], .rmw .weak .rendezvousArrive none (told.own 0)⟩],
     [.acc ⟨[.meet 0], .read .weak (.wait (.reached 3)) (told.own 1)⟩],
     [.acc ⟨[.barrier 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 32 wt) none u⟩],
     [.acc ⟨[.barrier 0], .read (.strong .acquire .cta) (.wait (.past u.phase)) w⟩]], []⟩

def recs0 (i : Told) (u w v : Val) : List (StepOut Loc) :=
  [⟨[[.acc ⟨bar8, .fresh ⟨2, by decide⟩⟩]], []⟩,
   bar 1 i u w 30,
   ⟨[[.acc ⟨(d4 0), .write .weak 1⟩]], []⟩,
   ⟨[[.acc ⟨bar8, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) v⟩]], []⟩,
   ⟨[[.exit]], []⟩]

def recs1 (i : Told) (u w v : Val) : List (StepOut Loc) :=
  [bar 0 i u w 1,
   ⟨[[.acc ⟨(d4 1), .write .weak 1⟩]], []⟩,
   ⟨[[.acc ⟨bar8, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) v⟩]], []⟩,
   ⟨[[.exit]], []⟩]

def recs2 (i : Told) (u w q x a b : Val) : List (StepOut Loc) :=
  [bar 0 i u w 1,
   ⟨[[.acc ⟨bar8, .read (.strong .relaxed .cta) (.test (.parity false)) q⟩],
     [.acc ⟨bar8, .read (.strong .acquire .cta) (.wait (.parity false)) x⟩]], []⟩,
   ⟨[[.acc ⟨(d4 0), .read .weak .ret a⟩]], []⟩,
   ⟨[[.acc ⟨(d4 1), .read .weak .ret b⟩]], []⟩,
   ⟨[[.exit]], []⟩]

/-- What an access reaches, read off `locate`. -/
theorem bytes_eq {t : Fin 3} {sp : Win} {al k n : Nat} {l bs : List Loc} (h : (env t).bytes sp al k n = some l)
    (e : (env t).bytes sp al k n = some bs) : l = bs :=
  Option.some.inj (h.symm.trans e)

set_option maxHeartbeats 1000000 in
theorem thread0 {rs : List (StepOut Loc)} {s : TState Reg} (g0 : Run (env 0) (env 0).start rs s)
    (hx : Exited (env 0) s) (pass : ∀ r ∈ rs, r.fails = false) : ∃ i u w v, rs = recs0 i u w v := by
  obtain ⟨r, rs, hrs, s1, h1, g1⟩ := run_cons g0 hx (by rfl); subst hrs; clear g0
  obtain ⟨l, c, rfl, hl, hcnt, rfl⟩ := valid_mbInit (by rfl) h1
  obtain rfl := bytes_eq hl rfl
  obtain rfl : c = ⟨2, by decide⟩ := Option.some.inj (hcnt.symm.trans rfl)
  obtain ⟨r, rs, hrs, s1, h1, g2⟩ := run_cons g1 hx (by rfl); subst hrs; clear g1
  obtain ⟨i, u, w, rfl, rfl⟩ := valid_barSync (by rfl) h1 (pass _ (by simp))
  obtain ⟨r, rs, hrs, s1, h1, g3⟩ := run_cons g2 hx (by rfl); subst hrs; clear g2
  obtain ⟨l, rfl, hl, rfl⟩ := valid_st (by rfl) h1
  obtain rfl := bytes_eq hl rfl
  obtain ⟨r, rs, hrs, s1, h1, g4⟩ := run_cons g3 hx (by rfl); subst hrs; clear g3
  obtain ⟨l, c, v, n, rfl, hl, hc, rfl⟩ := valid_arrive (by rfl) h1
  obtain rfl := bytes_eq hl rfl
  obtain rfl : c = ⟨1, by decide⟩ := Option.some.inj (hc.symm.trans rfl)
  obtain ⟨r, rs, hrs, s1, h1, g5⟩ := run_cons g4 hx (by rfl); subst hrs; clear g4
  obtain ⟨rfl, rfl⟩ := valid_exit (by rfl) h1
  obtain ⟨rfl, -⟩ := run_exited g5 (by rfl)
  exact ⟨i, u, w, v, rfl⟩

set_option maxHeartbeats 1000000 in
theorem thread1 {rs : List (StepOut Loc)} {s : TState Reg} (g0 : Run (env 1) (env 1).start rs s)
    (hx : Exited (env 1) s) (pass : ∀ r ∈ rs, r.fails = false) : ∃ i u w v, rs = recs1 i u w v := by
  obtain ⟨r, rs, hrs, s1, h1, g1⟩ := run_cons g0 hx (by rfl); subst hrs; clear g0
  obtain ⟨i, u, w, rfl, rfl⟩ := valid_barSync (by rfl) h1 (pass _ (by simp))
  obtain ⟨r, rs, hrs, s1, h1, g2⟩ := run_cons g1 hx (by rfl); subst hrs; clear g1
  obtain ⟨l, rfl, hl, rfl⟩ := valid_st (by rfl) h1
  obtain rfl := bytes_eq hl rfl
  obtain ⟨r, rs, hrs, s1, h1, g3⟩ := run_cons g2 hx (by rfl); subst hrs; clear g2
  obtain ⟨l, c, v, n, rfl, hl, hc, rfl⟩ := valid_arrive (by rfl) h1
  obtain rfl := bytes_eq hl rfl
  obtain rfl : c = ⟨1, by decide⟩ := Option.some.inj (hc.symm.trans rfl)
  obtain ⟨r, rs, hrs, s1, h1, g4⟩ := run_cons g3 hx (by rfl); subst hrs; clear g3
  obtain ⟨rfl, rfl⟩ := valid_exit (by rfl) h1
  obtain ⟨rfl, -⟩ := run_exited g4 (by rfl)
  exact ⟨i, u, w, v, rfl⟩

set_option maxHeartbeats 1000000 in
theorem thread2 {rs : List (StepOut Loc)} {s : TState Reg} (g0 : Run (env 2) (env 2).start rs s)
    (hx : Exited (env 2) s) (pass : ∀ r ∈ rs, r.fails = false) : ∃ i u w q x a b na nb, rs = recs2 i u w q x a b ∧ Loaded 4 a na ∧ Loaded 4 b nb ∧
      s.regs 1 = some na ∧ s.regs 2 = some nb := by
  obtain ⟨r, rs, hrs, s1, h1, g1⟩ := run_cons g0 hx (by rfl); subst hrs; clear g0
  obtain ⟨i, u, w, rfl, rfl⟩ := valid_barSync (by rfl) h1 (pass _ (by simp))
  obtain ⟨r, rs, hrs, s1, h1, g2⟩ := run_cons g1 hx (by rfl); subst hrs; clear g1
  obtain ⟨l, q, x, rfl, hl, rfl⟩ := valid_waitLoop (by rfl) h1
  obtain rfl := bytes_eq hl rfl
  obtain ⟨r, rs, hrs, s1, h1, g3⟩ := run_cons g2 hx (by rfl); subst hrs; clear g2
  obtain ⟨l, a, na, rfl, hl, hna, rfl⟩ := valid_ld (by rfl) h1
  obtain rfl := bytes_eq hl rfl
  obtain ⟨r, rs, hrs, s1, h1, g4⟩ := run_cons g3 hx (by rfl); subst hrs; clear g3
  obtain ⟨l, b, nb, rfl, hl, hnb, rfl⟩ := valid_ld (by rfl) h1
  simp only [TState.num, TState.val, Option.getD] at hl
  obtain rfl := bytes_eq hl rfl
  obtain ⟨r, rs, hrs, s1, h1, g5⟩ := run_cons g4 hx (by rfl); subst hrs; clear g4
  obtain ⟨rfl, rfl⟩ := valid_exit (by rfl) h1
  obtain ⟨rfl, rfl⟩ := run_exited g5 (by rfl)
  exact ⟨i, u, w, q, x, a, b, na, nb, rfl, hna, hnb, by simp [TState.set, TState.adv], by simp [TState.set, TState.adv]⟩

/-! ## The memory half

The runs' records up to the values they read (`runsX`). An execution of them names each event (`name`): an event named
by a location is its initial value, one named by a position of the runs the event there (`Prog.name_cases`); every
position has an event (`hcov`), each its own (`hinj`). Footprint facts are decided event by event (`touch`, `writer`). -/

def runsX (i0 : Told) (u0 w0 v0 : Val) (i1 : Told) (u1 w1 v1 : Val) (i2 : Told) (u2 w2 q x a b : Val) :
    Fin 3 → List (StepOut Loc) :=
  fun t => if t = 0 then recs0 i0 u0 w0 v0 else if t = 1 then recs1 i1 u1 w1 v1 else recs2 i2 u2 w2 q x a b

section
variable {i0 i1 i2 : Told} {u0 w0 v0 u1 w1 v1 u2 w2 q x a b : Val}
set_option hygiene false in
local notation "RX" => runsX i0 u0 w0 v0 i1 u1 w1 v1 i2 u2 w2 q x a b

/-- No record starts a unit. -/
theorem no_unit (t : Fin 3) (i : Nat) (r : StepOut Loc) (h : (RX t)[i]? = some r) : r.unit = [] := by
  have : ∀ r ∈ RX t, r.unit = [] := by
    fin_cases t <;> simp [runsX, recs0, recs1, recs2, bar]
  exact this r (List.mem_of_getElem? h)

end

/-- A slot and `bar` share no byte, nor do the two slots. -/
theorem d_bar {k : Nat} {l : Loc} (h : l ∈ d4 k) (h' : l ∈ bar8) : False := by
  simp only [d4, bar8, List.mem_cons, List.not_mem_nil, or_false] at h h'
  rcases h with rfl | rfl | rfl | rfl <;> simp at h'

theorem d_d {l : Loc} (h : l ∈ d4 0) (h' : l ∈ d4 1) : False := by
  simp only [d4, List.mem_cons, List.not_mem_nil, or_false] at h h'
  rcases h with rfl | rfl | rfl | rfl <;> simp at h'

theorem mem_bar8 : ∀ l ∈ bar8, ∃ i, l = .bar i := by decide
theorem mem_d4 : ∀ k, ∀ l ∈ d4 k, ∃ i, l = .d k i := by
  intro k l hl; simp only [d4, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

section
variable {E : Type} {G : Exec (ids (Fin 3) Unit Unit Loc) E} {name : E → Name (Fin 3) Loc} {i0 i1 i2 : Told}
  {u0 w0 v0 u1 w1 v1 u2 w2 q x a b : Val}
  (hn : ∀ e, P.evAt (runsX i0 u0 w0 v0 i1 u1 w1 v1 i2 u2 w2 q x a b) (name e) = some ((G.ev e).mapE name))
include hn

set_option maxHeartbeats 4000000 in
/-- What a thread's event touches, by location: each slot's bytes its store and its load; `bar`'s the `init`, the two
arrives, the test and the wait; the warp instance's word the rendezvous arrivals and waits, and the barrier's word the
barrier arrivals and waits, each touching its word alone; otherwise the event accesses no memory (a meeting, an exit)
and touches no barrier word. -/
theorem touch {e : E} (hi : ¬G.IsInit e) {l : Loc} (hl : G.In e l) :
    (l ∈ d4 0 ∧ (name e = .own 0 2 0 0 ∨ name e = .own 2 2 0 0)) ∨
    (l ∈ d4 1 ∧ (name e = .own 1 1 0 0 ∨ name e = .own 2 3 0 0)) ∨
    (l ∈ bar8 ∧ (name e = .own 0 0 0 0 ∨ name e = .own 0 3 0 0 ∨ name e = .own 1 2 0 0 ∨ name e = .own 2 1 0 0 ∨
      name e = .own 2 1 1 0)) ∨
    (G.fp e = [.meet 0] ∧ (name e = .own 0 1 0 1 ∨ name e = .own 0 1 1 0 ∨
      name e = .own 1 0 0 1 ∨ name e = .own 1 0 1 0 ∨ name e = .own 2 0 0 1 ∨ name e = .own 2 0 1 0)) ∨
    (G.fp e = [.barrier 0] ∧ (name e = .own 0 1 2 0 ∨ name e = .own 0 1 3 0 ∨ name e = .own 1 0 2 0 ∨
      name e = .own 1 0 3 0 ∨ name e = .own 2 0 2 0 ∨ name e = .own 2 0 3 0)) ∨
    (¬G.IsMemOp e ∧ ¬G.In e (.barrier 0)) := by
  rcases Prog.name_cases hn no_unit e with ⟨l', -, he⟩ | ⟨t, i, k, j, y, hne, hy, he⟩
  · exact (hi ⟨l', _, he⟩).elim
  rw [hne]
  unfold ownAt at hy
  simp only [Exec.In, Exec.fp, Ev.fp, he] at hl
  fin_cases t <;> rcases i with _ | _ | _ | _ | _ | i <;> rcases k with _ | _ | _ | _ | k <;>
    rcases j with _ | _ | j <;>
    simp [runsX, recs0, recs1, recs2, bar] at hy <;> subst hy <;>
    simp [Exec.In, Exec.fp, Ev.fp, Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, Op.reads,
      Op.writes, he, hl] at hl ⊢

/-- An initial value is its location's. -/
theorem init_ev {w : E} (hi : G.IsInit w) : ∃ l, G.ev w = .init l (init l) := by
  obtain ⟨l', v', he'⟩ := hi
  rcases Prog.name_cases hn no_unit w with ⟨l, -, he⟩ | ⟨t, i, k, j, y, -, -, he⟩
  · exact ⟨l, he⟩
  · rw [he] at he'; cases he'

theorem init_wv {w : E} (hi : G.IsInit w) {l : Loc} (hl : G.In w l) : G.wv w = init l := by
  obtain ⟨l0, he⟩ := init_ev hn hi
  simp only [Exec.In, Exec.fp, Ev.fp, he, List.mem_singleton] at hl
  subst hl; simp [Exec.wv, he, Exec.acc?]

/-- The barrier's word is one location: what touches it touches nothing else. -/
theorem round_one : ∀ e l', G.In e (.barrier 0) → G.In e l' → l' = .barrier 0 := by
  intro e l' h1 h2
  by_cases hi : G.IsInit e
  · obtain ⟨l0, he⟩ := init_ev hn hi
    simp only [Exec.In, Exec.fp, Ev.fp, he, List.mem_singleton] at h1 h2
    rw [h2, h1]
  · rcases touch hn hi h1 with ⟨hl, -⟩ | ⟨hl, -⟩ | ⟨hl, -⟩ | ⟨hfp, -⟩ | ⟨hfp, -⟩ | ⟨-, hr⟩
    · simp [d4] at hl
    · simp [d4] at hl
    · simp [bar8] at hl
    · simp [Exec.In, hfp] at h1
    · simpa [Exec.In, hfp] using h2
    · exact (hr h1).elim

/-- The writes of a byte: its initial value; each slot's store, `bar`'s `init` and two arrives, the instance's three
arrivals and the barrier's three. -/
theorem writer {w : E} (hw : G.Writes w) {l : Loc} (hl : G.In w l) : G.IsInit w ∨
    (l ∈ d4 0 ∧ name w = .own 0 2 0 0) ∨ (l ∈ d4 1 ∧ name w = .own 1 1 0 0) ∨
    (l ∈ bar8 ∧ (name w = .own 0 0 0 0 ∨ name w = .own 0 3 0 0 ∨ name w = .own 1 2 0 0)) ∨
    (l = .meet 0 ∧ (name w = .own 0 1 0 1 ∨ name w = .own 1 0 0 1 ∨ name w = .own 2 0 0 1)) ∨
    (l = .barrier 0 ∧ (name w = .own 0 1 2 0 ∨ name w = .own 1 0 2 0 ∨ name w = .own 2 0 2 0)) := by
  by_cases hi : G.IsInit w
  · exact .inl hi
  rcases touch hn hi hl with ⟨hl', h3 | h3⟩ | ⟨hl', h3 | h3⟩ | ⟨hl', h3 | h3 | h3 | h3 | h3⟩ |
      ⟨hfp, h3 | h3 | h3 | h3 | h3 | h3⟩ | ⟨hfp, h3 | h3 | h3 | h3 | h3 | h3⟩ | ⟨hm, -⟩
  all_goals first
    | exact (hm (.inr hw)).elim
    | (simp [Exec.Writes, Exec.acc?, Prog.ev_own hn h3 rfl, Op.writes] at hw; done)
    | (have hl'' : l = .meet 0 := by simpa [Exec.In, hfp] using hl
       subst hl''; simp [h3])
    | (have hl'' : l = .barrier 0 := by simpa [Exec.In, hfp] using hl
       subst hl''; simp [h3])
    | simp [hl', h3]

/-- Every read overlapping an arrival at `bar` is morally strong with it. -/
theorem strong {e r : E} (he : name e ∈ [.own 0 3 0 0, .own 1 2 0 0])
    (hr : G.Reads r) (hl : G.Overlap r e) (hri : ¬G.IsInit r) : G.MorallyStrong e r := by
  obtain ⟨l, hrl, hel⟩ := hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases touch hn hri hrl with ⟨hl', h3 | h3⟩ | ⟨hl', h3 | h3⟩ | ⟨hl', h3 | h3 | h3 | h3 | h3⟩ |
      ⟨hfp, h3 | h3 | h3 | h3 | h3 | h3⟩ | ⟨hfp, h3 | h3 | h3 | h3 | h3 | h3⟩ | ⟨hm, -⟩ <;>
    rcases he with he | he
  all_goals first
    | exact (hm (.inl hr)).elim
    | (have er := Prog.ev_own hn h3 rfl; simp [Exec.Reads, Exec.acc?, er, Op.reads] at hr; done)
    | exact MorallyStrong.of_cta (Prog.ev_own hn he rfl) (Prog.ev_own hn h3 rfl) (Subsingleton.elim _ _) rfl rfl
    | (have ee := Prog.ev_own hn he rfl
       simp only [Exec.In, Exec.fp, Ev.fp, ee] at hel
       first
         | exact (d_bar hl' hel).elim
         | (simp only [List.mem_singleton] at hel; subst hel; simp [d4, bar8] at hl'; done)
         | (simp only [Exec.In, hfp, List.mem_singleton] at hrl; subst hrl; simp [bar8] at hel; done))

variable (hinj : Function.Injective name)
  (hcov : ∀ n, (P.evAt (runsX i0 u0 w0 v0 i1 u1 w1 v1 i2 u2 w2 q x a b) n).isSome → ∃ e, name e = n)
  (hro : G.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2) (h : G.Admitted)
include hinj hcov hro h

omit hro in
/-- Each wait of the barrier synchronizes with thread 0's arrival (`bar_sync`): the barrier word's writes are its
initial value, its first phase, and the three arrivals, weighing 30, 1 and 1 of the count 32, and each wait is for the
phase its thread's arrival joined. -/
theorem round_sync {a0 bw : E} (ha0 : name a0 = .own 0 1 2 0) (hb : name bw = .own 1 0 3 0 ∨ name bw = .own 2 0 3 0) :
    G.Sync a0 bw := by
  classical
  obtain ⟨a1, ha1⟩ := hcov (.own 1 0 2 0) rfl
  obtain ⟨a2, ha2⟩ := hcov (.own 2 0 2 0) rfl
  have ea0 := Prog.ev_own hn ha0 rfl
  have ea1 := Prog.ev_own hn ha1 rfl
  have ea2 := Prog.ev_own hn ha2 rfl
  have h01 : a0 ≠ a1 := by rintro rfl; rw [ha0] at ha1; cases ha1
  have h02 : a0 ≠ a2 := by rintro rfl; rw [ha0] at ha2; cases ha2
  have h12 : a1 ≠ a2 := by rintro rfl; rw [ha1] at ha2; cases ha2
  have mem : ∀ e ∈ ({a0, a1, a2} : Finset E), e = a0 ∨ e = a1 ∨ e = a2 := by
    intro e he; simpa only [Finset.mem_insert, Finset.mem_singleton] using he
  have hw : ∀ w, G.Writes w → G.In w (.barrier 0) → G.IsInit w ∨ w ∈ ({a0, a1, a2} : Finset E) := by
    intro w hw hl
    rcases writer hn hw hl with hi | ⟨hl', -⟩ | ⟨hl', -⟩ | ⟨hl', -⟩ | ⟨hm, -⟩ | ⟨-, h3 | h3 | h3⟩
    · exact .inl hi
    · simp [d4] at hl'
    · simp [d4] at hl'
    · simp [bar8] at hl'
    · cases hm
    · exact .inr (by rw [hinj (h3.trans ha0.symm)]; simp)
    · exact .inr (by rw [hinj (h3.trans ha1.symm)]; simp)
    · exact .inr (by rw [hinj (h3.trans ha2.symm)]; simp)
  have harr : ∀ e ∈ ({a0, a1, a2} : Finset E), ∃ t r k s u, G.ev e = .own t r k
      (.acc ⟨[.barrier 0], .rmw s (.bar (0, none) 0 32 ((fun a => if a = a0 then 30 else 1) e)) none u⟩) := by
    intro e he
    rcases mem e he with rfl | rfl | rfl
    · exact ⟨0, (0, 1), 2, .strong (.relaxed, .release) .cta, u0, by rw [ea0]; simp⟩
    · exact ⟨1, (1, 0), 2, .strong (.relaxed, .release) .cta, u1, by rw [ea1]; simp [Ne.symm h01]⟩
    · exact ⟨2, (2, 0), 2, .strong (.relaxed, .release) .cta, u2, by rw [ea2]; simp [Ne.symm h02]⟩
  have hsum : ∑ e ∈ ({a0, a1, a2} : Finset E), (fun a => if a = a0 then 30 else 1) e ≤ 32 := by
    simp [Finset.sum_insert, h01, h02, h12, Ne.symm h01, Ne.symm h02]
  have hpos : ∀ e ∈ ({a0, a1, a2} : Finset E), 0 < (fun a => if a = a0 then 30 else 1) e :=
    fun e _ => by show 0 < (if e = a0 then 30 else 1); split <;> omega
  rcases hb with hb | hb
  · have eb := Prog.ev_own hn hb rfl
    have hu : u1 = G.rv a1 := by simp [Exec.rv, ea1, Op.rv?, Exec.acc?]
    rw [hu] at eb
    exact bar_sync h (round_one hn) hw harr (fun w hi hl => by rw [init_wv hn hi hl]; rfl) hsum hpos eb (by simp)
      (Subsingleton.elim _ _) (by simp) (by simp [Exec.rel, ea0, Op.rel, Exec.acc?])
  · have eb := Prog.ev_own hn hb rfl
    have hu : u2 = G.rv a2 := by simp [Exec.rv, ea2, Op.rv?, Exec.acc?]
    rw [hu] at eb
    exact bar_sync h (round_one hn) hw harr (fun w hi hl => by rw [init_wv hn hi hl]; rfl) hsum hpos eb (by simp)
      (Subsingleton.elim _ _) (by simp) (by simp [Exec.rel, ea0, Op.rel, Exec.acc?])

/-- The `init` is causally before what threads 1 and 2 do with `bar` after the barrier (`sync_cause`). -/
theorem init_cause {ini y : E} (hini : name ini = .own 0 0 0 0)
    (hy : name y = .own 1 2 0 0 ∨ name y = .own 2 1 0 0 ∨ name y = .own 2 1 1 0) : G.Cause ini y := by
  obtain ⟨a0, ha0⟩ := hcov (.own 0 1 2 0) rfl
  have eini := Prog.ev_own hn hini rfl
  have ea0 := Prog.ev_own hn ha0 rfl
  have hx : G.CausalPo ini a0 :=
    (.of (Prog.po_own hro eini ea0 (.inl (by decide))) (by simp [Exec.tcgen05, Exec.tcAfterFence, eini, ea0]))
  rcases hy with hy | hy | hy
  · obtain ⟨bw, hbw⟩ := hcov (.own 1 0 3 0) rfl
    have ebw := Prog.ev_own hn hbw rfl
    have ey := Prog.ev_own hn hy rfl
    exact sync_cause h hx (round_sync hn hinj hcov h ha0 (.inl hbw)) (not_restrictedFence_acc ea0)
      (not_restrictedFence_acc ebw) (.of (Prog.po_own hro ebw ey (.inl (by decide))) (by simp [Exec.tcgen05, Exec.tcAfterFence, ebw, ey])) (proxy_own eini) (proxy_own ey)
  all_goals
    obtain ⟨bw, hbw⟩ := hcov (.own 2 0 3 0) rfl
    have ebw := Prog.ev_own hn hbw rfl
    have ey := Prog.ev_own hn hy rfl
    exact sync_cause h hx (round_sync hn hinj hcov h ha0 (.inr hbw)) (not_restrictedFence_acc ea0)
      (not_restrictedFence_acc ebw) (.of (Prog.po_own hro ebw ey (.inl (by decide))) (by simp [Exec.tcgen05, Exec.tcAfterFence, ebw, ey])) (proxy_own eini) (proxy_own ey)

/-- Each producer's store is causally before the consumer's load of its slot: the wait returns on `bar`'s first phase,
whose two arrivals are the producers' (`mb_handoff`). -/
theorem slot_cause {st ld : E}
    (hp : (name st = .own 0 2 0 0 ∧ name ld = .own 2 2 0 0) ∨ (name st = .own 1 1 0 0 ∧ name ld = .own 2 3 0 0)) :
    G.Cause st ld := by
  classical
  obtain ⟨ini, hini⟩ := hcov (.own 0 0 0 0) rfl
  obtain ⟨p0, hp0⟩ := hcov (.own 0 3 0 0) rfl
  obtain ⟨p1, hp1⟩ := hcov (.own 1 2 0 0) rfl
  obtain ⟨qw, hqw⟩ := hcov (.own 2 1 1 0) rfl
  have eini := Prog.ev_own hn hini rfl
  have ep0 := Prog.ev_own hn hp0 rfl
  have ep1 := Prog.ev_own hn hp1 rfl
  have eqw := Prog.ev_own hn hqw rfl
  have mem : ∀ e ∈ ({p0, p1} : Finset E), e = p0 ∨ e = p1 := by
    intro e he; simpa only [Finset.mem_insert, Finset.mem_singleton] using he
  have sfp : ∀ {e : E} {t r k y}, G.ev e = .own t r k (.acc ⟨bar8, y⟩) → G.SameFp e ini := fun ee l => by
    simp [Exec.In, Exec.fp, Ev.fp, ee, eini]
  have hw : ∀ w, G.Writes w → G.Overlap w ini → G.IsInit w ∨ w = ini ∨ w ∈ ({p0, p1} : Finset E) := by
    intro w hw ⟨l, hwl, hil⟩
    have hl8 : l ∈ bar8 := by simpa [Exec.In, Exec.fp, Ev.fp, eini] using hil
    rcases writer hn hw hwl with hi | ⟨hl', -⟩ | ⟨hl', -⟩ | ⟨-, h3 | h3 | h3⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact .inl hi
    · exact (d_bar hl' hl8).elim
    · exact (d_bar hl' hl8).elim
    · exact .inr (.inl (hinj (h3.trans hini.symm)))
    · exact .inr (.inr (by rw [hinj (h3.trans hp0.symm)]; simp))
    · exact .inr (.inr (by rw [hinj (h3.trans hp1.symm)]; simp))
    · simp [bar8] at hl8
    · simp [bar8] at hl8
  have hci : ∀ r, G.Reads r → G.SameFp r ini → ¬G.IsInit r → G.Cause ini r := by
    intro r hr hs hri
    have hl : G.In r (.bar 0) := (hs _).2 (by simp [Exec.In, Exec.fp, Ev.fp, eini, bar8])
    rcases touch hn hri hl with ⟨hl', -⟩ | ⟨hl', -⟩ | ⟨-, h3 | h3 | h3 | h3 | h3⟩ | ⟨hfp, -⟩ | ⟨hfp, -⟩ | ⟨hm, -⟩
    · simp [d4] at hl'
    · simp [d4] at hl'
    · simp [Exec.Reads, Exec.acc?, Prog.ev_own hn h3 rfl, Op.reads] at hr
    · have er := Prog.ev_own hn h3 rfl
      exact h.base_cause (CausalPo.base (.of (Prog.po_own hro eini er (.inl (by decide)))
        (by simp [Exec.tcgen05, Exec.tcAfterFence, eini, er]))) (proxy_own eini) (proxy_own er)
    · exact init_cause hn hinj hcov hro h hini (.inl h3)
    · exact init_cause hn hinj hcov hro h hini (.inr (.inl h3))
    · exact init_cause hn hinj hcov hro h hini (.inr (.inr h3))
    · simp [Exec.In, hfp] at hl
    · simp [Exec.In, hfp] at hl
    · exact (hm (.inl hr)).elim
  have harr : ∀ e ∈ ({p0, p1} : Finset E), G.Reads e ∧ G.Writes e ∧ ¬G.IsInit e ∧ G.SameFp e ini ∧
      G.wv e = (Upd.mbStep 1 0 (G.rv e)).getD (G.rv e) := by
    intro e he
    rcases mem e he with rfl | rfl
    · exact ⟨by simp [Exec.Reads, Exec.acc?, ep0, Op.reads], by simp [Exec.Writes, Exec.acc?, ep0, Op.writes],
        not_init_own ep0, sfp ep0, by simp [Exec.wv, Exec.rv, ep0, Op.rv?, Upd.eval, Exec.acc?]⟩
    · exact ⟨by simp [Exec.Reads, Exec.acc?, ep1, Op.reads], by simp [Exec.Writes, Exec.acc?, ep1, Op.writes],
        not_init_own ep1, sfp ep1, by simp [Exec.wv, Exec.rv, ep1, Op.rv?, Upd.eval, Exec.acc?]⟩
  have hs : ∀ e ∈ ({p0, p1} : Finset E), ∀ r, G.Reads r → G.SameFp r ini → ¬G.IsInit r → G.MorallyStrong e r := by
    intro e he r hr hsf hri
    have hl : G.In r (.bar 0) := (hsf _).2 (by simp [Exec.In, Exec.fp, Ev.fp, eini, bar8])
    rcases mem e he with rfl | rfl
    · exact strong hn (by simp [hp0]) hr ⟨_, hl, by simp [Exec.In, Exec.fp, Ev.fp, ep0, bar8]⟩ hri
    · exact strong hn (by simp [hp1]) hr ⟨_, hl, by simp [Exec.In, Exec.fp, Ev.fp, ep1, bar8]⟩ hri
  have hrel : ∀ e ∈ ({p0, p1} : Finset E), G.rel e = true := by
    intro e he
    rcases mem e he with rfl | rfl
    · simp [Exec.rel, ep0, Op.rel, Exec.acc?]
    · simp [Exec.rel, ep1, Op.rel, Exec.acc?]
  have hc : ({p0, p1} : Finset E).card ≤ (⟨2, by decide⟩ : MbCount).1 := (Finset.card_insert_le _ _).trans (by simp)
  rcases hp with ⟨hs', hl'⟩ | ⟨hs', hl'⟩
  · have est := Prog.ev_own hn hs' rfl
    have eld := Prog.ev_own hn hl' rfl
    exact mb_handoff h hw eini hci harr hs hc hrel eqw (sfp eqw) (by simp [Exec.acq, eqw, Op.acq, Exec.acc?]) (by simp)
      (.of (Prog.po_own hro est ep0 (.inl (by decide))) (by simp [Exec.tcgen05, Exec.tcAfterFence, est, ep0]))
      (.of (Prog.po_own hro eqw eld (.inl (by decide))) (by simp [Exec.tcgen05, Exec.tcAfterFence, eqw, eld])) (proxy_own est)
      (proxy_own eld)
  · have est := Prog.ev_own hn hs' rfl
    have eld := Prog.ev_own hn hl' rfl
    exact mb_handoff h hw eini hci harr hs hc hrel eqw (sfp eqw) (by simp [Exec.acq, eqw, Op.acq, Exec.acc?]) (by simp)
      (.of (Prog.po_own hro est ep1 (.inl (by decide))) (by simp [Exec.tcgen05, Exec.tcAfterFence, est, ep1]))
      (.of (Prog.po_own hro eqw eld (.inl (by decide))) (by simp [Exec.tcgen05, Exec.tcAfterFence, eqw, eld])) (proxy_own est)
      (proxy_own eld)

theorem race_free : ¬G.Race := by
  rintro ⟨l, e, f, hw, mf, ie, if_, hle, hlf, hu, hat, hef, hfe, -⟩
  have hne := Exec.ne_of_conflict hw ie hu hat
  rcases touch hn ie hle with ⟨hl, ha⟩ | ⟨hl, ha⟩ | ⟨hl, ha⟩ | ⟨hfa, ha⟩ | ⟨hfa, ha⟩ | ⟨hma, -⟩
  · rcases touch hn if_ hlf with ⟨-, hb⟩ | ⟨hl', -⟩ | ⟨hl', -⟩ | ⟨hfb, -⟩ | ⟨hfb, -⟩ | ⟨hmb, -⟩
    · rcases ha with ha | ha <;> rcases hb with hb | hb <;> first
        | exact hne (hinj (ha.trans hb.symm))
        | exact hef (slot_cause hn hinj hcov hro h (.inl ⟨ha, hb⟩))
        | exact hfe (slot_cause hn hinj hcov hro h (.inl ⟨hb, ha⟩))
    · exact (d_d hl hl').elim
    · exact (d_bar hl hl').elim
    · simp only [Exec.In, hfb, List.mem_singleton] at hlf; subst hlf; simp [d4] at hl
    · simp only [Exec.In, hfb, List.mem_singleton] at hlf; subst hlf; simp [d4] at hl
    · exact (hmb mf).elim
  · rcases touch hn if_ hlf with ⟨hl', -⟩ | ⟨-, hb⟩ | ⟨hl', -⟩ | ⟨hfb, -⟩ | ⟨hfb, -⟩ | ⟨hmb, -⟩
    · exact (d_d hl' hl).elim
    · rcases ha with ha | ha <;> rcases hb with hb | hb <;> first
        | exact hne (hinj (ha.trans hb.symm))
        | exact hef (slot_cause hn hinj hcov hro h (.inr ⟨ha, hb⟩))
        | exact hfe (slot_cause hn hinj hcov hro h (.inr ⟨hb, ha⟩))
    · exact (d_bar hl hl').elim
    · simp only [Exec.In, hfb, List.mem_singleton] at hlf; subst hlf; simp [d4] at hl
    · simp only [Exec.In, hfb, List.mem_singleton] at hlf; subst hlf; simp [d4] at hl
    · exact (hmb mf).elim
  · rcases touch hn if_ hlf with ⟨hl', -⟩ | ⟨hl', -⟩ | ⟨-, hb⟩ | ⟨hfb, -⟩ | ⟨hfb, -⟩ | ⟨hmb, -⟩
    · exact (d_bar hl' hl).elim
    · exact (d_bar hl' hl).elim
    · rcases ha with ha | ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb | hb <;>
        have ea := Prog.ev_own hn ha rfl <;> have eb := Prog.ev_own hn hb rfl <;> first
        | exact hne (hinj (ha.trans hb.symm))
        | exact hat (MorallyStrong.of_cta ea eb (Subsingleton.elim _ _) rfl rfl).atomic
        | exact hat (MorallyStrong.of_acc ea eb (.inl rfl)).atomic
        | exact hef (init_cause hn hinj hcov hro h ha (by simp [hb]))
        | exact hfe (init_cause hn hinj hcov hro h hb (by simp [ha]))
    · simp only [Exec.In, hfb, List.mem_singleton] at hlf; subst hlf; simp [bar8] at hl
    · simp only [Exec.In, hfb, List.mem_singleton] at hlf; subst hlf; simp [bar8] at hl
    · exact (hmb mf).elim
  · have hl : l = .meet 0 := by simpa [Exec.In, hfa] using hle
    subst hl
    rcases touch hn if_ hlf with ⟨hl', -⟩ | ⟨hl', -⟩ | ⟨hl', -⟩ | ⟨-, hb⟩ | ⟨hfb, -⟩ | ⟨hmb, -⟩
    · simp [d4] at hl'
    · simp [d4] at hl'
    · simp [bar8] at hl'
    · rcases ha with ha | ha | ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb | hb | hb <;>
        have ea := Prog.ev_own hn ha rfl <;> have eb := Prog.ev_own hn hb rfl <;>
        exact hat (AtomicWith.of_obj ea eb rfl rfl)
    · simp [Exec.In, hfb] at hlf
    · exact (hmb mf).elim
  · have hl : l = .barrier 0 := by simpa [Exec.In, hfa] using hle
    subst hl
    rcases touch hn if_ hlf with ⟨hl', -⟩ | ⟨hl', -⟩ | ⟨hl', -⟩ | ⟨hfb, -⟩ | ⟨-, hb⟩ | ⟨-, hr⟩
    · simp [d4] at hl'
    · simp [d4] at hl'
    · simp [bar8] at hl'
    · simp [Exec.In, hfb] at hlf
    · rcases ha with ha | ha | ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb | hb | hb <;>
        have ea := Prog.ev_own hn ha rfl <;> have eb := Prog.ev_own hn hb rfl <;>
        exact hat (AtomicWith.of_obj ea eb rfl rfl)
    · exact (hr hlf).elim
  · exact (hma (.inr hw)).elim

/-- Each load reads its producer's store: every byte's leftover contents are overwritten before it (`slot_cause`), and
the store is the slot's only other write. -/
theorem load_value (hsp : G.space = P.space) {st ld : E}
    (hp : (name st = .own 0 2 0 0 ∧ name ld = .own 2 2 0 0) ∨ (name st = .own 1 1 0 0 ∧ name ld = .own 2 3 0 0)) :
    G.rv ld = .num 1 := by
  have hc := slot_cause hn hinj hcov hro h hp
  rcases hp with ⟨hs, hl⟩ | ⟨hs, hl⟩ <;>
  · have est := Prog.ev_own hn hs rfl
    have eld := Prog.ev_own hn hl rfl
    have hne : st ≠ ld := by rintro rfl; rw [est] at eld; cases eld
    have hrl : G.Reads ld := by simp [Exec.Reads, Exec.acc?, eld, Op.reads]
    have hws : G.Writes st := by simp [Exec.Writes, Exec.acc?, est, Op.writes]
    have hall : ∀ l, G.In ld l → G.rf st l ld := fun l hl' => by
      obtain ⟨w, hw⟩ := h.wf.rf_total ld l hrl hl'
      obtain ⟨hww, -, hwl, -⟩ := h.wf.rf_wf w l ld hw
      have hsl : G.In st l := by simpa [Exec.In, Exec.fp, Ev.fp, est, eld] using hl'
      rcases writer hn hww hwl with hi | ⟨hd, h3⟩ | ⟨hd, h3⟩ | ⟨hb, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact (h.no_read_init hw hi hws hsl (not_init_own est) hne hc).elim
      all_goals first
        | (obtain rfl := hinj (h3.trans hs.symm); exact hw)
        | exact (d_d hd (by simpa [Exec.In, Exec.fp, Ev.fp, est] using hsl)).elim
        | exact (d_d (by simpa [Exec.In, Exec.fp, Ev.fp, est] using hsl) hd).elim
        | exact (d_bar (k := 0) (by simpa [Exec.In, Exec.fp, Ev.fp, est] using hsl) hb).elim
        | exact (d_bar (k := 1) (by simpa [Exec.In, Exec.fp, Ev.fp, est] using hsl) hb).elim
        | (simp [Exec.In, Exec.fp, Ev.fp, est, d4] at hsl; done)
    have := h.rv_eq hrl hall (by simp [Exec.fp, Ev.fp, est, eld])
      (.inr ⟨1, 8, by simp [Exec.wv, est, Exec.acc?], fun _ _ => by simp [hsp, P, Space.bits],
        by simp [Exec.fp, Ev.fp, eld, d4]⟩)
    simpa [Exec.rv, Exec.wv, eld, est, Op.rv?, Exec.acc?] using this

/-- Both loads read 1. -/
theorem loads (hsp : G.space = P.space) : a = .num 1 ∧ b = .num 1 := by
  obtain ⟨s0, hs0⟩ := hcov (.own 0 2 0 0) rfl
  obtain ⟨l0, hl0⟩ := hcov (.own 2 2 0 0) rfl
  obtain ⟨s1, hs1⟩ := hcov (.own 1 1 0 0) rfl
  obtain ⟨l1, hl1⟩ := hcov (.own 2 3 0 0) rfl
  have h0 := load_value hn hinj hcov hro h hsp (.inl ⟨hs0, hl0⟩)
  have h1 := load_value hn hinj hcov hro h hsp (.inr ⟨hs1, hl1⟩)
  simp [Exec.rv, Prog.ev_own hn hl0 rfl, Prog.ev_own hn hl1 rfl, Op.rv?, Exec.acc?] at h0 h1
  exact ⟨h0, h1⟩

end

/-- **Two producers, one consumer.** Every admitted execution of every complete run, no line of it having failed, is
race-free, and the consumer's loads read both producers' stores, so its `%r1` and `%r2` end 1. -/
theorem two_producers {runs : Fin 3 → List (StepOut Loc)} (hc : P.Complete runs) {E : Type}
    {G : Exec (ids (Fin 3) Unit Unit Loc) E} (hx : P.Executes runs G) (ok : ¬G.Failed) (h : G.Admitted) :
    ¬G.Race ∧
      ∀ s, Run (P.env 2) (P.env 2).start (runs 2) s → Exited (P.env 2) s → s.regs 1 = some 1 ∧ s.regs 2 = some 1 := by
  have quiet := hx.quiet ok
  obtain ⟨s0, hr0, hx0⟩ := hc.run (Prog.not_cancels fun _ => rfl) 0
  obtain ⟨i0, u0, w0, v0, h0⟩ := thread0 hr0 hx0 (quiet 0)
  obtain ⟨s1, hr1, hx1⟩ := hc.run (Prog.not_cancels fun _ => rfl) 1
  obtain ⟨i1, u1, w1, v1, h1⟩ := thread1 hr1 hx1 (quiet 1)
  obtain ⟨s2, hr2, hx2⟩ := hc.run (Prog.not_cancels fun _ => rfl) 2
  obtain ⟨i2, u2, w2, q, x, a, b, -, -, h2, -, -, -, -⟩ := thread2 hr2 hx2 (quiet 2)
  have hr : runs = runsX i0 u0 w0 v0 i1 u1 w1 v1 i2 u2 w2 q x a b := by
    funext t; fin_cases t
    · exact h0
    · exact h1
    · exact h2
  subst hr
  obtain ⟨name, hinj, hcov, hn, hro, -, -, hsp, -⟩ := hx
  refine ⟨race_free hn hinj hcov hro h, fun s hr hx => ?_⟩
  obtain ⟨_, _, _, _, _, a', b', na, nb, h2', hna, hnb, hs1, hs2⟩ := thread2 hr hx (quiet 2)
  have ha : a' = a := by
    have := congrArg (fun rs : List (StepOut Loc) => ownAt (fun _ : Fin 3 => rs) 2 2 0 0) h2'
    simpa [ownAt, recs2, runsX] using this.symm
  have hb : b' = b := by
    have := congrArg (fun rs : List (StepOut Loc) => ownAt (fun _ : Fin 3 => rs) 2 3 0 0) h2'
    simpa [ownAt, recs2, runsX] using this.symm
  obtain ⟨la, lb⟩ := loads hn hinj hcov hro h hsp
  rw [ha, la] at hna; rw [hb, lb] at hnb
  exact ⟨by rw [hs1, hna]; rfl, by rw [hs2, hnb]; rfl⟩

#print axioms bytes_eq
#print axioms thread0
#print axioms thread1
#print axioms thread2
#print axioms no_unit
#print axioms d_bar
#print axioms d_d
#print axioms mem_bar8
#print axioms mem_d4
#print axioms touch
#print axioms init_ev
#print axioms init_wv
#print axioms round_one
#print axioms writer
#print axioms strong
#print axioms round_sync
#print axioms init_cause
#print axioms slot_cause
#print axioms race_free
#print axioms load_value
#print axioms loads
#print axioms two_producers

end Lachesis.LemMP2
