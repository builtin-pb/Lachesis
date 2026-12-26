import Proofs.Kit.LemLast
import Proofs.Kit.LemSync
import Mathlib.Tactic.FinCases

/-! # Message passing of a 64-bit value through an mbarrier

The litmus program `litmus/mbarrier/mp-arrive-release-wait-acquire-cta.litmus` with `data` a `.u64`, decoded by hand. Thread 0
stores 0 to `data`, initializes `bar` (count 1) and meets thread 1 at `barrier.sync 0`, then stores `0x0101010101010101`
(every byte nonzero) and arrives with `.release`; thread 1 meets it at the barrier, polls `try_wait.parity.acquire` in a
retry loop, then loads `data` with `ld.weak.cta.shared.u64`. Every admitted execution of every complete run, no line of
it having failed, is race-free and the load reads `0x0101010101010101`: each of `data`'s eight bytes comes from the second store. The
orders are `LemSync.bar_sync`'s and `LemSync.mb_handoff`'s, the value `LemLast.rv_last`'s; claim over `P.exec runs rf co` becomes one over every `G` with
`P.Executes runs G`, and the footprint facts a check decided on its parts (`LemFoot.lean`) are decided event by event
(`touch`, `writer_of`), as `Clean.lean` does.

Left out of 27 theorems, each because its statement names a a check-only object: `info_eq` (`Prog.info`,
`info₀`), `bounds₀` and `names_complete` (`runs₀`'s parts, `partOf`, the `Name.part` list `names`), `writers_round`,
`writers_bar`, `writers_data` (`writers`, filtering `info₀`'s kinds; their content is in `writer_of`),
`pairs_ok` (`conflict₀`, `OverlapOf`), `one₀` (`Prog.fpList`; restated as `round_one`), `strong₀` and `strong`
(`OverlapOf`, `info₀`), `bar_readers₀` (`SameFpOf`), `strip_eq` (`Prog.strip`), `part_named` (`names`; its content is
`Prog.name_cases`, used in `touch`), `in_fp` (`Prog.fpList`). Restated: `bytes_eq`, `thread0`, `thread1`, `mem_bar8`,
`mem_data8`, `writer_of` (`w ∈ writers l` stated as the byte's writers by name), `round_one`, `round_sync`, `barrier_cause`, `cause_st1_ld`, `race_free`, `load_value`,
`message_passing`; added, the event facts these rest on: `no_unit`, `data_bar`, `touch`, `init_ev`,
`init_wv`. -/

namespace Lachesis.RelMP64

open Lachesis.Exec

/-- The program's locations: `data`'s eight bytes (a `.u64`), `bar`'s eight (a `.b64` mbarrier object, S:28760–28774),
each CTA barrier's word and each meeting instance of the warp (one location each). -/
inductive Loc
  | data (i : Fin 8)
  | bar (i : Fin 8)
  | barrier (b : BarId)
  | meet (k : Nat)
  deriving DecidableEq

instance : Inhabited Loc := ⟨.data 0⟩

/-- The byte address `n` names where it is aligned to `al` (S:5611–5614): `data` at addresses 0–7, `bar` at 8–15, byte
`i` at address `+ i`. -/
def locate (al n : Nat) : Option Loc :=
  if n % al ≠ 0 then none
  else if h : n < 8 then some (.data ⟨n, h⟩) else if h' : 8 ≤ n ∧ n < 16 then some (.bar ⟨n - 8, by omega⟩) else none

/-- `data`'s bytes and `bar`'s, in order of significance. -/
def data8 : List Loc := [.data 0, .data 1, .data 2, .data 3, .data 4, .data 5, .data 6, .data 7]
def bar8 : List Loc := [.bar 0, .bar 1, .bar 2, .bar 3, .bar 4, .bar 5, .bar 6, .bar 7]

/-- `%rd0`, `%p1`, `%rd1`. -/
abbrev Reg := Fin 3

def code0 : List (Instr Reg) :=
  [.st .weak (.sp .shared) 8 (.imm 0) [.imm 0], .mbInit (.imm 8) (.imm 1), .bar (.imm 0) (.imm 0) .sync,
   .st .weak (.sp .shared) 8 (.imm 0) [.imm 0x0101010101010101],
   .arrive (.strong (.relaxed, .release) .cta) (.sp .shared) 0 (.imm 8) (.imm 1) (.imm 0), .exit]

def code1 : List (Instr Reg) :=
  [.bar (.imm 0) (.imm 0) .sync, .waitLoop .acquire .cta 1 (.imm 8) .parity (.imm 0) [] 1 false,
   .ld .weak (.sp .shared) 8 [2] (.imm 0), .exit]

def env (t : Fin 2) : Env Reg Loc :=
  { code := (if t = 0 then code0 else code1).map (none, ·), tid := t, locate := fun _ => locate,
    round := fun _ => default, wgLanes := 3, ctaSize := 32, cluSize := 2, leader := fun _ => 0, policy := cachePolicies.contains, bar := .barrier, meet := fun _ => .meet }

/-- Initial values: `data` and `bar` hold leftover contents (S:4177–4179); a CTA barrier its first phase, and a meeting
instance, no arrivals. -/
def init : Loc → Val
  | .data _ | .bar _ => .leftover
  | .barrier _ => .bar ⟨[], 0, (0, none), 0⟩
  | .meet .. => .arrived 0

def P : Prog (Fin 2) Unit Unit Loc Reg :=
  { env, cta := fun _ => (), clu := fun _ => (), init, space := fun _ => .shared, home := fun _ => (),
    answer := fun _ => none }

/-! ## The thread halves: each thread's records, read off its run -/

/-- A lane's `bar.sync 0` at line `pc`: its warp's rendezvous (`told`: the instance it meets, what its arrival and its
wait at the instance's word read), then its arrival at the barrier's word with its weight `wt` (`weight`: thread 0, the
warp's lowest lane, 31, thread 1 one) of the CTA's 32 (its one warp), and its wait for the phase it joined (reading `u`,
`w`). -/
def bar (pc : Nat) (told : Told) (u w : Val) (wt : Nat) : StepOut Loc :=
  ⟨[[.meet (.meet 0) { site := pc } told.ins,
      .acc ⟨[.meet 0], .rmw .weak .rendezvousArrive none (told.own 0)⟩],
     [.acc ⟨[.meet 0], .read .weak (.wait (.reached 2)) (told.own 1)⟩],
     [.acc ⟨[.barrier 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 32 wt) none u⟩],
     [.acc ⟨[.barrier 0], .read (.strong .acquire .cta) (.wait (.past u.phase)) w⟩]], []⟩

/-- Thread 0's records; `told`, `u`, `w`: its barrier's (`bar`); `v`: what its arrive reads. -/
def recs0 (told : Told) (u w v : Val) : List (StepOut Loc) :=
  [⟨[[.acc ⟨data8, .write .weak 0⟩]], []⟩,
   ⟨[[.acc ⟨bar8, .fresh ⟨1, by decide⟩⟩]], []⟩,
   bar 2 told u w 31,
   ⟨[[.acc ⟨data8, .write .weak 0x0101010101010101⟩]], []⟩,
   ⟨[[.acc ⟨bar8, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) v⟩]], []⟩,
   ⟨[[.exit]], []⟩]

/-- Thread 1's records; `told`, `u`, `w` as thread 0's; `q`, `x`: what its first poll and its wait read; `v`: what its
load reads. -/
def recs1 (told : Told) (u w q x v : Val) : List (StepOut Loc) :=
  [bar 0 told u w 1,
   ⟨[[.acc ⟨bar8, .read (.strong .relaxed .cta) (.test (.parity false)) q⟩],
     [.acc ⟨bar8, .read (.strong .acquire .cta) (.wait (.parity false)) x⟩]], []⟩,
   ⟨[[.acc ⟨data8, .read .weak .ret v⟩]], []⟩,
   ⟨[[.exit]], []⟩]

/-- What an access reaches, read off `locate`. -/
theorem bytes_eq {t : Fin 2} {sp : Win} {al k n : Nat} {l bs : List Loc} (h : (env t).bytes sp al k n = some l)
    (e : (env t).bytes sp al k n = some bs) : l = bs :=
  Option.some.inj (h.symm.trans e)

theorem thread0 {rs : List (StepOut Loc)} {s : TState Reg} (g0 : Run (env 0) (env 0).start rs s)
    (hx : Exited (env 0) s) (pass : ∀ r ∈ rs, r.fails = false) : ∃ told u w v, rs = recs0 told u w v := by
  obtain ⟨r, rs, hrs, s1, h1, g1⟩ := run_cons g0 hx (by rfl); subst hrs; clear g0
  obtain ⟨l, rfl, hl, rfl⟩ := valid_st (by rfl) h1
  obtain rfl := bytes_eq hl rfl
  obtain ⟨r, rs, hrs, s1, h1, g2⟩ := run_cons g1 hx (by rfl); subst hrs; clear g1
  obtain ⟨l, c, rfl, hl, hcnt, rfl⟩ := valid_mbInit (by rfl) h1
  obtain rfl := bytes_eq hl rfl
  obtain rfl : c = ⟨1, by decide⟩ := Option.some.inj (hcnt.symm.trans rfl)
  obtain ⟨r, rs, hrs, s1, h1, g3⟩ := run_cons g2 hx (by rfl); subst hrs; clear g2
  obtain ⟨told, u, w, rfl, rfl⟩ := valid_barSync (by rfl) h1 (pass _ (by simp))
  obtain ⟨r, rs, hrs, s1, h1, g4⟩ := run_cons g3 hx (by rfl); subst hrs; clear g3
  obtain ⟨l, rfl, hl, rfl⟩ := valid_st (by rfl) h1
  obtain rfl := bytes_eq hl rfl
  obtain ⟨r, rs, hrs, s1, h1, g5⟩ := run_cons g4 hx (by rfl); subst hrs; clear g4
  obtain ⟨l, c, v, n, rfl, hl, hc, rfl⟩ := valid_arrive (by rfl) h1
  obtain rfl := bytes_eq hl rfl
  obtain rfl : c = ⟨1, by decide⟩ := Option.some.inj (hc.symm.trans rfl)
  obtain ⟨r, rs, hrs, s1, h1, g6⟩ := run_cons g5 hx (by rfl); subst hrs; clear g5
  obtain ⟨rfl, rfl⟩ := valid_exit (by rfl) h1
  obtain ⟨rfl, -⟩ := run_exited g6 (by rfl)
  exact ⟨told, u, w, v, rfl⟩

theorem thread1 {rs : List (StepOut Loc)} {s : TState Reg} (g0 : Run (env 1) (env 1).start rs s)
    (hx : Exited (env 1) s) (pass : ∀ r ∈ rs, r.fails = false) : ∃ told u w q x v n, rs = recs1 told u w q x v ∧ Loaded 8 v n ∧ s.regs 2 = some n := by
  obtain ⟨r, rs, hrs, s1, h1, g1⟩ := run_cons g0 hx (by rfl); subst hrs; clear g0
  obtain ⟨told, u, w, rfl, rfl⟩ := valid_barSync (by rfl) h1 (pass _ (by simp))
  obtain ⟨r, rs, hrs, s1, h1, g2⟩ := run_cons g1 hx (by rfl); subst hrs; clear g1
  obtain ⟨l, q, x, rfl, hl, rfl⟩ := valid_waitLoop (by rfl) h1
  obtain rfl := bytes_eq hl rfl
  obtain ⟨r, rs, hrs, s1, h1, g3⟩ := run_cons g2 hx (by rfl); subst hrs; clear g2
  obtain ⟨l, v, n, rfl, hl, hn, rfl⟩ := valid_ld (by rfl) h1
  obtain rfl := bytes_eq hl rfl
  obtain ⟨r, rs, hrs, s1, h1, g4⟩ := run_cons g3 hx (by rfl); subst hrs; clear g3
  obtain ⟨rfl, rfl⟩ := valid_exit (by rfl) h1
  obtain ⟨rfl, rfl⟩ := run_exited g4 (by rfl)
  exact ⟨told, u, w, q, x, v, n, rfl, hn, by simp [TState.set, TState.adv]⟩

/-! ## The memory half

The runs' records up to the values they read (`runsX`). An execution of them names each event (`name`): an event named
by a location is its initial value, one named by a position of the runs the event there (`Prog.name_cases`); every
position has an event (`hcov`), each its own (`hinj`). -/

def runsX (i0 : Told) (u0 w0 v0 : Val) (i1 : Told) (u1 w1 q x v : Val) : Fin 2 → List (StepOut Loc) :=
  fun t => if t = 0 then recs0 i0 u0 w0 v0 else recs1 i1 u1 w1 q x v

/-- No record starts a unit. -/
theorem no_unit {i0 i1 : Told} {u0 w0 v0 u1 w1 q x v : Val} (t : Fin 2) (i : Nat) (r : StepOut Loc)
    (h : (runsX i0 u0 w0 v0 i1 u1 w1 q x v t)[i]? = some r) : r.unit = [] := by
  have : ∀ r ∈ runsX i0 u0 w0 v0 i1 u1 w1 q x v t, r.unit = [] := by
    fin_cases t <;> simp [runsX, recs0, recs1, bar]
  exact this r (List.mem_of_getElem? h)

/-- `data` and `bar` share no byte. -/
theorem data_bar {l : Loc} (h : l ∈ data8) (h' : l ∈ bar8) : False := by
  simp only [data8, bar8, List.mem_cons, List.not_mem_nil, or_false] at h h'
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h'

theorem mem_bar8 : ∀ l ∈ bar8, ∃ i, l = .bar i := by decide
theorem mem_data8 : ∀ l ∈ data8, ∃ i, l = .data i := by decide

section
variable {E : Type} {G : Exec (ids (Fin 2) Unit Unit Loc) E} {name : E → Name (Fin 2) Loc} {i0 i1 : Told}
  {u0 w0 v0 u1 w1 q x v : Val}
  (hn : ∀ e, P.evAt (runsX i0 u0 w0 v0 i1 u1 w1 q x v) (name e) = some ((G.ev e).mapE name))
include hn

/-- What a thread's event touches, by location: `data`'s bytes the stores and the load; `bar`'s the `init`, the arrive,
the test and the wait; the warp instance's word the rendezvous arrivals and waits, and the barrier's word the barrier
arrivals and waits, each touching its word alone; otherwise the event accesses no memory (a meeting, an exit) and
touches no barrier word. -/
theorem touch {e : E} (hi : ¬G.IsInit e) {l : Loc} (hl : G.In e l) :
    (l ∈ data8 ∧ (name e = .own 0 0 0 0 ∨ name e = .own 0 3 0 0 ∨ name e = .own 1 2 0 0)) ∨
    (l ∈ bar8 ∧ (name e = .own 0 1 0 0 ∨ name e = .own 0 4 0 0 ∨ name e = .own 1 1 0 0 ∨ name e = .own 1 1 1 0)) ∨
    (G.fp e = [.meet 0] ∧
      (name e = .own 0 2 0 1 ∨ name e = .own 0 2 1 0 ∨ name e = .own 1 0 0 1 ∨ name e = .own 1 0 1 0)) ∨
    (G.fp e = [.barrier 0] ∧
      (name e = .own 0 2 2 0 ∨ name e = .own 0 2 3 0 ∨ name e = .own 1 0 2 0 ∨ name e = .own 1 0 3 0)) ∨
    (¬G.IsMemOp e ∧ ¬G.In e (.barrier 0)) := by
  rcases Prog.name_cases hn no_unit e with ⟨l', -, he⟩ | ⟨t, i, k, j, y, hne, hy, he⟩
  · exact (hi ⟨l', _, he⟩).elim
  rw [hne]
  unfold ownAt at hy
  simp only [Exec.In, Exec.fp, Ev.fp, he] at hl
  fin_cases t <;> rcases i with _ | _ | _ | _ | _ | _ | i <;> rcases k with _ | _ | _ | _ | k <;>
    rcases j with _ | _ | j <;>
    simp [runsX, recs0, recs1, bar] at hy <;> subst hy <;>
    simp [Exec.In, Exec.fp, Ev.fp, Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, Op.reads, Op.writes, he, hl]
    at hl ⊢

/-- An initial value is its location's. -/
theorem init_ev {w : E} (hi : G.IsInit w) : ∃ l, G.ev w = .init l (init l) := by
  obtain ⟨l', v', he'⟩ := hi
  rcases Prog.name_cases hn no_unit w with ⟨l, -, he⟩ | ⟨t, i, k, j, y, -, -, he⟩
  · exact ⟨l, he⟩
  · rw [he] at he'; cases he'

theorem init_wv {w : E} (hi : G.IsInit w) {l : Loc} (hl : G.In w l) : G.wv w = init l := by
  obtain ⟨l0, he⟩ := init_ev hn hi
  simp only [Exec.In, Exec.fp, he, List.mem_singleton] at hl
  subst hl; simp [Exec.wv, he, Exec.acc?]

/-- The barrier's word is one location: what touches it touches nothing else. -/
theorem round_one : ∀ e l', G.In e (.barrier 0) → G.In e l' → l' = .barrier 0 := by
  intro e l' h1 h2
  by_cases hi : G.IsInit e
  · obtain ⟨l0, he⟩ := init_ev hn hi
    simp only [Exec.In, Exec.fp, he, List.mem_singleton] at h1 h2
    rw [h2, h1]
  · rcases touch hn hi h1 with ⟨hl, -⟩ | ⟨hl, -⟩ | ⟨hfp, -⟩ | ⟨hfp, -⟩ | ⟨-, hr⟩
    · simp [data8] at hl
    · simp [bar8] at hl
    · simp [Exec.In, hfp] at h1
    · simpa [Exec.In, hfp] using h2
    · exact (hr h1).elim

/-- The writes of a byte: its initial value; `data`'s two stores, `bar`'s `init` and arrive, the instance's and the
barrier's arrivals. -/
theorem writer_of {w : E} (hw : G.Writes w) {l : Loc} (hl : G.In w l) : G.IsInit w ∨
    (l ∈ data8 ∧ (name w = .own 0 0 0 0 ∨ name w = .own 0 3 0 0)) ∨
    (l ∈ bar8 ∧ (name w = .own 0 1 0 0 ∨ name w = .own 0 4 0 0)) ∨
    (l = .meet 0 ∧ (name w = .own 0 2 0 1 ∨ name w = .own 1 0 0 1)) ∨
    (l = .barrier 0 ∧ (name w = .own 0 2 2 0 ∨ name w = .own 1 0 2 0)) := by
  by_cases hi : G.IsInit w
  · exact .inl hi
  rcases touch hn hi hl with ⟨hl', h3 | h3 | h3⟩ | ⟨hl', h3 | h3 | h3 | h3⟩ | ⟨hfp, h3 | h3 | h3 | h3⟩ |
    ⟨hfp, h3 | h3 | h3 | h3⟩ | ⟨hm, -⟩
  · exact .inr (.inl ⟨hl', .inl h3⟩)
  · exact .inr (.inl ⟨hl', .inr h3⟩)
  · simp [Exec.Writes, Exec.acc?, Prog.ev_own hn h3 rfl, Op.writes] at hw
  · exact .inr (.inr (.inl ⟨hl', .inl h3⟩))
  · exact .inr (.inr (.inl ⟨hl', .inr h3⟩))
  · simp [Exec.Writes, Exec.acc?, Prog.ev_own hn h3 rfl, Op.writes] at hw
  · simp [Exec.Writes, Exec.acc?, Prog.ev_own hn h3 rfl, Op.writes] at hw
  · exact .inr (.inr (.inr (.inl ⟨by simpa [Exec.In, hfp] using hl, .inl h3⟩)))
  · simp [Exec.Writes, Exec.acc?, Prog.ev_own hn h3 rfl, Op.writes] at hw
  · exact .inr (.inr (.inr (.inl ⟨by simpa [Exec.In, hfp] using hl, .inr h3⟩)))
  · simp [Exec.Writes, Exec.acc?, Prog.ev_own hn h3 rfl, Op.writes] at hw
  · exact .inr (.inr (.inr (.inr ⟨by simpa [Exec.In, hfp] using hl, .inl h3⟩)))
  · simp [Exec.Writes, Exec.acc?, Prog.ev_own hn h3 rfl, Op.writes] at hw
  · exact .inr (.inr (.inr (.inr ⟨by simpa [Exec.In, hfp] using hl, .inr h3⟩)))
  · simp [Exec.Writes, Exec.acc?, Prog.ev_own hn h3 rfl, Op.writes] at hw
  · exact (hm (.inr hw)).elim

variable (hinj : Function.Injective name)
  (hcov : ∀ n, (P.evAt (runsX i0 u0 w0 v0 i1 u1 w1 q x v) n).isSome → ∃ e, name e = n)
  (hro : G.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2) (h : G.Admitted)
include hinj hcov hro h

omit hro in
/-- Thread 1's barrier wait synchronizes with thread 0's arrival (`bar_sync`): the barrier word's writes are its
initial value, its first phase, and the two arrivals, weighing 31 and 1 of the count 32, and the wait is for the phase
thread 1's arrival joined. -/
theorem round_sync {a0 b1 : E} (ha0 : name a0 = .own 0 2 2 0) (hb1 : name b1 = .own 1 0 3 0) : G.Sync a0 b1 := by
  classical
  obtain ⟨a1, ha1⟩ := hcov (.own 1 0 2 0) rfl
  have ea0 := Prog.ev_own hn ha0 rfl
  have ea1 := Prog.ev_own hn ha1 rfl
  have eb1 := Prog.ev_own hn hb1 rfl
  have h01 : a0 ≠ a1 := by rintro rfl; rw [ha0] at ha1; cases ha1
  have hu1 : u1 = G.rv a1 := by simp [Exec.rv, ea1, Op.rv?, Exec.acc?]
  rw [hu1] at eb1
  refine LemSync.bar_sync (A := {a0, a1}) (q := 0) (n := 32) (wt := fun a => if a = a0 then 31 else 1) h (round_one hn)
    (fun w hw hl => ?_) (fun a ha => ?_) (fun w hi hl => by rw [init_wv hn hi hl]; rfl)
    (by simp [Finset.sum_pair h01, Ne.symm h01]) (fun a _ => by split <;> omega) eb1 (by simp)
    (Subsingleton.elim _ _) (by simp) (by simp [Exec.rel, ea0, Op.rel, Exec.acc?])
  · rcases writer_of hn hw hl with hi | ⟨hd, -⟩ | ⟨hb, -⟩ | ⟨hm, -⟩ | ⟨-, hw' | hw'⟩
    · exact .inl hi
    · simp [data8] at hd
    · simp [bar8] at hb
    · cases hm
    · exact .inr (by rw [hinj (hw'.trans ha0.symm)]; simp)
    · exact .inr (by rw [hinj (hw'.trans ha1.symm)]; simp)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ⟨0, (0, 2), 2, .strong (.relaxed, .release) .cta, u0, by rw [ea0]; simp⟩
    · exact ⟨1, (1, 0), 2, .strong (.relaxed, .release) .cta, u1, by rw [ea1]; simp [Ne.symm h01]⟩

/-- What thread 0 did before the barrier is causally before what thread 1 does after it. -/
theorem barrier_cause {a b : E} {i k i' k' : Nat} {xa xb : Ev Loc} (ea : G.ev a = .own 0 (0, i) k xa) (hi : i < 2)
    (eb : G.ev b = .own 1 (1, i') k' xb) (hi' : 0 < i') (hda : G.tcgen05 a = false) (hdb : G.tcgen05 b = false)
    (na : ∀ fp v, xa ≠ .acc ⟨fp, .nc v⟩ := by simp) (nb : ∀ fp v, xb ≠ .acc ⟨fp, .nc v⟩ := by simp) :
    G.Cause a b := by
  obtain ⟨a0, ha0⟩ := hcov (.own 0 2 2 0) rfl
  obtain ⟨b1, hb1⟩ := hcov (.own 1 0 3 0) rfl
  have ea0 := Prog.ev_own hn ha0 rfl
  have eb1 := Prog.ev_own hn hb1 rfl
  exact h.base_cause
    ((CausalPo.base (CausalPo.ordinary (Prog.po_own hro ea ea0 (.inl (by omega))) hda
        (by simp [Exec.tcgen05, ea0]))).trans
      ((Sync.base (round_sync hn hinj hcov h ha0 hb1) (not_restrictedFence_acc ea0) (not_restrictedFence_acc eb1)).trans
        (CausalPo.base (CausalPo.ordinary (Prog.po_own hro eb1 eb (.inl hi'))
          (by simp [Exec.tcgen05, eb1]) hdb)))) (proxy_own ea na) (proxy_own eb nb)

/-- The load is causally after the second store (`mb_handoff`): `bar`'s writes are its leftover contents, the `init`
and the one releasing arrive (count 1); every other read of `bar` is causally after the `init` (by program order or the
barrier) and morally strong with the arrive; the wait acquires and returns on parity 0. -/
theorem cause_st1_ld {s1 ld : E} (hs1 : name s1 = .own 0 3 0 0) (hld : name ld = .own 1 2 0 0) : G.Cause s1 ld := by
  classical
  obtain ⟨arr, harr⟩ := hcov (.own 0 4 0 0) rfl
  obtain ⟨w, hw⟩ := hcov (.own 1 1 1 0) rfl
  obtain ⟨ini, hini⟩ := hcov (.own 0 1 0 0) rfl
  have es1 := Prog.ev_own hn hs1 rfl
  have eld := Prog.ev_own hn hld rfl
  have earr := Prog.ev_own hn harr rfl
  have ew := Prog.ev_own hn hw rfl
  have eini := Prog.ev_own hn hini rfl
  have hacc : ∀ b, G.Reads b → G.SameFp b ini → ¬G.IsInit b →
      name b = .own 0 4 0 0 ∨ name b = .own 1 1 0 0 ∨ name b = .own 1 1 1 0 := fun b hrd hf hbi => by
    have hl : G.In b (.bar 0) := (hf _).2 (by simp [Exec.In, Exec.fp, Ev.fp, eini, bar8])
    rcases touch hn hbi hl with ⟨hl', -⟩ | ⟨-, hb | hb⟩ | ⟨hfb, -⟩ | ⟨hfb, -⟩ | ⟨hm, -⟩
    · simp [data8] at hl'
    · simp [Exec.Reads, Exec.acc?, Prog.ev_own hn hb rfl, Op.reads] at hrd
    · exact hb
    · simp [Exec.In, hfb] at hl
    · simp [Exec.In, hfb] at hl
    · exact (hm (.inl hrd)).elim
  refine LemSync.mb_handoff (A := {arr}) h ?_ eini ?_ ?_ ?_ (by simp) ?_ ew
    (fun l => by simp [Exec.In, Exec.fp, Ev.fp, ew, eini]) (by simp [Exec.acq, ew, Op.acq, Exec.acc?])
    (Finset.mem_singleton_self arr) (.of (Prog.po_own hro es1 earr (.inl (by decide))) (by simp [Exec.tcgen05, Exec.tcAfterFence, es1, earr]))
    (.of (Prog.po_own hro ew eld (.inl (by decide))) (by simp [Exec.tcgen05, Exec.tcAfterFence, ew, eld])) (proxy_own es1)
    (proxy_own eld)
  · rintro w' hw' ⟨l, hl, hli⟩
    have hl8 : l ∈ bar8 := by simpa [Exec.In, Exec.fp, Ev.fp, eini] using hli
    rcases writer_of hn hw' hl with hi | ⟨hd, -⟩ | ⟨-, h3 | h3⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact .inl hi
    · exact (data_bar hd hl8).elim
    · exact .inr (.inl (hinj (h3.trans hini.symm)))
    · exact .inr (.inr (by rw [hinj (h3.trans harr.symm)]; simp))
    · simp [bar8] at hl8
    · simp [bar8] at hl8
  · intro b hrd hf hbi
    rcases hacc b hrd hf hbi with h3 | h3 | h3 <;> have eb := Prog.ev_own hn h3 rfl <;> first
      | exact h.base_cause (CausalPo.base (.of (Prog.po_own hro eini eb (.inl (by decide)))
          (by simp [Exec.tcgen05, Exec.tcAfterFence, eini, eb]))) (proxy_own eini) (proxy_own eb)
      | exact barrier_cause hn hinj hcov hro h eini (by decide) eb (by decide) (by simp [Exec.tcgen05, eini])
          (by simp [Exec.tcgen05, eb])
  · intro a ha
    rw [Finset.mem_singleton.1 ha]
    exact LemSync.arrival earr (fun l => by simp [Exec.In, Exec.fp, Ev.fp, earr, eini])
  · intro a ha b hrd hf hbi
    rw [Finset.mem_singleton.1 ha]
    rcases hacc b hrd hf hbi with h3 | h3 | h3 <;> have eb := Prog.ev_own hn h3 rfl <;>
      exact MorallyStrong.of_cta earr eb (Subsingleton.elim _ _) rfl rfl
  · intro a ha
    rw [Finset.mem_singleton.1 ha]; simp [Exec.rel, earr, Op.rel, Exec.acc?]

theorem race_free : ¬G.Race := by
  rintro ⟨l, a, b, hw, mb, ia, ib, hla, hlb, hu, hat, hab, hba, -⟩
  have hne := Exec.ne_of_conflict hw ia hu hat
  rcases touch hn ia hla with ⟨hl, ha⟩ | ⟨hl, ha⟩ | ⟨hfa, ha⟩ | ⟨hfa, ha⟩ | ⟨hma, -⟩
  · rcases touch hn ib hlb with ⟨-, hb⟩ | ⟨hl', -⟩ | ⟨hfb, -⟩ | ⟨hfb, -⟩ | ⟨hmb, -⟩
    · rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
        have ea := Prog.ev_own hn ha rfl <;> have eb := Prog.ev_own hn hb rfl <;> first
        | exact hne (hinj (ha.trans hb.symm))
        | exact hat (MorallyStrong.of_acc ea eb (.inl rfl)).atomic
        | exact hab (barrier_cause hn hinj hcov hro h ea (by decide) eb (by decide) (by simp [Exec.tcgen05, ea])
            (by simp [Exec.tcgen05, eb]))
        | exact hba (barrier_cause hn hinj hcov hro h eb (by decide) ea (by decide) (by simp [Exec.tcgen05, eb])
            (by simp [Exec.tcgen05, ea]))
        | exact hab (cause_st1_ld hn hinj hcov hro h ha hb)
        | exact hba (cause_st1_ld hn hinj hcov hro h hb ha)
    · exact (data_bar hl hl').elim
    · simp only [Exec.In, hfb, List.mem_singleton] at hlb; subst hlb; simp [data8] at hl
    · simp only [Exec.In, hfb, List.mem_singleton] at hlb; subst hlb; simp [data8] at hl
    · exact (hmb mb).elim
  · rcases touch hn ib hlb with ⟨hl', -⟩ | ⟨-, hb⟩ | ⟨hfb, -⟩ | ⟨hfb, -⟩ | ⟨hmb, -⟩
    · exact (data_bar hl' hl).elim
    · rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
        have ea := Prog.ev_own hn ha rfl <;> have eb := Prog.ev_own hn hb rfl <;> first
        | exact hne (hinj (ha.trans hb.symm))
        | exact hat (MorallyStrong.of_acc ea eb (.inl rfl)).atomic
        | exact hat (MorallyStrong.of_cta ea eb (Subsingleton.elim _ _) rfl rfl).atomic
        | exact hab (barrier_cause hn hinj hcov hro h ea (by decide) eb (by decide) (by simp [Exec.tcgen05, ea])
            (by simp [Exec.tcgen05, eb]))
        | exact hba (barrier_cause hn hinj hcov hro h eb (by decide) ea (by decide) (by simp [Exec.tcgen05, eb])
            (by simp [Exec.tcgen05, ea]))
    · simp only [Exec.In, hfb, List.mem_singleton] at hlb; subst hlb; simp [bar8] at hl
    · simp only [Exec.In, hfb, List.mem_singleton] at hlb; subst hlb; simp [bar8] at hl
    · exact (hmb mb).elim
  · have hl : l = .meet 0 := by simpa [Exec.In, hfa] using hla
    subst hl
    rcases touch hn ib hlb with ⟨hl', -⟩ | ⟨hl', -⟩ | ⟨-, hb⟩ | ⟨hfb, -⟩ | ⟨hmb, -⟩
    · simp [data8] at hl'
    · simp [bar8] at hl'
    · rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
        have ea := Prog.ev_own hn ha rfl <;> have eb := Prog.ev_own hn hb rfl <;>
        exact hat (AtomicWith.of_obj ea eb rfl rfl)
    · simp [Exec.In, hfb] at hlb
    · exact (hmb mb).elim
  · have hl : l = .barrier 0 := by simpa [Exec.In, hfa] using hla
    subst hl
    rcases touch hn ib hlb with ⟨hl', -⟩ | ⟨hl', -⟩ | ⟨hfb, -⟩ | ⟨-, hb⟩ | ⟨-, hr⟩
    · simp [data8] at hl'
    · simp [bar8] at hl'
    · simp [Exec.In, hfb] at hlb
    · rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
        have ea := Prog.ev_own hn ha rfl <;> have eb := Prog.ev_own hn hb rfl <;>
        exact hat (AtomicWith.of_obj ea eb rfl rfl)
    · exact (hr hlb).elim
  · exact (hma (.inr hw)).elim

/-- The load reads the second store, all eight bytes (`rv_last`): the only other non-initial write overlapping it is
the first store, causally before the second. -/
theorem load_value (hsp : G.space = P.space) : v = .num 0x0101010101010101 := by
  obtain ⟨ld, hld⟩ := hcov (.own 1 2 0 0) rfl
  obtain ⟨s1, hs1⟩ := hcov (.own 0 3 0 0) rfl
  obtain ⟨s0, hs0⟩ := hcov (.own 0 0 0 0) rfl
  have eld := Prog.ev_own hn hld rfl
  have es1 := Prog.ev_own hn hs1 rfl
  have es0 := Prog.ev_own hn hs0 rfl
  have hne : s1 ≠ ld := by rintro rfl; rw [es1] at eld; cases eld
  have := LemLast.rv_last (hfits := .inr ⟨0x0101010101010101, 8, by simp [Exec.wv, es1, Exec.acc?],
      fun _ _ => by simp [hsp, P, Space.bits], by simp [Exec.fp, Ev.fp, eld, data8]⟩) h
    (by simp [Exec.Reads, Exec.acc?, eld, Op.reads])
    (not_init_own eld)
    (by simp [Exec.Writes, Exec.acc?, es1, Op.writes]) (by simp [Exec.fp, Ev.fp, es1, eld])
    (not_init_own es1) hne (cause_st1_ld hn hinj hcov hro h hs1 hld) fun w' hw' ⟨l, hl', hl⟩ hwi hw1 _ => by
      have hl8 : l ∈ data8 := by simpa [Exec.In, Exec.fp, Ev.fp, eld] using hl
      rcases writer_of hn hw' hl' with hi | ⟨-, h3 | h3⟩ | ⟨hb, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact (hwi hi).elim
      · obtain rfl := hinj (h3.trans hs0.symm)
        exact .inl (h.base_cause (CausalPo.base (.of (Prog.po_own hro es0 es1
          (.inl (by decide))) (by simp [Exec.tcgen05, Exec.tcAfterFence, es0, es1]))) (proxy_own es0) (proxy_own es1))
      · exact (hw1 (hinj (h3.trans hs1.symm))).elim
      · exact (data_bar hl8 hb).elim
      · simp [data8] at hl8
      · simp [data8] at hl8
  simpa [Exec.rv, Exec.wv, eld, es1, Op.rv?, Exec.acc?] using this

end

/-- **Message passing of a 64-bit value through an mbarrier.** Every admitted execution of every complete run of the
program, no line of it having failed, is race-free, and thread 1's load reads `0x0101010101010101`, so `%rd1` ends `0x0101010101010101`. -/
theorem message_passing {runs : Fin 2 → List (StepOut Loc)} (hc : P.Complete runs) {E : Type}
    {G : Exec (ids (Fin 2) Unit Unit Loc) E} (hx : P.Executes runs G) (ok : ¬G.Failed) (h : G.Admitted) :
    ¬G.Race ∧ ∀ s, Run (P.env 1) (P.env 1).start (runs 1) s → Exited (P.env 1) s → s.regs 2 = some 0x0101010101010101 := by
  have quiet := hx.quiet ok
  obtain ⟨s0, hr0, hx0⟩ := hc.run (Prog.not_cancels fun _ => rfl) 0
  obtain ⟨i0, u0, w0, v0, h0⟩ := thread0 hr0 hx0 (quiet 0)
  obtain ⟨s1, hr1, hx1⟩ := hc.run (Prog.not_cancels fun _ => rfl) 1
  obtain ⟨i1, u1, w1, q, x, v, n, h1, -, -⟩ := thread1 hr1 hx1 (quiet 1)
  have hr : runs = runsX i0 u0 w0 v0 i1 u1 w1 q x v := by
    funext t; fin_cases t
    · exact h0
    · exact h1
  subst hr
  obtain ⟨name, hinj, hcov, hn, hro, -, -, hsp, -⟩ := hx
  refine ⟨race_free hn hinj hcov hro h, fun s hr hx => ?_⟩
  obtain ⟨i1', u1', w1', q', x', v', n', h1', hn', hs⟩ := thread1 hr hx (quiet 1)
  have hv : v' = v := by
    have := congrArg (fun rs : List (StepOut Loc) => ownAt (fun _ : Fin 2 => rs) 1 2 0 0) h1'
    simpa [ownAt, recs1, runsX] using this.symm
  rw [hv, load_value hn hinj hcov hro h hsp] at hn'
  rw [hs, hn']; rfl

#print axioms bytes_eq
#print axioms thread0
#print axioms thread1
#print axioms no_unit
#print axioms data_bar
#print axioms mem_bar8
#print axioms mem_data8
#print axioms touch
#print axioms init_ev
#print axioms init_wv
#print axioms round_one
#print axioms writer_of
#print axioms round_sync
#print axioms barrier_cause
#print axioms cause_st1_ld
#print axioms race_free
#print axioms load_value
#print axioms message_passing

end Lachesis.RelMP64
