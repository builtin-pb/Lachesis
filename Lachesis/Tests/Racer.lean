import Tests.Decided

/-! # Message passing under a mixed-size racer

`Racer.lean` (at e56fd23c0: program on per-byte memory) restated over the one event type, decided
over every execution (`Prog.Executes`) of every complete run, its events listed by what they are (`ev_cases`, as in
`Decided.lean`).

`litmus/memory/mp-u64-data-u16-racer-flag-relaxed.litmus` (expect `bad`): `grid 3`; `.global .align 8 .u64 x`;
`.global .align 128 .u32 flag`; CTA 0: `mov.u64 %rd1, 0x0101010101010101; st.relaxed.gpu.global.u64 [x], %rd1;
st.release.gpu.global.u32 [flag], 1`; CTA 1: `mov.u16 %rs1, 0x8181; st.relaxed.gpu.global.u16 [x+4], %rs1`; CTA 2:
`ld.acquire.gpu.global.u32 %r1, [flag]; ld.relaxed.gpu.global.u32 %r2, [x]`. The racer's `u16` store overlaps the
`u64` store at bytes 4–5 without overlapping it completely, so the two are not morally strong (S:7097–7108), and nothing
orders them: a mixed-size data race (S:7118–7129) in every well-formed execution of every complete run
(`mixed_race`). -/

namespace Lachesis.Racer

open Lachesis Lachesis.Exec Lachesis.Decided

set_option linter.unusedSectionVars false

section Into

variable {I : Ids} {E : Type} {G : Exec I E}

/-- An observation ends with a hop into a reader. -/
theorem obs_last {x z : E} (h : G.Obs x z) : ∃ w l, G.rf w l z := by
  rcases h with h | ⟨h, -⟩
  · induction h with
    | single h => exact ⟨_, h.1.choose, h.1.choose_spec⟩
    | tail _ h _ => exact ⟨_, h.1.choose, h.1.choose_spec⟩
  · induction h with
    | single h => exact ⟨_, h.1.choose, h.1.choose_spec⟩
    | tail _ h _ => exact ⟨_, h.1.choose, h.1.choose_spec⟩

/-- Every earlier event of a thread in program order is the thread's. -/
theorem po_into {t : I.Th} {a b : E} (hb : ∃ r k x, G.ev b = .own t r k x) (h : G.po a b) :
    ∃ r k x, G.ev a = .own t r k x := by
  obtain ⟨r, k, x, hb⟩ := hb
  obtain ⟨t', r1, r2, k1, k2, x1, y, ha, hb', -⟩ := h
  rw [hb] at hb'; cases hb'
  exact ⟨_, _, _, ha⟩

end Into

inductive Loc
  | x (i : Fin 8)
  | flag (i : Fin 4)
  deriving DecidableEq

instance : Inhabited Loc := ⟨.x 0⟩

/-- `x` at global address 0, `flag` at 128. -/
def locate (_ : Win) (al n : Nat) : Option Loc :=
  if n % al ≠ 0 then none else
  if h : n < 8 then some (.x ⟨n, h⟩) else if h' : 128 ≤ n ∧ n < 132 then some (.flag ⟨n - 128, by omega⟩) else none

/-- `%rd1`, `%rs1`, `%r1`, `%r2`. -/
abbrev Reg := Fin 4

def code (t : Fin 3) : List (Instr Reg) :=
  if t = 0 then
    [.alu .mov 0 [.imm 0x0101010101010101], .st (.strong .relaxed .gpu) (.sp .global) 8 (.imm 0) [.reg 0],
     .st (.strong .release .gpu) (.sp .global) 4 (.imm 128) [.imm 1], .exit]
  else if t = 1 then [.alu .mov 1 [.imm 0x8181], .st (.strong .relaxed .gpu) (.sp .global) 2 (.imm 4) [.reg 1], .exit]
  else [.ld (.strong .acquire .gpu) (.sp .global) 4 [2] (.imm 128), .ld (.strong .relaxed .gpu) (.sp .global) 4 [3] (.imm 0), .exit]

def env (t : Fin 3) : Env Reg Loc :=
  { code := (code t).map (none, ·), tid := 0, locate, round := fun _ => default, wgLanes := 1, ctaSize := 1, cluSize := 1,
    bar := fun _ => default, meet := fun _ => default }

def P : Prog (Fin 3) (Fin 3) Unit Loc Reg :=
  { env, cta := id, clu := fun _ => (), init := fun _ => .num 0, space := fun _ => .global, home := fun _ => 0,
    answer := fun _ => none }

def x8 : List Loc := (List.finRange 8).map .x
def x4 : List Loc := [.x 0, .x 1, .x 2, .x 3]
def x45 : List Loc := [.x 4, .x 5]
def fl : List Loc := (List.finRange 4).map .flag

def recs0 : List (StepOut Loc) :=
  [⟨[], []⟩, ⟨[[.acc ⟨x8, .write (.strong .relaxed .gpu) 0x0101010101010101⟩]], []⟩,
   ⟨[[.acc ⟨fl, .write (.strong .release .gpu) 1⟩]], []⟩, ⟨[[.exit]], []⟩]

def recs1 : List (StepOut Loc) :=
  [⟨[], []⟩, ⟨[[.acc ⟨x45, .write (.strong .relaxed .gpu) 0x8181⟩]], []⟩, ⟨[[.exit]], []⟩]

def recs2 (v w : Val) : List (StepOut Loc) :=
  [⟨[[.acc ⟨fl, .read (.strong .acquire .gpu) .ret v⟩]], []⟩, ⟨[[.acc ⟨x4, .read (.strong .relaxed .gpu) .ret w⟩]], []⟩,
   ⟨[[.exit]], []⟩]

theorem reach_x8 (t : Fin 3) : (env t).bytes (.sp .global) 8 8 0 = some x8 := by fin_cases t <;> decide
theorem reach_x4 (t : Fin 3) : (env t).bytes (.sp .global) 4 4 0 = some x4 := by fin_cases t <;> decide
theorem reach_x45 (t : Fin 3) : (env t).bytes (.sp .global) 2 2 4 = some x45 := by fin_cases t <;> decide
theorem reach_fl (t : Fin 3) : (env t).bytes (.sp .global) 4 4 128 = some fl := by fin_cases t <;> decide

theorem thread0 {rs : List (StepOut Loc)} {s : TState Reg} (g0 : Run (env 0) (env 0).start rs s)
    (hx : Exited (env 0) s) : rs = recs0 := by
  obtain ⟨r, rs, hrs, s1, h1, g1⟩ := run_cons g0 hx (by rfl); subst hrs; clear g0
  obtain ⟨rfl, -, rfl⟩ := valid_alu (by rfl) h1
  obtain ⟨r, rs, hrs, s1, h1, g2⟩ := run_cons g1 hx (by rfl); subst hrs; clear g1
  obtain ⟨l, rfl, hl, rfl⟩ := valid_st (by rfl) h1
  obtain rfl := bytes_of hl (reach_x8 0)
  obtain ⟨r, rs, hrs, s1, h1, g3⟩ := run_cons g2 hx (by rfl); subst hrs; clear g2
  obtain ⟨l, rfl, hl, rfl⟩ := valid_st (by rfl) h1
  obtain rfl := bytes_of hl (reach_fl 0)
  obtain ⟨r, rs, hrs, s1, h1, g4⟩ := run_cons g3 hx (by rfl); subst hrs; clear g3
  obtain ⟨rfl, rfl⟩ := valid_exit (by rfl) h1
  obtain ⟨rfl, -⟩ := run_exited g4 (by rfl)
  simp [recs0, TState.num, TState.val, TState.set, TState.adv, AluOp.apply]

theorem thread1 {rs : List (StepOut Loc)} {s : TState Reg} (g0 : Run (env 1) (env 1).start rs s)
    (hx : Exited (env 1) s) : rs = recs1 := by
  obtain ⟨r, rs, hrs, s1, h1, g1⟩ := run_cons g0 hx (by rfl); subst hrs; clear g0
  obtain ⟨rfl, -, rfl⟩ := valid_alu (by rfl) h1
  obtain ⟨r, rs, hrs, s1, h1, g2⟩ := run_cons g1 hx (by rfl); subst hrs; clear g1
  obtain ⟨l, rfl, hl, rfl⟩ := valid_st (by rfl) h1
  obtain rfl := bytes_of hl (reach_x45 1)
  obtain ⟨r, rs, hrs, s1, h1, g3⟩ := run_cons g2 hx (by rfl); subst hrs; clear g2
  obtain ⟨rfl, rfl⟩ := valid_exit (by rfl) h1
  obtain ⟨rfl, -⟩ := run_exited g3 (by rfl)
  simp [recs1, TState.num, TState.val, TState.set, TState.adv, AluOp.apply]

theorem thread2 {rs : List (StepOut Loc)} {s : TState Reg} (g0 : Run (env 2) (env 2).start rs s)
    (hx : Exited (env 2) s) : ∃ v w, rs = recs2 v w := by
  obtain ⟨r, rs, hrs, s1, h1, g1⟩ := run_cons g0 hx (by rfl); subst hrs; clear g0
  obtain ⟨l, v, n, rfl, hl, -, rfl⟩ := valid_ld (by rfl) h1
  obtain rfl := bytes_of hl (reach_fl 2)
  obtain ⟨r, rs, hrs, s1, h1, g2⟩ := run_cons g1 hx (by rfl); subst hrs; clear g1
  obtain ⟨l, w, n', rfl, hl, -, rfl⟩ := valid_ld (by rfl) h1
  obtain rfl := bytes_of hl (reach_x4 2)
  obtain ⟨r, rs, hrs, s1, h1, g3⟩ := run_cons g2 hx (by rfl); subst hrs; clear g2
  obtain ⟨rfl, rfl⟩ := valid_exit (by rfl) h1
  obtain ⟨rfl, -⟩ := run_exited g3 (by rfl)
  exact ⟨v, w, rfl⟩

def runsV (v w : Val) : Fin 3 → List (StepOut Loc) := fun t => if t = 0 then recs0 else if t = 1 then recs1 else recs2 v w

theorem runs_eq {runs : Fin 3 → List (StepOut Loc)} (hc : P.Complete runs) : ∃ v w, runs = runsV v w := by
  obtain ⟨s0, g0, x0⟩ := hc.run (Prog.not_cancels fun _ => rfl) 0
  obtain ⟨s1, g1, x1⟩ := hc.run (Prog.not_cancels fun _ => rfl) 1
  obtain ⟨s2, g2, x2⟩ := hc.run (Prog.not_cancels fun _ => rfl) 2
  obtain ⟨v, w, hv⟩ := thread2 g2 x2
  refine ⟨v, w, funext fun t => ?_⟩
  fin_cases t
  · exact thread0 g0 x0
  · exact thread1 g1 x1
  · exact hv

theorem no_unit (v w : Val) (t : Fin 3) (i : Nat) (r : StepOut Loc) (h : (runsV v w t)[i]? = some r) : r.unit = [] := by
  have : ∀ r ∈ runsV v w t, r.unit = [] := by fin_cases t <;> simp [runsV, recs0, recs1, recs2]
  exact this r (List.mem_of_getElem? h)

section
variable {v w : Val} {E : Type} {G : Exec (ids (Fin 3) (Fin 3) Unit Loc) E} {name : E → Name (Fin 3) Loc}
  (hn : ∀ e, P.evAt (runsV v w) (name e) = some ((G.ev e).mapE name))
include hn

/-- What each event is: an initial value, a store, a load, or an exit. -/
theorem ev_cases (e : E) : (∃ l, G.ev e = .init l (.num 0)) ∨
    G.ev e = .own 0 (0, 1) 0 (.acc ⟨x8, .write (.strong .relaxed .gpu) 0x0101010101010101⟩) ∨
    G.ev e = .own 0 (0, 2) 0 (.acc ⟨fl, .write (.strong .release .gpu) 1⟩) ∨ G.ev e = .own 0 (0, 3) 0 .exit ∨
    G.ev e = .own 1 (1, 1) 0 (.acc ⟨x45, .write (.strong .relaxed .gpu) 0x8181⟩) ∨ G.ev e = .own 1 (1, 2) 0 .exit ∨
    G.ev e = .own 2 (2, 0) 0 (.acc ⟨fl, .read (.strong .acquire .gpu) .ret v⟩) ∨
    G.ev e = .own 2 (2, 1) 0 (.acc ⟨x4, .read (.strong .relaxed .gpu) .ret w⟩) ∨ G.ev e = .own 2 (2, 2) 0 .exit := by
  rcases Prog.name_cases hn (no_unit v w) e with ⟨l, -, he⟩ | ⟨t, i, k, j, y, -, hy, he⟩
  · exact .inl ⟨l, he⟩
  · unfold ownAt at hy
    fin_cases t <;> rcases i with _ | _ | _ | _ | i <;> rcases k with _ | _ | k <;> rcases j with _ | j <;>
      simp [runsV, recs0, recs1, recs2] at hy <;> subst hy <;> simp [he]

-- A fact of every event, decided event by event.
set_option hygiene false in
macro "by_ev" e:ident : tactic => `(tactic| (
  rcases ev_cases hn $e:ident with ⟨l, he⟩ | he | he | he | he | he | he | he | he))

theorem facts : (∀ e i b, G.ev e ≠ .unit i b) ∧ (∀ e, ¬G.IsMbarInit e) ∧ (∀ e, ¬G.IsRestrictedFence e) ∧
    ∀ e s, ¬G.Joins e s := by
  refine ⟨fun e i b he' => ?_, fun e ⟨t, r, k, fp, c, he'⟩ => ?_, fun e ⟨t, r, k, c, he'⟩ => ?_, fun e s ⟨hu, _⟩ => ?_⟩
  · by_ev e <;> rw [he] at he' <;> cases he'
  · by_ev e <;> rw [he] at he' <;> cases he'
  · by_ev e <;> rw [he] at he' <;> cases he'
  · by_ev e <;> simp [Exec.upd?, Exec.acc?, he] at hu

/-- Thread 1's events: the racer and its exit, neither releasing, acquiring or reading. -/
theorem thread1_ev {e : E} (h1 : ∃ r k x, G.ev e = .own 1 r k x) :
    G.rel e = false ∧ G.acq e = false ∧ ¬G.Reads e := by
  obtain ⟨r, k, x, h1⟩ := h1
  by_ev e <;> rw [he] at h1 <;> simp at h1 <;> simp [Exec.rel, Exec.acq, Exec.Reads, Exec.acc?, he, Op.rel, Op.acq, Op.reads]

/-- No reader reads byte 4 or 5 of `x`, the racer's: the loads read `flag` and `x`'s bytes 0–3. -/
theorem no_read45 (r : E) (l : Loc) (hr : G.Reads r) (hl : G.In r l) (h2 : l ∈ x45) : False := by
  simp only [x45, List.mem_cons, List.not_mem_nil, or_false] at h2
  by_ev r <;> simp [Exec.Reads, Exec.acc?, he, Op.reads] at hr <;>
    simp [Exec.In, Exec.fp, Ev.fp, he, fl, x4, List.finRange] at hl <;> rcases h2 with rfl | rfl <;> simp_all

/-- **The race**: in every well-formed execution of the runs, the `u64` store and the racer race at byte `x 4`. -/
theorem race_of (hcov : ∀ n, (P.evAt (runsV v w) n).isSome → ∃ e, name e = n) (h : G.WF) : G.Race := by
  obtain ⟨hu, hf, hrf, hj⟩ := facts hn
  obtain ⟨a, ha⟩ := hcov (.own 0 1 0 0) rfl
  obtain ⟨b, hb⟩ := hcov (.own 1 1 0 0) rfl
  have ea : G.ev a = .own 0 (0, 1) 0 (.acc ⟨x8, .write (.strong .relaxed .gpu) 0x0101010101010101⟩) :=
    Prog.ev_own hn ha rfl
  have eb : G.ev b = .own 1 (1, 1) 0 (.acc ⟨x45, .write (.strong .relaxed .gpu) 0x8181⟩) := Prog.ev_own hn hb rfl
  have hba : ¬G.Cause b a := fun hc => by
    rcases cause_closed (fun e => ∃ r k x, G.ev e = .own 1 r k x) (fun _ _ ha h => po_thread ha h)
      (fun x hx => (thread1_ev hn hx).1) hu hf hj h.sc_wf ⟨_, _, _, eb⟩ hc with ⟨r, k, x, he⟩ | ⟨z, ho⟩
    · rw [ea] at he; simp at he
    · obtain ⟨r, l, hrf, -⟩ := obs_first ho
      obtain ⟨-, hrd, hin, hinr⟩ := h.rf_wf _ _ _ hrf
      exact no_read45 hn r l hrd hinr (by simpa [Exec.In, Exec.fp, Ev.fp, eb] using hin)
  /- Every step of base causality into thread 1 starts in thread 1: program order stays in it, no synchronization
  ends in it (it acquires nothing), and no unit pipelines. -/
  have hab : ¬G.Cause a b := fun hc => by
    have back : ∀ u y, G.BaseEdge u y → (∃ r k x, G.ev y = .own 1 r k x) → ∃ r k x, G.ev u = .own 1 r k x :=
      fun u y hb hy => by
        rcases hb with hp | ⟨⟨hs | ⟨w', r, -, -, ⟨-, hacq, -⟩⟩, -⟩, -⟩ | ⟨i, j, a, b, ⟨hi, -⟩, -⟩ | ⟨⟨-, hi⟩, -⟩
        · exact po_into hy hp.1
        · obtain ⟨t, r, k, s, he⟩ := (h.sc_wf _ _ hs).2
          have := (thread1_ev hn hy).2.1; simp [Exec.acq, he, Exec.acc?] at this
        · rw [(thread1_ev hn hy).2.1] at hacq; cases hacq
        · rw [unitOf_none hu] at hi; cases hi
        · rw [unitOf_none hu] at hi; cases hi
    rcases cause_into (fun e => ∃ r k x, G.ev e = .own 1 r k x) back (fun _ _ hp hy => po_into hy hp) hu hf hrf hj ⟨_, _, _, eb⟩ hc with
      ⟨r, k, x, he⟩ | ⟨z, ho, hz⟩
    · rw [ea] at he; simp at he
    · obtain ⟨w', l, hrf⟩ := obs_last ho
      exact (thread1_ev hn hz).2.2 (h.rf_wf _ _ _ hrf).2.1
  have hs : ¬G.SameFp a b := fun hs => by
    have := (hs (.x 0)).1 (by simp [Exec.In, Exec.fp, Ev.fp, ea, x8, List.finRange])
    simp [Exec.In, Exec.fp, Ev.fp, eb, x45] at this
  refine ⟨.x 4, a, b, by simp [Exec.Writes, Exec.acc?, ea, Op.writes],
    .inr (by simp [Exec.Writes, Exec.acc?, eb, Op.writes]), not_init_own ea, not_init_own eb,
    by simp [Exec.In, Exec.fp, Ev.fp, ea, x8, List.finRange], by simp [Exec.In, Exec.fp, Ev.fp, eb, x45],
    ?_, ?_, hab, hba⟩
  · rintro ⟨i, hi, -⟩; rw [unitOf_none hu] at hi; cases hi
  · rintro (hm | ⟨ho, -⟩)
    · exact hs (hm.2.2 (.inr (by simp [Exec.Writes, Exec.acc?, ea, Op.writes]))
        (.inr (by simp [Exec.Writes, Exec.acc?, eb, Op.writes])))
    · simp [Exec.obj, ea, Op.obj, Exec.acc?] at ho

end

/-- **The racer program is racy**: every well-formed execution of every complete run has a data race, PTX's mixed-size
data race (S:7124–7129). -/
theorem mixed_race {runs : Fin 3 → List (StepOut Loc)} (hc : P.Complete runs) {E : Type}
    {G : Exec (ids (Fin 3) (Fin 3) Unit Loc) E} (hx : P.Executes runs G) (h : G.WF) : G.Race := by
  obtain ⟨v, w, rfl⟩ := runs_eq hc
  obtain ⟨name, -, hcov, hn, -⟩ := hx
  exact race_of hn hcov h


end Lachesis.Racer

#print axioms Lachesis.Racer.obs_last
#print axioms Lachesis.Racer.cause_into
#print axioms Lachesis.Racer.po_into
#print axioms Lachesis.Racer.reach_x8
#print axioms Lachesis.Racer.reach_x4
#print axioms Lachesis.Racer.reach_x45
#print axioms Lachesis.Racer.reach_fl
#print axioms Lachesis.Racer.thread0
#print axioms Lachesis.Racer.thread1
#print axioms Lachesis.Racer.thread2
#print axioms Lachesis.Racer.runs_eq
#print axioms Lachesis.Racer.no_unit
#print axioms Lachesis.Racer.ev_cases
#print axioms Lachesis.Racer.facts
#print axioms Lachesis.Racer.thread1_ev
#print axioms Lachesis.Racer.no_read45
#print axioms Lachesis.Racer.race_of
#print axioms Lachesis.Racer.mixed_race
