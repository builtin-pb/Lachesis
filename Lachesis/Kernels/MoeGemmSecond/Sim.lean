import Kernels.MoeGemmSecond.Trace
import Proofs.Kit.Flow.Rules
import Proofs.Kit.Lines
import Proofs.Kit.Warp.LaneStep
import Proofs.Kit.Ordinary

/-! # A thread's run against its trace

`script` makes a plan (`Proofs/Kit/Flow/Plan`) of the entries of a thread, as long as what it reads of the host's bytes and hears at its meetings is right. `follow` reads it along a run.
-/

namespace Lachesis.MoeGemmSecond
open Front Flow

/-- The rank of a thread's block, its warp and its lane. -/
abbrev wp {k : KLaunch} (t : Thread k) : Nat := t.2.val / 32
abbrev ln {k : KLaunch} (t : Thread k) : Nat := t.2.val % 32

/-- The plan of a thread. -/
abbrev plan {k : KLaunch} (t : Thread k) : List Entry := prog k t.1 (wp t) (ln t = Elected k t.1 (wp t))

variable (k : KLaunch) (d : KDecoded) (t : Thread k)

/-- Record `r`, made after `m` meetings, is entry `x`'s. -/
abbrev Is (x : Entry) (r : Rec) : Prop := Did k d t.1 (wp t) (ln t) x.m x.act r
abbrev Looks (x : Entry) (r : Rec) : Prop := Shape k d t.1 (wp t) (ln t) x.m x.act r
abbrev Ok (x : Entry) (r : Rec) : Prop := Right t.1 (wp t) x.m x.act r

/-- A meeting that failed: its record has no access. -/
def Bad (a : Act) (r : Rec) : Prop := a.site.isSome ∧ ∀ st ∈ r.own, ∀ y, Ev.acc y ∉ st

def Act.meets (a : Act) : Nat := if a.site.isSome then 1 else 0

/-- The plan: the entries still to come; or `none`, where the thread read an address of Tensor Memory that is not 0, and goes to its trap. A record's tag is its entry, if it has one. -/
def script : Plan Loc (Option (List Entry)) (Option Entry) where
  does m q r tg m' q' := match q, tg with
    | none, _ => r = ⟨[], []⟩ ∧ tg = none ∧ m' = m ∧ q' = none
    | some F, none => Quiet k r ∧ Heard k d r ∧ m' = m ∧ q' = some F
    | some F, some x => ∃ F', F = x :: F' ∧ x.m = m ∧ Is k d t x r ∧ Ok k t x r ∧ m' = m + x.act.meets ∧ (q' = some F' ∨ x.act = .ptr ∧ ¬Zero r ∧ q' = none)
  ends q s := match q with
    | none => (env k d t).code[s.pc]? = some (none, .trap)
    | some F => F = [] ∧ Exited (env k d t) s
  stops m q r tg := match q, tg with
    | some _, none => Quiet k r ∧ ¬Heard k d r
    | some F, some x => (∃ F', F = x :: F') ∧ x.m = m ∧ Looks k d t x r ∧ ¬Ok k t x r ∧ (Bad x.act r → r.fails = true)
    | none, _ => False
  idle := none
  idles m q := by
    cases q
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨⟨rfl, .inl rfl⟩, fun _ h => (by cases h), rfl, rfl⟩

/-- What a thread keeps besides: its steps at the pair's barrier. -/
def Rest (cl : Nat) (s : State) : Prop := s.clu = cl

abbrev Sim (n : Nat) (s : State) (F : List Entry) : Prop := Flow.Sim (env k d t) (fun _ _ => True) (script k d t) n s (some F)

/-! ## Following a run -/

/-- The records `rs`, beside the entries `F`: each record is quiet (`none`) or the next entry's, up to the entries `F'`, and as it should be. -/
structure Path (F : List Entry) (rs : List Rec) (ts : List (Option Entry)) (F' : List Entry) : Prop where
  split : F = ts.filterMap id ++ F' ∧ ts.length = rs.length
  «at» : ∀ {i : Nat} {r : Rec}, rs[i]? = some r → (ts[i]? = some none ∧ Quiet k r ∧ Heard k d r) ∨ ∃ x ∈ F, ts[i]? = some (some x) ∧ Is k d t x r ∧ Ok k t x r

/-- How a run ends that has been as it should: it goes on or has exited, everything behind it; its next record is not as it should be; or it read an address of Tensor Memory that is not 0, and is at the trap. -/
inductive Ends (s : State) (pre : List Rec) (ts : List (Option Entry)) : List Rec → List Entry → Prop
  | live {F} (hv : ∃ r z, Valid (env k d t) s r z) : Ends s pre ts [] F
  | over (hx : Exited (env k d t) s) : Ends s pre ts [] []
  | untold {r rs F} (h : Quiet k r) (o : ¬Heard k d r) : Ends s pre ts (r :: rs) F
  | wrong {x r rs F} (h : Looks k d t x r) (o : ¬Ok k t x r) (hb : Bad x.act r → r.fails = true) : Ends s pre ts (r :: rs) (x :: F)
  | doomed {F} (ht : Prog.NoStep (env k d t) s → ∀ tl, Prog.Later (env k d t) s tl → ∀ r ∈ tl, r = .fail ⟨[], []⟩) (hd : ∃ (i : Nat) (x : Entry) (r : Rec), ts[i]? = some (some x) ∧ x.act = .ptr ∧ pre[i]? = some r ∧ ¬Zero r) : Ends s pre ts [] F

variable {k d t}

theorem Quiet.passes {r : Rec} (h : Quiet k r) : r.fails = false := by
  obtain ⟨-, h | ⟨x, h, hx⟩⟩ := h
  · simp [StepOut.fails, h]
  · cases x <;> simp [StepOut.fails, h] <;> exact hx

theorem Did.passes {c w l m : Nat} {a : Act} {r : Rec} (h : Did k d c w l m a r) : r.fails = false := by
  cases h with
  | allocEven => rename_i blk _ _ _ _; cases blk <;> simp [StepOut.fails, met, allocLast, allocAgain, handWait, handPut, ptrPut]
  | dealloc => rename_i blk; cases blk <;> simp [StepOut.fails, met] <;> split <;> simp
  | _ => simp [StepOut.fails, met, allocLast, allocAgain, handWait, handPut, ptrPut]

/-- A run as it should be holds no failure. -/
theorem Path.passes {F F' : List Entry} {rs : List Rec} {ts : List (Option Entry)} (h : Path k d t F rs ts F') (r : Rec) (hr : r ∈ rs) : r.fails = false := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr
  rcases h.at hi with ⟨-, h, -⟩ | ⟨_, -, -, h, -⟩
  exacts [h.passes, h.passes]

theorem Path.quiet {F F' : List Entry} {rs : List Rec} {ts : List (Option Entry)} {r : Rec} (h : Quiet k r) (o : Heard k d r) (p : Path k d t F rs ts F') : Path k d t F (r :: rs) (none :: ts) F' where
  split := ⟨p.split.1, congrArg (· + 1) p.split.2⟩
  «at» {i} _ hr := by
    cases i with
    | zero => cases hr; exact .inl ⟨rfl, h, o⟩
    | succ i => exact p.at (i := i) hr

theorem Path.did {F F' : List Entry} {rs : List Rec} {ts : List (Option Entry)} {x : Entry} {r : Rec} (h : Is k d t x r) (o : Ok k t x r) (p : Path k d t F rs ts F') : Path k d t (x :: F) (r :: rs) (some x :: ts) F' where
  split := ⟨congrArg (x :: ·) p.split.1, congrArg (· + 1) p.split.2⟩
  «at» {i} _ hr := by
    cases i with
    | zero => cases hr; exact .inr ⟨x, .head _, rfl, h, o⟩
    | succ i => exact (p.at (i := i) hr).imp_right fun ⟨y, hy, h⟩ => ⟨y, .tail _ hy, h⟩

/-- A path of the plan, read along the entries. -/
theorem script_path {m m' : Nat} {q q' : Option (List Entry)} {rs : List Rec} {ts : List (Option Entry)} (p : (script k d t).Path m q rs ts m' q') : ∀ F, q = some F ∨ q = none →
    ∃ F', Path k d t F rs ts F' ∧ (q' = some F' ∨ q' = none ∧ (q = none ∨ ∃ (i : Nat) (x : Entry) (r : Rec), ts[i]? = some (some x) ∧ x.act = .ptr ∧ rs[i]? = some r ∧ ¬Zero r)) := by
  induction p with
  | nil => exact fun F hq => ⟨F, ⟨⟨rfl, rfl⟩, by simp⟩, hq.imp_right fun h => ⟨h, .inl h⟩⟩
  | skip h => exact h.elim
  | @does m q r tg m' q1 rs ts m'' q2 h p ih =>
    intro F hq
    have up {x : Prop} : (∃ (i : Nat) (x : Entry) (r : Rec), ts[i]? = some (some x) ∧ x.act = .ptr ∧ rs[i]? = some r ∧ ¬Zero r) → x ∨ ∃ (i : Nat) (x : Entry) (r' : Rec), (tg :: ts)[i]? = some (some x) ∧ x.act = .ptr ∧ (r :: rs)[i]? = some r' ∧ ¬Zero r' :=
      fun ⟨i, h⟩ => .inr ⟨i + 1, h⟩
    rcases hq with rfl | rfl
    · cases tg with
      | none =>
        obtain ⟨h1, h2, rfl, rfl⟩ := h
        obtain ⟨F', p', h'⟩ := ih F (.inl rfl)
        exact ⟨F', p'.quiet h1 h2, h'.imp_right (.imp_right fun h => up (h.resolve_left nofun))⟩
      | some x =>
        obtain ⟨F1, rfl, -, h1, h2, rfl, rfl | ⟨h3, h4, rfl⟩⟩ := h
        · obtain ⟨F', p', h'⟩ := ih F1 (.inl rfl)
          exact ⟨F', p'.did h1 h2, h'.imp_right (.imp_right fun h => up (h.resolve_left nofun))⟩
        · obtain ⟨F', p', h'⟩ := ih F1 (.inr rfl)
          refine ⟨F', p'.did h1 h2, h'.imp_right (.imp_right fun _ => .inr ⟨0, x, r, rfl, h3, rfl, h4⟩)⟩
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      obtain ⟨F', p', h'⟩ := ih F (.inr rfl)
      exact ⟨F', p'.quiet ⟨rfl, .inl rfl⟩ fun _ h => (by cases h), h'.imp_right (.imp_right fun _ => .inl rfl)⟩

/-- Nothing comes after a trap but its failure. -/
theorem trap_later {s : State} (hc : (env k d t).code[s.pc]? = some (none, .trap)) : ∀ tl, Prog.Later (env k d t) s tl → ∀ r ∈ tl, r = .fail ⟨[], []⟩ := fun tl hl r hr => by
  rcases tl with _ | ⟨r0, tl⟩
  · cases hr
  obtain ⟨z, y, hn, hl⟩ := hl
  rcases hn with hv | hf
  · unfold Valid at hv; rw [hc] at hv
    obtain ⟨_, _, hv⟩ := hv; cases hv
  cases hf with
  | @error g i left hc' no =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hc.symm.trans hc'))
    have hnone : (env k d t).code[(s.past (env k d t) .trap left).pc]? = none := by simp [TState.past, Instr.holds]
    rcases tl with _ | ⟨r1, tl⟩
    · obtain rfl := List.mem_singleton.1 hr; rfl
    · obtain ⟨_, hn, -⟩ := hl
      rcases hn with hv | hf
      · unfold Valid at hv; rw [hnone] at hv; exact hv.elim
      · exact (hf.noStep.1 hnone).elim
  | @unset g i r1 b1 full regs hc' no fill does left =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hc.symm.trans hc'))
    unfold Valid at does; simp only [hc] at does
    obtain ⟨_, _, does⟩ := does; cases does

theorem follow {n : Nat} {rs : List Rec} {s z : State} {F : List Entry} (h : Sim k d t n s F) (hr : Run (env k d t) s rs z) :
    ∃ pre post ts F', rs = pre ++ post ∧ pre.length ≤ n ∧ Path k d t F pre ts F' ∧ Ends k d t z pre ts post F' := by
  obtain ⟨pre, post, ts, m, q, h1, h2, p, h3⟩ := h.follow (runP_of (fun _ _ => trivial) hr)
  obtain ⟨F', p', h4⟩ := script_path p F (.inl rfl)
  refine ⟨pre, post, ts, F', h1, h2, p', ?_⟩
  rcases h4 with rfl | ⟨rfl, h4⟩
  · rcases h3 with ⟨rfl, hv | ⟨rfl, hx⟩⟩ | ⟨-, r, post, tg, rfl, h3⟩
    · exact .live hv
    · exact .over hx
    · cases tg with
      | none => exact .untold h3.1 h3.2
      | some x => obtain ⟨⟨F1, rfl⟩, -, h5, h6, h7⟩ := h3; exact .wrong h5 h6 h7
  · rcases h3 with ⟨rfl, hv⟩ | ⟨-, r, post, tg, rfl, h3⟩
    · refine .doomed (fun hn => ?_) (h4.resolve_left nofun)
      rcases hv with ⟨_, _, hv⟩ | ht
      · exact (hn.2 _ _ hv).elim
      · exact trap_later ht
    · exact h3.elim

end Lachesis.MoeGemmSecond
