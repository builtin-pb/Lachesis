import Proofs.Exist.Staged
import Proofs.Kit.Launch
import Proofs.Kit.Kit
import Proofs.Kit.Realizable.Units

/-!
# The launches of a contract are fit

`Hosted S.prog` for the front end's program of several launches (`Launches.prog`), from each launch's own `Basis`: its
threads' code is the launch's, behind a start where it waits for others (`startAfter`), and its bytes are the launch's,
renamed by the memory their allocation maps.
-/

namespace Lachesis

open Front

variable {L : Type}

/-! ## Code behind a start -/

/-- A thread's code leaves its last line only by an `exit`, or where a line that holds what follows it fails (`Instr.holds`). -/
structure Env.Ends [DecidableEq L] (e : Env Reg L) : Prop where
  start : e.entry < e.code.length
  next : ∀ s r z, Valid e s r z → z.pc < e.code.length ∨ Ev.exit ∈ r.own.flatten ∨
    r.fails = true ∧ ∃ g i, e.code[s.pc]? = some (g, i) ∧ i.holds = true

theorem Run.last {R : Type} [DecidableEq R] {e : Env R L} {s z : TState R} {rs : List (StepOut L)} {r : StepOut L} (h : Run e s (rs ++ [r]) z) :
    ∃ u, Run e s rs u ∧ Valid e u r z := by
  induction rs generalizing s with
  | nil => obtain ⟨u, hv, h⟩ := h; cases h; exact ⟨s, rfl, hv⟩
  | cons q rs ih =>
    obtain ⟨u, hv, h⟩ := h
    obtain ⟨x, hx, hr⟩ := ih h
    exact ⟨x, ⟨u, hv, hx⟩, hr⟩

variable [DecidableEq L]

/-- A run no line of which failed ends by an `exit`. -/
theorem Env.Ends.exit {e : Env Reg L} (h : e.Ends) {rs : List (StepOut L)} {s : TState Reg} (run : Run e e.start rs s)
    (fine : ∀ r ∈ rs, r.fails = false) (ex : Exited e s) : ∃ r ∈ rs, Ev.exit ∈ r.own.flatten := by
  have ge := List.getElem?_eq_none_iff.mp ex
  cases rs using List.reverseRecOn with
  | nil => cases run; exact absurd h.start (not_lt.mpr ge)
  | append_singleton rs r =>
    obtain ⟨u, _, hv⟩ := run.last
    refine ⟨r, by simp, ((h.next _ _ _ hv).resolve_left (not_lt.mpr ge)).resolve_right fun f => ?_⟩
    cases (fine r (by simp)).symm.trans f.1

section Held

variable {e : Env Reg L} {s z : TState Reg} {r : StepOut L} {rs : List (StepOut L)}

/-- A meeting of code behind a start: the code's own, but that a line that fails and holds what follows it goes past the
longer code's end. -/
private theorem meetStep_late {i : Instr Reg} {x ord told pick rest s0 ok}
    (h : meetStep (startAfter e) s i x ord told pick rest (some s0) ok = some (r, z)) :
    meetStep e s i x ord told pick rest (some s0) ok = some (r, z) ∧ (i.holds = true → (MeetOk s told.ins && ok) = true) ∨
    meetStep e s i x ord told pick rest (some s0) ok = some (r, { z with pc := e.code.length }) ∧ r.fails = true ∧
      z.pc = (startAfter e).code.length := by
  simp only [meetStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h ⊢
  obtain ⟨m, hm, v, hv, _, hn, h⟩ := h
  change some (_, _) = _ at h
  cases hall : (MeetOk s told.ins && ok)
  · by_cases hh : i.holds = true
    · right
      rw [hall] at h
      cases h
      refine ⟨⟨m, hm, v, hv, _, hn, ?_⟩, StepOut.fail_fails _, ?_⟩
      · simp [TState.past, hh]; rfl
      · simp [TState.past, hh]
    · left
      rw [hall] at h
      cases h
      exact ⟨⟨m, hm, v, hv, _, hn, by simp [TState.past, hh]; rfl⟩, fun h => (hh h).elim⟩
  · left
    rw [hall] at h
    cases h
    exact ⟨⟨m, hm, v, hv, _, hn, rfl⟩, fun _ => rfl⟩

/-- A step from a line of the thread's own code. -/
theorem held_step (ends : e.Ends) {x} (line : e.code[s.pc]? = some x) (h : Valid (startAfter e) s r z) :
    Valid e s r z ∧ z.pc < e.code.length ∨ Valid e s r { z with pc := e.code.length } ∧ Exited (startAfter e) z := by
  have lt := (List.getElem?_eq_some_iff.mp line).1
  have line' : (startAfter e).code[s.pc]? = some x := by
    change (e.code ++ _)[s.pc]? = _
    rwa [List.getElem?_append_left lt]
  obtain ⟨g, i⟩ := x
  unfold Valid at h
  rw [line'] at h
  obtain ⟨told, pick, h⟩ := h
  have own {q w} (h : step e s told pick g i = some (q, w)) : Valid e s q w := by
    unfold Valid; rw [line]; exact ⟨told, pick, h⟩
  have ev : g.eval (startAfter e) s = g.eval e s := by rcases g with _ | ⟨_, _⟩ <;> rfl
  simp only [step, ev, Option.bind_eq_bind, Option.bind_eq_some_iff] at h own
  obtain ⟨b, hb, h⟩ := h
  -- what the code's own step gives, where it neither exits nor fails at a line that holds the thread
  have inside (hv : Valid e s r z) (no : Ev.exit ∉ r.own.flatten) (go : i.holds = true → r.fails = false) :
      Valid e s r z ∧ z.pc < e.code.length :=
    ⟨hv, ((ends.next _ _ _ hv).resolve_right fun h => h.elim no fun ⟨hf, g', i', hl, hh⟩ => by
      cases line.symm.trans hl
      cases (go hh).symm.trans hf)⟩
  cases b with
  | false =>
    left
    cases h
    exact inside (own ⟨_, hb, rfl⟩) (by simp) fun _ => rfl
  | true =>
    simp only [ite_true] at h
    by_cases hx : i = .exit
    · subst hx
      cases h
      exact .inr ⟨own ⟨_, hb, rfl⟩, List.getElem?_eq_none le_rfl⟩
    have noexit (hv : Valid e s r z) : Ev.exit ∉ r.own.flatten := fun h => by
      obtain ⟨⟨_, l⟩, _⟩ := Exist.exit_line hv h
      cases line.symm.trans l
      exact hx rfl
    by_cases hbar : ∃ a n f, i = .bar a n f
    · obtain ⟨a, n, f, rfl⟩ := hbar
      simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨id, hid, k, hk, c, hc, h⟩ := h
      obtain ⟨o, y, s', h, back⟩ : ∃ o y s', meetStep (startAfter e) s (.bar a n f) id.val false told pick
            (barEvs (e.bar id) (k % 2 ^ 32, o) y c (weight e) (f != .arrive) (told.own 2) (told.own 3)) (some s') (ArgOk id.val told.ins) =
            some (r, z) ∧
          ∀ {q w}, meetStep e s (.bar a n f) id.val false told pick
            (barEvs (e.bar id) (k % 2 ^ 32, o) y c (weight e) (f != .arrive) (told.own 2) (told.own 3)) (some s') (ArgOk id.val told.ins) =
            some (q, w) → Valid e s q w := by
        have back {q w} (h : Instr.step e s told pick (.bar a n f) = some (q, w)) : Valid e s q w :=
          own ⟨true, hb, by rw [ite_eq_left rfl]; exact h⟩
        cases f with
        | red o d p neg =>
          obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
          exact ⟨some o, _, _, h, fun h => back (Option.bind_eq_some_iff.mpr ⟨id, hid, Option.bind_eq_some_iff.mpr ⟨k, hk,
            Option.bind_eq_some_iff.mpr ⟨c, hc, Option.bind_eq_some_iff.mpr ⟨v, hv, h⟩⟩⟩⟩)⟩
        | sync | arrive => exact ⟨none, 0, s, h, fun h => back (Option.bind_eq_some_iff.mpr ⟨id, hid, Option.bind_eq_some_iff.mpr ⟨k, hk,
            Option.bind_eq_some_iff.mpr ⟨c, hc, h⟩⟩⟩)⟩
      rcases meetStep_late h with ⟨h, ok⟩ | ⟨h, hf, pc⟩
      · refine .inl (inside (back h) (noexit (back h)) fun hh => ?_)
        rcases meetStep_cases h with ⟨_, rfl, _⟩ | ⟨no, _⟩
        · refine Bool.eq_false_iff.mpr fun hf => ?_
          obtain ⟨st, hst, hf⟩ := StepOut.fails_iff.mp hf
          revert hst hf
          cases f != .arrive <;> simp [syncEvs, meetEv, barEvs, or_imp, forall_and] <;> aesop
        · cases (ok hh).symm.trans no
      · exact .inr ⟨back h, List.getElem?_eq_none pc.ge⟩
    · have hold : i.holds = true → r.fails = false := by
        intro hh
        have : i = .trap := by
          cases i <;> simp_all [Instr.holds]
        subst this
        simp [Instr.step] at h
      have val : TState.val (startAfter e) = TState.val e := by funext s x; cases x <;> rfl
      have same : Instr.step (startAfter e) s told pick i = Instr.step e s told pick i := by
        cases i
        case exit => exact (hx rfl).elim
        case bar => exact (hbar ⟨_, _, _, rfl⟩).elim
        case waitLoop | spin | casSpin => simp only [Instr.step, iter, Cond.loop_congr val, val]; rfl
        all_goals rfl
      have hv := own ⟨_, hb, by simpa [same] using h⟩
      exact .inl (inside hv (noexit hv) hold)

/-- **A thread held at its start** is at its start, past it, on a run of its own code, or has exited. -/
theorem held_run (ends : e.Ends) (h : Run (startAfter e) (startAfter e).start rs s) :
    s = (startAfter e).start ∨ s = (startAfter e).start.adv ∨ (∃ rs', Run e e.start rs' s ∧ s.pc < e.code.length) ∨
      Exited (startAfter e) s := by
  have l0 : (startAfter e).code[e.code.length]? = some (none, .asyncWait .start) := by simp [startAfter]
  have l1 : (startAfter e).code[e.code.length + 1]? = some (none, .bra e.entry) := by simp [startAfter]
  induction rs using List.reverseRecOn generalizing s with
  | nil => exact .inl h
  | append_singleton rs r ih =>
    obtain ⟨u, hu, hv⟩ := h.last
    rcases ih hu with rfl | rfl | ⟨rs', hr, live⟩ | ex
    · unfold Valid at hv
      rw [show (startAfter e).start.pc = e.code.length from rfl, l0] at hv
      obtain ⟨_, _, hv⟩ := hv
      cases hv
      exact .inr (.inl rfl)
    · unfold Valid at hv
      rw [show (startAfter e).start.adv.pc = e.code.length + 1 from rfl, l1] at hv
      obtain ⟨_, _, hv⟩ := hv
      cases hv
      exact .inr (.inr (.inl ⟨[], rfl, ends.start⟩))
    · rcases held_step ends (List.getElem?_eq_getElem live) hv with ⟨hv, lt⟩ | ⟨_, ex⟩
      · exact .inr (.inr (.inl ⟨_, hr.snoc hv, lt⟩))
      · exact .inr (.inr (.inr ex))
    · exact (ex.no_valid _ _ hv).elim

end Held

/-! ## Places of an allocation -/

theorem locate_no_heap {V : Vars} {c t al n : Nat} {sp : Space} {j b : Nat} : V.locate c t sp al n ≠ some (.heap j b) := by
  intro h
  unfold Vars.locate at h
  obtain ⟨v, _, h⟩ := List.exists_of_findSome?_eq_some h
  split at h <;> cases h

theorem locateIn_no_heap {V : Vars} {K : Clusters} {c t al n : Nat} {w : Win} {j b : Nat} :
    V.locateIn K c t w al n ≠ some (.heap j b) := by
  intro h
  by_cases hw : w = .generic
  · subst hw
    rw [Vars.locateIn_generic] at h
    split_ifs at h <;> exact locate_no_heap h
  unfold Vars.locateIn at h
  split at h
  · exact hw rfl
  all_goals first
    | exact locate_no_heap h
    | (split_ifs at h; exact locate_no_heap h)
    | (split_ifs at h; cases h)

/-- An allocation's byte is named by its number, through the global or the generic window. -/
theorem KLaunch.locate_heap {ℓ : KLaunch} {d : KDecoded} {c t al n : Nat} {w : Win} {j b : Nat}
    (h : ℓ.locate d c t w al n = some (.heap j b)) : j < ℓ.allocs.length ∧ w ≠ .sp .shared := by
  unfold KLaunch.locate at h
  dsimp only at h
  have found (h : (match (d.vars ℓ.dyn).locateIn ℓ.clusters c t w al n with | some l => some l | none => ℓ.allocLoc al n) =
      some (.heap j b)) : j < ℓ.allocs.length := by
    split at h
    · rename_i l hl
      cases h
      exact (locateIn_no_heap hl).elim
    · unfold KLaunch.allocLoc at h
      split at h
      · obtain ⟨⟨A, k⟩, hk, h⟩ := List.exists_of_findSome?_eq_some h
        dsimp only at h
        split at h
        · cases h
          exact (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hk)).1
        · cases h
      · cases h
  split at h
  · exact ⟨found h, by simp⟩
  · exact ⟨found h, by simp⟩
  · exact (locateIn_no_heap h).elim

/-! ## The program of several launches -/

namespace Front.Launches

variable (S : Launches)

abbrev Thread := (k : Fin S.launches.length) × (Fin S.launches[k].ℓ.nctas × Fin S.launches[k].ℓ.nthreads)

/-- A launch's program with the multimem addresses that its host has made. -/
def own (g : Launched) : Prog (Fin g.ℓ.nctas × Fin g.ℓ.nthreads) Nat Nat Loc Reg :=
  { g.ℓ.prog g.d with
    env := fun t => { g.ℓ.env g.d t.1 t.2 with
      multi := g.multi.zipIdx.map fun ((b, n), j) al a => if a % al = 0 ∧ b ≤ a ∧ a < b + n then some (.heap (g.ℓ.allocs.length + j) (a - b)) else none } }

theorem own_plain {g : Launched} (h : g.multi = []) : own g = g.ℓ.prog g.d := by unfold own; rw [h]; rfl

/-- A multimem address names, in each memory, the bytes of a range that lies past the allocations. -/
theorem own_multi {g : Launched} {t} {f} (hf : f ∈ ((own g).env t).multi) :
    ∃ j b, g.ℓ.allocs.length ≤ j ∧ ∀ al n l, f al n = some l → l = .heap j (n - b) ∧ b ≤ n := by
  obtain ⟨⟨⟨b, n⟩, j⟩, -, rfl⟩ := List.mem_map.1 hf
  refine ⟨_, b, Nat.le_add_right _ j, fun al a l h => ?_⟩
  dsimp only at h
  split at h
  · rename_i c; cases h; exact ⟨rfl, c.2.1⟩
  · cases h

/-- What is asked of each launch: that it is fit by itself; that its threads end by an `exit`; and that it names each memory
through one allocation. -/
structure Alone (g : Launched) : Prop where
  fit : Exist.Basis (own g)
  ends : ∀ t, ((own g).env t).Ends
  memory : ∀ i j, i < g.ℓ.allocs.length → j < g.ℓ.allocs.length → g.memory i = g.memory j → i = j

variable {S} (k : Fin S.launches.length)

/-- The byte a location of launch `k` is. -/
def byte (l : Loc) : Option Nat × Loc := S.host.byte (some k.val, l)

theorem byte_alloc (j b : Nat) : byte k (.heap j b) = (none, .heap (S.launches[k].memory j) b) := by
  simp [byte, HostProgram.byte, host]

theorem byte_word {l : Loc} (h : ∀ j b, l ≠ .heap j b) : byte k l = (some k.val, l) := by
  cases l <;> first | rfl | exact (h _ _ rfl).elim

theorem byte_inj {k' : Fin S.launches.length} {l l' : Loc} (h : ∀ j b, l ≠ .heap j b) (eq : byte k l = byte k' l') :
    k = k' ∧ l = l' := by
  rw [byte_word k h] at eq
  by_cases hl : ∃ j b, l' = .heap j b
  · obtain ⟨j, b, rfl⟩ := hl
    rw [byte_alloc] at eq
    cases eq
  · rw [byte_word k' fun j b e => hl ⟨j, b, e⟩] at eq
    simp only [Prod.mk.injEq, Option.some.injEq] at eq
    exact ⟨Fin.ext eq.1, eq.2⟩

theorem space_byte (l : Loc) : S.prog.flat.space (byte k l) = (own S.launches[k]).space l := by
  cases l <;> simp [byte, HostProgram.byte, host, Prog.flat, prog, own, KLaunch.prog, Vars.spaceOf]

theorem init_word {l : Loc} (h : ∀ j b, l ≠ .heap j b) : S.prog.flat.init (byte k l) =
    (own S.launches[k]).init l := by
  rw [byte_word k h]
  simp [Prog.flat, prog, own, KLaunch.prog]

/-- A thread as its launch gives it, held at its start where the launch has prerequisites. -/
def late (g : Launched) (e : Env Reg Loc) : Env Reg Loc := if g.prereqs.isEmpty && g.inFlight.isEmpty then e else startAfter e

theorem pair_of {g : Launched} {u} {p : Pair Loc} (h : ((own g).env u).pair = some p) : p = pairOf g.ℓ.clusters u.1 := by
  change (if g.d.paired then some (pairOf g.ℓ.clusters u.1.val) else none) = some p at h
  split at h <;> cases h
  rfl

theorem peer_heap {K : Clusters} {c j b : Nat} : (pairOf K c).peer (.heap j b) = none := rfl

/-- Its pair, the launch's own. -/
theorem pair_own (t : Thread S) : Pair.Renames (fun l => (some t.1.val, l))
    ((own S.launches[t.1]).env t.2).pair (S.prog.env t).pair := by
  obtain ⟨k, c, i⟩ := t
  have eq : (S.prog.env ⟨k, c, i⟩).pair = ((own S.launches[k]).env (c, i)).pair.map fun p =>
      ⟨fun (o, l) => if o = some k.val then (p.peer l).map fun l => (some k.val, l) else none, (some k.val, p.hand)⟩ := by
    simp only [prog]
    split <;> rfl
  rw [eq]
  cases ((own S.launches[k]).env (c, i)).pair with
  | none => trivial
  | some p => exact ⟨rfl, fun l => by simp⟩

theorem env_own (t : Thread S) : S.prog.env t =
    (late S.launches[t.1] ((own S.launches[t.1]).env t.2)).map (fun l => (some t.1.val, l)) (S.prog.env t).pair := by
  obtain ⟨k, c, i⟩ := t
  have eq : ∀ b n j al a, (if a % al = 0 ∧ b ≤ a ∧ a < b + n then some (some k.val, Loc.heap (S.launches[k].ℓ.allocs.length + j) (a - b)) else none) =
      (if a % al = 0 ∧ b ≤ a ∧ a < b + n then some (Loc.heap (S.launches[k].ℓ.allocs.length + j) (a - b)) else none).map fun l => (some k.val, l) := by
    intros; split <;> rfl
  simp only [prog, late, eq]
  split <;> simp only [startAfter, own, Env.map, List.map_map] <;> rfl

theorem peers_flat : S.prog.PeersFlat := by
  rintro t p hp ⟨o, l⟩
  have ren := pair_own t
  cases hq : ((own S.launches[t.1]).env t.2).pair with
  | none => rw [hq, hp] at ren; exact ren.elim
  | some q =>
    obtain rfl := pair_of hq
    by_cases hl : ∃ j b, l = .heap j b
    · obtain ⟨j, b, rfl⟩ := hl
      obtain ⟨k, c, i⟩ := t
      have eq : p.peer = fun (o, l) => if o = some k.val then ((pairOf S.launches[k].ℓ.clusters c).peer l).map fun l => (some k.val, l) else none := by
        simp only [prog] at hp
        split at hp <;>
        · simp only [startAfter, Env.map, Option.map_eq_some_iff] at hp
          obtain ⟨q', hq', rfl⟩ := hp
          have : some q' = some (pairOf S.launches[k].ℓ.clusters c) := hq'.symm.trans hq
          cases this
          rfl
      have none' (o' j' b') : p.peer (o', .heap j' b') = none := by rw [eq]; dsimp only; split <;> rfl
      rw [none']
      simp only [HostProgram.byte, host, Option.elim]
      split <;> rw [none']
    · have : S.host.byte (o, l) = (o, l) := by
        cases l <;> first | rfl | exact (hl ⟨_, _, rfl⟩).elim
      rw [this]

/-- **A thread's bytes are its launch's**, renamed. -/
theorem flat_env (t : Thread S) : S.prog.flat.env t =
    (late S.launches[t.1] ((own S.launches[t.1]).env t.2)).map (byte t.1) (S.prog.flat.env t).pair ∧
    Pair.Renames (byte t.1) ((own S.launches[t.1]).env t.2).pair (S.prog.flat.env t).pair := by
  constructor
  · change (S.prog.env t).map _ _ = _
    conv_lhs => rw [env_own t]
    rw [Env.map_map]
    rfl
  · have h1 := pair_own t
    have h2 := (peers_flat (S := S)).renames t
    revert h1 h2
    change _ → Pair.Renames _ _ (S.prog.flat.env t).pair → _
    cases ((own S.launches[t.1]).env t.2).pair <;> cases (S.prog.env t).pair <;>
      cases (S.prog.flat.env t).pair <;> intro h1 h2 <;> first | trivial | exact h1.elim | exact h2.elim | skip
    refine ⟨h2.1.trans (congrArg _ h1.1), fun l => ?_⟩
    rw [byte, h2.2, h1.2, Option.map_map]
    rfl

theorem flat_multi {k : Fin S.launches.length} {u} : (S.prog.flat.env ⟨k, u⟩).multi =
    ((own S.launches[k]).env u).multi.map fun f al n => (f al n).map (byte k) := by
  rw [(flat_env ⟨k, u⟩).1]; unfold late; split <;> rfl

/-! ## A held thread's steps -/

section Late

variable {g : Launched} {e : Env Reg Loc} {s z : TState Reg} {r : StepOut Loc} {rs : List (StepOut Loc)}

theorem late_mem {x} (h : x ∈ (late g e).code) : x ∈ e.code ∨ x = (none, .asyncWait .start) ∨ x = (none, .bra e.entry) := by
  unfold late at h
  split at h
  · exact .inl h
  · simpa [startAfter] using h

/-- A step of a held thread from past its launch's code: at its start, or on the way to its entry. -/
theorem late_start (line : e.code[s.pc]? = none) (h : Valid (startAfter e) s r z) : r.unit = [] ∧
    (∀ a, Ev.acc a ∉ r.own.flatten) ∧ (z.pc = e.code.length + 1 ∨ z.pc = e.entry) := by
  unfold Valid at h
  have ge := List.getElem?_eq_none_iff.mp line
  rw [show (startAfter e).code[s.pc]? = [((none, .asyncWait .start) : Guard Reg × Instr Reg),
    (none, .bra e.entry)][s.pc - e.code.length]? from List.getElem?_append_right ge] at h
  obtain hn | hn | hn : s.pc - e.code.length = 0 ∨ s.pc - e.code.length = 1 ∨ 2 ≤ s.pc - e.code.length := by omega
  · rw [hn] at h
    obtain ⟨_, _, h⟩ := h
    cases h
    exact ⟨rfl, by simp, .inl (by change s.pc + 1 = _; omega)⟩
  · rw [hn] at h
    obtain ⟨_, _, h⟩ := h
    cases h
    exact ⟨rfl, by simp, .inr rfl⟩
  · rw [List.getElem?_eq_none (by simpa using hn)] at h
    exact h.elim

/-- A step is one of the launch's own, or accesses nothing. -/
theorem late_step (ends : e.Ends) (h : Valid (late g e) s r z) : (∃ z', Valid e s r z') ∨ r.unit = [] ∧ ∀ a, Ev.acc a ∉ r.own.flatten := by
  unfold late at h
  split at h
  · exact .inl ⟨z, h⟩
  cases line : e.code[s.pc]? with
  | some x => exact .inl ((held_step ends line h).elim (fun h => ⟨_, h.1⟩) fun h => ⟨_, h.1⟩)
  | none => exact .inr ⟨(late_start line h).1, (late_start line h).2.1⟩

/-- At a line of the launch's code that is neither its start nor what follows it, the thread is on a run of its own. -/
theorem late_run (ends : e.Ends) (h : Run (late g e) (late g e).start rs s) {x} (line : (late g e).code[s.pc]? = some x)
    (h1 : x ≠ (none, .asyncWait .start)) (h2 : x ≠ (none, .bra e.entry)) :
    ∃ rs', Run e e.start rs' s ∧ e.code[s.pc]? = some x := by
  unfold late at h line
  split at h <;> rename_i hg
  · rw [ite_eq_left hg] at line
    exact ⟨rs, h, line⟩
  rw [ite_eq_right hg] at line
  have l0 : (startAfter e).code[e.code.length]? = some (none, .asyncWait .start) := by simp [startAfter]
  have l1 : (startAfter e).code[e.code.length + 1]? = some (none, .bra e.entry) := by simp [startAfter]
  rcases held_run ends h with rfl | rfl | ⟨rs', hr, lt⟩ | ex
  · exact (h1 (Option.some.inj (line.symm.trans l0))).elim
  · exact (h2 (Option.some.inj (line.symm.trans l1))).elim
  · rw [show (startAfter e).code[s.pc]? = e.code[s.pc]? from List.getElem?_append_left lt] at line
    exact ⟨rs', hr, line⟩
  · exact (Option.some_ne_none _ (line.symm.trans ex)).elim

theorem late_ends (ends : e.Ends) : (late g e).Ends := by
  unfold late
  split
  · exact ends
  have long : (startAfter e).code.length = e.code.length + 2 := by simp [startAfter]
  refine ⟨by rw [long]; exact Nat.lt_add_of_pos_right (by decide), fun s r z h => ?_⟩
  rw [long]
  cases line : e.code[s.pc]? with
  | none =>
    have := ends.start
    rcases (late_start line h).2.2 with h | h <;> exact .inl (by omega)
  | some x =>
    rcases held_step ends line h with ⟨_, lt⟩ | ⟨hv, _⟩
    · exact .inl (by omega)
    · refine .inr (((ends.next _ _ _ hv).resolve_left (lt_irrefl _)).imp_right fun ⟨hf, g, i, l, hh⟩ => ⟨hf, g, i, ?_, hh⟩)
      rw [← l]
      exact List.getElem?_append_left (List.getElem?_eq_some_iff.mp l).1

end Late

/-! ## Fit -/

variable {k}

theorem mem_own {f : Loc → Option Nat × Loc} {r : StepOut Loc} {x} (h : x ∈ (r.map f).own.flatten) :
    ∃ y ∈ r.own.flatten, y.map f = x := by
  simpa [StepOut.map, ← List.map_flatten] using h

theorem mem_unit {f : Loc → Option Nat × Loc} {r : StepOut Loc} {x} (h : x ∈ (r.map f).unit.flatten) :
    ∃ y ∈ r.unit.flatten, y.map f = x := by
  simpa [StepOut.map, ← List.map_flatten] using h

theorem mem_acc {f : Loc → Option Nat × Loc} {r : StepOut Loc} {a} (h : Ev.acc a ∈ (r.map f).own.flatten) :
    ∃ b, Ev.acc b ∈ r.own.flatten ∧ b.map f = a := by
  obtain ⟨y, hy, eq⟩ := mem_own h
  cases y <;> cases eq
  exact ⟨_, hy, rfl⟩

/-- No two bytes of a launch's record are one byte. -/
theorem fp_nodup (one : Alone S.launches[k]) {u : Fin S.launches[k].ℓ.nctas × Fin S.launches[k].ℓ.nthreads} {s z : TState Reg} {r : StepOut Loc}
    (h : Valid ((own S.launches[k]).env u) s r z) {fp : List Loc}
    (hf : (∃ a, Ev.acc a ∈ r.own.flatten ∧ a.fp = fp) ∨ ∃ a ∈ r.unit.flatten, a.fp = fp) (nd : fp.Nodup) :
    (fp.map (byte k)).Nodup := by
  rcases Valid.lone h with h | ⟨_, _, _, _, _, _, _, -, h⟩
  swap
  · -- a `multimem` access is of one memory
    obtain ⟨nil, rows⟩ := multimem_rows h
    obtain ⟨a, ha, rfl⟩ := hf.resolve_right fun ⟨a, ha, _⟩ => by simp [nil] at ha
    obtain ⟨f, hf, _, row⟩ := rows a ha
    obtain ⟨j, b, -, names⟩ := own_multi hf
    have at_ {l} (hl : l ∈ a.fp) : ∃ o, l = .heap j o := let ⟨_, _, he⟩ := mapM_mem row l hl; ⟨_, (names _ _ _ he).1⟩
    refine List.Nodup.map_on (fun l hl l' hl' eq => ?_) nd
    obtain ⟨_, rfl⟩ := at_ hl
    obtain ⟨_, rfl⟩ := at_ hl'
    rw [byte_alloc, byte_alloc] at eq
    cases eq; rfl
  let ok (l : Loc) : Prop := ∀ j b, l = .heap j b → j < S.launches[k].ℓ.allocs.length
  have word {l : Loc} (h : ∀ j b, l ≠ .heap j b) : ok l := fun j b e => (h j b e).elim
  obtain ⟨r', rfl⟩ := Rename.within ok (fun w al n l hl j b e => (KLaunch.locate_heap (e ▸ hl)).1)
    (fun b => word (by rintro _ _ ⟨⟩)) (fun b => word (by rintro _ _ ⟨⟩)) (fun _ _ => word (by rintro _ _ ⟨⟩))
    (fun l hl => by obtain ⟨_, _, rfl⟩ := KLaunch.env_alloc hl; exact word (by rintro _ _ ⟨⟩)) (fun l hl => by cases hl; exact word (by rintro _ _ ⟨⟩))
    (fun p hp => by
      obtain rfl := pair_of hp
      refine ⟨word (by rintro _ _ ⟨⟩), fun l l' hl => ?_⟩
      cases l <;> simp only [pairOf, Option.map_eq_some_iff, reduceCtorEq] at hl <;>
        (obtain ⟨_, _, rfl⟩ := hl; exact word (by rintro _ _ ⟨⟩))) (fun _ h => absurd h List.not_mem_nil) h
  have : ∃ fp' : List {l // ok l}, fp = fp'.map Subtype.val := by
    rcases hf with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · have : ∃ b, Ev.acc b ∈ r'.own.flatten ∧ b.map Subtype.val = a := by
        have : ∃ y ∈ r'.own.flatten, y.map Subtype.val = Ev.acc a := by simpa [StepOut.map, ← List.map_flatten] using ha
        obtain ⟨y, hy, eq⟩ := this
        cases y <;> cases eq
        exact ⟨_, hy, rfl⟩
      obtain ⟨b, _, rfl⟩ := this
      exact ⟨b.fp, rfl⟩
    · have : ∃ b ∈ r'.unit.flatten, b.map Subtype.val = a := by simpa [StepOut.map, ← List.map_flatten] using ha
      obtain ⟨b, _, rfl⟩ := this
      exact ⟨b.fp, rfl⟩
  obtain ⟨fp, rfl⟩ := this
  rw [List.map_map]
  refine (List.Nodup.of_map _ nd).map ?_
  rintro ⟨l, hl⟩ ⟨l', hl'⟩ eq
  refine Subtype.ext ?_
  change byte k l = byte k l' at eq
  by_cases h : ∃ j b, l = .heap j b
  · obtain ⟨j, b, rfl⟩ := h
    by_cases h' : ∃ j b, l' = .heap j b
    · obtain ⟨j', b', rfl⟩ := h'
      rw [byte_alloc, byte_alloc] at eq
      simp only [Prod.mk.injEq, Loc.heap.injEq, true_and] at eq
      exact congrArg₂ Loc.heap (one.memory j j' (hl _ _ rfl) (hl' _ _ rfl) eq.1) eq.2
    · exact (byte_inj k (fun j b e => h' ⟨j, b, e⟩) eq.symm).2.symm
  · exact (byte_inj k (fun j b e => h ⟨j, b, e⟩) eq).2

section Fit

open Exist

theorem cta_eq {t u : Thread S} (h : S.prog.flat.cta t = S.prog.flat.cta u) : t.1 = u.1 := by
  obtain ⟨k, c, i⟩ := t
  obtain ⟨k', c', i'⟩ := u
  exact Fin.ext (Prod.mk.inj h).1

theorem warp_iff {k : Fin S.launches.length} {u v} :
    Warp S.prog.flat ⟨k, u⟩ ⟨k, v⟩ ↔ Warp (own S.launches[k]) u v := by
  have tid (w) : (S.prog.flat.env ⟨k, w⟩).tid = ((own S.launches[k]).env w).tid := by
    rw [(flat_env ⟨k, w⟩).1]; unfold late; split <;> rfl
  unfold Warp
  rw [tid, tid]
  exact and_congr_left' ⟨fun h => (Prod.mk.inj h).2, fun h => Prod.ext rfl h⟩

theorem uniform_byte {k : Fin S.launches.length} {fp : List Loc}
    (h : Uniform (own S.launches[k]) fp) : Uniform S.prog.flat (fp.map (byte k)) := by
  obtain ⟨n, h⟩ := h
  refine ⟨n, fun l hl => ?_⟩
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
  exact (congrArg Space.bits (space_byte k l')).trans (h l' hl')

/-- A thread's fields, its launch's renamed. -/
theorem fields (t : Thread S) : let e := (own S.launches[t.1]).env t.2
    let f := S.prog.flat.env t
    (∀ μ n, f.meet μ n = byte t.1 (e.meet μ n)) ∧ (∀ b, f.bar b = byte t.1 (e.bar b)) ∧ (∀ n, f.round n = byte t.1 (e.round n)) ∧
    f.alloc = e.alloc.map (byte t.1) ∧ f.tid = e.tid ∧ f.ctaSize = e.ctaSize ∧ f.cluSize = e.cluSize ∧ f.wgLanes = e.wgLanes ∧
    f.matrixOk = e.matrixOk ∧ (∀ w al n, f.locate w al n = (e.locate w al n).map (byte t.1)) ∧
    (∀ w al k n, f.bytes w al k n = (e.bytes w al k n).map (List.map (byte t.1))) ∧
    (∀ a m c, f.span a m c = (e.span a m c).map (List.map (byte t.1))) ∧ ∀ s, TState.val f s = TState.val e s := by
  dsimp only
  rw [(flat_env t).1]
  generalize (own S.launches[t.1]).env t.2 = e
  generalize (S.prog.flat.env t).pair = pr
  have h (g : Launched) : (late g e).locate = e.locate ∧ (late g e).tid = e.tid ∧ (late g e).window = e.window := by
    unfold late; split <;> exact ⟨rfl, rfl, rfl⟩
  obtain ⟨h1, -, h3⟩ := h S.launches[t.1]
  refine ⟨fun _ _ => ?_, fun _ => ?_, fun _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ => ?_, fun s => ?_⟩
  case refine_9 => funext n i; rw [Rename.matrixOk]; unfold Env.matrixOk Env.bytes; rw [h1]
  case refine_10 => rw [Rename.locate, h1]
  case refine_11 => rw [Rename.bytes]; unfold Env.bytes; rw [h1]
  case refine_12 => rw [Rename.span]; unfold Env.span; rw [h1]
  case refine_13 => rw [Rename.val]; funext x; unfold TState.val; rw [h3]
  all_goals (unfold late; split <;> rfl)

private theorem pairs_of {k : Fin S.launches.length} {u} {p} (h : (S.prog.flat.env ⟨k, u⟩).pair = some p) :
    ∃ q, ((own S.launches[k]).env u).pair = some q ∧ p.hand = byte k q.hand ∧
      ∀ l, p.peer (byte k l) = (q.peer l).map (byte k) := by
  have ren := (flat_env ⟨k, u⟩).2
  rw [h] at ren
  dsimp only at ren
  cases hq : ((own S.launches[k]).env u).pair with
  | none => rw [hq] at ren; exact ren.elim
  | some q => rw [hq] at ren; exact ⟨q, rfl, ren⟩

private theorem round_of {k : Fin S.launches.length} {l : Loc} (hl : ∀ j b, l ≠ .heap j b) (h : Round S.prog.flat (byte k l)) :
    Round (own S.launches[k]) l := by
  obtain ⟨⟨k', u⟩, n, h⟩ := h
  rw [(fields ⟨k', u⟩).2.2.1 n] at h
  obtain ⟨rfl, rfl⟩ := byte_inj k hl h.symm
  exact ⟨u, n, rfl⟩

private theorem allocator_of {l : Option Nat × Loc} (h : Allocator S.prog.flat l) : ∃ (k : Fin S.launches.length) (l' : Loc), l = byte k l' ∧
    Allocator (own S.launches[k]) l' ∧ ∀ j b, l' ≠ .heap j b := by
  obtain ⟨⟨k, u⟩, h⟩ := h
  rw [(fields ⟨k, u⟩).2.2.2.1] at h
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨k, l, rfl, ⟨u, hl⟩, ?_⟩
  obtain ⟨_, _, rfl⟩ := KLaunch.env_alloc (t := u.2) hl
  rintro _ _ ⟨⟩

private theorem late_ren (t : Thread S) :
    Pair.Renames (byte t.1) (late S.launches[t.1] ((own S.launches[t.1]).env t.2)).pair (S.prog.flat.env t).pair := by
  have h := (flat_env t).2
  unfold late
  split <;> exact h

private theorem step_own {k : Fin S.launches.length} {u} (ends : ((own S.launches[k]).env u).Ends) {s z : TState Reg} {r} (h : Valid (S.prog.flat.env ⟨k, u⟩) s r z) :
    ∃ r', r = r'.map (byte k) ∧ ((∃ z', Valid ((own S.launches[k]).env u) s r' z') ∨
      r'.unit = [] ∧ ∀ a, Ev.acc a ∉ r'.own.flatten) := by
  have ren := late_ren ⟨k, u⟩
  rw [(flat_env ⟨k, u⟩).1] at h
  obtain ⟨r', h', rfl⟩ := (Rename.valid ren).mp h
  exact ⟨r', rfl, late_step ends h'⟩

private theorem code_same (one : ∀ k : Fin S.launches.length, Alone S.launches[k]) {k : Fin S.launches.length} {u v}
    (h : Warp (own S.launches[k]) u v) :
    (S.prog.flat.env ⟨k, u⟩).code = (S.prog.flat.env ⟨k, v⟩).code := by
  have h1 := ((one k).fit.shared u v h).1
  rw [(flat_env ⟨k, u⟩).1, (flat_env ⟨k, v⟩).1]
  change (late _ _).code = (late _ _).code
  unfold late
  split
  · exact h1
  · exact congrArg (· ++ _) h1

private theorem unmapped {k : Fin S.launches.length} {r : StepOut Loc} (h : NamesPlaced (r.map (byte k))) : NamesPlaced r := fun u hu x hx =>
  h (u.map (Access.map (byte k))) (List.mem_map_of_mem hu) (x.map (byte k)) (List.mem_map_of_mem hx)

/-- **The program's bytes are fit**, where each launch is alone. -/
theorem fit (one : ∀ k : Fin S.launches.length, Alone S.launches[k]) : Exist.Basis S.prog.flat where
  multi := by
    rintro ⟨k, u⟩ _ hf al n _ hn
    rw [flat_multi] at hf
    obtain ⟨f, mem, rfl⟩ := List.mem_map.1 hf
    obtain ⟨l, h, rfl⟩ := Option.map_eq_some_iff.1 hn
    exact (space_byte k l).trans ((one k).fit.multi u f mem al n l h)
  reduces := by
    rintro ⟨k, u⟩ no g w m a sem o d h
    rw [(flat_env ⟨k, u⟩).1] at h
    rcases late_mem h with h | h | h
    · exact (one k).fit.reduces u (fun e => no (by rw [flat_multi, e]; rfl)) g w m a sem o d h
    · cases h
    · cases h
  launch := by
    rintro ⟨k, u⟩
    obtain ⟨h1, h2, h4⟩ := (one k).fit.launch u
    let emb : (Fin S.launches[k].ℓ.nctas × Fin S.launches[k].ℓ.nthreads) ↪ Thread S :=
      ⟨fun v => ⟨k, v⟩, fun _ _ h => by cases h; rfl⟩
    have ctas : (Finset.univ.filter fun t : Thread S => S.prog.flat.cta t = S.prog.flat.cta ⟨k, u⟩) =
        (Finset.univ.filter fun v => (own S.launches[k]).cta v = (own S.launches[k]).cta u).map emb := by
      ext ⟨k', v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro h
        obtain rfl := cta_eq h
        exact ⟨v, (Prod.mk.inj h).2, rfl⟩
      · rintro ⟨w, h, eq⟩
        cases eq
        exact Prod.ext rfl h
    have clus : (Finset.univ.filter fun t : Thread S => S.prog.flat.clu (S.prog.flat.cta t) = S.prog.flat.clu (S.prog.flat.cta ⟨k, u⟩)) =
        (Finset.univ.filter fun v => (own S.launches[k]).clu ((own S.launches[k]).cta v) =
          (own S.launches[k]).clu ((own S.launches[k]).cta u)).map emb := by
      have clu (k' : Fin S.launches.length) (v) : S.prog.flat.clu (S.prog.flat.cta ⟨k', v⟩) =
          (k'.val, (own S.launches[k']).clu ((own S.launches[k']).cta v)) := by
        simp [Prog.flat, prog, own, KLaunch.prog]
      ext ⟨k', v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, clu]
      constructor
      · intro h
        obtain rfl := Fin.ext (Prod.mk.inj h).1
        exact ⟨v, (Prod.mk.inj h).2, rfl⟩
      · rintro ⟨w, h, eq⟩
        cases eq
        exact Prod.ext rfl h
    refine ⟨?_, ?_, ?_⟩
    · rw [(fields _).2.2.2.2.2.1, h1, ctas, Finset.map_eq_image, Finset.image_image]
      congr 2
      exact Finset.image_congr fun v _ => (congrArg (· / 32) (fields (S := S) ⟨k, v⟩).2.2.2.2.1).symm
    · rw [(fields _).2.2.2.2.2.2.1, h2, clus, Finset.card_map]
    · intro q
      rw [(fields _).2.2.2.2.2.2.2.1, h4 q]
      constructor
      · rintro ⟨v, c, a, b⟩
        refine ⟨⟨k, v⟩, Prod.ext rfl c, ?_, ?_⟩
        · rw [(fields _).2.2.2.2.1, (fields _).2.2.2.2.1]; exact a
        · rw [(fields _).2.2.2.2.1]; exact b
      · rintro ⟨⟨k', v⟩, c, a, b⟩
        obtain rfl := cta_eq c
        rw [(fields _).2.2.2.2.1, (fields _).2.2.2.2.1] at a
        rw [(fields _).2.2.2.2.1] at b
        exact ⟨v, (Prod.mk.inj c).2, a, b⟩
  fails := by
    by_cases h : 0 < S.launches.length
    · refine .inl ⟨0, ?_⟩
      change S.prog.answer 0 = _
      simp only [prog]
      rw [show bits 0 65 63 = 0 from rfl]
      simp [List.getElem?_eq_getElem h, clcAnswer]
    · exact .inr fun t => (h (Nat.zero_lt_of_lt t.1.isLt)).elim
  places := by
    rintro ⟨k, u⟩ ⟨k', v⟩ h tid
    obtain rfl := cta_eq h
    rw [(fields _).2.2.2.2.1, (fields _).2.2.2.2.1] at tid
    exact congrArg (Sigma.mk k) ((one k).fit.places u v (Prod.mk.inj h).2 tid)
  meets := by
    rintro ⟨k, u⟩ ⟨k', v⟩ μ ν n m
    rw [(fields _).1, (fields _).1]
    constructor
    · intro h
      obtain ⟨rfl, h⟩ := byte_inj k (by rintro _ _ ⟨⟩) h
      exact (((one k).fit.meets u v μ ν n m).mp h).imp_right (·.imp_right warp_iff.mpr)
    · rintro ⟨rfl, rfl, h⟩
      obtain rfl := cta_eq h.1
      exact congrArg _ (((one k).fit.meets u v μ μ n n).mpr ⟨rfl, rfl, warp_iff.mp h⟩)
  fresh := by
    rintro ⟨k, u⟩ μ n
    rw [(fields _).1]
    exact (init_word k (by rintro _ _ ⟨⟩)).trans ((one k).fit.fresh u μ n)
  shared := by
    rintro ⟨k, u⟩ ⟨k', v⟩ h
    obtain rfl := cta_eq h.1
    obtain ⟨_, h2, h3, h4⟩ := (one k).fit.shared u v (warp_iff.mp h)
    refine ⟨code_same one (warp_iff.mp h), ?_, ?_, ?_⟩
    · rw [(fields _).2.2.2.2.2.2.2.2.1, (fields _).2.2.2.2.2.2.2.2.1]; exact h2
    · funext n; rw [(fields _).2.2.1, (fields _).2.2.1]; exact congrArg (byte k <| · n) h3
    · funext n; rw [(fields _).2.1, (fields _).2.1]; exact congrArg (byte k <| · n) h4
  barriers := by
    rintro ⟨k, u⟩ b
    rw [(fields _).2.1]
    refine ⟨(init_word k (by rintro _ _ ⟨⟩)).trans ((one k).fit.barriers u b).1, ?_⟩
    rintro ⟨k', v⟩ j h
    rw [(fields _).2.1] at h
    obtain ⟨rfl, h⟩ := byte_inj k (by rintro _ _ ⟨⟩) h
    rw [(fields _).2.2.2.2.2.1, (fields _).2.2.2.2.2.1]
    exact ((one k).fit.barriers u b).2 v j h
  counts := by
    rintro ⟨k, u⟩ ⟨k', v⟩ j g b x f h line s z rs us meets rfl pcs hr hr' on_ on' a a' ha ha'
    obtain rfl := cta_eq h.1
    have mine (w) {rs s} (line : (S.prog.flat.env ⟨k, w⟩).code[s.pc]? = some (g, .bar b x f))
        (h : Run (S.prog.flat.env ⟨k, w⟩) (S.prog.flat.env ⟨k, w⟩).start rs s) :
        ∃ rs', Run ((own S.launches[k]).env w) ((own S.launches[k]).env w).start rs' s ∧
          ((own S.launches[k]).env w).code[s.pc]? = some (g, .bar b x f) := by
      have ren := late_ren ⟨k, w⟩
      rw [(flat_env ⟨k, w⟩).1] at line h
      obtain ⟨rs', h, _⟩ := (Rename.run ren).mp h
      exact late_run ((one k).ends w) h line (by simp) (by simp)
    obtain ⟨rs, hr, line'⟩ := mine u line hr
    obtain ⟨us, hr', _⟩ := mine v (by rw [← code_same one (warp_iff.mp h), ← pcs]; exact line) hr'
    have val (w s) := (fields (S := S) ⟨k, w⟩).2.2.2.2.2.2.2.2.2.2.2.2 s
    rw [val] at ha ha'
    have eval (w) (s : TState Reg) : g.eval (S.prog.flat.env ⟨k, w⟩) s = g.eval ((own S.launches[k]).env w) s := by
      cases g with
      | none => rfl
      | some p => simp only [Guard.eval, val]
    rw [eval] at on_ on'
    exact (one k).fit.counts u v s.pc g b x f (warp_iff.mp h) line' s z rs us meets rfl pcs hr hr' on_ on' a a' ha ha'
  words := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨k, u⟩ μ n
      rw [(fields _).1]
      exact ⟨(space_byte k _).trans ((one k).fit.words.1 u μ n).1, fun h => ((one k).fit.words.1 u μ n).2 (round_of (by rintro _ _ ⟨⟩) h)⟩
    · rintro ⟨k, u⟩ n
      rw [(fields _).2.1]
      exact ⟨(space_byte k _).trans ((one k).fit.words.2.1 u n).1, fun h => ((one k).fit.words.2.1 u n).2 (round_of (by rintro _ _ ⟨⟩) h)⟩
    · rintro l (h | ⟨⟨k, u⟩, n, rfl⟩)
      · obtain ⟨k, l, rfl, h, _⟩ := allocator_of h
        exact (space_byte k l).trans ((one k).fit.words.2.2 l (.inl h))
      · rw [(fields _).2.2.1]
        exact (space_byte k _).trans ((one k).fit.words.2.2 _ (.inr ⟨u, n, rfl⟩))
  locate := by
    rintro ⟨k, u⟩ w n l h
    rw [(fields _).2.2.2.2.2.2.2.2.2.1] at h
    obtain ⟨l', h', rfl⟩ := Option.map_eq_some_iff.mp h
    have := (one k).fit.locate u w n l' h'
    exact ⟨fun e => this.1 ((space_byte k l').symm.trans e), fun e => (space_byte k l').trans (this.2 e)⟩
  widths := by
    rintro ⟨k, u⟩ s r z h
    obtain ⟨r, rfl, ⟨z', h⟩ | ⟨h1, h2⟩⟩ := step_own ((one k).ends u) h
    · obtain ⟨w1, w2⟩ := (one k).fit.widths u s r z' h
      refine ⟨fun a ha hr => ?_, fun nm a ha hr => ?_⟩
      · obtain ⟨b, hb, rfl⟩ := mem_acc ha
        exact uniform_byte (w1 b hb hr)
      · obtain ⟨b, hb, rfl⟩ := mem_unit ha
        exact uniform_byte (w2 (unmapped nm) b hb hr)
    · refine ⟨fun a ha _ => ?_, fun _ a ha _ => ?_⟩
      · obtain ⟨b, hb, _⟩ := mem_acc ha
        exact (h2 b hb).elim
      · obtain ⟨b, hb, _⟩ := mem_unit ha
        rw [h1] at hb
        cases hb
  nodup := by
    rintro ⟨k, u⟩ s r z h
    obtain ⟨r, rfl, ⟨z', h⟩ | ⟨h1, h2⟩⟩ := step_own ((one k).ends u) h
    · obtain ⟨w1, w2⟩ := (one k).fit.nodup u s r z' h
      refine ⟨fun a ha hr => ?_, fun nm a ha hr => ?_⟩
      · obtain ⟨b, hb, rfl⟩ := mem_acc ha
        exact fp_nodup (one k) h (.inl ⟨b, hb, rfl⟩) (w1 b hb hr)
      · obtain ⟨b, hb, rfl⟩ := mem_unit ha
        exact fp_nodup (one k) h (.inr ⟨b, hb, rfl⟩) (w2 (unmapped nm) b hb hr)
    · refine ⟨fun a ha _ => ?_, fun _ a ha _ => ?_⟩
      · obtain ⟨b, hb, _⟩ := mem_acc ha
        exact (h2 b hb).elim
      · obtain ⟨b, hb, _⟩ := mem_unit ha
        rw [h1] at hb
        cases hb
  polls := by
    rintro ⟨k, u⟩ g i h
    have line : (g, i) ∈ (late S.launches[k] ((own S.launches[k]).env u)).code := by
      rw [(flat_env ⟨k, u⟩).1] at h; exact h
    have bytes {w n} (h : PollBytes (own S.launches[k]).space ((own S.launches[k]).env u) w n) :
        PollBytes S.prog.flat.space (S.prog.flat.env ⟨k, u⟩) w n := by
      intro x fp hf l hl
      rw [(fields _).2.2.2.2.2.2.2.2.2.2.1] at hf
      obtain ⟨fp', hf', rfl⟩ := Option.map_eq_some_iff.mp hf
      obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
      exact fun e => h x fp' hf' l' hl' ((space_byte k l').symm.trans e)
    rcases late_mem line with h | h | h
    · have h := (one k).fit.polls u g i h
      cases i <;> try trivial
      case waitLoop => exact bytes h
      case spin | casSpin => exact ⟨bytes h.1, h.2⟩
    · cases h; trivial
    · cases h; trivial
  syncs := by
    rintro ⟨k, u⟩ g b n f h
    rw [(flat_env ⟨k, u⟩).1] at h
    rcases late_mem h with h | h | h
    · exact (one k).fit.syncs u g b n f h
    · cases h
    · cases h
  aligned := by
    rintro ⟨k, u⟩ g sem w n d a xs body p pos h m fp hf ⟨k', v⟩ q ls hs l hl hlf
    have line : (g, Instr.casSpin sem w n d a xs body p pos) ∈ (late S.launches[k] ((own S.launches[k]).env u)).code := by
      rw [(flat_env ⟨k, u⟩).1] at h; exact h
    rw [Env.mbar, (fields _).2.2.2.2.2.2.2.2.2.2.1] at hs
    rw [(fields _).2.2.2.2.2.2.2.2.2.2.1] at hf
    obtain ⟨fp', hf', rfl⟩ := Option.map_eq_some_iff.mp hf
    obtain ⟨ls', hs', rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hl
    obtain ⟨y', hy', eq⟩ := List.mem_map.mp hlf
    have word : ∀ j b, y ≠ .heap j b := by
      rintro j b rfl
      unfold Env.bytes at hs'
      obtain ⟨_, _, hs'⟩ := Option.bind_eq_some_iff.mp hs'
      obtain ⟨_, _, hi⟩ := mapM_mem hs' _ hy
      change S.launches[k'].ℓ.locate S.launches[k'].d v.1 v.2 (.sp .shared) 1 _ = _ at hi
      exact (KLaunch.locate_heap hi).2 rfl
    obtain ⟨rfl, rfl⟩ := byte_inj k' word eq.symm
    rcases late_mem line with h | h | h
    · exact List.map_subset _ ((one k').fit.aligned u g sem w n d a xs body p pos h m fp' hf' v q ls' hs' y hy hy')
    · cases h
    · cases h
  allocators := by
    intro l h
    obtain ⟨k, l, rfl, h, hl⟩ := allocator_of h
    obtain ⟨⟨v, h1⟩, h2⟩ := (one k).fit.allocators l h
    exact ⟨⟨v, (init_word k hl).trans h1⟩, fun h => h2 (round_of hl h)⟩
  cells := by
    rintro ⟨k, u⟩ a n g h b m le
    have line : (g, Instr.alloc a n) ∈ (late S.launches[k] ((own S.launches[k]).env u)).code := by
      rw [(flat_env ⟨k, u⟩).1] at h; exact h
    rcases late_mem line with h | h | h
    · obtain ⟨cs, hc, peers⟩ := (one k).fit.cells u a n g h b m le
      refine ⟨cs.map (byte k), by rw [(fields _).2.2.2.2.2.2.2.2.2.2.2.1]; exact congrArg _ hc, fun p hp => ?_⟩
      obtain ⟨q, hq, _, peer⟩ := pairs_of hp
      rw [List.mapM_map, Rename.mapM_map_congr (g := byte k) (h := q.peer) (h' := p.peer ∘ byte k) peer, Option.isSome_map]
      exact peers q hq
    · cases h
    · cases h
  pairs := by
    rintro ⟨k, u⟩ p hp
    obtain ⟨q, hq, hand, _⟩ := pairs_of hp
    obtain ⟨h1, h2⟩ := (one k).fit.pairs u q hq
    rw [hand]
    refine ⟨(space_byte k _).trans h1, ?_⟩
    rintro ⟨k', v⟩ w n h
    rw [(fields _).2.2.2.2.2.2.2.2.2.1] at h
    obtain ⟨l, h, eq⟩ := Option.map_eq_some_iff.mp h
    obtain rfl := pair_of hq
    obtain ⟨rfl, rfl⟩ := byte_inj k (by rintro _ _ ⟨⟩) eq.symm
    exact h2 v w n h

end Fit

/-- **The front end's program of several launches is hosted**, where each launch is alone, each prerequisite is earlier
and each thread names, after an admitted execution, the maps its launch places. -/
theorem hosted (one : ∀ k : Fin S.launches.length, Alone S.launches[k])
    (order : ∀ (k : Nat) (g : Launched), S.launches[k]? = some g → ∀ p, p ∈ g.prereqs ∨ p ∈ g.inFlight → p < k)
    (maps : Exist.PlacedMaps S.prog) :
    Exist.Hosted S.prog := by
  have prereq {t u : Thread S} (h : Exist.Prereq S.prog t u) : t.1.val ∈ S.launches[u.1].prereqs ∨ t.1.val ∈ S.launches[u.1].inFlight := by
    obtain ⟨k, c, i⟩ := t
    obtain ⟨k', c', i'⟩ := u
    simpa [Exist.Prereq, prog, host] using h
  have word {l : Loc} (k) (h : ∀ j b, l ≠ .heap j b) : S.host.byte (some k, l) = (some k, l) := by
    cases l <;> first | rfl | exact (h _ _ rfl).elim
  have meet (t : Thread S) (μ n) : ∃ c w, (S.prog.env t).meet μ n = (some t.1.val, .meet c w μ n) := by
    rw [env_own t]
    refine ⟨t.2.1, t.2.2 / 32, ?_⟩
    change (some t.1.val, (late _ _).meet μ n) = _
    unfold late
    split <;> rfl
  refine ⟨fit one, peers_flat, fun t u μ ν n m h => ?_, fun t u h => ?_, fun t u h => ?_, fun t u _ => ?_, maps⟩
  · obtain ⟨c, w, h1⟩ := meet t μ n
    obtain ⟨c', w', h2⟩ := meet u ν m
    rw [h1, h2] at h ⊢
    rwa [word _ (by rintro _ _ ⟨⟩), word _ (by rintro _ _ ⟨⟩)] at h
  · exact order u.1 _ (List.getElem?_eq_getElem u.1.isLt) _ (prereq h)
  · have hp := prereq h
    have code : (S.prog.env u).code = (late S.launches[u.1] ((own S.launches[u.1]).env u.2)).code := by
      rw [env_own u]; rfl
    have entry : (S.prog.env u).entry = (late S.launches[u.1] ((own S.launches[u.1]).env u.2)).entry := by
      rw [env_own u]; rfl
    rw [Exist.Env.firstEvent, code, entry]
    unfold late
    split
    · rename_i he
      simp only [Bool.and_eq_true, List.isEmpty_iff] at he
      replace hp : t.1.val ∈ S.launches[u.1].prereqs ∨ t.1.val ∈ S.launches[u.1].inFlight := hp
      rw [he.1, he.2] at hp
      simp at hp
    · generalize (own S.launches[u.1]).env u.2 = e
      have line : (startAfter e).code[e.code.length]? = some (none, .asyncWait .start) := by simp [startAfter]
      have le : Exist.quietLines (startAfter e).code ≤ e.code.length := by
        by_contra lt
        obtain ⟨_, _, _, h⟩ := Exist.quietLines_alu (not_le.mp lt)
        cases line.symm.trans h
      rw [show max (startAfter e).entry (Exist.quietLines (startAfter e).code) = e.code.length from max_eq_left le]
      exact line
  · rw [env_own t]
    intro rs s h fine ex
    have ren : Pair.Renames (fun l => (some t.1.val, l)) (late S.launches[t.1] ((own S.launches[t.1]).env t.2)).pair
        (S.prog.env t).pair := by
      have := pair_own t
      unfold late
      split <;> exact this
    obtain ⟨rs, h', rfl⟩ := (Rename.run ren).mp h
    obtain ⟨r, hr, hx⟩ := (late_ends ((one t.1).ends t.2)).exit h' (fun r hr => Exist.fails_map.symm.trans (fine _ (List.mem_map_of_mem hr))) ex
    refine ⟨_, List.mem_map_of_mem hr, ?_⟩
    simp only [StepOut.map, ← List.map_flatten]
    exact List.mem_map_of_mem (f := Ev.map _) hx

/-- **A safe program of several launches has a complete run**, where each launch is alone, and each thread names, after an
admitted execution, the maps its launch places. -/
theorem realizable_of_safe {ds : List KDecoded} (admits : S.Admits ds) (one : ∀ k : Fin S.launches.length, Alone S.launches[k])
    (maps : Exist.PlacedMaps S.prog)
    (safe : S.prog.Safe) : Realizable S.prog :=
  (hosted one (fun k g h p hp => hp.elim (fun hp => ((admits.2.2 k g h).1 p hp).1) fun hp => ((admits.2.2 k g h).2 p hp).1) maps).realizable safe

#print axioms realizable_of_safe

end Front.Launches

end Lachesis
