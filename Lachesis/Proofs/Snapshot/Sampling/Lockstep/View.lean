import Proofs.Snapshot.Sampling.Lockstep.Record
import Proofs.Kit.Flow.Tape
import Proofs.Kit.Warp.Answer

/-! # One view of an execution, a stall or a failure

What the machine is compared with: the threads' records, an admitted execution of some or all of their events, and for each
thread how many of its records are wholly in it (`front`). A complete or cut-off execution and the events done at a stall
both give one. -/
namespace Lachesis.Lockstep
open Front Project Exec

abbrev Thread (ℓ : KLaunch) := Fin ℓ.nctas × Fin ℓ.nthreads

/-- The states of a thread's issued records, indexed like them. -/
structure Track (env : Env Reg Loc) (rs : List (StepOut Loc)) where
  st : Nat → TState Reg
  start : st 0 = env.start
  step : ∀ ⦃i r⦄, rs[i]? = some r → Issue env (st i) r (st (i + 1))

/-- Issued records and where they lead have a track through a given state of theirs. -/
theorem track {env : Env Reg Loc} {pre tail : List (StepOut Loc)} {s : TState Reg} (run : Run env env.start pre s)
    (later : Prog.Later env s tail) : ∃ x : Track env (pre ++ tail), x.st pre.length = s := by
  let Follows (f : Nat → TState Reg) (xs : List (StepOut Loc)) := ∀ ⦃i r⦄, xs[i]? = some r → Issue env (f i) r (f (i + 1))
  have cons {a r xs} {f : Nat → TState Reg} (h : Issue env a r (f 0)) (hf : Follows f xs) :
      Follows (fun | 0 => a | i + 1 => f i) (r :: xs) := by
    rintro (_ | i) y hy
    · cases hy; exact h
    · exact hf hy
  have after : ∀ {xs a}, (∃ z, RunBy (Issue env) a xs z) → ∃ f, f 0 = a ∧ Follows f xs := by
    intro xs
    induction xs with
    | nil => exact fun {a} _ => ⟨fun _ => a, rfl, nofun⟩
    | cons r xs ih =>
      rintro a ⟨z, b, hb, h⟩
      obtain ⟨f, rfl, hf⟩ := ih ⟨z, h⟩
      exact ⟨_, rfl, cons hb hf⟩
  have through : ∀ {xs a}, Run env a xs s → ∃ f, f 0 = a ∧ Follows f (xs ++ tail) ∧ f xs.length = s := by
    intro xs
    induction xs with
    | nil => rintro a rfl; obtain ⟨f, h0, hf⟩ := after later; exact ⟨f, h0, hf, h0⟩
    | cons r xs ih =>
      rintro a ⟨b, hb, h⟩
      obtain ⟨f, rfl, hf, hs⟩ := ih h
      exact ⟨_, rfl, cons (.inl hb) hf, hs⟩
  obtain ⟨f, h0, hf, hs⟩ := through run
  exact ⟨⟨f, h0, hf⟩, hs⟩

/-- An issued step that leaves an event is a step. -/
theorem Issue.valid {env : Env Reg Loc} {s z : TState Reg} {r : StepOut Loc} (h : Issue env s r z) (ne : r.own ≠ []) :
    Valid env s r z := h.resolve_right fun ⟨_, e, _⟩ => ne (by rw [e])

theorem Acc.ne {r : StepOut Loc} {fp : List Loc} {k : Kind} (h : Acc r fp k) : r.own ≠ [] := by
  cases k <;> obtain ⟨_, h, -⟩ := h <;> exact List.ne_nil_of_mem h

theorem meets_ne {r : StepOut Loc} {l o ins} (h : ∃ st ∈ r.own, Ev.meet l o ins ∈ st) : r.own ≠ [] := by
  obtain ⟨_, h, -⟩ := h; exact List.ne_nil_of_mem h

/-- The states of a run. -/
def _root_.Lachesis.Flow.Tape.track {env : Env Reg Loc} {rs : List (StepOut Loc)} (x : Flow.Tape env rs) : Track env rs :=
  ⟨x.st, x.start, fun _ _ h => .inl (x.step h)⟩

structure View (ℓ : KLaunch) (d : KDecoded) where
  rs : Thread ℓ → List (StepOut Loc)
  E : Type
  G : Exec (ids (Thread ℓ) Nat Nat Loc) E
  name : E → Name (Thread ℓ) Loc
  index : Index (ℓ.prog d) rs G name
  admitted : G.Admitted
  met : (ℓ.prog d).Met rs
  later : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (rs t)
  covered : Warp.Covered rs G
  run : ∀ t, Track ((ℓ.prog d).env t) (rs t)
  front : Thread ℓ → Nat
  inside : ∀ t, front t ≤ (rs t).length
  kept : ∀ {t i k j x}, i < front t → ownAt (rs) t i k j = some x → ∃ e, name e = .own t i k j
  halt : ∀ t, front t < (rs t).length → ∃ k j a, ownAt rs t (front t) k j = some (.acc a) ∧
    a.op.blocks = true ∧ ¬∃ e, G.ev e = .own t (t, front t) k (.acc a)
  clean : (∀ {t i k j x}, ownAt rs t i k j = some x → ∃ e, name e = .own t i k j) ∨
    ∀ t i, i < front t → ((run t).st (i + 1)).fault = false

namespace View
variable {ℓ : KLaunch} {d : KDecoded} (v : View ℓ d) (plain : Plain d)
  {t : Thread ℓ} {i j k : Nat} {e a b : v.E} {r : StepOut Loc} {x : Ev Loc}

abbrev st (t : Thread ℓ) (i : Nat) : TState Reg := (v.run t).st i

include plain in
theorem shape (h : (v.rs t)[i]? = some r) : Shape d.V ((ℓ.prog d).env t) t.1 (v.st t i).meets (v.st t i).pc r :=
  ((v.run t).step h).elim (Lockstep.shape plain) fun ⟨_, e, _⟩ => e ▸ .quiet

/-- Where an event of a thread stands. -/
theorem place {q : Thread ℓ × Nat} (he : v.G.ev e = .own t q k x) :
    ∃ i j r, q = (t, i) ∧ v.name e = .own t i k j ∧ (v.rs t)[i]? = some r ∧ (r.own[k]?).bind (·[j]?) = some x := by
  obtain ⟨i, j, rfl, hn, h⟩ := Prog.own_name v.index.atName he
  simp only [ownAt, Option.bind_eq_some_iff] at h
  obtain ⟨r, hr, h⟩ := h
  exact ⟨i, j, r, rfl, hn, hr, by simpa [Option.bind_eq_some_iff] using h⟩

theorem event (hr : (v.rs t)[i]? = some r) (hx : (r.own[k]?).bind (·[j]?) = some x) (live : i < v.front t) :
    ∃ e, v.name e = .own t i k j ∧ v.G.ev e = .own t (t, i) k x := by
  have h : ownAt v.rs t i k j = some x := by simpa [ownAt, hr] using hx
  obtain ⟨e, he⟩ := v.kept live h
  exact ⟨e, he, Prog.ev_own v.index.atName he h⟩

include plain in
/-- An event is an initial value or a thread's; a plain kernel has no unit. -/
theorem kinds (e : v.E) : (∃ l, v.G.ev e = .init l (ℓ.init d l)) ∨ ∃ t q k x, v.G.ev e = .own t q k x := by
  rcases Prog.name_cases v.index.atName (fun t i r hr => by cases v.shape plain hr <;> rfl) e with
    ⟨l, -, h⟩ | ⟨t, i, k, j, x, -, -, h⟩
  · exact .inl ⟨l, h⟩
  · exact .inr ⟨t, _, k, x, h⟩

theorem cta (t : Thread ℓ) : v.G.cta t = t.1 := by
  obtain ⟨_, -, -, -, -, h, -⟩ := v.index.part.events; rw [h]; rfl

/-- No thread goes past the wait it stops at: what reads an object's word stands at its front at most. -/
theorem reached (ha : v.G.ev a = .own t (t, i) k x) (ho : v.G.obj a = true) (hr : v.G.Reads a) : i ≤ v.front t := by
  by_contra! far
  obtain ⟨_, _, _, eq, -, hr', -⟩ := v.place ha
  cases eq
  obtain ⟨k', j, z, hz, -, no⟩ := v.halt _ (far.trans (List.getElem?_eq_some_iff.mp hr').1)
  exact no (v.index.part.earlier ha ho hr (.inl far) hz)

theorem before (ha : v.G.ev a = .own t (t, i) k x) {j' k' : Nat} {y : Ev Loc} (hb : v.G.ev b = .own t (t, j') k' y)
    (h : i < j' ∨ i = j' ∧ k < k') : v.G.po a b := v.index.part.events.order ha hb h

/-- How a thread's accesses are numbered: by the barriers behind them. -/
noncomputable def turn (e : v.E) : Nat := match v.G.ev e with
  | .own t q _ _ => rnd (v.rs t) q.2
  | _ => 0

theorem turn_own (h : v.G.ev e = .own t (t, i) k x) : v.turn e = rnd (v.rs t) i := by simp [turn, h]

/-- A barrier's record, and its line. -/
theorem Shape.of_bar {V : Vars} {env : Env Reg Loc} {c m pc : Nat} (h : Shape V env c m pc r) (hb : r.isBar = true) :
    ∃ ins u0 w0 u w, r = barRec env m pc ins u0 w0 u w ∧ ∃ g, env.code[pc]? = some (g, .bar (.imm 0) (.imm 0) .sync) := by
  cases h with
  | bar ins u0 w0 u w at_ => exact ⟨ins, u0, w0, u, w, rfl, at_⟩
  | data => rename_i es _; cases es <;> simp [StepOut.isBar] at hb
  | _ => simp [StepOut.isBar, meetRec] at hb

include plain in
/-- An event at the barrier's word is a stage of a barrier's record. -/
theorem barrier {q : Thread ℓ × Nat} (he : v.G.ev e = .own t q k x) {c : Nat} (hl : Loc.bar c 0 ∈ x.fp) : t.1 = c ∧
    ∃ i ins u0 w0 u w, q = (t, i) ∧ v.name e = .own t i k 0 ∧
      (v.rs t)[i]? = some (barRec ((ℓ.prog d).env t) (v.st t i).meets (v.st t i).pc ins u0 w0 u w) ∧
      (k = 2 ∧ x = .acc ⟨[.bar t.1 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0
          (32 * ((ℓ.nthreads + 31) / 32)) (weight (ℓ.env d t.1 t.2))) none u⟩ ∨
        k = 3 ∧ x = .acc ⟨[.bar t.1 0], .read (.strong .acquire .cta) (.wait (.past u.phase)) w⟩) := by
  obtain ⟨i, j, r, rfl, hn, hr, hx⟩ := v.place he
  have far {l} (h : Near t.1 l) : l ≠ Loc.bar c 0 := by
    rintro rfl; rcases h with h | ⟨_, _, h⟩ <;> simp at h
  have sh := v.shape plain hr
  cases sh with
  | quiet => simp at hx
  | exit => rcases k with _ | k <;> rcases j with _ | j <;> simp at hx; subst hx; simp [Ev.fp] at hl
  | data hd =>
    rcases k with _ | k <;> simp at hx
    cases hd _ (List.mem_of_getElem? hx) with
    | read h | write h | atom h => exact (far (h _ hl) rfl).elim
  | meet =>
    rcases k with _ | _ | k <;> rcases j with _ | _ | j <;> simp [meetRec] at hx <;> subst hx <;>
      simp [Ev.fp, Warp.env_meet] at hl
  | bad => rcases k with _ | k <;> rcases j with _ | j <;> simp at hx; subst hx; simp [Ev.fp, Warp.env_meet] at hl
  | bar ins u0 w0 u w =>
    rcases k with _ | _ | _ | _ | k <;> rcases j with _ | _ | j <;> simp [barRec] at hx <;> subst hx <;>
      simp [Ev.fp, Warp.env_meet, Warp.env_bar] at hl <;> refine ⟨hl.symm, i, ins, u0, w0, u, w, rfl, hn, hr, ?_⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, rfl⟩

end View
end Lachesis.Lockstep
