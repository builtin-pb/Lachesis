import Proofs.Kit.StepFacts
import Proofs.Kit.Facts

/-! # How a thread ends

An exit is a thread's last record, and has nothing beside it; a line that has a step does not fail. -/

namespace Lachesis

variable {R L : Type} [DecidableEq R] {env : Env R L} {s u z : TState R} {rs : List (StepOut L)} {r : StepOut L}

/-- The step that made a record. -/
theorem issues_at : ∀ {rs : List (StepOut L)} {s : TState R}, Issues env s rs z → ∀ {n : Nat} {r}, rs[n]? = some r →
    ∃ a b, Issues env s (rs.take n) a ∧ Next env a r b ∧ Issues env b (rs.drop (n + 1)) z
  | [], _, _, _, _, h => by simp at h
  | q :: rs, s, ⟨v, h1, h2⟩, 0, r, h => by cases h; exact ⟨s, v, rfl, h1, h2⟩
  | q :: rs, s, ⟨v, h1, h2⟩, n + 1, r, h => by
    obtain ⟨a, b, h3, h4, h5⟩ := issues_at h2 (by simpa using h)
    exact ⟨a, b, ⟨v, h1, h3⟩, h4, h5⟩

/-- A line that has a step does not fail. -/
theorem Next.valid (h : Next env s r u) {q v} (hv : Valid env s q v) : Valid env s r u := by
  rcases h with h | h
  · exact h
  · cases h with
    | error _ _ st => exact (st _ _ hv).elim
    | unset _ st => exact (st _ _ hv).elim

/-- An exit is a thread's last. -/
theorem Next.exits (h : Next env s r u) {st : List (Ev L)} (hs : st ∈ r.own) (hx : Ev.exit ∈ st) : Exited env u := by
  have key : ∀ {s b : TState R} {q : StepOut L}, Valid env s q b → st ∈ q.own → Exited env b := fun v hq => by
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hq
    exact (v.rare hk).1 hx
  rcases h with h | h
  · exact key h hs
  · cases h with
    | error => simp [StepOut.fail] at hs; subst hs; simp at hx
    | unset _ _ _ d _ =>
      rcases List.mem_append.1 hs with hs | hs
      · have := key d hs; exact this
      · simp at hs; subst hs; simp at hx

/-- Where the text exits under no guard, an exit is of such a line. -/
theorem Next.exit_line (hn : env.NoCancel) (hu : ∀ g, (g, Instr.exit) ∈ env.code → g = none) (h : Next env s r u) {st : List (Ev L)} (hs : st ∈ r.own) (hx : Ev.exit ∈ st) : env.code[s.pc]? = some (none, .exit) := by
  have key : ∀ {s b : TState R} {q : StepOut L}, Valid env s q b → st ∈ q.own → env.code[s.pc]? = some (none, .exit) := fun {s b q} v hq => by
    unfold Valid at v
    split at v
    · rename_i g i hl
      obtain ⟨_, _, v⟩ := v
      have he : i = .exit := by
        by_contra he
        have := step_common (fun a mb cm e => hn g a mb cm (e ▸ List.mem_of_getElem? hl)) he v st hq _ hx
        simp at this
      subst he
      rw [hl, hu g (List.mem_of_getElem? hl)]
    · exact v.elim
  rcases h with h | h
  · exact key h hs
  · cases h with
    | error => simp [StepOut.fail] at hs; subst hs; simp at hx
    | unset _ no _ d _ =>
      rcases List.mem_append.1 hs with hs | hs
      · have := key d hs; exact this
      · simp at hs; subst hs; simp at hx

/-- And its record is the exit alone. -/
theorem Next.exit_alone (hn : env.NoCancel) (hu : ∀ g, (g, Instr.exit) ∈ env.code → g = none) (h : Next env s r u) {st : List (Ev L)} (hs : st ∈ r.own) (hx : Ev.exit ∈ st) : r = ⟨[[.exit]], []⟩ := by
  have hl := h.exit_line hn hu hs hx
  have hv : Valid env s ⟨[[.exit]], []⟩ { s with pc := env.code.length } := by
    unfold Valid; rw [hl]
    exact ⟨⟨fun _ => .leftover, fun _ _ => .leftover, fun _ => none⟩, ⟨fun _ => 0, fun _ _ _ => none⟩, rfl⟩
  obtain ⟨_, _, h⟩ := valid_line hl (h.valid hv)
  simp [Instr.step] at h; exact h.1.symm

theorem Next.noCancel (hn : env.NoCancel) (h : Next env s r u) : r.NoCancel := by
  rcases h with h | h
  · exact h.noCancel hn
  · cases h with
    | error => intro st hs x; simp [StepOut.fail] at hs; subst hs; simp
    | unset _ _ _ d _ =>
      intro st hs x
      rcases List.mem_append.1 hs with hs | hs
      · exact d.noCancel hn st hs x
      · simp at hs; subst hs; simp

theorem Exited.no_more (h : Exited env s) (hr : Issues env s rs z) : rs = [] := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    obtain ⟨_, h1, -⟩ := hr
    have hn : env.code[s.pc]? = none := h
    rcases h1 with h1 | h1
    · simp [Valid, hn] at h1
    · cases h1 <;> simp_all

end Lachesis
