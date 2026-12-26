import Proofs.Kit.Warp.Sites

/-! The meetings of a lane have the counts of an initial segment, each under its own membermask. -/

namespace Lachesis.Warp

open Lachesis.Front

variable {d : KDecoded} {ℓ : KLaunch} {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {rs : List (StepOut Loc)} {env : Env Reg Loc}
  {i k j μ m c w : Nat} {o : Offer} {ins : Offers} {l : Loc}

def Visit (rs : List (StepOut Loc)) (i : Nat) (l : Loc) : Prop :=
  ∃ r, rs[i]? = some r ∧ ∃ o ins, MeetR r l o ins

theorem visit (h : ownAt runs t i k j = some (.meet l o ins)) : Visit (runs t) i l := by
  obtain ⟨r, hr, hj⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨r, hr, _, _, k, j, hj⟩

theorem Visit.at_event (h : Visit (runs t) i l) :
    ∃ k j o ins, ownAt runs t i k j = some (.meet l o ins) := by
  obtain ⟨r, hr, o, ins, k, j, hj⟩ := h
  exact ⟨k, j, o, ins, by simpa [ownAt, hr] using hj⟩

theorem Visit.length (h : Visit rs i l) : i < rs.length := by
  obtain ⟨r, hr, _⟩ := h
  exact (List.getElem?_eq_some_iff.1 hr).1

theorem Visit.location (hr : (ℓ.prog d).Runs runs) (h : Visit (runs t) i (.meet c w μ m)) :
    t.1.val = c ∧ t.2.val / 32 = w := by
  obtain ⟨k, j, o, ins, hj⟩ := h.at_event
  obtain ⟨_, n, _, hl⟩ := meets_ge (hr.1 t).choose_spec (meetIn_of_ownAt hj)
  simp only [env_meet, Loc.meet.injEq] at hl
  exact ⟨hl.1.symm, hl.2.1.symm⟩

/-- **A run visits its counts' words in order**: before a visit to a word of count `m`, its records meet only at lower
counts, and they visit a word of every count from the run's first state's up to `m`. -/
theorem earlier (hinj : ∀ {μ μ' m m'}, env.meet μ m = env.meet μ' m' → m = m')
    {s sf : TState Reg} (hr : Run env s rs sf) (h : Visit rs i (env.meet μ m)) :
    (∀ j < i, ∀ l, Visit rs j l → ∃ μ, ∃ n < m, l = env.meet μ n) ∧
    (∀ n, s.meets ≤ n → n < m → ∃ j < i, ∃ μ, Visit rs j (env.meet μ n)) := by
  induction i generalizing rs s with
  | zero =>
    cases rs with
    | nil => have := h.length; simp at this
    | cons r rs =>
      obtain ⟨s1, hv, _⟩ := hr
      obtain ⟨g, a, _, hF⟩ := stepFacts hv
      obtain ⟨r', hr', o, ins, hm⟩ := h
      obtain rfl : r = r' := Option.some.inj hr'
      have he := hinj (hF.meet _ _ _ hm).2.2.1
      exact ⟨fun _ h => by omega, fun _ _ _ => by omega⟩
  | succ i ih =>
    cases rs with
    | nil => have := h.length; simp at this
    | cons r rs =>
      obtain ⟨s1, hv, hr⟩ := hr
      obtain ⟨g, a, _, hF⟩ := stepFacts hv
      have ht : Visit rs i (env.meet μ m) := h
      obtain ⟨hprev, hfill⟩ := ih hr ht
      obtain ⟨r', hr', o, ins, hm⟩ := ht
      have hm' : MeetIn rs (env.meet μ m) o ins := by
        obtain ⟨k, j, hj⟩ := hm
        exact meetIn_of_ownAt (rs := fun _ : Unit => rs) (t := ()) (i := i) (k := k) (j := j)
          (by simpa [ownAt, hr'] using hj)
      obtain ⟨_, n, hn, he⟩ := meets_ge hr hm'
      obtain rfl := hinj he
      have he' := hF.meets
      constructor
      · intro j hj l h
        cases j with
        | zero =>
          obtain ⟨r', h0, o, ins, hm⟩ := h
          obtain rfl : r = r' := Option.some.inj h0
          obtain ⟨hmask, hg, hl, _⟩ := hF.meet _ _ _ hm
          simp only [hg, hmask, and_self, ↓reduceIte] at he'
          exact ⟨_, _, by omega, hl⟩
        | succ j => exact hprev j (by omega) l h
      · intro n hle hlt
        by_cases hs1 : s1.meets ≤ n
        · obtain ⟨j, hj, hv⟩ := hfill n hs1 hlt
          exact ⟨j + 1, by omega, hv⟩
        split at he'
        · next h =>
          obtain ⟨o, ins, hm⟩ := hF.fires h.1 h.2
          obtain rfl : n = s.meets := by omega
          exact ⟨0, by omega, _, r, rfl, o, ins, hm⟩
        · omega

theorem Visit.before (hr : (ℓ.prog d).Runs runs) (h : Visit (runs t) i (.meet c w μ m))
    {j : Nat} (hj : j < i) (h' : Visit (runs t) j l) : ∃ μ, ∃ n < m, l = .meet c w μ n := by
  obtain ⟨rfl, rfl⟩ := h.location hr
  exact (earlier (env := (ℓ.prog d).env t) (fun h => by rw [env_meet] at h; exact (Loc.meet.inj h).2.2.2)
    (hr.1 t).choose_spec h).1 j hj l h'

theorem Visit.prior (hr : (ℓ.prog d).Runs runs) (h : Visit (runs t) i (.meet c w μ m))
    {n : Nat} (hn : n < m) : ∃ j < i, ∃ μ, Visit (runs t) j (.meet c w μ n) := by
  obtain ⟨rfl, rfl⟩ := h.location hr
  exact (earlier (env := (ℓ.prog d).env t) (fun h => by rw [env_meet] at h; exact (Loc.meet.inj h).2.2.2)
    (hr.1 t).choose_spec h).2 n (Nat.zero_le _) hn

end Lachesis.Warp
