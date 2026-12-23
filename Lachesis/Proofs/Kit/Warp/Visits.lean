import Proofs.Kit.Warp.Sites

/-! The meetings of a lane form an initial segment of the warp's meeting words. -/

namespace Lachesis.Warp

open Lachesis.Front

variable {d : KDecoded} {ℓ : KLaunch} {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {rs : List (StepOut Loc)} {env : Env Reg Loc}
  {i k j m c w : Nat} {o : Offer} {ins : Offers} {l : Loc}

theorem valid_prefix {R L : Type} {next : TState R → StepOut L → TState R → Prop} :
    ∀ {rs : List (StepOut L)} {s sf : TState R} {i : Nat} {r : StepOut L},
    RunBy next s rs sf → rs[i]? = some r →
      ∃ s0 s1, RunBy next s (rs.take i) s0 ∧ next s0 r s1
  | [], _, _, _, _, _, h => by simp at h
  | r :: rs, s, sf, i, r', ⟨s1, hv, h⟩, hi => by
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst r'
      exact ⟨s, s1, rfl, hv⟩
    | succ i =>
      obtain ⟨s0, s2, hp, hv'⟩ := valid_prefix h (i := i) (r := r') hi
      exact ⟨s0, s2, ⟨s1, hv, hp⟩, hv'⟩

theorem run_le {s sf : TState Reg} (hr : Run env s rs sf) (hf : sf.fault = false) :
    s.fault = false ∧ s.meets ≤ sf.meets := by
  induction rs generalizing s with
  | nil => subst hr; exact ⟨hf, le_rfl⟩
  | cons r rs ih =>
    obtain ⟨s1, hv, h⟩ := hr
    obtain ⟨hf1, hle⟩ := ih h
    obtain ⟨hs, g, i, hc, hF⟩ := stepFacts hv
    exact ⟨hs, le_trans (by rw [hF.meets hf1]; omega) hle⟩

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

theorem Visit.location (hr : (ℓ.prog d).Runs runs) (h : Visit (runs t) i (.meet c w m)) :
    t.1.val = c ∧ t.2.val / 32 = w := by
  obtain ⟨k, j, o, ins, hj⟩ := h.at_event
  obtain ⟨n, _, hl⟩ := meets_ge (hr.1 t).choose_spec (meetIn_of_ownAt hj)
  simp only [env_meet, Loc.meet.injEq] at hl
  exact ⟨hl.1.symm, hl.2.1.symm⟩

/-- **A run visits its counts' words in order**: before a visit to the word of count `m`, its records meet only at lower
counts, and they visit the word of every count from the run's first state's up to `m`. -/
theorem earlier (hinj : Function.Injective env.meet)
    {s sf : TState Reg} (hr : Run env s rs sf) (h : Visit rs i (env.meet m)) :
    (∀ j < i, ∀ l, Visit rs j l → ∃ n < m, l = env.meet n) ∧
    (∀ n, s.meets ≤ n → n < m → ∃ j < i, Visit rs j (env.meet n)) := by
  induction i generalizing rs s with
  | zero =>
    cases rs with
    | nil => have := h.length; simp at this
    | cons r rs =>
      obtain ⟨s1, hv, _⟩ := hr
      obtain ⟨_, g, a, _, hF⟩ := stepFacts hv
      obtain ⟨r', hr', o, ins, hm⟩ := h
      obtain rfl : r = r' := Option.some.inj hr'
      have he := hinj (hF.meet _ _ _ hm).2.2.1
      exact ⟨fun _ h => by omega, fun _ _ _ => by omega⟩
  | succ i ih =>
    cases rs with
    | nil => have := h.length; simp at this
    | cons r rs =>
      obtain ⟨s1, hv, hr⟩ := hr
      obtain ⟨_, g, a, _, hF⟩ := stepFacts hv
      have ht : Visit rs i (env.meet m) := h
      obtain ⟨hprev, hfill⟩ := ih hr ht
      obtain ⟨r', hr', o, ins, hm⟩ := ht
      have hm' : MeetIn rs (env.meet m) o ins := by
        obtain ⟨k, j, hj⟩ := hm
        exact meetIn_of_ownAt (rs := fun _ : Unit => rs) (t := ()) (i := i) (k := k) (j := j)
          (by simpa [ownAt, hr'] using hj)
      obtain ⟨n, hn, he⟩ := meets_ge hr hm'
      obtain rfl := hinj he
      have he' := hF.meets (fault_of_meetIn hr hm')
      constructor
      · intro j hj l h
        cases j with
        | zero =>
          obtain ⟨r', h0, o, ins, hm⟩ := h
          obtain rfl : r = r' := Option.some.inj h0
          obtain ⟨hmask, hg, hl, _⟩ := hF.meet _ _ _ hm
          simp only [hg, hmask, and_self, ↓reduceIte] at he'
          exact ⟨_, by omega, hl⟩
        | succ j => exact hprev j (by omega) l h
      · intro n hle hlt
        by_cases hs1 : s1.meets ≤ n
        · obtain ⟨j, hj, hv⟩ := hfill n hs1 hlt
          exact ⟨j + 1, by omega, hv⟩
        split at he'
        · next h =>
          obtain ⟨o, ins, hm⟩ := hF.fires h.1 h.2
          obtain rfl : n = s.meets := by omega
          exact ⟨0, by omega, r, rfl, o, ins, hm⟩
        · omega

theorem Visit.before (hr : (ℓ.prog d).Runs runs) (h : Visit (runs t) i (.meet c w m))
    {j : Nat} (hj : j < i) (h' : Visit (runs t) j l) : ∃ n < m, l = .meet c w n := by
  obtain ⟨rfl, rfl⟩ := h.location hr
  exact (earlier (env := (ℓ.prog d).env t) (fun a b h => by simpa [env_meet] using h)
    (hr.1 t).choose_spec h).1 j hj l h'

theorem Visit.prior (hr : (ℓ.prog d).Runs runs) (h : Visit (runs t) i (.meet c w m))
    {n : Nat} (hn : n < m) : ∃ j < i, Visit (runs t) j (.meet c w n) := by
  obtain ⟨rfl, rfl⟩ := h.location hr
  exact (earlier (env := (ℓ.prog d).env t) (fun a b h => by simpa [env_meet] using h)
    (hr.1 t).choose_spec h).2 n (Nat.zero_le _) hn

end Lachesis.Warp
