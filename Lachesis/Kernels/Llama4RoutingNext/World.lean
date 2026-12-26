import Kernels.Llama4RoutingNext.Count
import Kernels.Llama4RoutingNext.Trace

/-! # An admitted execution's accesses, and what orders them -/

namespace Lachesis.Llama4RoutingNext
open Front

variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List (StepOut Loc)} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E}

/-- An admitted execution of runs of the threads, stopped anywhere, each on a path of its trace for the answers `A`. -/
structure World (k : KLaunch) (d : KDecoded) (runs : Thread k → List (StepOut Loc)) (G : Exec (ids (Thread k) Nat Nat Loc) E)
    (A : Thread k → Nat → List Nat) (ts : Thread k → List Tag) (F' : Thread k → List Entry) : Prop where
  set : Setup k d
  isRuns : (k.prog d).Runs runs
  he : (k.prog d).Executes runs G
  ha : G.Admitted
  path : ∀ t, Path k (env k d t) (trace k (active k) t (A t)) (runs t) (ts t) (F' t)
  fine : ∀ t σ, .failed σ ∉ ts t
  told : ∀ t (i : Nat), (ts t)[i]? = some (.did 0) → A t 0 = [t.2.val / 32]
  heard : ∀ t (i : Nat), ∀ x ∈ trace k (active k) t (A t), (ts t)[i]? = some (.did x.label) → ∀ site arg src as, x.item = .act (.shfl site arg src) as →
    ∃ u : Thread k, u.1 = t.1 ∧ u.2.val = 32 * (t.2.val / 32) + src.val ∧ ∃ y ∈ trace k (active k) u (A u), ∃ b ans, y.item = .act b ans ∧ b.site.isSome ∧ y.mt = x.mt ∧
      (∃ i' : Nat, (ts u)[i']? = some (.did y.label)) ∧ ∀ s' arg' src', b = .shfl s' arg' src' → as = [arg']

theorem exited_noStep {e : Env Reg Loc} {s : TState Reg} (hx : Exited e s) {r y} (hv : Valid e s r y) : False := by
  unfold Valid at hv; rw [show e.code[s.pc]? = none from hx] at hv; exact hv

/-- Every lane of an execution admitted whole. -/
theorem Ctx.whole {ac : Nat} {pre : Thread k → List (StepOut Loc)} (a : Ctx k d pre runs G (fun _ => True)) {t : Thread k} {A ts F' n s} (L : Lane k d pre G (fun _ => True) t ac A ts F' n s) : n = (pre t).length := by
  by_contra hn
  exact L.most (by have := L.le; omega) fun _ _ _ _ _ _ _ => trivial

theorem closed_self (c w m : Nat) : Closed runs runs c w m := fun u i k' j o ins h => by
  obtain ⟨r, hr, -⟩ := Option.bind_eq_some_iff.1 h
  exact (List.getElem?_eq_some_iff.1 hr).1

section
variable (a : Ctx k d runs runs G (fun _ => True)) {A : Thread k → Nat → List Nat} {ts : Thread k → List Tag} {F' : Thread k → List Entry} {n : Thread k → Nat} {s : Thread k → TState Reg}
  (L : ∀ t, Lane k d runs G (fun _ => True) t (active k) (A t) (ts t) (F' t) (n t) (s t)) (fine : ∀ t σ, .failed σ ∉ ts t)
include a L

include fine in
theorem heard {t : Thread k} {i : Nat} {x : Entry} (hx : x ∈ trace k (active k) t (A t)) (hi : (ts t)[i]? = some (.did x.label)) {site arg src as} (he : x.item = .act (.shfl site arg src) as) :
    ∃ u : Thread k, u.1 = t.1 ∧ u.2.val = 32 * (t.2.val / 32) + src.val ∧ ∃ y ∈ trace k (active k) u (A u), ∃ b ans, y.item = .act b ans ∧ b.site.isSome ∧ y.mt = x.mt ∧
      (∃ i' : Nat, (ts u)[i']? = some (.did y.label)) ∧ ∀ s' arg' src', b = .shfl s' arg' src' → as = [arg'] := by
  obtain ⟨r, hr, hn, x', hx', b, ans, h0, he', -, hd⟩ := (L t).tells hi
  obtain rfl := trace_up.eq hx' hx h0
  cases he.symm.trans he'
  obtain ⟨o, ins, hm⟩ := hd.is_meet rfl
  obtain ⟨-, -, -, -, hs, v, hw⟩ := hd.meet hm
  obtain ⟨-, o', ho', hans⟩ := hs _ _ _ rfl
  rw [Warp.env_meet] at hm hw
  rw [a.set.peers] at hw
  obtain ⟨o'', u, i', k', j', ins', hq, hlane, hlu, hu⟩ := a.supply (fun _ _ _ _ _ _ _ => trivial) ((at_runs a L hr).2 hm) ((at_runs a L hr).2 hw) src
  obtain rfl := Option.some.inj (ho'.symm.trans hq)
  obtain ⟨-, hc', hw', -, -, y, hy, b, ans', hey, hmt, ⟨b', hsite, -⟩, harg, htag⟩ := offered a L hlu (closed_self _ _ _ _ _ _ _ _ _ hu) hu
  have hq' : u.2.val % 32 = src.val := by rw [← hlane]; rfl
  refine ⟨u, Fin.ext hc', by omega, y, hy, b, ans', hey, by simp [hsite], hmt, ?_, fun s' arg' src' hb => by rw [hans, harg _ _ _ hb]⟩
  rcases htag with h | h
  · exact ⟨i', h⟩
  · exact (fine u _ (List.mem_of_getElem? h)).elim

end

/-- **No line of the kernel fails.** -/
theorem defined (h : Setup k d) : ¬(k.prog d).Undefined := by
  intro hu
  obtain ⟨pre, hst, runs, hb, ⟨later, hm, -⟩, E, G, he, ha⟩ := hu.first
  obtain ⟨t, s, hs, halt, hclosed⟩ := hst.prefix_meetings later hb fun _ _ _ _ _ _ h => by
    simp only [Warp.env_meet, Loc.meet.injEq] at h
    exact h.2.2.2
  have a : Ctx k d pre runs G (fun _ => True) :=
    ⟨h, fun t => let ⟨s, _, h, _⟩ := hb t; ⟨s, h⟩, fun t => let ⟨_, tl, _, h, _⟩ := hb t; ⟨tl, h.symm⟩,
      later, hm, he, .inl ⟨ha, fun _ => trivial⟩, fun t i r hi hlt _ => (hb t).choose_spec.choose_spec.2.2.2 r
        (List.mem_iff_getElem?.2 ⟨i, by rw [List.getElem?_dropLast, ite_eq_left (by omega), hi]⟩)⟩
  have hz : ∀ u, ∃ z, Run (env k d u) (env k d u).start (pre u) z ∧ (u = t → z = s) := fun u => by
    by_cases hu : u = t
    · subst hu; exact ⟨s, hs, fun _ => rfl⟩
    · obtain ⟨z, hz⟩ := a.run u; exact ⟨z, hz, fun h => (hu h).elim⟩
  choose z hz hzt using hz
  choose N A ts F' n y _ L hy using fun t => a.lane1 t (hz t)
  have hn t := a.whole (L t)
  have hs' : y t = s := (hy t (hn t)).trans (hzt t rfl)
  rcases (L t).stop with ⟨fine, h⟩ | ⟨σ, ts', h⟩
  · rcases halt with ⟨hx, hv⟩ | ⟨r, hr, hf⟩
    · rcases h with ⟨r, y', h⟩ | h
      · exact hv r y' (hs' ▸ h)
      · exact hx (hs' ▸ h.1)
    · cases hf.symm.trans ((L t).path.passes fine r (by rw [hn t, List.take_length]; exact hr))
  · refine no_fail (t := t) a L (fun _ => trivial) ha (i := ts'.length) (σ := σ) (by rw [h, List.getElem?_append_right le_rfl]; simp) ?_
    intro i0 k' j q o ins hi0 ho u i k'' j' o' ins' h'
    have hlt : i0 < (pre t).length := by
      have h1 := (L t).length; have h2 := hn t; rw [h] at h1; simp at h1; omega
    have : ownAt pre t i0 k' j = some (.meet (.meet t.1 (t.2.val / 32) full q) o ins) := (ownAt_prefix a.issued).2 hlt ho
    exact hclosed _ _ _ _ _ _ this _ _ _ _ _ _ h'

/-- **What an admitted execution is made of**: each thread on a path of its trace, no thread stopped but at its exit, and all bounded. -/
theorem world (h : Setup k d) (hr : (k.prog d).Runs runs) (he : (k.prog d).Executes runs G) (ha : G.Admitted) (z : Thread k → TState Reg) (hz : ∀ t, Run (env k d t) (env k d t).start (runs t) (z t)) :
    ∃ A ts F', World k d runs G A ts F' ∧ ∀ t, (runs t).length ≤ steps k ∧ ((Exited (env k d t) (z t) ∧ F' t = []) ∨ ∃ r y, Valid (env k d t) (z t) r y) := by
  have a : Ctx k d runs runs G (fun _ => True) :=
    ⟨h, hr.1, fun _ => List.prefix_refl _, hr.later, hr.2.1, he, .inl ⟨ha, fun _ => trivial⟩,
      fun t _ r hi _ _ => he.quiet (hr.issued.not_failed (defined h) he ha) t r (List.mem_of_getElem? hi)⟩
  choose A ts F' n s L hs using fun t => a.lane t (hz t)
  have hn t := a.whole (L t)
  have fine t σ : .failed σ ∉ ts t := fun hm => by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
    exact no_fail a L (fun _ => trivial) ha hi fun _ _ _ _ _ _ _ _ => closed_self _ _ _
  refine ⟨A, ts, F', ⟨h, hr, he, ha, fun t => ?_, fine, fun t i hi => told_warp a L hi (fun _ _ _ _ _ _ _ => trivial) (closed_self _ _ _),
    fun t i x hx hi site arg src as he => heard a L fine hx hi he⟩, fun t => ⟨hn t ▸ (L t).bound, ?_⟩⟩
  · have := (L t).path; rwa [hn t, List.take_length] at this
  · rw [← hs t (hn t)]
    rcases (L t).stop with ⟨-, h | h⟩ | ⟨σ, ts', h⟩
    · exact .inr h
    · exact .inl h
    · exact (fine t σ (by rw [h]; simp)).elim

end Lachesis.Llama4RoutingNext
