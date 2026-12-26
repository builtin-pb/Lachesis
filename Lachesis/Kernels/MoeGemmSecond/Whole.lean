import Kernels.MoeGemmSecond.Admitted

/-! # The program has a step wherever it comes, and is right -/

namespace Lachesis.MoeGemmSecond
open Front Exec Exec.Ring
open Flow (State)

variable {k : KLaunch} {d : KDecoded}

/-- More steps than a thread makes. -/
noncomputable def bound (h : Setup k d) : Nat := Finset.univ.sup fun t : Thread k => (follows h t).choose

theorem View.play_of {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} (V : View k d pre runs H) (z : Thread k → State)
    (hz : ∀ t, ∃ tl, Run (env k d t) (env k d t).start (pre t) (z t) ∧ runs t = pre t ++ tl ∧ (tl = [] ∨ Prog.Past (env k d t) (pre t) (z t) tl)) :
    ∃ P Q ts F', Play k d pre runs H P Q ts F' z ∧ ∀ t, (P t).length ≤ bound V.set := by
  have key (t : Thread k) : ∃ p post ts F', Lane k d pre runs t p post ts F' (z t) ∧ p.length ≤ bound V.set := by
    obtain ⟨tl, hr, he, ht⟩ := hz t
    have hs := (follows V.set t).choose_spec
    obtain ⟨p, post, ts, F', h1, h0, h2, h3⟩ := follow hs hr
    refine ⟨p, post, ts, F', ⟨h1, h2, h3, hr, tl, he, ht⟩, h0.trans ?_⟩
    exact Finset.le_sup (f := fun t : Thread k => (follows V.set t).choose) (Finset.mem_univ t)
  choose P Q ts F' L hl using key
  exact ⟨P, Q, ts, F', ⟨V, L⟩, hl⟩

namespace Play
variable {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z)
include W

/-- No thread comes to the trap. -/
theorem open_ (hX : (k.prog d).Executes runs H) (t : Thread k) : (∃ r y, Valid (env k d t) (z t) r y) ∨ Exited (env k d t) (z t) ∧ F' t = [] := by
  have hE := (W.L t).ends
  rw [(W.whole hX t).1] at hE
  generalize hF : F' t = f at hE
  cases hE with
  | live hv => exact .inl hv
  | over hx => exact .inr ⟨hx, rfl⟩
  | doomed ht hd =>
    exfalso
    obtain ⟨i, x, r, h1, h2, h3, h4⟩ := hd
    rcases W.on_path h3 with ⟨h, -⟩ | ⟨x', hs⟩
    · rw [h1] at h; cases h
    · have := h1.symm.trans hs.tag; cases this
      exact h4 (W.ptr_zero hs h2 fun h => W.do_ hX hs h)
end Play

theorem view_all (h : Setup k d) {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}
    (ht : ∀ t, ∃ s tl, Run (env k d t) (env k d t).start (pre t) s ∧ runs t = pre t ++ tl ∧ (tl = [] ∨ Prog.Past (env k d t) (pre t) s tl)) (hl : ∀ t, Prog.Later (env k d t) (env k d t).start (runs t)) (hm : (k.prog d).Met runs) (he : (k.prog d).Executes runs H) (ha : H.Admitted) : View k d pre runs H :=
  ⟨h, ht, hl, hm, he.upTo, ha, by intro e t i k' y _ i' k'' j z _ h; exact he.own_event h, .inr fun h => he.own_event h⟩

/-- **No thread comes to a line without a step.** -/
theorem defined (h : Setup k d) : ¬(k.prog d).Undefined := by
  intro hu
  obtain ⟨pre, rs, hi, -, hb, E, G, he, ha, hf⟩ := hu.cut
  choose s tail hp he' hl _ using hb
  obtain ⟨P, Q, ts, F', W, -⟩ := (view_all h (fun t => ⟨s t, tail t, hp t, he' t, hl t⟩) hi.1 hi.2.1 he ha).play_of s fun t => ⟨tail t, hp t, he' t, hl t⟩
  obtain ⟨t, r, hm, st, hst, hx⟩ := he.failed_iff.1 hf
  have hpre := (W.whole he t).2.symm
  -- the runs are as they should be, so no thread goes past one
  have h0 : tail t = [] := ((W.L t).clean hpre (hl t)).resolve_right fun ⟨hn, _⟩ => by
    rcases W.open_ he t with ⟨r, y, h⟩ | ⟨h, -⟩
    · exact hn.2 r y h
    · exact hn.1 h
  rw [he', h0, List.append_nil, hpre] at hm
  exact Bool.noConfusion (((W.L t).path.passes r hm).symm.trans (StepOut.fails_iff.2 ⟨st, hst, hx⟩))

/-- The threads' paths in an admitted execution of runs, each to its end where the runs are complete. -/
theorem plays (h : Setup k d) {runs : Thread k → List Rec} (hr : (k.prog d).Runs runs) {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} (he : (k.prog d).Executes runs G) (ha : G.Admitted) :
    ∃ P Q ts F' z, Play k d runs runs G P Q ts F' z ∧ (∀ t, P t = runs t) ∧ (∀ t, (runs t).length ≤ bound h) ∧ ((k.prog d).Complete runs → Play.Done k d runs F' z) := by
  have V : View k d runs runs G := view_all h (fun t => let ⟨s, hs⟩ := hr.1 t; ⟨s, [], hs, by simp, .inl rfl⟩) hr.later hr.2.1 he ha
  have hnc : ∀ t, ((k.prog d).env t).NoCancel := by
    obtain ⟨P, Q, ts, F', z, W⟩ := V.play; exact W.noCancel
  obtain ⟨z, hz, hC⟩ : ∃ z : Thread k → State, (∀ t, Run (env k d t) (env k d t).start (runs t) (z t)) ∧ ((k.prog d).Complete runs → ∀ t, Exited (env k d t) (z t)) := by
    by_cases hC : (k.prog d).Complete runs
    · have : ∀ t, ∃ s, Run (env k d t) (env k d t).start (runs t) s ∧ Exited (env k d t) s := hC.run (hC.not_cancels hnc)
      choose z hz hx using this
      exact ⟨z, hz, fun _ => hx⟩
    · choose z hz using hr.1
      exact ⟨z, hz, fun h => (hC h).elim⟩
  obtain ⟨P, Q, ts, F', W, hb⟩ := V.play_of z fun t => ⟨[], hz t, by simp, .inl rfl⟩
  have hP := fun t => (W.whole he t).2
  refine ⟨P, Q, ts, F', z, W, hP, fun t => hP t ▸ hb t, fun hc => ?_⟩
  have hx := hC hc
  have key t : F' t = [] := by
    rcases W.open_ he t with ⟨r, y, h1⟩ | ⟨-, h1⟩
    · have := hx t
      unfold Valid at h1; unfold Exited at this; rw [this] at h1; exact h1.elim
    · exact h1
  exact ⟨key, hx, fun t r hr => (W.L t).path.passes r (by rw [hP]; exact hr), hz⟩

/-- **Every admitted execution of runs is right.** -/
theorem admitted (h : Setup k d) {runs : Thread k → List Rec} (hr : (k.prog d).Runs runs) {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E} (he : (k.prog d).Executes runs G) (ha : G.Admitted) :
    (∀ t, (runs t).length ≤ bound h) ∧ ¬G.Wrong ∧ ((k.prog d).Complete runs → ¬G.Faulty) := by
  obtain ⟨P, Q, ts, F', z, W, hP, hb, hL⟩ := plays h hr he ha
  exact ⟨hb, (W.right he hr hP hL).2⟩
end Lachesis.MoeGemmSecond
