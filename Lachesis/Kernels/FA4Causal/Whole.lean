import Kernels.FA4Causal.Play

/-! # Whole executions: no thread comes to a line without a step -/

namespace Lachesis.FA4Causal
open Front Flow Exec

variable {k : KLaunch} {d : KDecoded} {q : Call} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E}

/-- The threads on their plans, to states given. -/
theorem View.play_of (V : View k d q pre runs H) (z : Thread k → State) (hz : ∀ t, ∃ tl, Run (env k d t) (env k d t).start (pre t) (z t) ∧ runs t = pre t ++ tl ∧ (tl = [] ∨ Prog.Past (env k d t) (pre t) (z t) tl)) :
    ∃ P Q ts F', Play k d q pre runs H P Q ts F' z ∧ ∀ t, (P t).length ≤ enough q + 400 := by
  have key (t : Thread k) : ∃ p post ts F', Lane k d q pre runs t p post ts F' (z t) ∧ p.length ≤ enough q + 400 := by
    obtain ⟨tl, hr, he, ht⟩ := hz t
    by_cases hne : runs t = []
    · have h0 : pre t = [] := (List.append_eq_nil_iff.1 (he.symm.trans hne)).1
      rw [h0] at hr
      have h : z t = (env k d t).start := hr
      exact ⟨[], [], [], plan q runs t, ⟨by rw [h0]; rfl, ⟨⟨rfl, rfl⟩, by simp⟩, .live (h ▸ progress_at V.set t), by rw [h0, h]; rfl, tl, he, ht⟩, Nat.zero_le _⟩
    · obtain ⟨p, post, ts, F', h1, h0, h2, h3⟩ := follow (follows (t := t) V.set (world_lawful V.set V.sched t hne)) hr
      exact ⟨p, post, ts, F', ⟨h1, h2, h3, hr, tl, he, ht⟩, h0⟩
  choose P Q ts F' L hl using key
  exact ⟨P, Q, ts, F', ⟨V, L⟩, hl⟩

/-- What an execution of the runs has of each unit. -/
theorem units_of (he : (k.prog d).Executes runs H) {i0 : E} {t : Thread k} {i n j : Nat} {r : Rec} {y : Ev Loc} {b0 : Access Loc Nat .unit} (h0 : H.ev i0 = .own t (t, i) 0 y) (hr : (runs t)[i]? = some r) (hy : r.own[0]? = some [y]) (hb : (r.unit[n]?).bind (·[j]?) = some b0) :
    ∃ e b, H.ev e = .unit i0 b ∧ b.fp = b0.fp ∧ (∀ s q v, b0.op = .read s q v → b.op = .read s q v) ∧ (∀ s n, b0.op = .write s n → b.op = .write s n) ∧ ∀ s q w v, b0.op = .rmw s q w v → b.op = .rmw s q w v := by
  obtain ⟨name, hi, hcov, hn, -⟩ := id he
  have hu0 : ∃ us, r.unit[n]? = some us := Option.isSome_iff_exists.1 (by cases h : r.unit[n]? <;> simp [h] at hb ⊢)
  obtain ⟨e, he1⟩ := hcov (.unit t i n j) (by simp only [Prog.evAt, hr, Option.bind_some, hb]; rfl)
  obtain ⟨i1, b, hev, hi1, hbb⟩ := Prog.unit_ev hn he1 hr hb
  -- the unit's issuer is the one event of the record's first stage
  have h1 := hn i1
  rw [hi1] at h1
  simp only [Prog.evAt, ownAt, hr, Option.bind_some, hy, Option.map_eq_some_iff] at h1
  obtain ⟨y1, h1, h2⟩ := h1
  have hn0 : n = 0 := by rcases n with _ | n <;> [rfl; simp at h1]
  subst hn0
  have hii : i1 = i0 := by
    obtain ⟨i2, j2, h4, h3, h5⟩ := Prog.own_name hn h0
    cases h4
    have : j2 = 0 := by simp only [ownAt, hr, Option.bind_some, hy] at h5; rcases j2 with _ | j2 <;> [rfl; simp at h5]
    subst this
    exact hi (hi1.trans h3.symm)
  subst hii
  have hf := congrArg Access.fp hbb
  have ho := congrArg Access.op hbb
  simp only at hf ho
  refine ⟨e, b, hev, hf, ?_, ?_, ?_⟩ <;> generalize b.op = o at ho ⊢
  · rintro s q v h; rw [h] at ho; cases o <;> simp [Op.mapR] at ho ⊢; exact ho
  · rintro s n h; rw [h] at ho; cases o <;> simp [Op.mapR] at ho ⊢; exact ho
  · rintro s q w v h; rw [h] at ho; cases o <;> simp [Op.mapR] at ho ⊢; exact ho

theorem view_all (h : Setup k d q) (ht : ∀ t, ∃ s tl, Run (env k d t) (env k d t).start (pre t) s ∧ runs t = pre t ++ tl ∧ (tl = [] ∨ Prog.Past (env k d t) (pre t) s tl)) (hl : ∀ t, Prog.Later (env k d t) (env k d t).start (runs t))
    (hm : (k.prog d).Met runs) (hs : (k.prog d).Scheduled runs) (he : (k.prog d).Executes runs H) (ha : H.Admitted) : View k d q pre runs H where
  set := h
  tails := ht
  later := hl
  met := hm
  sched := hs
  he := he.upTo
  ha := ha
  back _ := fun _ h => he.own_event h
  units := units_of he
  all := .inr fun h => he.own_event h

namespace Play
variable {P Q : Thread k → List Rec} {ts : Thread k → List (Option Item)} {F' : Thread k → List Item} {z : Thread k → State}
  (W : Play k d q pre runs H P Q ts F' z)
include W

/-- Where all is done, nothing is wrong on any path. -/
theorem all_done (hX : (k.prog d).Executes runs H) (t : Thread k) : Q t = [] ∧ P t = pre t := by
  have hE := (W.L t).ends
  have he := (W.L t).eq
  suffices Q t = [] by rw [this, List.append_nil] at he; exact ⟨this, he.symm⟩
  generalize hQ : Q t = q' at hE
  generalize hF : F' t = f at hE
  cases hE with
  | live | over => rfl
  | @untold r rs F h o =>
    exfalso
    obtain ⟨tl, he', -⟩ := (W.L t).tail
    have h1 : (runs t)[(P t).length]? = some r := by rw [he', he, hQ]; simp
    refine o fun st hst fp v hm hfix a hi => ?_
    obtain ⟨k1, hk⟩ := List.mem_iff_getElem?.1 hst
    obtain ⟨j1, hj1⟩ := List.mem_iff_getElem?.1 hm
    obtain ⟨e, hev⟩ := hX.own_event (t := t) (i := (P t).length) (k := k1) (j := j1) (x := .acc ⟨fp, .read .weak .ret v⟩) (by simp [ownAt, h1, hk, hj1])
    exact W.V.heard hev hfix hi
  | wrong hx ho hb =>
    exact (truth W.V W.L _ t.1 t _ _ _ _ rfl hQ hF ho (Nat.lt_succ_self _) (counts_of W.V W.L hQ hF ho (Nat.lt_succ_self _) (.inr fun h => hX.own_event h))).elim

theorem open_ (hX : (k.prog d).Executes runs H) (t : Thread k) : (∃ r y, Valid (env k d t) (z t) r y) ∨ Exited (env k d t) (z t) ∧ F' t = [] := by
  have hE := (W.L t).ends
  rw [(W.all_done hX t).1] at hE
  generalize hF : F' t = f at hE
  cases hE with
  | live hv => exact .inl hv
  | over hx => exact .inr ⟨hx, rfl⟩
end Play

/-- **No thread comes to a line without a step.** -/
theorem defined (h : Setup k d q) : ¬(k.prog d).Undefined := by
  intro hu
  obtain ⟨pre, rs, hi, -, hb, E, G, he, ha, hf⟩ := hu.cut
  choose s tail hp he' hl _ using hb
  obtain ⟨P, Q, ts, F', W, -⟩ := (view_all h (fun t => ⟨s t, tail t, hp t, he' t, hl t⟩) hi.1 hi.2.1 hi.2.2 he ha).play_of s fun t => ⟨tail t, hp t, he' t, hl t⟩
  obtain ⟨t, r, hm, st, hst, hx⟩ := he.failed_iff.1 hf
  have hpre := (W.all_done he t).2.symm
  have h0 : tail t = [] := ((W.L t).clean hpre (hl t)).resolve_right fun ⟨hn, _⟩ => by
    rcases W.open_ he t with ⟨r, y, h⟩ | ⟨h, -⟩
    · exact hn.2 r y h
    · exact hn.1 h
  rw [he', h0, List.append_nil, hpre] at hm
  exact Bool.noConfusion (((W.L t).path.passes r hm).symm.trans (StepOut.fails_iff.2 ⟨st, hst, hx⟩))

/-- Runs that are complete: each thread that runs at all comes to its end, and a block runs whole or not at all. -/
structure Done (k : KLaunch) (d : KDecoded) (runs : Thread k → List Rec) (F' : Thread k → List Item) (z : Thread k → State) : Prop where
  over : ∀ t, runs t ≠ [] → F' t = [] ∧ Exited (env k d t) (z t)
  all : ∀ t u : Thread k, t.1 = u.1 → runs t ≠ [] → runs u ≠ []

/-- The threads' paths in an admitted execution of runs, each to its end where the runs are complete. -/
theorem plays (h : Setup k d q) (hr : (k.prog d).Runs runs) (he : (k.prog d).Executes runs H) (ha : H.Admitted) :
    ∃ P Q ts F' z, Play k d q runs runs H P Q ts F' z ∧ (∀ t, P t = runs t) ∧ (∀ t, (runs t).length ≤ enough q + 400) ∧ (∀ t, Run (env k d t) (env k d t).start (runs t) (z t)) ∧ ((k.prog d).Complete runs → Done k d runs F' z) := by
  have V : View k d q runs runs H := view_all h (fun t => let ⟨s, hs⟩ := hr.1 t; ⟨s, [], hs, by simp, .inl rfl⟩) hr.later hr.2.1 hr.2.2 he ha
  obtain ⟨z, hz, hzx⟩ : ∃ z : Thread k → State, (∀ t, Run (env k d t) (env k d t).start (runs t) (z t)) ∧ ∀ t, (∃ s, Run (env k d t) (env k d t).start (runs t) s ∧ Exited (env k d t) s) → Exited (env k d t) (z t) := by
    have key (t : Thread k) : ∃ s, Run (env k d t) (env k d t).start (runs t) s ∧ ((∃ s, Run (env k d t) (env k d t).start (runs t) s ∧ Exited (env k d t) s) → Exited (env k d t) s) := by
      by_cases hx : ∃ s, Run (env k d t) (env k d t).start (runs t) s ∧ Exited (env k d t) s
      · obtain ⟨s, h1, h2⟩ := hx; exact ⟨s, h1, fun _ => h2⟩
      · obtain ⟨s, h1⟩ := hr.1 t; exact ⟨s, h1, fun h => (hx h).elim⟩
    choose z hz using key
    exact ⟨z, fun t => (hz t).1, fun t => (hz t).2⟩
  obtain ⟨P, Q, ts, F', W, hb⟩ := V.play_of z fun t => ⟨[], hz t, by simp, .inl rfl⟩
  have hP := fun t => (W.all_done he t).2
  refine ⟨P, Q, ts, F', z, W, hP, fun t => hP t ▸ hb t, hz, fun hc => ⟨fun t ht => ?_, fun t u hu ht hu' => ?_⟩⟩
  · obtain ⟨s, h1, h2⟩ := hc t
    have hx := hzx t ⟨s, h1, h2.resolve_right fun ⟨t', i, h⟩ => ht ((hr.2.2.2.2 _ _ _ h).2 t rfl)⟩
    rcases W.open_ he t with ⟨r, y, hv⟩ | ⟨-, h3⟩
    · have hx' := hx
      unfold Valid at hv; unfold Exited at hx'; rw [hx'] at hv; exact hv.elim
    · exact ⟨h3, hx⟩
  · obtain ⟨s, h1, h2⟩ := hc u
    rw [hu'] at h1
    obtain rfl : s = (env k d u).start := h1
    rcases h2 with h2 | ⟨t', i, h⟩
    · obtain ⟨r, y, hv⟩ := progress_at h u
      unfold Valid at hv; unfold Exited at h2; rw [h2] at hv; exact hv
    · exact ht ((hr.2.2.2.2 _ _ _ h).2 t (congrArg (fun x : Fin k.nctas => (k.prog d).clu x.val) hu))
end Lachesis.FA4Causal
