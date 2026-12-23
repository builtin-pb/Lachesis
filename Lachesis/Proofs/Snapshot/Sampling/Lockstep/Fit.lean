import Proofs.Snapshot.Sampling.Lockstep.Along

/-! # A thread in view takes a step the machine allows -/
namespace Lachesis.Lockstep.View
open Front Project Exec Phased

variable {ℓ : KLaunch} {d : KDecoded} {v : View ℓ d} (plain : Plain d) (whole : ℓ.nthreads % 32 = 0) {c : Fin ℓ.nctas}
  {C : Cfg ℓ.nthreads} {cnt base : Fin ℓ.nthreads → Nat} {n p : Nat} {u : Fin ℓ.nthreads} {r : StepOut Loc}

theorem Along.entered (A : v.Along c C cnt base n) (hu : cnt u ≤ v.front (c, u)) : ∃ u, base u ≤ v.front (c, u) :=
  ⟨u, (A.le u).trans hu⟩

/-- A thread's meetings, a failed one counted, never fall, and rise at a meeting. -/
theorem rising {t : Thread ℓ} {i : Nat} (hr : (v.rs t)[i]? = some r) :
    (v.st t i).meets + (v.st t i).fault.toNat ≤ (v.st t (i + 1)).meets + (v.st t (i + 1)).fault.toNat ∧
    ((∃ l o ins, Meets r l o ins) → 0 < (v.st t (i + 1)).meets + (v.st t (i + 1)).fault.toNat) := by
  rcases (v.run t).step hr with h | ⟨-, rfl, hp⟩
  swap
  · refine ⟨by change (v.st t i).meets + _ ≤ ((v.run t).st (i + 1)).meets + ((v.run t).st (i + 1)).fault.toNat; rw [hp.1]; simp [TState.clearFault], ?_⟩
    rintro ⟨_, _, _, _, h, -⟩; simp at h
  · have hf := h.fault
    cases hz : (v.st t (i + 1)).fault
    · constructor
      · have : (v.st t i).meets ≤ (v.st t (i + 1)).meets := meets_le (d := d) (c := t.1) (t := t.2) h hz
        have hf : (v.st t i).fault = false := hf
        simp [hf, this]
      · rintro ⟨l, o, ins, hm⟩
        have := (Meets.counted (d := d) (c := t.1) (t := t.2) h hm).2.2 hz
        have : (v.st t (i + 1)).meets = (v.st t i).meets + 1 := this
        omega
    · have : (v.st t (i + 1)).meets = (v.st t i).meets := Warp.fault_meets h hz
      have hf : (v.st t i).fault = false := hf
      simp [hf, this]

include plain in
/-- A load before its thread's first meeting is in view. -/
theorem early {t : Thread ℓ} {i : Nat} (hr : (v.rs t)[i]? = some r) (hm : (v.st t i).meets = 0) {fp : List Loc} {kd : Kind}
    (ha : Acc r fp kd) : i < v.front t := by
  by_contra! far
  have lt := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨k, j, a, ha', hb, -⟩ := v.halt t (by omega)
  obtain ⟨r', hr', hx⟩ := Option.bind_eq_some_iff.mp ha'
  have meets : ∃ l o ins, Meets r' l o ins :=
    let ⟨_, _, ⟨o, ins, h⟩, _⟩ := waits (v.shape plain hr') hx hb; ⟨_, o, ins, h⟩
  rcases far.lt_or_eq with far | far
  swap
  · rw [far, hr] at hr'; cases hr'
    obtain ⟨l, o, ins, st, hs, hm⟩ := meets
    have sh := v.shape plain hr
    cases sh with
    | data h => cases List.mem_singleton.mp hs; cases h _ hm
    | _ => exact absurd ha (by cases kd <;> simp [Acc, meetRec, barRec])
  have up : ∀ m, v.front t + 1 + m ≤ i → 0 < (v.st t (v.front t + 1 + m)).meets + (v.st t (v.front t + 1 + m)).fault.toNat := by
    intro m
    induction m with
    | zero => exact fun _ => (rising hr').2 meets
    | succ m ih =>
      intro h
      have hrm := List.getElem?_eq_getElem (l := v.rs t) (show v.front t + 1 + m < _ by omega)
      exact (ih (by omega)).trans_le (rising hrm).1
  have := up (i - (v.front t + 1)) (by omega)
  rw [show v.front t + 1 + (i - (v.front t + 1)) = i by omega, hm] at this
  have hf : (v.st t i).fault = false := (((v.run t).step hr).valid ha.ne).fault
  simp [hf] at this

include plain in
/-- **Every step of a thread is honest**: what it reads of its parameters before its first meeting is the launch's. -/
theorem honest (v : View ℓ d) (t : Thread ℓ) (i : Nat) (r : StepOut Loc) (hr : (v.rs t)[i]? = some r) :
    Honest ℓ d (v.st t i) r := by
  intro hm st hs fp sem w hw ne param n hn
  have ha : Acc r fp .read := ⟨st, hs, _, _, hw⟩
  have live := early plain hr hm ha
  obtain ⟨e, acc, rfl⟩ := v.loaded plain hr hs hw live
  refine (v.returns acc (by simp) hn.1 fun w' l hrf j hj => ?_).1
  have hl := List.mem_of_getElem? hj
  obtain ⟨hw', -, hwl, -⟩ := v.admitted.wf.rf_wf w' l e hrf
  rcases v.data plain hwl ⟨_, acc.near l hl⟩ with ⟨l', h⟩ | ⟨t', j', fp', k', hb⟩
  · have hll : l = l' := by simpa [Exec.In, Exec.fp, h] using hwl
    subst hll
    refine ⟨0, by simp [Exec.fp, h], ?_⟩
    rw [show v.G.wv w' = ℓ.init d l by simp [Exec.wv, h], hn.2 j l hj]
    simp [byteAt, Val.part, bits]
  · exact (hb.open_ (hb.writes.mp hw') l (hb.mem.mp hwl) (param l hl)).elim

include plain in
/-- A write in a record is one its thread's steps may make. -/
theorem may (v : View ℓ d) {t : Thread ℓ} {j : Nat} {l : Loc} (h : v.Wrote t j l) :
    May (Honest ℓ d) (ℓ.env d t.1 t.2) false (ℓ.env d t.1 t.2).start l := by
  obtain ⟨r, fp, k, hr, ha, hk, hl⟩ := h
  have := tape_may (v.run t) plain (v.honest plain t) (Nat.zero_le j) (free := false) (by simp) hr ha hk hl
  rwa [(v.run t).start] at this

include plain in
/-- A read of a phase no write of the phase can meet. -/
theorem Along.still (A : v.Along c C cnt base n) (can : Can d c p C) (hu : (C.st u).pc = p) (live : cnt u < v.front (c, u))
    (hr : (v.rs (c, u))[cnt u]? = some r) (hv : Valid (ℓ.env d c u) (C.st u) r (v.st (c, u) (cnt u + 1)))
    {fp : List Loc} (ha : Acc r fp .read) :
    (∀ t' j, t'.1 = c → (t' = (c, u) → j ≤ cnt u) → rnd (v.rs t') j = n → ∀ l ∈ fp, ¬v.Wrote t' j l) ∧
    ∀ t' j, t'.1 ≠ c → ∀ l ∈ fp, ¬v.Wrote t' j l := by
  have round := A.round (A.entered live.le)
  constructor
  · rintro ⟨c', w⟩ j hc hj hn l hl ⟨r', fp', k', hr', ha', hk, hl'⟩
    obtain rfl : c' = c := hc
    obtain ⟨-, hs, hb, least⟩ := round w
    by_cases same : w = u
    · subst same
      have hj := hj rfl
      rcases hj.lt_or_eq with lt | rfl
      · have := can.log w hu r _ hv fp .read ha w fp' k' ((A.log w fp' k').1 j (least j hn) lt (by omega) ⟨r', hr', ha'⟩)
        rcases this with h | ⟨h, -⟩ | ⟨-, _, -, h⟩ | ⟨-, -, _, _, h⟩
        · exact h l hl' hl
        · exact hk h
        · cases h
        · cases h
      · obtain rfl := Option.some.inj (hr.symm.trans hr')
        exact hk (acc_read plain hv ha ha')
    · refine can.quiet u hu r _ hv fp ha l hl w same ?_
      rw [← hs]
      exact tape_may (v.run (c', w)) plain (v.honest plain (c', w)) (least j hn) (fun _ => hb.trans hn.symm) hr' ha' hk hl'
  · exact fun t' j hc l hl wr => can.apart u hu r _ hv fp .read ha l hl t' hc (v.may plain wr)

theorem _root_.Lachesis.Lockstep.Can.ready (can : Can d c p C) (hu : (C.st u).pc = p) :
    ∃ r z, Valid (ℓ.env d c u) (C.st u) r z :=
  let ⟨r, z, h, _⟩ := can.step u hu; ⟨r, z, h⟩

/-- The step of a thread in view, from the machine's state: where the machine has one, the thread has not failed. -/
theorem Along.took (A : v.Along c C cnt base n) (ready : ∃ r z, Valid (ℓ.env d c u) (C.st u) r z) (here : cnt u ≤ v.front (c, u))
    (hr : (v.rs (c, u))[cnt u]? = some r) : Valid (ℓ.env d c u) (C.st u) r (v.st (c, u) (cnt u + 1)) := by
  have := (v.run (c, u)).step hr
  rw [show (v.run (c, u)).st (cnt u) = C.st u from A.here u here] at this
  obtain ⟨r', z, h⟩ := ready
  exact this.resolve_right fun no => no.1.2 _ _ h

include plain whole in
/-- **A lane of the warp in view offers what the machine says.** -/
theorem Along.offered (A : v.Along c C cnt base n) (can : Can d c p C) (hu : (C.st u).pc = p) (live : cnt u < v.front (c, u))
    (hr : (v.rs (c, u))[cnt u]? = some r) {i : Instr Reg} (hc : d.body[p]? = some (none, i)) (hm : i.mask.isSome)
    {x : Nat} {ins : Offers}
    (first : (r.own[0]?).bind (·[0]?) = some (.meet ((ℓ.env d c u).meet (C.st u).meets) ⟨p, x⟩ ins))
    (waits : (v.st (c, u) (cnt u + 1)).fault = false → ∃ w, (r.own[1]?).bind (·[0]?) =
      some (.acc ⟨[(ℓ.env d c u).meet (C.st u).meets], .read .weak (.wait (.reached (ℓ.env d c u).peers)) w⟩))
    {q : Fin 32} {o : Offer} (ho : ins q = some o) : offers ℓ d c C.st u q = some o := by
  have at0 : ownAt v.rs (c, u) (cnt u) 0 0 = some (.meet (.meet c (u.val / 32) (C.st u).meets) ⟨p, x⟩ ins) := by
    rw [ownAt, hr]; exact first
  obtain ⟨⟨c', w⟩, i', k', j', y, hown, lane⟩ := (v.met (c, u) (cnt u) 0 0 _ _ ins at0 q o).mp ho
  obtain ⟨r', hr', hx⟩ := Option.bind_eq_some_iff.mp hown
  have hin : Meets r' (.meet c (u.val / 32) (C.st u).meets) o y := by
    obtain ⟨st, h1, h2⟩ := Option.bind_eq_some_iff.mp hx
    exact ⟨st, List.mem_of_getElem? h1, List.mem_of_getElem? h2⟩
  have real : Valid (ℓ.env d c' w) (v.st (c', w) i') r' (v.st (c', w) (i' + 1)) :=
    ((v.run (c', w)).step hr').valid (meets_ne hin)
  obtain ⟨hl, -, -⟩ := Meets.counted real hin
  have hl : Loc.meet c (u.val / 32) (C.st u).meets = .meet c' (w.val / 32) (v.st (c', w) i').meets := hl
  obtain ⟨hcc, hww, hmm⟩ := Loc.meet.inj hl
  obtain rfl : c = c' := Fin.ext hcc
  have hw := (can.warp _ _ hc hm).2 u w hww hu
  have lv : (C.st w).meets = (C.st u).meets := (A.level u w hww).symm
  have one {a b : Nat} {k k' j j' : Nat} {o o' y y'}
      (h : ownAt v.rs (c, w) a k j = some (.meet (.meet c (u.val / 32) (C.st u).meets) o y))
      (h' : ownAt v.rs (c, w) b k' j' = some (.meet (.meet c (u.val / 32) (C.st u).meets) o' y')) : a = b :=
    Warp.meet_record (fun a b h => by simpa [Warp.env_meet] using h) (v.later (c, w)) h h'
  -- the lane's record is not past its front
  have near : i' ≤ v.front (c, w) := by
    by_contra! far
    have short : v.front (c, w) < (v.rs (c, w)).length := far.trans (List.getElem?_eq_some_iff.mp hr').1
    obtain ⟨k, j, z, hz, no⟩ := v.halt _ short
    rcases v.clean with all | nf
    · obtain ⟨e, he⟩ := all hz
      exact no.2 ⟨e, Prog.ev_own v.index.atName he hz⟩
    obtain ⟨g, hg⟩ := waits (nf (c, u) (cnt u) live)
    obtain ⟨b, -, hb⟩ := v.event hr hg live
    rw [show (ℓ.env d c u).peers = 32 from Warp.peers (d := d) whole (c, u)] at hb
    obtain ⟨-, -, -, a, ⟨i'', k'', _, _, ha, j'', _, _, hj⟩, -⟩ := Warp.joined (u := (c, w)) whole v.later v.index.part.events
      v.covered v.admitted hb rfl hww.symm
    obtain rfl := one hown hj
    exact absurd (v.reached ha (by simp [Exec.obj, Exec.acc?, ha, Op.obj, Op.mapR, Upd.obj])
      (by simp [Exec.Reads, Exec.acc?, ha, Op.reads, Op.mapR])) (Nat.not_le.mpr far)
  have eq : i' = cnt w := by
    rcases Nat.lt_trichotomy i' (cnt w) with lt | h | gt
    · have := A.counted w i' r' _ _ _ lt near hr' hin
      omega
    · exact h
    · have lw : cnt w < v.front (c, w) := by omega
      have hrw := List.getElem?_eq_getElem (l := v.rs (c, w)) (lw.trans_le (v.inside _))
      have hvw := A.took (can.ready hw) lw.le hrw
      obtain ⟨x', ins', -, -, -, first', -⟩ := meeting plain hvw (by rw [hw]; exact hc) hm
      have at' : ownAt v.rs (c, w) (cnt w) 0 0 = some (.meet (.meet c (u.val / 32) (C.st u).meets) ⟨(C.st w).pc, x'⟩ ins') := by
        rw [ownAt, hrw, hww, ← lv]; exact first'
      exact one hown at'
  subst eq
  have hvw := A.took (can.ready hw) near hr'
  obtain ⟨x', ins', hoff, -, all, -, -⟩ := meeting plain hvw (by rw [hw]; exact hc) hm
  have idx : 32 * (u.val / 32) + q.val = w.val := by
    have : w.val % 32 = q.val := congrArg Fin.val lane
    omega
  have := (all _ _ _ hin).2.1
  subst this
  unfold offers
  rw [dite_eq_left (by rw [idx]; exact w.isLt)]
  simp only [idx]
  exact hoff

include plain whole in
/-- **A thread in view takes a step the machine allows.** -/
theorem Along.fit (A : v.Along c C cnt base n) (can : Can d c p C) (hu : (C.st u).pc = p) (live : cnt u < v.front (c, u)) :
    ∃ r, (v.rs (c, u))[cnt u]? = some r ∧ Valid (ℓ.env d c u) (C.st u) r (v.st (c, u) (cnt u + 1)) ∧
      Fits d c C u r ∧ (v.st (c, u) (cnt u + 1)).fault = false ∧ ∀ e fp, v.Access e (c, u) (cnt u) fp .read → v.Fed e := by
  have hr := List.getElem?_eq_getElem (l := v.rs (c, u)) (live.trans_le (v.inside _))
  generalize (v.rs (c, u))[cnt u]'_ = r at hr
  have hv := A.took (can.ready hu) live.le hr
  have he := A.entered live.le
  have hn : rnd (v.rs (c, u)) (cnt u) = n := A.flat he u _ (A.le u) le_rfl (by omega)
  refine ⟨r, hr, hv, ?_⟩
  -- a load of this record, and what it returns
  have loaded {e fp} (acc : v.Access e (c, u) (cnt u) fp .read) : ∃ m, v.G.rv e = .num m ∧ v.Fed e ∧ Holds C.mem fp m := by
    obtain ⟨r1, h1, ha⟩ := acc.acc
    rw [hr] at h1; cases h1
    obtain ⟨r', z, h', fit, -⟩ := can.step u hu
    obtain ⟨st', hs', sem', w', hm'⟩ := acc_same plain hv h' ha
    obtain ⟨m, -, holds⟩ := fit.loads st' hs' fp sem' w' hm'
    obtain ⟨quiet, apart⟩ := A.still plain can hu live hr hv ha
    have := v.load plain acc holds (fun l _ => by rw [hn]; exact A.mem he l)
      (fun t' j h1 h2 h3 => quiet t' j h1 h2 (h3.trans hn)) apart
    exact ⟨m, this.1, this.2, holds⟩
  suffices (∀ l o ins, Meets r l o ins → ins = offers ℓ d c C.st u) ∧ (v.st (c, u) (cnt u + 1)).fault = false from
    ⟨⟨fun st hs fp sem w hm => ?_, fun st hs l o ins hm => this.1 l o ins ⟨st, hs, hm⟩⟩, this.2,
      fun e fp acc => let ⟨_, _, h, _⟩ := loaded acc; h⟩
  · obtain ⟨e, acc, hw⟩ := v.loaded plain hr hs hm live
    obtain ⟨m, h1, -, holds⟩ := loaded acc
    exact ⟨m, hw.symm.trans h1, holds⟩
  by_cases coll : ∃ g i, d.body[p]? = some (g, i) ∧ i.mask.isSome
  · obtain ⟨g, i, hc, hm⟩ := coll
    obtain rfl := (can.warp g i hc hm).1
    obtain ⟨x, ins, -, -, all, first, good⟩ := meeting plain hv (by rw [hu]; exact hc) hm
    rw [hu] at first good
    have some_ := fun q o => A.offered plain whole can hu live hr hc hm first (fun h => (good (.inr h)).1) (q := q) (o := o)
    obtain ⟨⟨w, wait⟩, clear⟩ := good (.inl fun q o ho => by
      have := some_ q o ho
      unfold offers at this
      split at this
      · rename_i lt
        set w : Fin ℓ.nthreads := ⟨_, lt⟩
        have hww : u.val / 32 = w.val / 32 := by simp [w]; omega
        have hw := (can.warp _ _ hc hm).2 u w hww hu
        obtain ⟨r', z, h', -⟩ := can.step w hw
        obtain ⟨x', _, hoff, bar, -⟩ := meeting plain h' (by rw [hw]; exact hc) hm
        have := Option.some.inj (hoff.symm.trans this)
        subst this
        exact ⟨hw, fun hb => bar (by rw [hw]; exact hb)⟩
      · cases this)
    obtain ⟨b, -, hb⟩ := v.event hr wait live
    rw [show (ℓ.env d c u).peers = 32 from Warp.peers (d := d) whole (c, u)] at hb
    have full := Warp.instance_full whole v.later v.met v.index.part.events v.covered v.admitted
      (t := (c, u)) (i := cnt u) (k := 0) (j := 0) (by rw [ownAt, hr]; exact first) hb
    refine ⟨fun l o ins' h => ?_, clear full⟩
    rw [(all l o ins' h).2.2]
    funext q
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (full q)
    rw [ho, some_ q o ho]
  · refine ⟨fun l o ins h => ?_, ?_⟩
    · obtain ⟨-, ⟨g, i, hc, hm⟩, -⟩ := Meets.counted hv h
      exact (coll ⟨g, i, by rw [← hu]; exact hc, hm⟩).elim
    · by_contra hf
      obtain ⟨g, i, _, _, hc, hm, -⟩ := Warp.step_fault hv (by simpa using hf)
      exact coll ⟨g, i, by rw [← hu]; exact hc, hm⟩

end Lachesis.Lockstep.View
