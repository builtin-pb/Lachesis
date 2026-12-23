import Proofs.Snapshot.Sampling.Lockstep.Tick

/-! # What a phase leaves in memory -/
namespace Lachesis.Lockstep.View
open Front Project Exec Phased

variable {ℓ : KLaunch} {d : KDecoded} {v : View ℓ d} (plain : Plain d) {c : Fin ℓ.nctas} {n : Nat} {l : Loc} {a b w : v.E}

/-- **Two accesses of a byte that do not clash**: one reads, its thread's own where the other writes; or both write one value to the
same bytes, or both update them. -/
theorem _root_.Lachesis.Lockstep.Compat.meet {N : Nat} {u w : Fin N} {fp fp' : List Loc} {k k' : Kind}
    (h : Compat u fp k w fp' k' ∨ Compat w fp' k' u fp k) (hl : l ∈ fp) (hl' : l ∈ fp') :
    k = .read ∨ k' = .read ∧ u = w ∨ fp' = fp ∧ ((∃ n, k = .write n ∧ k' = .write n) ∨ (∃ x m, k = .atom x m) ∧ ∃ x m, k' = .atom x m) := by
  unfold Compat at h
  grind

/-- The phase-`n` accesses of a CTA clash with none of each other. -/
def Peace (v : View ℓ d) (c : Fin ℓ.nctas) (n : Nat) : Prop := ∀ {a b : v.E} {u w : Fin ℓ.nthreads} {i j fp k fp' k'},
  v.Access a (c, u) i fp k → v.Access b (c, w) j fp' k' → rnd (v.rs (c, u)) i = n → rnd (v.rs (c, w)) j = n →
    Compat u fp k w fp' k' ∨ Compat w fp' k' u fp k

theorem finite (v : View ℓ d) (l : Loc) : {w | v.G.Writes w ∧ v.G.In w l}.Finite := by
  refine (v.index.part.events.finite_noninitial.union (t := {w | v.G.IsInit w ∧ v.G.In w l}) ?_).subset fun w hw => ?_
  · refine Set.Subsingleton.finite ?_
    rintro a ⟨⟨la, va, ha⟩, hla⟩ b ⟨⟨lb, vb, hb⟩, hlb⟩
    simp only [Exec.In, Exec.fp, ha, hb, List.mem_singleton] at hla hlb
    subst hla; subst hlb
    exact v.index.part.events.init_unique ha hb
  · by_cases hi : v.G.IsInit w
    · exact .inr ⟨hi, hw.2⟩
    · exact .inl hi

/-- Coherence on the writes of a byte is well founded, both ways. -/
theorem founded (v : View ℓ d) (l : Loc) :
    WellFounded (fun a b : {w | v.G.Writes w ∧ v.G.In w l} => v.G.co a b) ∧
    WellFounded (fun a b : {w | v.G.Writes w ∧ v.G.In w l} => v.G.co b a) := by
  have : Finite {w | v.G.Writes w ∧ v.G.In w l} := finite v l
  have ov (a b : {w | v.G.Writes w ∧ v.G.In w l}) : v.G.Overlap a b := ⟨l, a.2.2, b.2.2⟩
  have two (r : {w | v.G.Writes w ∧ v.G.In w l} → {w | v.G.Writes w ∧ v.G.In w l} → Prop) (trans : ∀ a b c, r a b → r b c → r a c)
      (irrefl : ∀ a, ¬r a a) : WellFounded r :=
    have : IsTrans _ r := ⟨trans⟩
    have : Std.Irrefl r := ⟨irrefl⟩
    Finite.wellFounded_of_trans_of_irrefl r
  exact ⟨two _ (fun a b c h h' => v.admitted.wf.co_trans _ _ _ h h' (ov a c)) fun a => v.admitted.wf.co_irrefl _,
    two _ (fun a b c h h' => v.admitted.wf.co_trans _ _ _ h' h (ov c a)) fun a => v.admitted.wf.co_irrefl _⟩

theorem last_exists (v : View ℓ d) (c : Fin ℓ.nctas) (n : Nat) (l : Loc) : ∃ x, v.Last c n l x := by
  obtain ⟨e, he⟩ := v.index.part.initial l
  have h0 : v.Past c n e l := ⟨by simp [Exec.Writes, he], by simp [Exec.In, Exec.fp, he], .inl ⟨_, _, he⟩⟩
  obtain ⟨⟨w, hw⟩, hp, hmin⟩ := (founded v l).2.has_min {w | v.Past c n w.1 l} ⟨⟨e, h0.1, h0.2.1⟩, h0⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hw.2
  exact ⟨_, w, j, hp, hj, rfl, fun w' hp' => hmin ⟨w', hp'.1, hp'.2.1⟩ hp'⟩

theorem Past.up {c n w l} (h : v.Past c n w l) {m : Nat} (le : n ≤ m) : v.Past c m w l :=
  ⟨h.1, h.2.1, h.2.2.imp_right fun ⟨t, i, fp, k, h1, h2, h3⟩ => ⟨t, i, fp, k, h1, h2, h3.trans_le le⟩⟩

/-- A write before the next round is of an earlier one, or the round's. -/
theorem Past.last (h : v.Past c (n + 1) w l) :
    v.Past c n w l ∨ ∃ (u : Fin ℓ.nthreads) (i : Nat) (fp : List Loc) (k : Kind), v.Access w (c, u) i fp k ∧ rnd (v.rs (c, u)) i = n := by
  rcases h.2.2 with hi | ⟨⟨c', u⟩, i, fp, k, ha, hc, lt⟩
  · exact .inl ⟨h.1, h.2.1, .inl hi⟩
  obtain rfl : c' = c := Fin.ext hc
  rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | eq
  · exact .inl ⟨h.1, h.2.1, .inr ⟨_, _, _, _, ha, rfl, lt⟩⟩
  · exact .inr ⟨u, i, fp, k, ha, eq⟩

include plain in
/-- A write of the phase covers every earlier one. -/
theorem Past.under {t : Thread ℓ} {i : Nat} {fp : List Loc} {k : Kind} (h : v.Past c n w l) (ha : v.Access a t i fp k)
    (hc : t.1 = c) (hn : rnd (v.rs t) i = n) (hk : k ≠ .read) (hl : l ∈ fp) : v.G.co w a := by
  have hwa := ha.writes.mpr hk
  have hla := ha.mem.mpr hl
  have ne : w ≠ a := by
    rintro rfl
    rcases h.2.2 with h | ⟨t', i', fp', k', h', hc', lt⟩
    · exact ha.not_init h
    · have := ha.turn; rw [h'.turn] at this; omega
  rcases h.2.2 with hi | ⟨t', i', fp', k', h', hc', lt⟩
  · exact v.admitted.wf.co_init _ _ hi hwa ⟨l, h.2.1, hla⟩ ne
  · exact v.admitted.co_of_cause h.1 hwa ⟨l, h.2.1, hla⟩ ne (v.cause plain h' ha (Fin.ext (by rw [hc', hc])) (by omega))

/-- What a write of a phase writes. -/
theorem Access.value {t : Thread ℓ} {i : Nat} {fp : List Loc} {m : Nat} (h : v.Access a t i fp (.write m)) : v.G.wv a = .num m := by
  obtain ⟨op, h, hd⟩ := h.ev
  cases hd; simp [Exec.wv, Exec.acc?, h, Op.mapR]

theorem Access.update {t : Thread ℓ} {i : Nat} {fp : List Loc} {x : Lockstep.Update} {k m : Nat} (h : v.Access a t i fp (.atom x k))
    (hr : v.G.rv a = .num m) : v.G.wv a = .num (updated x k m) := by
  obtain ⟨op, h, hd⟩ := h.ev
  cases hd
  simp only [Exec.rv, Exec.acc?, h, Op.mapR] at hr
  simp at hr; subst hr
  simp [Exec.wv, Exec.acc?, h, Op.mapR, Upd.eval, updated]

/-- Two updates of the same bytes are atomic with each other. -/
theorem Access.atomic {t t' : Thread ℓ} {i i' : Nat} {fp : List Loc} {x x' : Lockstep.Update} {k k' : Nat} (h : v.Access a t i fp (.atom x k))
    (h' : v.Access b t' i' fp (.atom x' k')) : v.G.AtomicWith a b := by
  obtain ⟨op, e, hd⟩ := h.ev
  obtain ⟨op', e', hd'⟩ := h'.ev
  cases hd; cases hd'
  refine .inl ⟨.inr ⟨?_, ?_⟩, ?_, fun _ _ => ⟨fun l => by rw [h.mem, h'.mem], by simp⟩⟩
  · simp [Exec.ScopeIncludes, Exec.scope?, Exec.acc?, e, Op.mapR, Op.scope?]
  · simp [Exec.ScopeIncludes, Exec.scope?, Exec.acc?, e', Op.mapR, Op.scope?]
  · rw [proxy_own e, proxy_own e']

/-- Write `a` is an update of the phase: of the bytes `fp`, by `x`. -/
def Update (v : View ℓ d) (c : Fin ℓ.nctas) (n : Nat) (fp : List Loc) (a : v.E) (x : Lockstep.Update) (k : Nat) : Prop :=
  ∃ t i, v.Access a t i fp (.atom x k) ∧ t.1 = c ∧ rnd (v.rs t) i = n

/-- **Update `a` leaves a fold of the phase's updates so far**: number `m`, with every property the updates keep and that the
number `n0` before them, or any of them up to `a`, gives. -/
structure Folded (v : View ℓ d) (c : Fin ℓ.nctas) (n : Nat) (fp : List Loc) (n0 : Nat) (a : v.E) (m : Nat) : Prop where
  num : v.G.wv a = .num m
  lt : m < 2 ^ (8 * fp.length)
  fold : ∀ P : Nat → Prop, (∀ a x k, v.Update c n fp a x k → ∀ m, P m → P (updated x k m)) →
    (P n0 ∨ ∃ a' x k, v.Update c n fp a' x k ∧ (∀ m, P (updated x k m)) ∧ (a' = a ∨ v.G.co a' a)) → P m
  fed : v.Fed a

section
variable (peace : Peace v c n)

include peace in
/-- A write of the phase meeting an update is an update of the same bytes. -/
theorem atom_of {t t' : Thread ℓ} {i i' : Nat} {fp fp' : List Loc} {x : Lockstep.Update} {k : Nat} {k' : Kind}
    (h : v.Access a t i fp (.atom x k)) (h' : v.Access b t' i' fp' k') (hc : t.1 = c) (hc' : t'.1 = c)
    (hn : rnd (v.rs t) i = n) (hn' : rnd (v.rs t') i' = n) (hk : k' ≠ .read) (hl : l ∈ fp) (hl' : l ∈ fp') :
    fp' = fp ∧ ∃ x' m', k' = .atom x' m' := by
  obtain ⟨c1, u⟩ := t; obtain ⟨c2, w⟩ := t'
  obtain rfl : c1 = c := hc
  obtain rfl : c2 = c1 := hc'
  rcases Compat.meet (peace h h' hn hn') hl hl' with q | ⟨q, -⟩ | ⟨e, ⟨_, q, -⟩ | ⟨-, q⟩⟩
  · cases q
  · exact absurd q hk
  · cases q
  · exact ⟨e, q⟩

include plain peace in
/-- **What the phase's updates leave**, by induction along their order. -/
theorem updates {mem : Loc → Val} (hm : ∀ l, v.Last c n l (byteAt (mem l) 0)) {fp : List Loc} (ne : fp ≠ []) {n0 : Nat}
    (h0 : Holds mem fp n0)
    (apart : ∀ t' j, t'.1 ≠ c → ∀ l ∈ fp, ¬v.Wrote t' j l) {x : Lockstep.Update} {k : Nat} (up : v.Update c n fp a x k) : ∃ m, v.Folded c n fp n0 a m := by
  obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil fp ne
  suffices ∀ a : {w | v.G.Writes w ∧ v.G.In w l0}, ∀ x k, v.Update c n fp a.1 x k → ∃ m, v.Folded c n fp n0 a.1 m from
    let ⟨_, _, h, _⟩ := up; this ⟨a, h.writes.mpr (by simp), h.mem.mpr hl0⟩ x k up
  clear up
  intro a
  induction a using (founded v l0).1.induction with
  | _ a ih =>
  obtain ⟨a, wa, la⟩ := a
  rintro x k ⟨t, i, ha, hc, hn⟩
  have between {l w u x' k'} (hrf : v.G.rf w l a) (hu : v.Update c n fp u x' k') (h1 : v.G.co w u) (h2 : v.G.co u a) : False :=
    let ⟨_, _, hu, _⟩ := hu; (v.admitted.rmw_source hrf wa).2 u (hu.atomic ha) ⟨h1, h2⟩
  -- a source is of an earlier phase, or an update of this one
  have kinds {l w} (hl : l ∈ fp) (hrf : v.G.rf w l a) : v.Past c n w l ∨ ∃ x' k', v.Update c n fp w x' k' := by
    obtain ⟨hw, -, hwl, -⟩ := v.admitted.wf.rf_wf w l a hrf
    rcases v.data plain hwl ⟨_, ha.near l hl⟩ with ⟨l', h⟩ | ⟨t', j, fp', k', hb⟩
    · exact .inl ⟨hw, hwl, .inl ⟨_, _, h⟩⟩
    have hk := hb.writes.mp hw
    have hl' := hb.mem.mp hwl
    have hc' : t'.1 = c := by_contra fun h => apart t' j h l hl (hb.wrote hk hl')
    rcases Nat.lt_trichotomy (rnd (v.rs t') j) n with lt | eq | gt
    · exact .inl ⟨hw, hwl, .inr ⟨t', j, fp', k', hb, by rw [hc'], lt⟩⟩
    · obtain ⟨rfl, x', m', rfl⟩ := atom_of peace ha hb hc hc' hn eq hk hl hl'
      exact .inr ⟨x', m', t', j, hb, hc', eq⟩
    · exact (v.admitted.not_cause_rf hrf ha.not_nc (v.cause plain ha hb (hc.trans hc'.symm) (by omega))).elim
  -- what it reads: a fold of the updates before it
  suffices ∃ m, m < 2 ^ (8 * fp.length) ∧ v.Feeds a fp m ∧
      ∀ P : Nat → Prop, (∀ a x k, v.Update c n fp a x k → ∀ m, P m → P (updated x k m)) →
        (P n0 ∨ ∃ a' x k, v.Update c n fp a' x k ∧ (∀ m, P (updated x k m)) ∧ v.G.co a' a) → P m by
    obtain ⟨m, lt, from_, fold⟩ := this
    obtain ⟨ret, fed⟩ := v.returns ha (by simp) lt from_
    refine ⟨_, ha.update ret, by rw [ha.fits.2 x k rfl]; exact Nat.mod_lt _ (by positivity), fun P keep pre => ?_, fed⟩
    have after := fun pre => keep a x k ⟨t, i, ha, hc, hn⟩ m (fold P keep pre)
    rcases pre with p0 | ⟨a', x', k', h', est, rfl | co'⟩
    · exact after (.inl p0)
    · obtain ⟨_, _, h', -⟩ := h'
      obtain ⟨op, e1, d1⟩ := ha.ev
      obtain ⟨op', e2, d2⟩ := h'.ev
      rw [e1] at e2; cases e2; cases d1; cases d2
      exact est m
    · exact after (.inr ⟨a', x', k', h', est, co'⟩)
  by_cases new : ∃ l1 ∈ fp, ∃ w1, v.G.rf w1 l1 a ∧ ∃ x' k', v.Update c n fp w1 x' k'
  · obtain ⟨l1, hl1, w1, hrf1, x', k', up1⟩ := new
    obtain ⟨t', i', h1, hc1, hn1⟩ := id up1
    have co1 := (v.admitted.rmw_source hrf1 wa).1
    have write1 := h1.writes.mpr (by simp : Kind.atom x' k' ≠ .read)
    obtain ⟨m, F⟩ := ih ⟨w1, write1, h1.mem.mpr hl0⟩ co1 _ _ up1
    refine ⟨m, F.lt, fun w l hrf j hj => ?_, fun P keep pre => F.fold P keep (pre.imp_right ?_)⟩
    · have hl := List.mem_of_getElem? hj
      obtain rfl : w = w1 := by
        by_contra ne
        obtain ⟨hw, -, hwl, -⟩ := v.admitted.wf.rf_wf w l a hrf
        rcases v.admitted.wf.co_total w w1 hw write1 ⟨l, hwl, h1.mem.mpr hl⟩ ne with q | q
        · exact between hrf up1 q co1
        · rcases kinds hl hrf with old | ⟨_, _, hb⟩
          · exact v.admitted.co_cycle q (old.under plain h1 hc1 hn1 (by simp) hl)
          · exact between hrf1 hb q (v.admitted.rmw_source hrf wa).1
      exact ⟨j, by rw [h1.fp_eq]; exact hj, by rw [F.num]; rfl⟩
    · rintro ⟨a', x1, k1, h', est, co'⟩
      refine ⟨a', x1, k1, h', est, ?_⟩
      by_contra! no
      obtain ⟨_, _, h2, -⟩ := id h'
      rcases v.admitted.wf.co_total a' w1 (h2.writes.mpr (by simp)) write1 ⟨l0, h2.mem.mpr hl0, h1.mem.mpr hl0⟩ no.1 with q | q
      · exact no.2 q
      · exact between hrf1 h' q co'
  push Not at new
  have old {l w} (hl : l ∈ fp) (hrf : v.G.rf w l a) : v.Past c n w l := (kinds hl hrf).resolve_right
    fun ⟨x', k', h⟩ => new l hl w hrf x' k' h
  refine ⟨n0, h0.1, fun w l hrf j hj => ?_, fun P _ pre => pre.resolve_right ?_⟩
  · have hl := List.mem_of_getElem? hj
    have past := old hl hrf
    obtain ⟨w', j', rfl, hj', h⟩ := Last.unique v (hm l) past fun w' hp' hco => by
      rcases hp'.2.2 with hi | ⟨t', i', fp', k', h', hc', lt⟩
      · exact v.admitted.co_cycle hco (v.admitted.wf.co_init w' w hi past.1 ⟨l, hp'.2.1, past.2.1⟩
          (by rintro rfl; exact v.admitted.wf.co_irrefl _ hco))
      · refine v.admitted.co_cycle hco (v.admitted.co_of_cause_rf hrf ha.not_nc hp'.1 hp'.2.1
          (by rintro rfl; exact v.admitted.wf.co_irrefl _ hco) ?_ (v.cause plain h' ha (Fin.ext (by rw [hc', hc])) (by omega)))
        rintro rfl; have := h'.turn; rw [ha.turn] at this; omega
    refine ⟨j', hj', ?_⟩
    rw [← h, h0.2 j l hj]
    simp [byteAt, Val.part, bits]
  · rintro ⟨a', x1, k1, h', -, co'⟩
    obtain ⟨_, _, h2, hc2, hn2⟩ := id h'
    obtain ⟨w, hrf⟩ := v.admitted.wf.rf_total a l0 (ha.reads.mpr (by simp)) (ha.mem.mpr hl0)
    exact between hrf h' ((old hl0 hrf).under plain h2 hc2 hn2 (by simp) hl0) co'
end

end Lachesis.Lockstep.View
