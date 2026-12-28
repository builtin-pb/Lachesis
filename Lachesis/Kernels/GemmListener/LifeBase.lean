import Kernels.GemmListener.Laws

/-! # The ends of a block's life

A thread that acts in another block has met all threads of the cluster before; and what comes before the return of a wait comes before that thread's exit.
-/

namespace Lachesis.GemmListener
open Front Exec Ring

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E}

/-- The block of rank `r` in a thread's cluster is of that cluster. -/
theorem clu_of (h : Setup k d) {t u : Thread k} {r : Nat} (hr : r < 4) (hu : u.1.val = bl k t.1 r) : World.clu u = World.clu t := by
  unfold World.clu; rw [hu]; exact h.bl_bl t.1.isLt hr (by decide)

theorem home_sm (c o : Nat) : Loc.home (sm c o) = c := by rw [sm_eq]; rfl

namespace World

/-- The end of block `c`'s life is behind `e`. -/
def Ends (W : World k d E) (c : Nat) (e : E) : Prop := ∃ ex, W.H.IsExit ex ∧ W.H.ctaOf ex = c ∧ W.H.BaseOrBefore e ex

theorem exit_after (hd : W.Done) {e : E} {t : Thread k} {i j : Nat} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j y) (hy : y ≠ .exit) : ∃ ex, W.H.IsExit ex ∧ W.H.ctaOf ex = t.1.val ∧ W.H.po e ex ∧ W.H.tcgen05 ex = false := by
  obtain ⟨ex, i', hx, hlast⟩ := hd.exit t ⟨t, e, _, _, _, rfl, he⟩
  refine ⟨ex, ⟨_, _, _, hx⟩, W.he.own_cta hx, W.po he hx (.inl ?_), by simp [tcgen05, hx]⟩
  rcases hlast he with rfl | h
  · rw [he] at hx; cases hx; exact (hy rfl).elim
  · exact h

/-- A blocking read is before every later event of its thread that others see. -/
theorem wait_before {q b : E} {t : Thread k} {r : Thread k × Nat} {j : Nat} {fp : Fp} {s : Strength Rd} {c : Cond} {v : Val} (hq : W.H.ev q = .own t r j (.acc ⟨fp, .read s (.wait c) v⟩)) (hp : W.H.po q b) (h : W.H.acq q ∨ W.H.Effect b ∧ ¬W.H.WriteOnly b) : W.H.Before q b :=
  .single (.inl (.inl ⟨.inl (by simp [Exec.blocks, acc?, hq, Op.blocks, Op.mapR]), hp, h.imp_right fun h => ⟨h.1, .inr (.inl h.2)⟩⟩))

theorem ends_wait (hd : W.Done) {e q : E} {t : Thread k} {i j : Nat} {fp : Fp} {s : Strength Rd} {c : Cond} {v : Val} (hq : W.H.ev q = .own t (t, i) j (.acc ⟨fp, .read s (.wait c) v⟩)) (h : e = q ∨ W.H.Before e q) : W.Ends t.1 e := by
  obtain ⟨ex, h1, h2, h3, -⟩ := exit_after hd hq nofun
  obtain ⟨_, _, _, hx⟩ := id h1
  have := wait_before hq h3 (.inr ⟨.inr (.inr (.inr h1)), fun h => by simp [Exec.WriteOnly, Exec.Writes, acc?, hx] at h⟩)
  exact ⟨ex, h1, h2, .inr (h.elim (· ▸ this) (·.trans this))⟩

/-- The meeting of the cluster, the last of the opening. -/
abbrev met0 (t : Thread k) : Entry := op 362 (u6 (wp t) + 1) (.clu false)

/-- **What a thread does behind the opening has an event of every thread of the cluster before it.** -/
theorem begun (R : W.Right) {t u : Thread k} {i j : Nat} {x : Entry} {y : Ev Loc} {e : E} (D : W.Do t i x j y e) (hx : (met0 t).lt x) (hc : clu u = clu t) : ∃ o, W.H.IsThread o ∧ W.H.ctaOf o = u.1.val ∧ W.H.Before o e := by
  obtain ⟨_, _, _, b, hi, Db⟩ := R.prev_come D hx
  obtain ⟨_, _, _, _, _, a, Da, hab⟩ := R.heard Db u hc
  exact ⟨a, ⟨_, _, _, _, Da.ev⟩, W.he.own_cta Da.ev, hab.1.trans (wait_before Db.ev (W.po Db.ev D.ev (.inl hi)) (.inl (by simp [Exec.acq, acc?, Db.ev, Op.acq, Op.mapR])))⟩

theorem begun_all (R : W.Right) {t : Thread k} {i j r : Nat} {x : Entry} {y : Ev Loc} {e e' : E} (D : W.Do t i x j y e) (hx : (met0 t).lt x) (hr : r < 4) (he : e' = e ∨ W.H.issueOf e' = some e) : ∃ o, W.H.IsThread o ∧ W.H.ctaOf o = bl k t.1 r ∧ W.H.BaseOrBefore o e' := by
  obtain ⟨u, hu, -⟩ := W.set.thread (W.set.bl_lt t.1.isLt hr) (w := 0) (l := 0) (by decide) (by decide)
  obtain ⟨o, h1, h2, h3⟩ := begun R D hx (clu_of W.set hr hu)
  exact ⟨o, h1, h2.trans hu, .inr (he.elim (· ▸ h3) fun h => h3.trans (.single (.inl (.inr (.inl h)))))⟩

/-- **A signal that a wait counts** is before that wait. -/
theorem counted (R : W.Right) {w : Wd} {m m' p : Nat} {e q : E} (h : W.bars.arr w m p e) (hq : W.bars.wait w m' q) (hm : m < m') : W.H.Before e q ∧ (W.H.MorallyStrong e q → W.H.Obs e q) := by
  have H := W.rules R
  obtain ⟨a, ha, h1, h2⟩ := ((H.good W.ha q).wait hq).reached m hm p (H.bounds h)
  obtain rfl := H.unique h ha
  exact ⟨h1, h2⟩

theorem ends_counted (R : W.Right) (hd : W.Done) {w : Wd} {m m' p : Nat} {e s q : E} (h : W.bars.arr w m p s) (hq : W.bars.wait w m' q) (hm : m < m') (he : e = s ∨ W.H.Before e s) : W.Ends w.blk e := by
  have := (counted R h hq hm).1
  obtain ⟨-, t, i, x, j, _, _, _, D, ht, -⟩ := hq
  exact ht ▸ ends_wait hd D.ev (.inr (he.elim (· ▸ this) (·.trans this)))

/-! ## Units -/

/-- `b` is the access `b0` of a record's unit. -/
def Same (t : Thread k) (i u : Nat) (b : Access Loc E .unit) (b0 : Access Loc Nat .unit) : Prop := ∃ name : E → Name (Thread k) Loc, (⟨b.fp, b.op.mapR name⟩ : Access Loc _ .unit) = ⟨b0.fp, b0.op.mapR (.unit t i u)⟩

theorem Same.signal {t : Thread k} {i u : Nat} {b : Access Loc E .unit} {fp : Fp} {up : Upd} {v : Val} (h : Same t i u b (.signal fp up v)) : b = .signal fp up v := by
  obtain ⟨name, h⟩ := h
  obtain ⟨fp', op⟩ := b
  unfold Access.signal at h ⊢
  cases op <;> simp_all [Op.mapR]

theorem Same.fp {t : Thread k} {i u : Nat} {b : Access Loc E .unit} {b0 : Access Loc Nat .unit} (h : Same t i u b b0) : b.fp = b0.fp := by
  obtain ⟨_, h⟩ := h; exact congrArg Access.fp h

/-- An access of a unit that loads or stores. -/
def Half : Op Nat .unit → Prop | .read _ (.feed _) _ | .write .. | .copy _ => True | _ => False

/-- **What a unit is**: a record's, all of whose accesses are there, by the same issue. -/
theorem unit_of (hd : W.Done) {e i0 : E} {b : Access Loc E .unit} (he : W.H.ev e = .unit i0 b) : ∃ (t : Thread k) (i u n : Nat) (r : Rec) (y : Ev Loc) (U : List (Access Loc Nat .unit)) (b0 : Access Loc Nat .unit),
    W.H.ev i0 = .own t (t, i) 0 y ∧ (W.runs t)[i]? = some r ∧ (r.own[0]?).bind (·[u]?) = some y ∧ r.unit[u]? = some U ∧ U[n]? = some b0 ∧ Same t i u b b0 ∧
    ∀ {n' : Nat} {b1 : Access Loc Nat .unit}, U[n']? = some b1 → ∃ e' b', W.H.ev e' = .unit i0 b' ∧ Same t i u b' b1 := by
  obtain ⟨name, inj, hcov, hn, -⟩ := hd.whole
  obtain ⟨t, i, u, n, r, b0, h1, hr, hb, hi, hs⟩ := Prog.unit_name hn he
  obtain ⟨U, hU, hb⟩ := Option.bind_eq_some_iff.1 hb
  obtain ⟨y, hy⟩ : ∃ y, ownAt W.runs t i 0 u = some y := by
    have h := hn i0
    rw [hi] at h
    simp only [Prog.evAt, Option.map_eq_some_iff] at h
    exact h.imp fun _ h => h.1
  refine ⟨t, i, u, n, r, y, U, b0, Prog.ev_own hn hi hy, hr, by simpa [ownAt, hr] using hy, hU, hb, ⟨name, hs⟩, fun {n' b1} h => ?_⟩
  obtain ⟨e', he'⟩ := hcov (.unit t i u n') (by simp [Prog.evAt, hr, hU, h])
  obtain ⟨i1, b', h2, h3, h4⟩ := Prog.unit_ev (b0 := b1) hn he' hr (by simp [hU, h])
  obtain rfl := inj (h3.trans hi.symm)
  exact ⟨e', b', h2, name, h4⟩

/-- A completed access is before what completes it. -/
theorem done_before {a s i0 : E} {t : Thread k} {i u : Nat} {b : Access Loc E .unit} {b0 : Access Loc Nat .unit} (ha : W.H.ev a = .unit i0 b) (hb : Same t i u b b0) (h0 : Half b0.op) (h : W.H.obj a = false → W.H.CompletedBy a s) : W.H.Before a s := by
  obtain ⟨name, hb⟩ := hb
  obtain ⟨fp, op⟩ := b; obtain ⟨fp', op'⟩ := b0
  have hb := congrArg Access.op hb
  have : W.H.obj a = false ∧ ¬(W.H.Reads a ∧ W.H.Writes a) := by
    cases op <;> cases op' <;> simp_all [Op.mapR, Half, Exec.obj, Exec.Reads, Exec.Writes, acc?, Op.obj, Op.reads, Op.writes]
  exact .single (.inl (.inr (.inr (.inl ⟨h this.1, this.2⟩))))

/-- A signal completes the rest of its unit. -/
theorem before_signal {a s i0 : E} {t : Thread k} {i u : Nat} {b : Access Loc E .unit} {b0 : Access Loc Nat .unit} {fp : Fp} {up : Upd} {v : Val} (ha : W.H.ev a = .unit i0 b) (hb : Same t i u b b0) (h0 : Half b0.op) (hs : W.H.ev s = .unit i0 (.signal fp up v)) (hu : up.obj) : W.H.Before a s :=
  done_before ha hb h0 fun h => ⟨h, .inl ⟨⟨i0, by simp [issueOf, ha], by simp [issueOf, hs]⟩, by simp [Exec.obj, acc?, hs, Access.signal, Op.obj, hu]⟩⟩

/-- A commit's signal completes the products of its thread. -/
theorem before_commit {a s i0 i1 : E} {t : Thread k} {i i' j j' u : Nat} {b : Access Loc E .unit} {b0 : Access Loc Nat .unit} {g : AsyncOp} {fp : Fp} {up : Upd} {v : Val} (ha : W.H.ev a = .unit i0 b) (hb : Same t i u b b0) (h0 : Half b0.op) (hi0 : W.H.ev i0 = .own t (t, i) j (.issue g)) (hg : g.committed = true)
    (hs : W.H.ev s = .unit i1 (.signal fp up v)) (hi1 : W.H.ev i1 = .own t (t, i') j' (.issue .commit)) (hi : i < i') : W.H.Before a s :=
  done_before ha hb h0 fun h => ⟨h, .inr ⟨i0, g, ⟨by simp [issueOf, ha], by simp [asyncOp, hi0]⟩, by
    simp only [TrackedByArm, hs]; exact ⟨W.po hi0 hi1 (.inl hi), .inl ⟨by simp [asyncOp, hi1], hg⟩⟩⟩⟩

end World
end Lachesis.GemmListener
