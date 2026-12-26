import Kernels.TopK.Mbar

/-! # The states of an mbarrier that one arrival and one copy's signal change -/

namespace Lachesis.TopK
open Front Exec

variable {k : KLaunch} {E : Type} {G : Exec (ids (Thread k) Nat Nat Loc) E}

/-- An arrival for `tx` bytes at `fp`. -/
def IsExp (G : Exec (ids (Thread k) Nat Nat Loc) E) (fp : Fp) (tx : Int) (e : E) : Prop := ∃ (t : Thread k) (i : Nat) (v : Val), G.ev e = .own t (t, i) 0 (.acc ⟨fp, .rmw (.strong (.relaxed, .relaxed) .cta) (.mb 1 tx) (some .ret) v⟩)
/-- A copy's signal of `tx` bytes at `fp`. -/
def IsSig (G : Exec (ids (Thread k) Nat Nat Loc) E) (fp : Fp) (tx : Int) (e : E) : Prop := ∃ (j : E) (v : Val), G.ev e = .unit j (.signal fp (.mb 0 (-tx)) v)

/-- **An mbarrier of one arrival**: all its writes in the execution are its beginning `w`, at most one arrival and one signal, for as many bytes. -/
structure OneMb (G : Exec (ids (Thread k) Nat Nat Loc) E) (fp : Fp) (w : E) (tx : Int) : Prop where
  ne : fp ≠ []
  ev : ∃ t i cnt, G.ev w = .own t (t, i) 0 (.acc ⟨fp, .fresh cnt⟩) ∧ ((∃ e, IsExp G fp tx e ∨ IsSig G fp tx e) → cnt.1 = 1)
  small : 0 ≤ tx ∧ tx < 2 ^ 20
  all : ∀ l ∈ fp, ∀ e, G.Writes e → G.In e l → G.IsInit e ∨ e = w ∨ IsExp G fp tx e ∨ IsSig G fp tx e
  exp : ∀ e e', IsExp G fp tx e → IsExp G fp tx e' → e = e'
  sig : ∀ e e', IsSig G fp tx e → IsSig G fp tx e' → e = e'
  pos : ∀ e, IsSig G fp tx e → 0 < tx
  cause : ∀ e, IsExp G fp tx e ∨ IsSig G fp tx e → G.Cause w e

namespace OneMb
variable {fp : Fp} {w : E} {tx : Int} (O : OneMb G fp w tx) (ha : G.Admitted)
include O

theorem wfacts : G.Writes w ∧ G.fp w = fp ∧ ¬G.IsInit w ∧ ((∃ e, IsExp G fp tx e ∨ IsSig G fp tx e) → G.wv w = .mbar ⟨1, 0, 1, 0⟩) := by
  obtain ⟨t, i, cnt, h, h1⟩ := O.ev
  exact ⟨by simp [Exec.Writes, Exec.acc?, h, Op.writes], by simp [Exec.fp, h, Ev.fp], not_init_own h, fun he => by simp [Exec.wv, Exec.acc?, h, MbState.fresh, h1 he]⟩

theorem xfacts {e : E} (he : IsExp G fp tx e ∨ IsSig G fp tx e) : G.Writes e ∧ G.Reads e ∧ G.fp e = fp ∧ G.obj e = true ∧ ¬G.IsInit e ∧ e ≠ w := by
  obtain ⟨t0, i0, cnt, h0, -⟩ := O.ev
  rcases he with ⟨t, i, v, h⟩ | ⟨j, v, h⟩
  · exact ⟨by simp [Exec.Writes, Exec.acc?, h, Op.writes], by simp [Exec.Reads, Exec.acc?, h, Op.reads], by simp [Exec.fp, h, Ev.fp], by simp [Exec.obj, Exec.acc?, h, Op.obj, Upd.obj], not_init_own h, by rintro rfl; rw [h] at h0; simp at h0⟩
  · exact ⟨by simp [Exec.Writes, Exec.acc?, h, Op.writes, Access.signal], by simp [Exec.Reads, Exec.acc?, h, Op.reads, Access.signal], by simp [Exec.fp, h, Access.signal], by simp [Exec.obj, Exec.acc?, h, Op.obj, Upd.obj, Access.signal], (by rintro ⟨_, _, h'⟩; rw [h] at h'; cases h'), (by rintro rfl; rw [h] at h0; cases h0)⟩

include ha

/-- All of an update's bytes come from one write: the beginning, or the other update. -/
theorem src {e : E} (he : IsExp G fp tx e ∨ IsSig G fp tx e) : ∃ p, (∀ p' l, G.rf p' l e → p' = p) ∧ (∃ l, G.rf p l e) ∧ G.co p e ∧ (p = w ∨ (IsExp G fp tx p ∨ IsSig G fp tx p) ∧ p ≠ e) := by
  obtain ⟨hw, hr, hf, ho, hi, hne⟩ := O.xfacts he
  obtain ⟨hw0, hf0, hi0, hv0⟩ := O.wfacts
  have kind {p l} (hrf : G.rf p l e) : p = w ∨ (IsExp G fp tx p ∨ IsSig G fp tx p) ∧ p ≠ e := by
    obtain ⟨h1, -, h2, h3⟩ := ha.wf.rf_wf p l e hrf
    have hl : l ∈ fp := by rw [Exec.In, hf] at h3; exact h3
    rcases O.all l hl p h1 h2 with h | h | h
    · exact (ha.no_read_init hrf h hw0 (by rw [Exec.In, hf0]; exact hl) hi0 hne.symm (O.cause e he)).elim
    · exact .inl h
    · exact .inr ⟨h, by rintro rfl; exact ha.rf_self hrf hi⟩
  obtain ⟨l0, hl0⟩ := List.exists_mem_of_ne_nil _ O.ne
  -- a source that is an update excludes the beginning
  have excl {p l l'} (hp : (IsExp G fp tx p ∨ IsSig G fp tx p) ∧ p ≠ e) (hrf : G.rf p l e) (hrf' : G.rf w l' e) : False := by
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := O.xfacts hp.1
    have hco : G.co w p := ha.co_of_cause hw0 g1 ⟨l0, by rw [Exec.In, hf0]; exact hl0, by rw [Exec.In, g3]; exact hl0⟩ (Ne.symm g6) (O.cause p hp.1)
    exact (ha.rmw_source hrf' hw).2 p (.inr ⟨g4, ho, fun l => by rw [Exec.In, Exec.In, g3, hf]⟩) ⟨hco, (ha.rmw_source hrf hw).1⟩
  have two {p p'} (h1 : (IsExp G fp tx p ∨ IsSig G fp tx p) ∧ p ≠ e) (h2 : (IsExp G fp tx p' ∨ IsSig G fp tx p') ∧ p' ≠ e) : p = p' := by
    obtain ⟨h1, n1⟩ := h1; obtain ⟨h2, n2⟩ := h2
    rcases he with he | he <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> first
      | exact O.exp _ _ h1 h2 | exact O.sig _ _ h1 h2 | exact (n1 (O.exp _ _ h1 he)).elim | exact (n2 (O.exp _ _ h2 he)).elim | exact (n1 (O.sig _ _ h1 he)).elim | exact (n2 (O.sig _ _ h2 he)).elim
  obtain ⟨p, hrf⟩ := ha.wf.rf_total e l0 hr (by rw [Exec.In, hf]; exact hl0)
  refine ⟨p, fun p' l' hrf' => ?_, ⟨l0, hrf⟩, (ha.rmw_source hrf hw).1, kind hrf⟩
  rcases kind hrf with h | h <;> rcases kind hrf' with h' | h'
  · rw [h, h']
  · subst h; exact (excl h' hrf' hrf).elim
  · subst h'; exact (excl h hrf hrf').elim
  · exact two h' h

theorem rv_src {e p : E} (hr : G.Reads e) (hall : ∀ p' l, G.rf p' l e → p' = p) {l : Loc} (hrf : G.rf p l e) (ho : (G.wv p).obj = true) : G.rv e = G.wv p := by
  have hret := ha.wf.rv_wf e hr
  obtain ⟨p', l', h1, h2⟩ := hret.object_source (hret.obj_of (w := p) hrf ho)
  rw [← h2, hall p' l' h1]

omit O ha in
theorem step_first {tx : Int} (h : 0 ≤ tx ∧ tx < 2 ^ 20) : Upd.mbStep 1 tx (.mbar ⟨1, 0, 1, 0⟩) = some (.mbar (if tx = 0 then ⟨1, 1, 1, 0⟩ else ⟨1, 0, 0, tx⟩)) ∧ Upd.mbStep 0 (-tx) (.mbar ⟨1, 0, 1, 0⟩) = some (.mbar ⟨1, 0, 1, -tx⟩) ∧
    (0 < tx → Upd.mbStep 1 tx (.mbar ⟨1, 0, 1, -tx⟩) = some (.mbar ⟨1, 1, 1, 0⟩) ∧ Upd.mbStep 0 (-tx) (.mbar ⟨1, 0, 0, tx⟩) = some (.mbar ⟨1, 1, 1, 0⟩)) := by
  have h1 : tx.natAbs < 1048576 := by omega
  refine ⟨?_, ?_, fun hp => ⟨?_, ?_⟩⟩
  · by_cases h0 : tx = 0
    · subst h0; rfl
    · simp [Upd.mbStep, MbState.step, MbState.txOk, h0, h1]
  · simp [Upd.mbStep, MbState.step, MbState.txOk, h1]
  · simp [Upd.mbStep, MbState.step, MbState.txOk, h1]
  · simp [Upd.mbStep, MbState.step, MbState.txOk, h1]

theorem wv_exp {e : E} (he : IsExp G fp tx e) : G.wv e = (Upd.mbStep 1 tx (G.rv e)).getD (G.rv e) := by
  obtain ⟨t, i, v, h⟩ := he
  simp [Exec.wv, Exec.rv, Exec.acc?, h, Upd.eval, Op.rv?]
theorem wv_sig {e : E} (he : IsSig G fp tx e) : G.wv e = (Upd.mbStep 0 (-tx) (G.rv e)).getD (G.rv e) := by
  obtain ⟨j, v, h⟩ := he
  simp [Exec.wv, Exec.rv, Exec.acc?, h, Upd.eval, Op.rv?, Access.signal]

/-- **What each update reads**: the state as begun, or as the other left it. -/
theorem state : (∀ e, IsExp G fp tx e → G.rv e = .mbar ⟨1, 0, 1, 0⟩ ∨ 0 < tx ∧ G.rv e = .mbar ⟨1, 0, 1, -tx⟩ ∧ ∃ s, IsSig G fp tx s ∧ G.co s e) ∧
    ∀ e, IsSig G fp tx e → G.rv e = .mbar ⟨1, 0, 1, 0⟩ ∨ G.rv e = .mbar ⟨1, 0, 0, tx⟩ ∧ ∃ a, IsExp G fp tx a ∧ G.co a e := by
  obtain ⟨hw0, hf0, hi0, hv0'⟩ := O.wfacts
  -- the first reads the beginning
  have first {y e : E} (hy : IsExp G fp tx y ∨ IsSig G fp tx y) (he : IsExp G fp tx e ∨ IsSig G fp tx e) (hyn : y ≠ e) (hco : G.co y e) (hdiff : ∀ p, (IsExp G fp tx p ∨ IsSig G fp tx p) → p ≠ y → p = e) : G.rv y = .mbar ⟨1, 0, 1, 0⟩ := by
    obtain ⟨p, h1, ⟨l, h2⟩, h3, h4⟩ := O.src ha hy
    have hv0 := hv0' ⟨_, hy⟩
    rcases h4 with rfl | ⟨h4, h5⟩
    · rw [O.rv_src ha (O.xfacts hy).2.1 h1 h2 (by rw [hv0]; rfl), hv0]
    · obtain rfl := hdiff p h4 h5; exact (ha.co_cycle hco h3).elim
  constructor
  · intro e he
    have hv0 := hv0' ⟨_, .inl he⟩
    obtain ⟨p, h1, ⟨l, h2⟩, h3, h4⟩ := O.src ha (.inl he)
    rcases h4 with rfl | ⟨h4, h5⟩
    · left; rw [O.rv_src ha (O.xfacts (.inl he)).2.1 h1 h2 (by rw [hv0]; rfl), hv0]
    · have hs : IsSig G fp tx p := h4.resolve_left fun h => h5 (O.exp _ _ h he)
      have hp := O.pos p hs
      have h6 := first (.inr hs) (.inl he) h5 h3 fun q hq hne => hq.elim (fun h => O.exp _ _ h he) fun h => (hne (O.sig _ _ h hs)).elim
      have h7 : G.wv p = .mbar ⟨1, 0, 1, -tx⟩ := by rw [O.wv_sig ha hs, h6, (step_first O.small).2.1]; rfl
      right; exact ⟨hp, by rw [O.rv_src ha (O.xfacts (.inl he)).2.1 h1 h2 (by rw [h7]; rfl), h7], p, hs, h3⟩
  · intro e he
    have hv0 := hv0' ⟨_, .inr he⟩
    obtain ⟨p, h1, ⟨l, h2⟩, h3, h4⟩ := O.src ha (.inr he)
    rcases h4 with rfl | ⟨h4, h5⟩
    · left; rw [O.rv_src ha (O.xfacts (.inr he)).2.1 h1 h2 (by rw [hv0]; rfl), hv0]
    · have hs : IsExp G fp tx p := h4.resolve_right fun h => h5 (O.sig _ _ h he)
      have hp := O.pos e he
      have h6 := first (.inl hs) (.inr he) h5 h3 fun q hq hne => hq.elim (fun h => (hne (O.exp _ _ h hs)).elim) fun h => O.sig _ _ h he
      have h7 : G.wv p = .mbar ⟨1, 0, 0, tx⟩ := by rw [O.wv_exp ha hs, h6, (step_first O.small).1, ite_eq_right (by omega)]; rfl
      right; exact ⟨by rw [O.rv_src ha (O.xfacts (.inr he)).2.1 h1 h2 (by rw [h7]; rfl), h7], p, hs, h3⟩

/-- **Its last write ends the phase**, where the arrival came and the signal if one is told of. -/
theorem last {a : E} (hea : IsExp G fp tx a) (hs : 0 < tx → ∃ s, IsSig G fp tx s) {L : E} {l : Loc} (hl : l ∈ fp) (h1 : G.Writes L) (h2 : G.In L l) (h3 : ∀ w', G.Writes w' → G.In w' l → ¬G.co L w') : G.wv L = .mbar ⟨1, 1, 1, 0⟩ := by
  obtain ⟨hw0, hf0, hi0, hv0⟩ := O.wfacts
  obtain ⟨st1, st2⟩ := O.state ha
  have fin {e : E} (he : IsExp G fp tx e ∨ IsSig G fp tx e) : G.In e l := by rw [Exec.In, (O.xfacts he).2.2.1]; exact hl
  have hwl : G.In w l := by rw [Exec.In, hf0]; exact hl
  have hLx : IsExp G fp tx L ∨ IsSig G fp tx L := by
    have hwa : G.co w a := ha.co_of_cause hw0 (O.xfacts (.inl hea)).1 ⟨l, hwl, fin (.inl hea)⟩ (Ne.symm (O.xfacts (.inl hea)).2.2.2.2.2) (O.cause a (.inl hea))
    rcases O.all l hl L h1 h2 with h | rfl | h
    · exact (h3 w hw0 hwl (ha.wf.co_init L w h hw0 ⟨l, h2, hwl⟩ (by rintro rfl; exact hi0 h))).elim
    · exact (h3 a (O.xfacts (.inl hea)).1 (fin (.inl hea)) hwa).elim
    · exact h
  -- the other is before it
  have before {y : E} (hy : IsExp G fp tx y ∨ IsSig G fp tx y) (hne : y ≠ L) : G.co y L :=
    (ha.wf.co_total y L (O.xfacts hy).1 h1 ⟨l, fin hy, h2⟩ hne).resolve_right (h3 y (O.xfacts hy).1 (fin hy))
  have ne {x y : E} (h : IsExp G fp tx x) (h' : IsSig G fp tx y) : x ≠ y := by
    rintro rfl; obtain ⟨_, _, _, h⟩ := h; obtain ⟨_, _, h'⟩ := h'; rw [h] at h'; cases h'
  rcases hLx with hL | hL
  · rw [O.wv_exp ha hL]
    rcases Int.lt_or_eq_of_le O.small.1 with hp | hp
    · obtain ⟨s, hs⟩ := hs hp
      have hsL := before (.inr hs) (ne hL hs).symm
      rcases st1 L hL with h | ⟨-, h, -⟩
      · -- it read the signal's
        exfalso
        obtain ⟨p, h4, ⟨l', h5⟩, h6, h7⟩ := O.src ha (.inl hL)
        rcases h7 with rfl | ⟨h7, h8⟩
        · have g := O.xfacts (.inr hs)
          have hw' : G.co p s := ha.co_of_cause hw0 g.1 ⟨l, hwl, fin (.inr hs)⟩ (Ne.symm g.2.2.2.2.2) (O.cause s (.inr hs))
          exact (ha.rmw_source h5 h1).2 s (.inr ⟨g.2.2.2.1, (O.xfacts (.inl hL)).2.2.2.1, fun l => by rw [Exec.In, Exec.In, g.2.2.1, (O.xfacts (.inl hL)).2.2.1]⟩) ⟨hw', hsL⟩
        · have hps := h7.resolve_left fun h' => h8 (O.exp _ _ h' hL)
          have h9 : G.rv p = .mbar ⟨1, 0, 1, 0⟩ ∨ G.rv p = .mbar ⟨1, 0, 0, tx⟩ := (st2 p hps).imp_right (·.1)
          have h10 : ∃ st, G.wv p = .mbar st ∧ (st.tx = -tx ∨ st.phase = 1) := by
            rcases h9 with h9 | h9 <;> rw [O.wv_sig ha hps, h9]
            · rw [(step_first O.small).2.1]; exact ⟨_, rfl, .inl rfl⟩
            · rw [((step_first O.small).2.2 hp).2]; exact ⟨_, rfl, .inr rfl⟩
          obtain ⟨st, h10, h11⟩ := h10
          have := O.rv_src ha (O.xfacts (.inl hL)).2.1 h4 h5 (by rw [h10]; rfl)
          rw [h, h10] at this; cases this; simp at h11; omega
      · rw [h, ((step_first O.small).2.2 hp).1]; rfl
    · rcases st1 L hL with h | ⟨h, -⟩
      · rw [h, (step_first O.small).1, ite_eq_left hp.symm]; rfl
      · omega
  · rw [O.wv_sig ha hL]
    have hp := O.pos L hL
    have haL := before (.inl hea) (ne hea hL)
    rcases st2 L hL with h | ⟨h, -⟩
    · exfalso
      obtain ⟨p, h4, ⟨l', h5⟩, h6, h7⟩ := O.src ha (.inr hL)
      rcases h7 with rfl | ⟨h7, h8⟩
      · have g := O.xfacts (.inl hea)
        have hw' : G.co p a := ha.co_of_cause hw0 g.1 ⟨l, hwl, fin (.inl hea)⟩ (Ne.symm g.2.2.2.2.2) (O.cause a (.inl hea))
        exact (ha.rmw_source h5 h1).2 a (.inr ⟨g.2.2.2.1, (O.xfacts (.inr hL)).2.2.2.1, fun l => by rw [Exec.In, Exec.In, g.2.2.1, (O.xfacts (.inr hL)).2.2.1]⟩) ⟨hw', haL⟩
      · have hps := h7.resolve_right fun h' => h8 (O.sig _ _ h' hL)
        have h9 : G.rv p = .mbar ⟨1, 0, 1, 0⟩ ∨ G.rv p = .mbar ⟨1, 0, 1, -tx⟩ := (st1 p hps).imp_right (·.2.1)
        have h10 : ∃ st, G.wv p = .mbar st ∧ (st.tx = tx ∨ st.phase = 1) := by
          rcases h9 with h9 | h9 <;> rw [O.wv_exp ha hps, h9]
          · rw [(step_first O.small).1, ite_eq_right (by omega)]; exact ⟨_, rfl, .inl rfl⟩
          · rw [((step_first O.small).2.2 hp).1]; exact ⟨_, rfl, .inr rfl⟩
        obtain ⟨st, h10, h11⟩ := h10
        have := O.rv_src ha (O.xfacts (.inr hL)).2.1 h4 h5 (by rw [h10]; rfl)
        rw [h, h10] at this; cases this; simp at h11; omega
    · rw [h, ((step_first O.small).2.2 hp).2]; rfl
end OneMb
end Lachesis.TopK
