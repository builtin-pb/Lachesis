import Kernels.GemmListener.QuarterBuffers

/-! # The columns' scales are used in order

Where each column has a scale of its own, each of the 128 storing threads stages one in every square, all meet, and all load them quarter by quarter; the next square's come behind that square's last stores.
-/

namespace Lachesis.GemmListener.Quarter
open Front Exec

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E} {t u : Thread k} {i j : Nat} {x x' : Entry} {y : Ev Loc} {e a b : E} {l : Loc} {c p v v' q n : Nat}

/-- Event `e` is, in square `v`, a use of byte `p` of block `c`'s scales: 0 a thread's staging, 1 a load. -/
inductive Scale (W : World k d E) (c p v : Nat) : Nat → E → Prop
  | stage {t : Thread k} {i x own v0 e} (D : W.Do t i x 0 (.acc ⟨by_ t.1 (scaleAt (seat t)) 4, .write .weak v0⟩) e) (hx : x.act = .stage (seat t) own) (hc : t.1.val = c) (hw : 4 ≤ wp t) (hv : v < W.sq (World.clu t)) (hp : On v 1366 x)
      (hb : scaleAt (seat t) ≤ p ∧ p < scaleAt (seat t) + 4) : Scale W c p v 0 e
  | load {t : Thread k} {i x s v0 q n e} (D : W.Do t i x 0 (.acc ⟨by_ t.1 (scaleAt s) 4, .read .weak .ret v0⟩) e) (hs : s < 128) (hc : t.1.val = c) (hw : 4 ≤ wp t) (hv : v < W.sq (World.clu t)) (hq : q < 4) (hn : n < 8) (hp : On v (scL q + n) x)
      (hb : scaleAt s ≤ p ∧ p < scaleAt s + 4) : Scale W c p v 1 e

theorem scale_of (R : W.Right) (hp : 33280 ≤ p ∧ p < 33792) (hi : ¬W.H.IsInit e) (hl : W.H.In e (sm c p)) : field k 1304 1 = 1 ∧ ∃ v κ, Scale W c p v κ e := by
  have fpo {r j fp op} {t : Thread k} (h : W.H.ev e = .own t r j (.acc ⟨fp, op⟩)) : sm c p ∈ fp := by simpa [Exec.In, Exec.fp, h, Ev.fp] using hl
  have fpu {i0 fp op} (h : W.H.ev e = .unit i0 ⟨fp, op⟩) : sm c p ∈ fp := by simpa [Exec.In, Exec.fp, h] using hl
  cases use R (.inl ⟨c, p, by omega, hp.2, rfl⟩) hi hl with
  | @put t _ _ _ q _ _ _ _ D ha hn =>
    have S := stands (R.mem D).1
    unfold Stands at S; rw [ha] at S
    obtain ⟨-, -, hq, hj, rfl, -⟩ := S
    obtain ⟨-, h5⟩ := sm_mem.1 (fpo D.ev)
    have := putAt_range (s := 32 * (wp t - 4) + ln t) (q := q) (seat_lt W t) hj hn
    unfold bufAt at this; omega
  | stage D ha =>
    have S := stands (R.mem D).1
    unfold Stands at S; rw [ha] at S
    obtain ⟨hw, -, hf, rfl, v, hv, h1, h2, h3⟩ := S
    obtain ⟨h4, h5⟩ := sm_mem.1 (fpo D.ev)
    exact ⟨hf, v, 0, .stage D ha h4.symm hw hv ⟨h1, h2, h3⟩ h5⟩
  | cols D ha hn =>
    have S := stands (R.mem D).1
    unfold Stands at S; rw [ha] at S
    obtain ⟨hw, -, hf, q, hq, m, hm, rfl, v, hv, h1, h2, h3⟩ := S
    obtain ⟨h4, h5⟩ := sm_mem.1 (fpo D.ev)
    exact ⟨hf, v, 1, .load D (by omega) h4.symm hw hv hq hm ⟨h1, h2, h3⟩ h5⟩
  | read _ h => rcases h with ⟨_, h⟩ | h; exacts [(par_ne h.symm).elim, (given_sm h rfl).elim]
  | src _ h => exact (given_sm h rfl).elim
  | buf D ha he =>
    have S := stands (R.mem D).1
    unfold Stands at S; rw [ha] at S
    obtain ⟨_, h4, h5⟩ := pairs_fst (fpu he)
    have := (sm_inj h4).2; have := S.2.2.1; unfold bufAt at h5; omega
  | out D ha he =>
    obtain ⟨_, -, h⟩ := pairs_snd (fpu he)
    unfold Arr.at at h; split at h
    · obtain ⟨_, _, -, -, -, h⟩ := allocLoc_byte h; rw [sm_eq] at h; cases h
    · cases h

theorem Scale.data {κ : Nat} (h : Scale W c p v κ e) : W.H.Data e ∧ (W.H.Writes e → κ = 0 ∧ ∃ n, W.H.wv e = .num n) ∧ (W.H.Reads e → κ = 1) ∧ W.H.In e (sm c p) ∧ W.H.proxy e = .generic := by
  cases h with
  | stage D _ hc _ _ _ hb => exact ⟨.write D.ev, fun _ => ⟨rfl, _, by simp [Exec.wv, acc?, D.ev]; rfl⟩, by simp [Exec.Reads, acc?, D.ev, Op.reads], by simpa [Exec.In, Exec.fp, D.ev, Ev.fp] using mem_by.2 ⟨p, by rw [hc], hb⟩, proxy_own D.ev⟩
  | load D _ hc _ _ _ _ _ hb => exact ⟨.read D.ev, by simp [Exec.Writes, acc?, D.ev, Op.writes], fun _ => rfl, by simpa [Exec.In, Exec.fp, D.ev, Ev.fp] using mem_by.2 ⟨p, by rw [hc], hb⟩, proxy_own D.ev⟩

/-- **The earlier of two uses of a scale's byte is caused before the later.** -/
theorem Scale.lt {κ κ' : Nat} (R : W.Right) (hf : field k 1304 1 = 1) (h : Scale W c p v κ a) (h' : Scale W c p v' κ' b) (hlt : v < v' ∨ v = v' ∧ κ = 0 ∧ κ' = 1) (hk : κ = 0 ∨ κ' = 0) : W.H.Cause a b := by
  refine W.ha.base_cause ?_ h.data.2.2.2.2 h'.data.2.2.2.2
  cases h with
  | @stage t i x own v0 _ D hx hc hw hv hp hb =>
    cases h' with
    | @stage t' i' x' own' v0' _ D' hx' hc' hw' hv' hp' hb' =>
      obtain rfl := seat_ext (Fin.ext (hc.trans hc'.symm)) hw hw' (by unfold scaleAt at hb hb'; omega)
      exact W.path D.ev D'.ev (.inl ((R.order D D').2 (hp.lt hp' (by omega))))
    | @load u i' x' s v0' q n _ D' hs hc' hw' hv' hq hn hp' hb' =>
      have htu : t.1 = u.1 := Fin.ext (hc.trans hc'.symm)
      obtain ⟨-, z, hz, hsz⟩ := in_scale W u (v := v) (by rw [← sq_eq W htu]; exact hv) hw' hf
      exact lapped R D D' htu hw hw' hz hsz.2.2.2.1 (hp.lt hsz.on (.inr ⟨rfl, by decide⟩)) (hsz.on.lt hp' (by have := (lines q hq).2.2.2.2.1; omega))
  | @load t i x s v0 q n _ D hs hc hw hv hq hn hp hb =>
    cases h' with
    | load => omega
    | @stage u i' x' own' v0' _ D' hx' hc' hw' hv' hp' hb' =>
      have htu : t.1 = u.1 := Fin.ext (hc.trans hc'.symm)
      obtain ⟨-, -, ⟨z, hz, hsz⟩, -⟩ := in_quarter W u (v := v) (q := 3) (by rw [← sq_eq W htu]; exact hv) hw' (by decide)
      exact lapped R D D' htu hw hw' hz hsz.2.2.2.1 (hp.lt hsz.on (.inr ⟨rfl, by have := (lines q hq).2.2.2.2.2; change _ < 1851; omega⟩)) (hsz.on.lt hp' (by omega))

/-- The staging of one entry. -/
theorem stage_rec {r : Rec} {s : Nat} {own : Bool} (h : W.Rcd t i x r) (hx : x.act = .stage s own) : ∃ v : Nat, r.own = [[.acc ⟨by_ t.1 (scaleAt s) 4, .write .weak v⟩]] := by
  obtain ⟨_, hd⟩ := h.did
  rw [hx] at hd
  generalize W.told t i = q at hd; generalize W.told t (i + 1) = q' at hd
  cases hd with
  | bad hs => cases hs
  | loose _ ha => simp at ha
  | stage => exact ⟨_, rfl⟩

theorem Scale.inj (R : W.Right) (h : Scale W c p v 0 a) (h' : Scale W c p v 0 b) : a = b := by
  cases h with
  | @stage t i x own v0 _ D hx hc hw hv hp hb =>
    cases h' with
    | @stage t' i' x' own' v0' _ D' hx' hc' hw' hv' hp' hb' =>
      obtain rfl := seat_ext (Fin.ext (hc.trans hc'.symm)) hw hw' (by unfold scaleAt at hb hb'; omega)
      obtain ⟨rfl, rfl⟩ := R.once D D' ⟨hp.1.trans hp'.1.symm, hp.2.1.trans hp'.2.1.symm, hp.2.2.trans hp'.2.2.symm⟩
      obtain ⟨r, _, hr, -⟩ := D.rcd R fun _ => by_meet
      obtain ⟨n1, n2, e1, e2, e3⟩ := W.number hr.rec_ D.ev D'.ev
      obtain ⟨_, ho⟩ := stage_rec hr hx
      rw [ho] at e1 e2
      refine e3 ?_
      rcases n1 with _ | n1 <;> rcases n2 with _ | n2 <;> simp at e1 e2 <;> rfl

/-- **What is loaded has been staged in the same square.** -/
theorem Scale.source (R : W.Right) (hf : field k 1304 1 = 1) (h : Scale W c p v 1 e) : ∃ a, Scale W c p v 0 a := by
  cases h with
  | @load u i x s v0 q n _ D hs hc hw hv hq hn hp hb =>
    obtain ⟨t, htu, hwt, rfl⟩ := thread_at W (u := u) hs
    obtain ⟨-, z, hz, hsz⟩ := in_scale W u hv hw hf
    obtain ⟨i2, x2, v2, m, g1, g2, g3, D2, -⟩ := heard R D htu hwt hw hz hsz.2.2.2.1 (hsz.on.lt hp (.inr ⟨rfl, by have := (lines q hq).2.2.2.2.1; omega⟩))
    have hvt : v < W.sq (World.clu t) := by rw [sq_eq W htu]; exact hv
    obtain ⟨own, y, hy, hsy⟩ := (in_scale W t hvt hwt hf).1
    obtain ⟨i3, r, -, o⟩ := before R D2 hy hsy.2.2.2.2 (hsy.on.lt ⟨g1.trans hsz.1, g2.trans hsz.2.1, g3.trans hsz.2.2.1⟩ (.inr ⟨rfl, by decide⟩))
    obtain ⟨w, hw'⟩ := stage_rec o.toRcd hsy.2.2.2.1
    obtain ⟨a, ha⟩ := o.all (j := 0) (n := 0) (by rw [hw']; rfl)
    exact ⟨a, .stage ⟨o.tag, ha⟩ hsy.2.2.2.1 ((congrArg Fin.val htu).trans hc) hwt hvt hsy.on hb⟩

/-- The scales. -/
theorem _root_.Lachesis.GemmListener.held_scales (R : W.Right) (_ : c < k.nctas) (hp : 33280 ≤ p ∧ p < 33792) : Held W.H (sm c p) W.Done := by
  refine held_plain (T := fun e => field k 1304 1 = 1 ∧ ∃ v κ, Scale W c p v κ e) W.ha (fun hi _ hl => scale_of R hp hi hl) (fun hi hl => ?_) (fun ⟨_, _, _, h⟩ => h.data.1) (fun ⟨_, _, _, h⟩ hw => (h.data.2.1 hw).2) ?_ ?_
  · rw [W.init_sm hi hl]; rfl
  · rintro a b ⟨hf, v, κ, h⟩ ⟨-, v', κ', h'⟩ hw hne -
    obtain rfl := (h.data.2.1 hw).1
    rcases Nat.lt_trichotomy v v' with hlt | rfl | hlt
    · exact .inl (h.lt R hf h' (.inl hlt) (.inl rfl))
    · by_cases hκ : κ' = 0
      · subst hκ; exact (hne (h.inj R h')).elim
      · obtain rfl : κ' = 1 := by cases h' <;> simp at hκ ⊢
        exact .inl (h.lt R hf h' (.inr ⟨rfl, rfl, rfl⟩) (.inl rfl))
    · exact .inr (.inl (h'.lt R hf h (.inl hlt) (.inr rfl)))
  · rintro e ⟨hf, v, κ, h⟩ hr
    obtain rfl := h.data.2.2.1 hr
    obtain ⟨a, ha⟩ := h.source R hf
    exact .inr ⟨a, ⟨hf, v, 0, ha⟩, by cases ha with | stage D => simp [Exec.Writes, acc?, D.ev, Op.writes], ha.data.2.2.2.1, by rintro rfl; have := ha.data.2.2.1 hr; omega, ha.lt R hf h (.inr ⟨rfl, rfl, rfl⟩) (.inl rfl)⟩

end Lachesis.GemmListener.Quarter
