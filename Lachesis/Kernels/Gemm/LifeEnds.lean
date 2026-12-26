import Kernels.Gemm.LifeWaits

/-! # What reaches into another block is waited for there -/

namespace Lachesis.Gemm
open Front Exec Ring

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E}

namespace World
variable (R : W.Right) (hd : W.Done) {t : Thread k} {i j v r : Nat} {x : Entry} {y : Ev Loc} {e e' i0 : E} {w : Val} {wr : Wr} {s : Scope}
include R hd

omit R hd in
/-- A thread of another block of the cluster. -/
theorem other (D : W.H.ev e = .own t (t, i) j y) (hr : r < 4) {w' l : Nat} (hw : w' < 8) (hl : l < 32) : ∃ u : Thread k, u.1.val = bl k t.1 r ∧ wp u = w' ∧ ln u = l ∧ clu u = clu t ∧ W.Live u ∧ rk k u.1 = r := by
  obtain ⟨u, hu, h1, h2⟩ := W.set.thread (W.set.bl_lt t.1.isLt hr) hw hl
  have hc := clu_of W.set hr hu
  exact ⟨u, hu, h1, h2, hc, ⟨t, e, _, _, _, hc.symm, D⟩, by rw [hu]; exact W.set.rk_bl t.1.isLt hr⟩

omit R hd in
theorem near (h : Setup k d) (hr : r < 4) : bl k t.1 0 = bl k (bl k t.1 r) 0 ∧ rk k (bl k t.1 r) = r ∧ bl k t.1 r < k.nctas :=
  ⟨(h.bl_bl t.1.isLt hr (by decide)).symm, h.rk_bl t.1.isLt hr, h.bl_lt t.1.isLt hr⟩

theorem ends_back (D : W.Do t i x j (.acc ⟨mb (bl k t.1 0) (backAt (v % 2)), .rmw (.strong (.relaxed, wr) s) (.mb 1 (0 : Nat)) (some .ret) w⟩) e) (hv : v < W.sq (clu t)) (hxv : x.v = v + 1) (hx : x.act = .arrive 0 (backAt (v % 2)) 0 wr s) : W.Ends (bl k t.1 0) e := by
  obtain ⟨u, hu, h1, -, hc, hL, hk⟩ := other D.ev (r := 0) (by decide) (w' := 1) (l := 0) (by decide) (by decide)
  obtain ⟨m, q, hq, hm⟩ := wait_back hd hL h1 hk (v := v) (hc ▸ hv)
  obtain ⟨n1, n2, n3⟩ := near (t := t) W.set (r := 0) (by decide)
  have hr := W.set.rk_lt t.1
  have ht := And.intro (W.set.wp_lt t) (ln_lt t)
  have hp : 32 * (if rk k t.1 = 0 then Wd.reader (wp t) else 7 + 6 * (rk k t.1 - 1) + if wp t = 0 then 0 else Wd.reader (wp t) - 1) + ln t < 800 := by
    unfold Wd.reader; split_ifs <;> omega
  rw [hu] at hq
  refine ends_counted R hd (w := .back (bl k t.1 0) (v % 2)) ⟨⟨n3, n2, Nat.mod_lt _ (by decide)⟩, hp, t, i, x, e, ⟨n1, by omega, by omega, rfl, _, _, hx⟩, ?_⟩ hq hm (.inl rfl)
  change W.Hit t i x _ ((Mode.ring 800 []).upd _) e e
  rw [Mode.upd_ring hp]; exact .own D

theorem ends_tempty (D : W.Do t i x j (.acc ⟨mb (bl k t.1 (lead (rk k t.1))) (temptyAt (v % 4)), .rmw (.strong (.relaxed, wr) s) (.mb 1 (0 : Nat)) (some .ret) w⟩) e) (hw : 4 ≤ wp t) (hv : v < W.sq (clu t)) (hxv : x.v = v + 1) (hx : x.act = .arrive (lead (rk k t.1)) (temptyAt (v % 4)) 0 wr s) : W.Ends (bl k t.1 (lead (rk k t.1))) e := by
  have hr := W.set.rk_lt t.1
  have ht := And.intro (W.set.wp_lt t) (ln_lt t)
  have hl : lead (rk k t.1) < 4 ∧ lead (rk k t.1) % 2 = 0 ∧ rk k t.1 - lead (rk k t.1) < 2 := by unfold lead; omega
  obtain ⟨u, hu, h1, -, hc, hL, hk⟩ := other D.ev hl.1 (w' := 0) (l := 0) (by decide) (by decide)
  obtain ⟨m, q, hq, hm⟩ := wait_tempty hd hL h1 (by rw [hk]; exact hl.2.1) (v := v) (hc ▸ hv)
  obtain ⟨n1, n2, n3⟩ := near (t := t) W.set hl.1
  have hp : 128 * (rk k t.1 - lead (rk k t.1)) + 32 * (wp t - 4) + ln t < 256 := by omega
  rw [hu] at hq
  refine ends_counted R hd (w := .tempty (bl k t.1 (lead (rk k t.1))) (v % 4)) ⟨⟨n3, by rw [n2]; exact hl.2.1, Nat.mod_lt _ (by decide)⟩, hp, t, i, x, e, ?_, ?_⟩ hq hm (.inl rfl)
  · simp only [Wd.Seat, Wd.blk, n2]
    exact ⟨n1, hw, by omega, by omega, trivial, trivial, _, _, hx⟩
  · change W.Hit t i x _ ((Mode.ring 256 []).upd _) e e
    rw [Mode.upd_ring hp]; exact .own D

theorem ends_arm (D : W.Do t i x j (.acc ⟨mb (bl k t.1 (ln t)) (ansAt (v % 2)), .rmw (.strong (.relaxed, wr) s) (.mb 1 (16 : Nat)) (some .ret) w⟩) e) (hw : wp t = 1 ∧ rk k t.1 = 0 ∧ ln t < 4) (hv : v < W.sq (clu t)) (hxv : x.v = v + 1) (hx : x.act = .arrive (ln t) (ansAt (v % 2)) 16 wr s) : W.Ends (bl k t.1 (ln t)) e := by
  obtain ⟨u, hu, h1, -, hc, hL, hk⟩ := other D.ev hw.2.2 (w' := 0) (l := 0) (by decide) (by decide)
  obtain ⟨q, hq⟩ := wait_ans hd hL h1 (v := v) (hc ▸ hv)
  obtain ⟨n1, n2, n3⟩ := near (t := t) W.set hw.2.2
  rw [hu] at hq
  refine ends_counted R hd (w := .ans (bl k t.1 (ln t)) (v % 2)) (p := 0) ⟨⟨n3, Nat.mod_lt _ (by decide)⟩, Nat.succ_pos _, t, i, x, e, ?_, .own D⟩ hq (Nat.lt_succ_self _) (.inl rfl)
  simp only [Wd.Seat, Wd.blk, n2]
  exact ⟨n1, hw.2.1, hw.1, by omega, by omega, .inl ⟨trivial, trivial, _, _, hx⟩⟩

theorem ends_ask {n : Nat} (D : W.Do t i x 0 (.issue (.tryCancel n)) i0) (he : W.H.ev e = .unit i0 (.signal (mb (bl k t.1 r) (ansAt (v % 2))) (.mb 0 (-16)) w)) (hr : r < 4) (hw : wp t = 1 ∧ rk k t.1 = 0) (hv : v < W.sq (clu t)) (hxv : x.v = v + 1) (hx : x.act = .ask (v % 2)) (h : e' = e ∨ W.H.Before e' e) : W.Ends (bl k t.1 r) e' := by
  obtain ⟨u, hu, h1, -, hc, hL, hk⟩ := other D.ev hr (w' := 0) (l := 0) (by decide) (by decide)
  obtain ⟨q, hq⟩ := wait_ans hd hL h1 (v := v) (hc ▸ hv)
  obtain ⟨n1, n2, n3⟩ := near (t := t) W.set hr
  rw [hu] at hq
  refine ends_counted R hd (w := .ans (bl k t.1 r) (v % 2)) (p := 1) ⟨⟨n3, Nat.mod_lt _ (by decide)⟩, Nat.lt_succ_self 1, t, i, x, i0, ?_, .unit D he⟩ hq (Nat.lt_succ_self _) h
  simp only [Wd.Seat, Wd.blk, n2]
  exact ⟨n1, hw.2, hw.1, by omega, by omega, .inr ⟨trivial, hx⟩⟩

theorem ends_empty (D : W.Do t i x 0 (.issue .commit) i0) (he : W.H.ev e = .unit i0 (.signal (mb (bl k t.1 r) (emptyAt ((v * steps k + j) % 8))) (.mb 1 0) w)) (hw : wp t = 0 ∧ rk k t.1 % 2 = 0) (hr : r ∈ fillers (rk k t.1)) (hv : v < W.sq (clu t)) (hj : j < steps k) (hxv : x.v = v + 1) (hxj : x.j = j + 1) (hx : x.act = .commit (emptyAt ((v * steps k + j) % 8)) (fillers (rk k t.1))) : W.Ends (bl k t.1 r) e := by
  have hk4 := W.set.rk_lt t.1
  obtain ⟨p, hr4, hp, hs⟩ : ∃ p, r < 4 ∧ p < 1 + r % 2 ∧ (r = 0 ∧ rk k t.1 = 0 ∧ p = 0 ∨ r = 2 ∧ rk k t.1 = 2 ∧ p = 0 ∨ r % 2 = 1 ∧ rk k t.1 = 2 * p ∧ p < 2) := by
    obtain h | h : rk k t.1 = 0 ∨ rk k t.1 = 2 := by omega
    all_goals rw [h] at hr ⊢; simp only [fillers, ↓reduceIte, OfNat.ofNat_ne_zero, List.mem_cons, List.not_mem_nil, or_false] at hr
    · rcases hr with rfl | rfl | rfl <;> exact ⟨0, by decide⟩
    · rcases hr with rfl | rfl | rfl
      exacts [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]
  obtain ⟨u, hu, h1, -, hc, hL, hk⟩ := other D.ev hr4 (w' := 2) (l := 0) (by decide) (by decide)
  have hg : v * steps k + j < W.sq (clu t) * steps k := by
    have := Nat.mul_le_mul_right (steps k) (Nat.succ_le_of_lt hv); rw [Nat.succ_mul] at this; omega
  obtain ⟨m, q, hq, hm⟩ := wait_empty hd hL h1 (hc ▸ hg)
  obtain ⟨n1, n2, n3⟩ := near (t := t) W.set hr4
  rw [hu] at hq
  refine ends_counted R hd (w := .empty (bl k t.1 r) ((v * steps k + j) % 8)) (p := p) ⟨⟨n3, Nat.mod_lt _ (by decide)⟩, by simp only [Wd.mode, n2]; exact hp, t, i, x, i0, ?_, ?_⟩ hq hm (.inl rfl)
  · simp only [Wd.Seat, Wd.blk, n2]
    exact ⟨n1, hw.1, by omega, by omega, by rw [hxv, hxj, Nat.add_sub_cancel, Nat.add_sub_cancel]; omega, hx, hs⟩
  · change W.Hit t i x _ ((Mode.ring (1 + rk k (bl k t.1 r) % 2) []).upd _) e i0
    rw [n2, Mode.upd_ring hp]; exact .unit D he

theorem ends_tfull {h : Nat} (hh : h < 2) (D : W.Do t i x 0 (.issue .commit) i0) (he : W.H.ev e = .unit i0 (.signal (mb (bl k t.1 (rk k t.1 + h)) (tfullAt (v % 4))) (.mb 1 0) w)) (hw : wp t = 0 ∧ rk k t.1 % 2 = 0) (hv : v < W.sq (clu t)) (hxv : x.v = v + 1) (hx : x.act = .commit (tfullAt (v % 4)) [rk k t.1, rk k t.1 + 1]) (h' : e' = e ∨ W.H.Before e' e) : W.Ends (bl k t.1 (rk k t.1 + h)) e' := by
  have hk4 := W.set.rk_lt t.1
  have hr4 : rk k t.1 + h < 4 := by omega
  obtain ⟨u, hu, h1, -, hc, hL, hk⟩ := other D.ev hr4 (w' := 4) (l := 0) (by decide) (by decide)
  obtain ⟨q, hq⟩ := wait_tfull hd hL (by omega) (v := v) (hc ▸ hv)
  obtain ⟨n1, n2, n3⟩ := near (t := t) W.set hr4
  rw [hu] at hq
  refine ends_counted R hd (w := .tfull (bl k t.1 (rk k t.1 + h)) (v % 4)) (p := 0) ⟨⟨n3, Nat.mod_lt _ (by decide)⟩, Nat.succ_pos _, t, i, x, i0, ?_, .unit D he⟩ hq (Nat.lt_succ_self _) h'
  simp only [Wd.Seat, Wd.blk, n2]
  exact ⟨n1, hw.1, by omega, by omega, by unfold lead; omega, trivial, _, hx⟩

/-- **What comes before a square's last commit is over in both blocks of the pair** before their storing warps go on. -/
theorem tile {h : Nat} (hh : h < 2) (hL : W.Live t) (hw : wp t = 0 ∧ rk k t.1 % 2 = 0) (hl : ln t = el t) (hv : v < W.sq (clu t)) : ∃ i x i0 fp w e, x.v = v + 1 ∧ x.j = steps k + 1 ∧ W.Do t i x 0 (.issue .commit) i0 ∧ W.H.ev e = .unit i0 (.signal fp (.mb 1 0) w) ∧
    ∀ e', W.H.Before e' e → W.Ends (bl k t.1 (rk k t.1 + h)) e' := by
  have hx : ∃ m, (⟨v + 1, steps k + 1, 1022, m, .commit (tfullAt (v % 4)) [rk k t.1, rk k t.1 + 1], true⟩ : Entry) ∈ W.prog t := by
    refine Exists.imp (fun _ => of_visit hv) ?_
    unfold visit
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hw.1]
    unfold multiplying
    simp only [hw.2, ↓reduceIte, List.mem_append]
    exact ⟨_, .inr (.tail _ (.head _))⟩
  obtain ⟨m, hx⟩ := hx
  obtain ⟨i, rc, V⟩ := hd.all t hL _ hx fun _ => hl
  obtain ⟨_, _, _, _, hr⟩ := V.said
  cases hr with
  | bad hs => cases hs
  | loose _ ha => simp at ha
  | @commit _ _ _ f =>
    obtain ⟨e, i0, b, h1, h2, h3⟩ := hd.whole.unit_event (t := t) (n := i) (u := h) (j := 0) (x := .issue .commit) (b0 := .signal (mb (bl k t.1 (rk k t.1 + h)) (tfullAt (v % 4))) (.mb 1 0) (f h)) V.rec_
      (by obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
          all_goals rfl) (by
        rw [ownAt, V.rec_]
        obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
        all_goals rfl)
    rw [Same.signal h3] at h1
    exact ⟨i, _, i0, _, _, e, rfl, rfl, ⟨V.tag, h2⟩, h1, fun e' h' => ends_tfull R hd hh ⟨V.tag, h2⟩ h1 hw hv rfl rfl (.inr h')⟩

/-- What a product does in either block of its pair. -/
theorem ends_mma {g : AsyncOp} {b : Access Loc E .unit} {b0 : Access Loc Nat .unit} {u h : Nat} (hh : h < 2) (D : W.Do t i x 0 (.issue g) i0) (hg : g.committed = true) (he : W.H.ev e = .unit i0 b) (hb : Same t i u b b0) (h0 : Half b0.op) (hw : wp t = 0 ∧ rk k t.1 % 2 = 0) (hl : ln t = el t) (hv : v < W.sq (clu t)) (hj : j < steps k) (hxv : x.v = v + 1) (hxj : x.j = j + 1) : W.Ends (bl k t.1 (rk k t.1 + h)) e := by
  obtain ⟨i', x', i1, _, _, s, h1, h2, D', hs, H⟩ := tile R hd hh ⟨t, i0, _, _, _, rfl, D.ev⟩ hw hl hv
  exact H e (before_commit he hb h0 D.ev hg hs D'.ev ((R.order D D').2 (.inr ⟨by omega, .inl (by omega)⟩)))

/-- What a copy brings to a block, and its signal at the first block of the pair. -/
theorem ends_load {r r' p : Nat} (hr : r < 4) (hr' : r' < 4) (hp : lead r' = lead r) (D : W.Do t i x 0 (.issue .bulkMb) i0) (he : W.H.ev e = .unit i0 (.signal (mb (bl k t.1 (lead r)) (fullAt ((v * steps k + j) % 8))) (.mb 0 (-(8192 : Nat))) w)) (hw : wp t = 2) (hv : v < W.sq (clu t)) (hj : j < steps k) (hxv : x.v = v + 1) (hxj : x.j = j + 1)
    {ds : List Nat} {o X Y Z : Nat} {b : Arr} (hx : x.act = .load ds o (fullAt ((v * steps k + j) % 8)) b X Y Z) (hs : (Wd.sources (lead r))[p]? = some (rk k t.1, Wd.part x.i)) (h : e' = e ∨ W.H.Before e' e) : W.Ends (bl k t.1 r') e' := by
  have hl : lead r < 4 ∧ lead r % 2 = 0 ∧ lead r + r' % 2 = r' := by unfold lead at *; omega
  have hp6 : p < 6 := by
    have := (List.getElem?_eq_some_iff.1 hs).1
    unfold Wd.sources at this; split at this <;> exact this
  obtain ⟨n1, n2, n3⟩ := near (t := t) W.set hl.1
  obtain ⟨u, hu, h1, h2, hc, hL, hk⟩ := other D.ev hl.1 (w' := 0) (l := chosen k (bl k t.1 (lead r)) 0) (by decide) (chosen_lt _ _)
  obtain ⟨iq, xq, wq, q, q1, q2, Dq, hq⟩ := wait_full hd hL h1 (by rw [hk]; exact hl.2.1) (v := v) (hc ▸ hv) hj
  obtain ⟨i', x', i1, _, _, s, h3, h4, D', hs', H⟩ := tile R hd (h := r' % 2) (Nat.mod_lt _ (by decide)) hL ⟨h1, by rw [hk]; exact hl.2.1⟩ (by rw [el, h2, hu, h1]) (v := v) (hc ▸ hv)
  rw [hu] at hq
  have h5 : W.H.Before e q := (counted R (w := .full (bl k t.1 (lead r)) ((v * steps k + j) % 8)) (m := (v * steps k + j) / 8) (p := p + 1) ⟨⟨n3, by rw [n2]; exact hl.2.1, Nat.mod_lt _ (by decide)⟩, by change p + 1 < 1 + 6; omega, t, i, x, i0, by
    simp only [Wd.Seat, Wd.blk, n2]
    exact ⟨n1, hw, by omega, by omega, by rw [hxv, hxj, Nat.add_sub_cancel, Nat.add_sub_cancel]; omega, .inr ⟨Nat.succ_pos _, ⟨_, _, _, _, _, _, hx⟩, hs⟩⟩, by
    have : (Mode.ring 1 [8192, 8192, 8192, 8192, 8192, 8192]).upd (p + 1) = .mb 0 (-(8192 : Nat)) := by interval_cases p <;> rfl
    change W.Hit t i x _ ((Mode.ring 1 [8192, 8192, 8192, 8192, 8192, 8192]).upd (p + 1)) e i0
    rw [this]; exact .unit D he⟩ hq (Nat.lt_succ_self _)).1
  have h6 : W.H.Before q s := (wait_before Dq.ev (W.po Dq.ev D'.ev (.inl ((R.order Dq D').2 (.inr ⟨by omega, .inl (by omega)⟩)))) (.inl (by simp [Exec.acq, acc?, Dq.ev, Op.acq, Op.mapR]))).trans (.single (.inl (.inr (.inl (by simp [issueOf, hs'])))))
  have := H e' ((h.elim (· ▸ h5) (·.trans h5)).trans h6)
  rw [hk, hu, W.set.bl_bl t.1.isLt hl.1 (by omega), hl.2.2] at this
  exact this

end World
end Lachesis.Gemm
