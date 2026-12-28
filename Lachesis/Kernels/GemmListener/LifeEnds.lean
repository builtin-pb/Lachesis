import Kernels.GemmListener.LifeWaits

/-! # What reaches into another block is waited for there -/

namespace Lachesis.GemmListener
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
  have hp : Wd.readAt (rk k t.1) (wp t) (ln t) < 802 := by
    unfold Wd.readAt; split_ifs <;> omega
  rw [hu] at hq
  refine ends_counted R hd (w := .back (bl k t.1 0) (v % 2)) ⟨⟨n3, n2, Nat.mod_lt _ (by decide)⟩, hp, t, i, x, e, ⟨n1, by omega, by omega, rfl, _, _, hx⟩, ?_⟩ hq hm (.inl rfl)
  change W.Hit t i x _ ((Mode.ring 802 []).upd _) e e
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

omit R hd in
theorem step_lt {V : Nat} (hv : v < V) (hj : j < steps k) : v * steps k + j < V * steps k := by
  have := Nat.mul_le_mul_right (steps k) (Nat.succ_le_of_lt hv); rw [Nat.succ_mul] at this; omega

/-- Arrivals at `empty`: the block's loader waits once more for each stage in the end. -/
theorem ends_at_empty {p : Nat} (D : W.Do t i x i' y i0) (hr : r < 4) (hv : v < W.sq (clu t)) (hj : j < steps k) (hp : p < 2 + 2 * (r % 2)) (hs : (Wd.empty (bl k t.1 r) ((v * steps k + j) % 8)).Seat ((v * steps k + j) / 8) p t x)
    (H : W.Hit t i x (mb (bl k t.1 r) (emptyAt ((v * steps k + j) % 8))) (.mb 1 0) e i0) : W.Ends (bl k t.1 r) e := by
  obtain ⟨u, hu, h1, -, hc, hL, hk⟩ := other D.ev hr (w' := 2) (l := 0) (by decide) (by decide)
  obtain ⟨m, q, hq, hm⟩ := wait_empty hd hL h1 (hc ▸ step_lt hv hj)
  obtain ⟨-, n2, n3⟩ := near (t := t) W.set hr
  rw [hu] at hq
  rw [← n2] at hp
  refine ends_counted R hd (w := .empty (bl k t.1 r) ((v * steps k + j) % 8)) (p := p) ⟨⟨n3, Nat.mod_lt _ (by decide)⟩, hp, t, i, x, i0, hs, ?_⟩ hq hm (.inl rfl)
  change W.Hit t i x _ ((Mode.ring (2 + 2 * (rk k (bl k t.1 r) % 2)) []).upd _) e i0
  rw [Mode.upd_ring hp]; exact H

theorem ends_empty (D : W.Do t i x 0 (.issue .commit) i0) (he : W.H.ev e = .unit i0 (.signal (mb (bl k t.1 r) (emptyAt ((v * steps k + j) % 8))) (.mb 1 0) w)) (hw : wp t = 0 ∧ rk k t.1 % 2 = 0) (hr : r < 4) (hv : v < W.sq (clu t)) (hj : j < steps k) (hxv : x.v = v + 1) (hxj : x.j = j + 1) (hx : x.act = .commit (emptyAt ((v * steps k + j) % 8)) [0, 1, 2, 3]) : W.Ends (bl k t.1 r) e := by
  have hk4 := W.set.rk_lt t.1
  exact ends_at_empty R hd D hr hv hj (p := rk k t.1 / 2) (by omega) ⟨(near W.set hr).1, by omega, by omega, by rw [hxv, hxj, Nat.add_sub_cancel, Nat.add_sub_cancel]; omega, .inl ⟨hw.1, hx, by omega, by omega⟩⟩ (.unit D he)

/-- The listeners' arrivals there, at the second block of each pair. -/
theorem ends_hear {i j : Nat} {n : Nat} (D : W.Do t i x n (.acc ⟨mb (bl k t.1 r) (emptyAt ((v * steps k + j) % 8)), .rmw (.strong (.relaxed, wr) s) (.mb 1 (0 : Nat)) (some .ret) w⟩) e) (hw : wp t = 3 ∧ r < 4 ∧ rk k t.1 % 2 = 1 ∧ r % 2 = 1) (hv : v < W.sq (clu t)) (hj : j < steps k) (hxv : x.v = v + 1) (hxj : x.j = j + 1)
    (hx : x.act = .arrive r (emptyAt ((v * steps k + j) % 8)) 0 wr s) : W.Ends (bl k t.1 r) e := by
  have hk4 := W.set.rk_lt t.1
  obtain ⟨n1, n2, -⟩ := near (t := t) W.set hw.2.1
  refine ends_at_empty R hd D hw.2.1 hv hj (p := 2 + rk k t.1 / 2) (by omega) ⟨n1, by omega, by omega, by rw [hxv, hxj, Nat.add_sub_cancel, Nat.add_sub_cancel]; omega, .inr ⟨hw.1, ?_, ?_, rfl⟩⟩ (.own D) <;> simp only [Wd.blk, n2]
  · exact ⟨_, _, hx⟩
  · exact hw.2.2.1.trans hw.2.2.2.symm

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
  have hx : ∃ m, (⟨v + 1, steps k + 1, 1021, m, .commit (tfullAt (v % 4)) [rk k t.1, rk k t.1 + 1], true⟩ : Entry) ∈ W.prog t := by
    refine Exists.imp (fun _ => of_visit hv) ?_
    unfold visit
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hw.1]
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

/-- Arrivals and signals at `full`: the block's multiplying warp, or its listener, waits for each filling. -/
theorem ends_at_full {n p : Nat} (D : W.Do t i x n y i0) (hr : r < 4) (hv : v < W.sq (clu t)) (hj : j < steps k) (hp : p < ((Wd.full (bl k t.1 r) ((v * steps k + j) % 8)).mode k).slots) (hs : (Wd.full (bl k t.1 r) ((v * steps k + j) % 8)).Seat ((v * steps k + j) / 8) p t x)
    (H : W.Hit t i x (mb (bl k t.1 r) (fullAt ((v * steps k + j) % 8))) (((Wd.full (bl k t.1 r) ((v * steps k + j) % 8)).mode k).upd p) e i0) (h : e' = e ∨ W.H.Before e' e) : W.Ends (bl k t.1 r) e' := by
  obtain ⟨u, hu, hw, hc, hL⟩ : ∃ u : Thread k, u.1.val = bl k t.1 r ∧ (wp u = 0 ∧ rk k u.1 % 2 = 0 ∨ wp u = 3 ∧ rk k u.1 % 2 = 1 ∧ ln u = el u) ∧ clu u = clu t ∧ W.Live u := by
    rcases Nat.mod_two_eq_zero_or_one r with h2 | h2
    · obtain ⟨u, hu, h1, -, hc, hL, hk⟩ := other D.ev hr (w' := 0) (l := 0) (by decide) (by decide)
      exact ⟨u, hu, .inl ⟨h1, hk ▸ h2⟩, hc, hL⟩
    · obtain ⟨u, hu, h1, hl, hc, hL, hk⟩ := other D.ev hr (w' := 3) (l := chosen k (bl k t.1 r) 3) (by decide) (chosen_lt _ _)
      exact ⟨u, hu, .inr ⟨h1, hk ▸ h2, by rw [el, hl, hu, h1]⟩, hc, hL⟩
  obtain ⟨q, hq⟩ := wait_full hd hL hw (v := v) (hc ▸ hv) hj
  rw [hu] at hq
  exact ends_counted R hd (w := .full (bl k t.1 r) ((v * steps k + j) % 8)) ⟨⟨(near (t := t) W.set hr).2.2, Nat.mod_lt _ (by decide)⟩, hp, t, i, x, i0, hs, H⟩ hq (Nat.lt_succ_self _) h

/-- What a copy brings to a block, and its signal there. -/
theorem ends_load {p : Nat} (hr : r < 4) (D : W.Do t i x 0 (.issue .bulkMb) i0) (he : W.H.ev e = .unit i0 (.signal (mb (bl k t.1 r) (fullAt ((v * steps k + j) % 8))) (.mb 0 (-(8192 : Nat))) w)) (hw : wp t = 2) (hv : v < W.sq (clu t)) (hj : j < steps k) (hxv : x.v = v + 1) (hxj : x.j = j + 1)
    {ds : List Nat} {o X Y Z : Nat} {b : Arr} (hx : x.act = .load ds o (fullAt ((v * steps k + j) % 8)) b X Y Z) (hs : (Wd.sources r)[p]? = some (rk k t.1, Wd.part x.i)) (h : e' = e ∨ W.H.Before e' e) : W.Ends (bl k t.1 r) e' := by
  have hp : p < 3 := (List.getElem?_eq_some_iff.1 hs).1
  obtain ⟨n1, n2, -⟩ := near (t := t) W.set hr
  refine ends_at_full R hd D hr hv hj (p := 2 - rk k (bl k t.1 r) % 2 + p) (by simp only [Wd.mode, Mode.slots, List.length_cons, List.length_nil]; omega) ⟨n1, by omega, by omega, by rw [hxv, hxj, Nat.add_sub_cancel, Nat.add_sub_cancel]; omega, .inr (.inr ⟨p, rfl, hw, ⟨_, _, _, _, _, _, hx⟩, ?_⟩)⟩ ?_ h
  · simp only [Wd.blk, n2]; exact hs
  · simp only [Wd.mode]; rw [Wd.upd_full hp]; exact .unit D he

/-- The listener's word to its pair's first block. -/
theorem ends_heard {n : Nat} (D : W.Do t i x n (.acc ⟨mb (bl k t.1 (lead (rk k t.1))) (fullAt ((v * steps k + j) % 8)), .rmw (.strong (.relaxed, wr) s) (.mb 1 (0 : Nat)) (some .ret) w⟩) e) (hw : wp t = 3 ∧ rk k t.1 % 2 = 1) (hv : v < W.sq (clu t)) (hj : j < steps k) (hxv : x.v = v + 1) (hxj : x.j = j + 1)
    (hx : x.act = .arrive (lead (rk k t.1)) (fullAt ((v * steps k + j) % 8)) 0 wr s) : W.Ends (bl k t.1 (lead (rk k t.1))) e := by
  have hk4 := W.set.rk_lt t.1
  have hl : lead (rk k t.1) < 4 ∧ lead (rk k t.1) % 2 = 0 ∧ rk k t.1 = lead (rk k t.1) + 1 := by unfold lead; omega
  obtain ⟨n1, n2, -⟩ := near (t := t) W.set hl.1
  refine ends_at_full R hd D hl.1 hv hj (p := 1) (by simp only [Wd.mode, Mode.slots]; omega) ⟨n1, by omega, by omega, by rw [hxv, hxj, Nat.add_sub_cancel, Nat.add_sub_cancel]; omega, .inr (.inl ⟨rfl, ?_, hw.1, ?_, ?_⟩)⟩ ?_ (.inl rfl)
  iterate 3 simp only [Wd.blk, n2]; first | exact hl.2.1 | exact hl.2.2 | exact ⟨_, _, hx⟩
  · rw [show ((Wd.full (bl k t.1 (lead (rk k t.1))) ((v * steps k + j) % 8)).mode k).upd 1 = .mb 1 (0 : Nat) by simp [Wd.mode, Mode.upd, n2, hl.2.1]]
    exact .own D

end World
end Lachesis.GemmListener
