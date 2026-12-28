import Kernels.GemmListener.GoesPast

/-! # When a barrier's phase is full, whoever waited for the phase before has gone on -/

namespace Lachesis.GemmListener.World
open Front Exec Ring

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E} (R : W.Right) {t : Thread k} {v : Nat} {x : Entry}

/-- The thread has done something behind the entry. -/
def Beyond (W : World k d E) (t : Thread k) (x : Entry) : Prop := ∃ i y j y' e, W.Do t i y j y' e ∧ x.lt y

theorem beyond {u : Thread k} {i j : Nat} {y : Entry} {y' : Ev Loc} {e : E} (D : W.Do u i y j y' e) (h : x.lt y) (h1 : u.1 = t.1) (h2 : wp u = wp t) (h3 : ln u = ln t) : W.Beyond t x := by
  obtain rfl := thread_ext (congrArg Fin.val h1) h2 h3; exact ⟨_, _, _, _, _, D, h⟩

/-- Where the entries stand that give a stage back: a commit, or a listener's arrival. -/
theorem empty_at {u : Thread k} {j' g p c : Nat} {y : Entry} (hs : (Wd.empty c (g % 8)).Seat (g / 8) p u y) (hk : Kind k u.1 (wp u) (ln u) (el u) (W.sq (clu u)) y)
    (hg : v * steps k + j' = g) (hj : j' < steps k) : y.v = v + 1 ∧ y.j = j' + 1 ∧ (wp u = 0 ∧ y.i = 1005 ∧ rk k u.1 = 2 * p ∧ p < 2 ∨ wp u = 3 ∧ ln u = el u ∧ 1907 < y.i ∧ rk k u.1 % 2 = rk k c % 2 ∧ p = 2 + rk k u.1 / 2) := by
  obtain ⟨-, hv, hj0, hs, h⟩ := hs
  have at_ (h : y.j ≤ steps k) : y.v = v + 1 ∧ y.j = j' + 1 := by
    obtain ⟨h4, h5⟩ := step_inj (S := steps k) (v := y.v - 1) (j := y.j - 1) (v' := v) (j' := j') (by omega) hj (by omega)
    omega
  rcases h with ⟨h0, ha, h1, h2⟩ | ⟨h0, ⟨_, _, ha⟩, h1, h2⟩
  · obtain ⟨-, -, h3, h4⟩ := at_empty hk ha (Nat.mod_lt _ (by decide))
    exact ⟨(at_ h3).1, (at_ h3).2, .inl ⟨h0, h4, h1, h2⟩⟩
  · obtain ⟨-, hl, -, -, j, h3, h4, h5⟩ := at_hear hk ha (Nat.mod_lt _ (by decide))
    exact ⟨(at_ (by omega)).1, (at_ (by omega)).2, .inr ⟨h0, hl, h5, h1, h2⟩⟩

theorem lt_j {x y : Entry} (hv : x.v = y.v) (hj : x.j < y.j) : x.lt y := .inr ⟨hv, .inl hj⟩

include R in
/-- All have read answer `v`. -/
theorem read_all {b : Thread k} (hb : rk k b.1 = 0) (hc : clu b = clu t) (hf : ∀ p < 802, ∃ a, W.bars.arr (.back b.1 (v % 2)) (v / 2) p a) (ht : wp t = 2 ∨ wp t = 1 ∧ rk k t.1 = 0 ∨ wp t = 0 ∨ 4 ≤ wp t ∨ wp t = 3 ∧ ln t = el t ∧ rk k t.1 % 2 = 1) :
    ∃ i y j y' e, W.Do t i y j y' e ∧ y.v = v + 1 ∧ y.v ≤ W.sq (clu t) ∧ (wp t = 2 ∧ y.j = steps k + 1 ∧ y.i = 563 ∨ wp t = 1 ∧ y.j = 0 ∧ y.i = 787 ∨ wp t = 0 ∧ y.j = 0 ∧ y.i = 872 ∨ 4 ≤ wp t ∧ y.j = 0 ∧ y.i = 1160 ∨ wp t = 3 ∧ y.j = steps k + 1 ∧ y.i = 1949) := by
  have w8 (u : Thread k) : wp u < 8 := W.set.wp_lt u
  have hlt : Wd.readAt (rk k t.1) (wp t) (ln t) < 802 := by
    have := W.set.rk_lt t.1; have := w8 t; have : ln t < 32 := Nat.mod_lt _ (by decide)
    unfold Wd.readAt; split_ifs <;> omega
  obtain ⟨a, ha⟩ := hf _ hlt
  obtain ⟨u, y, i, j, y', e, D, ⟨hn, h0, hv, hp, wr, sc, hy⟩, hm, hk⟩ := arr_do R ha
  obtain ⟨h1, h2⟩ := at_back hk hy (Nat.mod_lt _ (by decide))
  have hu : clu u = clu t := by
    have : bl k b.1 0 = b.1 := by have := own_bl W b; rwa [hb] at this
    exact hn.trans (by rw [← hc]; rfl)
  have ⟨t1, t3⟩ : (wp t = 1 → rk k t.1 = 0) ∧ (wp t = 3 → ln t = el t ∧ rk k t.1 % 2 = 1) := by rcases ht with h | h | h | h | h <;> constructor <;> intro <;> omega
  have ⟨u1, u3⟩ : (wp u = 1 → rk k u.1 = 0) ∧ (wp u = 3 → ln u = el u ∧ rk k u.1 % 2 = 1) := by rcases h2 with h | h | h | h | h <;> constructor <;> intro <;> omega
  obtain ⟨h3, h4, h5⟩ := seat_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (W.set.rk_lt t.1) (W.set.rk_lt u.1) (w8 t) (w8 u) t1 u1 (fun h => (t3 h).2) (fun h => (u3 h).2) hp
  have hb := same_block W hu h3.symm
  obtain rfl := thread_ext (congrArg Fin.val hb) h4.symm (by
    by_cases hw : wp t = 3
    · rw [(t3 hw).1, (u3 (h4 ▸ hw)).1, el, el, hb, h4]
    · exact (h5 hw).symm)
  have h6 : y.v = v + 1 := by clear h2 ht; omega
  exact ⟨i, y, j, y', e, D, h6, h1, h2.imp_right (.imp (.imp_right And.right) (.imp_right (.imp_right (.imp_right fun h => h.2.2))))⟩

include R in
/-- **When a phase is full, whoever waited for the one before has gone on.** -/
theorem stay_gone {w : Wd} {m : Nat} (h : Stay k t.1 (wp t) (ln t) (el t) (W.sq (clu t)) x w m) (hd : Does t x) (hf : W.bars.Filled w m) : W.Beyond t x := by
  have hS := W.set.steps_pos
  have ln32 (u : Thread k) : ln u < 32 := Nat.mod_lt _ (by decide)
  have r4 := W.set.rk_lt t.1
  have arr {p : Nat} (hp : p < (w.mode k).slots) := let ⟨a, ha⟩ := hf p hp; arr_do R ha
  have mem {u : Thread k} {y : Entry} {v' : Nat} (hy : y ∈ visit k u.1 (wp u) (ln u) (el u) (W.ans (clu u)) v') (hv : v' < W.sq (clu u)) : y ∈ W.prog u := mem_prog rfl hv hy
  cases h with
  | @asked v hw hr hv h =>
    obtain ⟨u, y, i, j, y', e, D, ⟨hu, hw1, h0, hs, hp, wr, sc, ha⟩, hy, hk⟩ := arr (p := ln t) (ln32 t)
    obtain ⟨h1, h2, h3⟩ := at_asked hk ha (Nat.mod_lt _ (by decide))
    have hu : u.1 = t.1 := Fin.ext hu
    obtain ⟨m, hz⟩ := (mem_ask (k := k) (c := u.1) (w := wp u) (l := ln u) (W := el u) (a := W.ans (clu u)) (v := v) hw1 (by rw [hu]; exact hr)).1
    obtain ⟨a, ha⟩ := waited_for R D (mem hz (by omega)) nofun rfl (lt_line (by dsimp only; omega) h2.symm (by dsimp only; omega)) (w := .go u.1 (v % 2)) rfl
      (fun D => ⟨⟨u.1.isLt, by rw [hu]; exact hr, Nat.mod_lt _ (by decide)⟩, u, _, _, _, _, _, _, D, rfl, hw1, Nat.succ_ne_zero _, by dsimp only; omega⟩) (n := v / 2) (p := ln t) (Nat.lt_succ_self _) (ln32 t)
    obtain ⟨u', z, i, j, y', e, D, ⟨hu', hw2, h0', hs', hp', wr, sc, ha⟩, hy, hk⟩ := arr_do R ha
    obtain ⟨h1', h2', h3'⟩ := at_go hk ha (Nat.mod_lt _ (by decide))
    exact beyond D (lt_line (by omega) (by omega) (by omega)) (Fin.ext (hu'.trans (congrArg Fin.val hu))) (hw2.trans hw.symm) hp'.symm
  | @go v hw hr hv h =>
    obtain ⟨u, y, i, j, y', e, D, ⟨hu, hw1, h0, hs, hp, wr, sc, ha⟩, hy, hk⟩ := arr (p := ln t) (ln32 t)
    obtain ⟨h1, h2, h3⟩ := at_go hk ha (Nat.mod_lt _ (by decide))
    have hu : u.1 = t.1 := Fin.ext hu
    obtain ⟨m, hz⟩ := (mem_go (k := k) (c := u.1) (w := wp u) (l := ln u) (W := el u) (a := W.ans (clu u)) (v := v + 2) hw1 (by rw [hu]; exact hr)).1
    rw [show (v + 2) % 2 = v % 2 by omega, show (v + 2) / 2 = v / 2 + 1 by omega] at hz
    obtain ⟨a, ha⟩ := waited_for R D (mem hz (by omega)) nofun rfl (lt_line (by dsimp only; omega) h2.symm (by dsimp only; omega)) (w := .asked u.1 (v % 2)) rfl
      (fun D => ⟨⟨u.1.isLt, by rw [hu]; exact hr, Nat.mod_lt _ (by decide)⟩, u, _, _, _, _, _, _, D, rfl, hw1, Nat.succ_ne_zero _, by dsimp only; omega⟩) (n := v / 2) (p := ln t) (Nat.lt_succ_self _) (ln32 t)
    obtain ⟨u', z, i, j, y', e, D, ⟨hu', hw2, h0', hs', hp', wr, sc, ha⟩, hy, hk⟩ := arr_do R ha
    obtain ⟨h1', h2', h3'⟩ := at_asked hk ha (Nat.mod_lt _ (by decide))
    exact beyond D (lt_line (by omega) (by omega) (by omega)) (Fin.ext (hu'.trans (congrArg Fin.val hu))) (hw2.trans hw.symm) hp'.symm
  | @back v hw hr h =>
    obtain ⟨i, y, j, y', e, D, h1, h2, h3⟩ := read_all R (t := t) hr rfl hf (.inr (.inl ⟨hw, hr⟩))
    exact ⟨i, y, j, y', e, D, lt_line (by omega) (by omega) (by omega)⟩
  | @ans v hv h =>
    obtain ⟨u, y, i, j, y', e, D, ⟨hu, hr, hw1, h0, hs, ⟨-, -, wr, sc, ha⟩ | ⟨hp, -⟩⟩, hy, hk⟩ := arr (p := 0) (by change 0 < 2; decide)
    · obtain ⟨h1, h2, h3⟩ := at_ans hk ha (Nat.mod_lt _ (by decide))
      obtain ⟨m, hz⟩ := (mem_ask (k := k) (c := u.1) (w := wp u) (l := ln u) (W := el u) (a := W.ans (clu u)) (v := v + 2) hw1 hr).2.2.1
      rw [show (v + 2) % 2 = v % 2 by omega, show (v + 2) / 2 = v / 2 + 1 by omega] at hz
      have hall := fun p (hp : p < 802) => waited_for R D (mem hz (by omega)) nofun rfl (lt_line (by dsimp only; omega) h2.symm (by dsimp only; omega)) (w := .back u.1 (v % 2)) rfl
        (fun D => ⟨⟨u.1.isLt, hr, Nat.mod_lt _ (by decide)⟩, u, _, _, _, _, _, _, D, rfl, hw1, Nat.succ_ne_zero _, by dsimp only; rw [ite_eq_right (by decide)]; omega⟩) (n := v / 2) (p := p) (Nat.lt_succ_self _) hp
      obtain ⟨i, y, j, y', e, D, h1, h2, h3⟩ := read_all R (t := t) hr hu hall (by omega)
      exact ⟨i, y, j, y', e, D, lt_line (by omega) (by omega) (by omega)⟩
    · cases hp
  | @full v j0 hv hj h =>
    generalize hg : v * steps k + j0 = g at *
    obtain ⟨u, y, i, j, y', e, D, ⟨hu, h0, hj1, hs, ⟨-, hw1, hr1, wr, sc, ha⟩ | ⟨hp, -⟩ | ⟨q, hp, -⟩⟩, hy, hk⟩ := arr (p := 0) (by change 0 < 2 - _ + 3; omega)
    · have hub := same_block W hu hr1
      obtain ⟨h1, j', h2, h3, h4⟩ := at_full hk ha (Nat.mod_lt _ (by decide))
      obtain ⟨m, hz⟩ := (mem_load (k := k) (c := u.1) (w := wp u) (l := ln u) (W := el u) (a := W.ans (clu u)) (v := y.v - 1) hw1 h2).1
      have hg' : (y.v - 1) * steps k + j' = g + 8 := by omega
      rw [hg', show (g + 8) % 8 = g % 8 by omega, show (g + 8) / 8 = g / 8 + 1 by omega] at hz
      -- the block's own multiplying warp or its own listener gave the stage back
      obtain ⟨a, ha⟩ := waited_for R D (mem hz (by omega)) nofun rfl (lt_line (by dsimp only; omega) h3.symm (by dsimp only; omega)) (w := .empty u.1 (g % 8)) rfl
        (fun D => ⟨⟨u.1.isLt, Nat.mod_lt _ (by decide)⟩, u, _, _, _, _, _, _, D, rfl, hw1, Nat.succ_ne_zero _, by rw [ite_eq_left (Nat.succ_ne_zero _)]; simp only [Nat.add_sub_cancel]; omega⟩) (n := g / 8) (p := (if wp t = 0 then 0 else 2) + rk k t.1 / 2) (Nat.lt_succ_self _) (by change _ < 2 + 2 * (rk k u.1 % 2); rw [hr1]; dsimp only [Wd.blk]; split <;> omega)
      obtain ⟨u', z, i, j, y', e, D, hs', hy, hk⟩ := arr_do R ha
      obtain ⟨h5, h6, h7⟩ := empty_at hs' hk hg hj
      have hn := hs'.1
      rw [hub] at h7
      rcases h.2.2 with ⟨hw, hr, hx⟩ | ⟨hw, hl, -, hx⟩
      · rw [ite_eq_left hw] at h7
        rcases h7 with ⟨hw2, h7, hr2, -⟩ | ⟨-, -, -, -, hr2⟩
        swap; · omega
        have hub' := same_block W (u := u') (t := t) (hn.trans hu) (by omega)
        obtain ⟨m, hz⟩ := ((mem_mult (k := k) (c := u'.1) (w := wp u') (l := ln u') (W := el u') (a := W.ans (clu u')) (v := v) hw2 (by rw [hub']; exact hr)).2.2.2 j0 hj).2.1
        obtain ⟨i', j', y', e', D'⟩ := elected R D (t := t) (mem hz (by rw [clu_fin hub']; exact hv)) rfl (lt_line h5.symm h6.symm (by dsimp only; omega)) hub'.symm (by rw [hw, hw2])
        exact ⟨_, _, _, _, _, D', lt_line h.1 h.2.1 (by dsimp only; omega)⟩
      · rw [ite_eq_right (by omega)] at h7
        rcases h7 with ⟨-, -, -, h7⟩ | ⟨hw2, hl2, h7, hr2, hr3⟩
        · omega
        have hub' := same_block W (u := u') (t := t) (hn.trans hu) (by omega)
        exact beyond D (lt_line (by omega) (by omega) (by omega)) hub' (hw2.trans hw.symm) (by rw [hl2, hl, el, el, hub', hw, hw2])
    · cases hp
    · omega
  | @empty v j0 hw hv hj h =>
    generalize hg : v * steps k + j0 = g at *
    -- the block's own multiplying warp, or its listener, has heard the block's own copy of the columns
    obtain ⟨u, y, i, j, y', e, D, hs', hy, hk⟩ := arr (p := 2 * (rk k t.1 % 2) + rk k t.1 / 2) (by change _ < 2 + 2 * (rk k t.1 % 2); omega)
    obtain ⟨h5, h6, h7⟩ := empty_at hs' hk hg hj
    have hu := hs'.1
    have hub := same_block W (u := u) (t := t) hu (by omega)
    obtain ⟨hw1, l, m, hl, hz⟩ : (wp u = 0 ∧ rk k u.1 % 2 = 0 ∨ wp u = 3) ∧ ∃ l m, l < y.i ∧ (⟨v + 1, j0 + 1, l, m, .wait (fullAt (g % 8)) (odd (g / 8 + 1)) .acquire .cta, false⟩ : Entry) ∈ visit k u.1 (wp u) (ln u) (el u) (W.ans (clu u)) v := by
      rw [← hg]
      rcases h7 with ⟨hw, h7, hr, -⟩ | ⟨hw, hl, h7, hr, hr3⟩
      · have hr : rk k u.1 % 2 = 0 := by omega
        obtain ⟨m, hz⟩ := ((mem_mult (k := k) (c := u.1) (w := wp u) (l := ln u) (W := el u) (a := W.ans (clu u)) (v := v) hw hr).2.2.2 j0 hj).1.2
        exact ⟨.inl ⟨hw, hr⟩, _, m, by omega, hz⟩
      · obtain ⟨m, hz⟩ := (mem_hear (k := k) (c := u.1) (w := wp u) (l := ln u) (W := el u) (a := W.ans (clu u)) (v := v) ⟨hw, by omega, hl⟩ hj).1
        exact ⟨.inr hw, _, m, by omega, hz⟩
    have hvu : v < W.sq (clu u) := by rw [show clu u = clu t from hu]; exact hv
    obtain ⟨a, ha⟩ := waited_for R D (mem hz hvu) nofun rfl (lt_line h5.symm h6.symm (by dsimp only; omega)) (w := .full u.1 (g % 8)) rfl
      (fun D => ⟨⟨u.1.isLt, Nat.mod_lt _ (by decide)⟩, u, _, _, _, _, _, _, D, rfl, Nat.succ_ne_zero _, by simp only [Nat.add_sub_cancel]; omega, hw1⟩) (n := g / 8) (p := 2 - rk k u.1 % 2 + 2) (Nat.lt_succ_self _) (by change _ < 2 - _ + 3; omega)
    obtain ⟨u', z, i, j, y', e, D, ⟨hn, h0, hj1, hs, ⟨hp, -⟩ | ⟨hp, -⟩ | ⟨q, hp, hw2, ⟨_, _, _, _, _, _, ha⟩, hsrc⟩⟩, hy, hk⟩ := arr_do R ha
    · omega
    · omega
    · dsimp only [Wd.blk] at hp hsrc
      obtain rfl : q = 2 := by omega
      have hub' := same_block W (u := u') (t := t) (hn.trans hu) (by
        rw [← hub]; simp only [Wd.sources, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hsrc; exact hsrc.1.symm)
      have hk' := hk.2; rw [ha] at hk'
      obtain ⟨-, h1, j', h2, h3, h4⟩ := hk'
      obtain ⟨h8, h9⟩ := step_inj (S := steps k) (v := z.v - 1) (j := j') (v' := v) (j' := j0) h2 hj (by rw [hg]; omega)
      obtain ⟨m, hz⟩ := (mem_load (k := k) (c := u'.1) (w := wp u') (l := ln u') (W := el u') (a := W.ans (clu u')) (v := v) hw2 hj).2.1
      obtain ⟨i', j', y', e', D'⟩ := elected R D (t := t) (mem hz (by rw [clu_fin hub']; exact hv)) rfl (lt_line (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; rw [← h9]; exact h4)) hub'.symm (by rw [hw, hw2])
      exact ⟨_, _, _, _, _, D', lt_line h.1 h.2.1 (by dsimp only; omega)⟩
  | @tfull v hw hv h =>
    obtain ⟨u, y, i, j, y', e, D, ⟨hu, hw1, h0, hs, hr1, -, ds, ha⟩, hy, hk⟩ := arr (p := 0) (by change 0 < 1; decide)
    obtain ⟨h1, h2, h3⟩ := at_tfull hk ha (Nat.mod_lt _ (by decide))
    dsimp only [Wd.blk] at hr1
    have hve : rk k u.1 % 2 = 0 := by rw [hr1]; unfold lead; omega
    obtain ⟨m, hz⟩ := (mem_mult (k := k) (c := u.1) (w := wp u) (l := ln u) (W := el u) (a := W.ans (clu u)) (v := v + 4) hw1 hve).1
    rw [show (v + 4) % 4 = v % 4 by omega, show (v + 4) / 4 = v / 4 + 1 by omega] at hz
    have w8 : wp t < 8 := W.set.wp_lt t
    have l32 := ln32 t
    obtain ⟨a, ha⟩ := waited_for R D (mem hz (by omega)) nofun rfl (lt_j (by dsimp only; omega) (by dsimp only; omega)) (w := .tempty u.1 (v % 4)) rfl
      (fun D => ⟨⟨u.1.isLt, hve, Nat.mod_lt _ (by decide)⟩, u, _, _, _, _, _, _, D, rfl, hw1, Nat.succ_ne_zero _, by rw [ite_eq_left rfl]; dsimp only; omega⟩) (n := v / 4) (p := 128 * (rk k t.1 - rk k u.1) + 32 * (wp t - 4) + ln t) (Nat.lt_succ_self _) (by
        change _ < 256; unfold lead at hr1; omega)
    obtain ⟨u', z, i, j, y', e, D, ⟨hn, hw2, h0', hs', hr2, hp, wr, sc, ha⟩, hy, hk⟩ := arr_do R ha
    obtain ⟨h1', h2', h3'⟩ := at_tempty hk ha (Nat.mod_lt _ (by decide))
    dsimp only [Wd.blk] at hr2 hp
    have w8' : wp u' < 8 := W.set.wp_lt u'
    have l32' := ln32 u'
    unfold lead at hr1 hr2
    refine beyond D (lt_line (by omega) (by omega) (by omega)) (same_block W (hn.trans hu) (by omega)) (by omega) (by omega)
  | @tempty v hw hr h =>
    obtain ⟨u, y, i, j, y', e, D, ⟨hu, hw1, h0, hs, hr1, -, wr, sc, ha⟩, hy, hk⟩ := arr (p := 0) (by change 0 < 256; decide)
    obtain ⟨h1, h2, h3⟩ := at_tempty hk ha (Nat.mod_lt _ (by decide))
    have hcu : clu u = clu t := hu
    dsimp only [Wd.blk] at hr1
    rcases h with ⟨hv, h⟩ | ⟨-, -, i, h⟩
    · obtain ⟨m, hz⟩ := (mem_store (k := k) (c := u.1) (w := wp u) (l := ln u) (W := el u) (a := W.ans (clu u)) (v := v) hw1).1
      obtain ⟨a, ha⟩ := waited_for R D (mem hz (by rw [hcu]; exact hv)) nofun rfl (lt_line (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)) (w := .tfull u.1 (v % 4)) rfl
        (fun D => ⟨⟨u.1.isLt, Nat.mod_lt _ (by decide)⟩, u, _, _, _, _, _, _, D, rfl, hw1, Nat.succ_ne_zero _, by dsimp only; omega⟩) (n := v / 4) (p := 0) (Nat.lt_succ_self _) (by change 0 < 1; decide)
      obtain ⟨u', z, i, j, y', e, D, ⟨hn, hw2, h0', hs', hr2, -, ds, ha⟩, hy, hk⟩ := arr_do R ha
      obtain ⟨h1', h2', h3'⟩ := at_tfull hk ha (Nat.mod_lt _ (by decide))
      dsimp only [Wd.blk] at hr2
      have hub' := same_block W (u := u') (t := t) (hn.trans hu) (by rw [hr2, hr1])
      obtain ⟨m, hz⟩ := (mem_mult (k := k) (c := u'.1) (w := wp u') (l := ln u') (W := el u') (a := W.ans (clu u')) (v := v) hw2 (by rw [hub']; exact hr)).2.1
      obtain ⟨i', j', y', e', D'⟩ := elected R D (t := t) (mem hz (by rw [clu_fin hub']; exact hv)) rfl (lt_line (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)) hub'.symm (by rw [hw, hw2])
      exact ⟨_, _, _, _, _, D', lt_j h.1 (by dsimp only; omega)⟩
    · rw [hcu] at h1; omega
  | @emptied i hw hi h =>
    generalize hg : W.sq (clu t) * steps k + i = g at *
    obtain ⟨u, y, _, _, _, _, D, ⟨hu, h0, hj, hs, ⟨-, ha, -⟩ | ⟨-, -, -, hp⟩⟩, hy, hk⟩ := arr (p := 0) (by change 0 < 2 + _; omega)
    swap; · omega
    obtain ⟨h1, h2, h3, -⟩ := at_empty hk ha (Nat.mod_lt _ (by decide))
    rw [show clu u = clu t from hu] at h1
    have := square_le (S := steps k) (show y.v - 1 < W.sq (clu t) by omega)
    omega
  | gone hw h =>
    obtain ⟨u, y, _, _, _, _, D, ⟨-, -, h, -⟩, -⟩ := arr (p := 0) (by change 0 < 32; decide)
    omega
end Lachesis.GemmListener.World
