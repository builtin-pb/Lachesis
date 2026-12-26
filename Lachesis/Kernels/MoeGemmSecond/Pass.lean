import Kernels.MoeGemmSecond.Answers

/-! # A phase's arrivals, and who has gone when a phase is full -/

namespace Lachesis.MoeGemmSecond
open Front Exec Exec.Ring
open Flow (State)

variable {k : KLaunch} {d : KDecoded}

/-- Phase `m` of a barrier is in the loops. -/
def Wd.Feas (k : KLaunch) (w : Wd) (m : Nat) : Prop := match w with
  | .full L s | .sf L s | .empty L s => 8 * m + s < 16 * its k L
  | .tfull c a | .tempty c a => 2 * m + a < its k c

namespace Play
variable {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' k' c o m n p g : Nat} {x x' : Entry} {e e' a b f i0 i1 : E} {y y' : Ev Loc} {w : Wd}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

/-- A lane of the pair's first warp that multiplies has come to a step's first barrier when the step commits. -/
theorem lane_late (D : Doo u x i j y e) (hw : wp u = 1) (h2 : u.1.val % 2 = 0) (hg : g < 16 * its k u.1) (hx : x.ph = 1 ∧ 64 * g + 10 < x.n) (hc : t.1 = u.1) (hw' : wp t = 1) : ∃ x' i' j' y' e', x'.ph = 1 ∧ x'.n = 64 * g + 10 ∧ Play.Came k d runs P ts F' t i' x' ∧ H.ev e' = .own t (t, i') j' y' := by
  obtain ⟨⟨_, hs⟩, hev⟩ := D
  obtain ⟨ib, rb, hlt, hsb⟩ := W.past_ hs (x' := ⟨1, 64 * g + 10, 6 + 8 * g + g / 16 + 3, .wbar (pick [562, 636, 706, 776] (g % 4))⟩) (in1 k _ _ _ hw h2 hg (by unfold step1 step1b; simp)) (lt_at rfl hx.1 hx.2)
  have hd := hsb.is
  unfold Is at hd
  obtain ⟨v, hv⟩ : ∃ v, (rb.own[1]?).bind (·[0]?) = some (Ev.acc ⟨[Loc.meet u.1 (wp u) full (6 + 8 * g + g / 16 + 3)], .read (.strong .acquire .cta) (.wait (.reached 32)) v⟩) := by cases hd; exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := W.there hsb hev (.inl hlt) hv
  obtain ⟨a, ia, ka, s', v', hea, hca, -⟩ := W.met_all (u := t) hsb hb rfl hc (hw'.trans hw.symm)
  exact ⟨_, ia, ka, _, a, rfl, rfl, hca, hea⟩

/-- **When a barrier's phase is full, whoever waited for the phase before has gone on.** -/
theorem gone (hw : w.Ok) (hwt : w.Wt m t x) (hx : x ∈ plan t) (hl : wp t = 0 → Lead t) (hf : (bars k d runs P ts H).Filled w m) : ∃ x' i' j' y' e', x.at_ k t.1 < x'.at_ k t.1 ∧ Play.Came k d runs P ts F' t i' x' ∧ H.ev e' = .own t (t, i') j' y' := by
  obtain ⟨hph, hct, hwt⟩ := hwt
  have big (h : ∃ x' i' j' y' e', x'.ph = 1 ∧ x.n < x'.n ∧ Play.Came k d runs P ts F' t i' x' ∧ H.ev e' = .own t (t, i') j' y') : ∃ x' i' j' y' e', x.at_ k t.1 < x'.at_ k t.1 ∧ Play.Came k d runs P ts F' t i' x' ∧ H.ev e' = .own t (t, i') j' y' := by
    obtain ⟨x', i', j', y', e', h1, h2, h3, h4⟩ := h
    exact ⟨x', i', j', y', e', lt_at hph h1 h2, h3, h4⟩
  have ofDo {x' : Entry} {i' j' : Nat} {y' : Ev Loc} {e' : E} (D : Doo t x' i' j' y' e') (h1 : x'.ph = 1) (h2 : x.n < x'.n) : ∃ x' i' j' y' e', x'.ph = 1 ∧ x.n < x'.n ∧ Play.Came k d runs P ts F' t i' x' ∧ H.ev e' = .own t (t, i') j' y' :=
    ⟨x', i', j', y', e', h1, h2, .inl D.seen, D.ev⟩
  refine big ?_
  have hc148 := W.set.cta t
  -- the event of an arrival
  have arr {p : Nat} (hp : p < w.mode.slots) : ∃ u ya i0, w.At m p u ya ∧ (∃ i y, Doo u ya i 0 y i0) ∧ (wp u ≤ 1 → Lead u) ∧ ya.n / 64 < len k u := by
    obtain ⟨a, ha⟩ := hf p hp
    obtain ⟨u, ya, i0, -, hat, hh, -, hl⟩ := W.arr_upd ha
    exact ⟨u, ya, i0, hat, hh.do_, hl, (W.hit_lt hh).1⟩
  cases w with
  | full L s =>
    simp only [Wd.Ok, Wd.blk] at hw hct hwt
    obtain ⟨hw1, m', rfl, hn⟩ := hwt
    obtain ⟨u, ya, i0, ⟨h1, h2, h3⟩, ⟨iu, yu, Du⟩, -, hlt⟩ := arr (p := 2) (by change 2 < 70; omega)
    obtain ⟨hwu, hnu⟩ : wp u = 2 ∧ ya.n = 64 * (8 * (m' + 1) + s) + 14 := by rcases h3 with h | h | ⟨_, _, h⟩ <;> omega
    clear h3
    unfold len at hlt; rw [ite_eq_left (by omega)] at hlt
    have hiu : its k u.1 = its k L := W.its_ld (by rw [h2]; rw [← hct]; unfold ld; omega)
    have h10 : 8 * (m' + 1) + s < 16 * its k u.1 := by omega
    have e1 : (8 * (m' + 1) + s) % 8 = s := by omega
    have e2 : (8 * (m' + 1) + s) / 8 = m' + 1 := by omega
    have hcu := W.set.cta u
    obtain ⟨q, iq, xq, s1, v1, hq, hiq, -, -, Dq⟩ := W.waited Du (w := .sf u.1 s) (m := m' + 1 + 1) hw.1 rfl (fun h => by omega) ⟨hwu, m' + 1, rfl, h10⟩ fun x' h h' => lt_at h h1 (by simp only [Wd.step, Wd.skew] at h'; omega)
    obtain ⟨c0, hc1, hc2, hc3⟩ := W.copier (runs := runs) u.1 hcu
    obtain ⟨xa, ia, a, ya', h4, h5, Da, -⟩ := W.heard_open hq (j := m' + 1) (by omega) hc1 hc2 hc3
    obtain ⟨q2, iq2, xq2, s2, v2, hq2, -⟩ := W.waited Da (w := .empty u.1 s) (m := m' + 1) hw.1 hc1 (fun _ => hc3) ⟨hc2, by rw [hc1]; exact h10⟩ fun x' h h' => lt_at h h4 (by simp only [Wd.step, Wd.skew] at h'; omega)
    obtain ⟨v, xc, ic, i1, sg, vv, g1, g2, g3, g4, g5, g6, Dc, -⟩ := W.heard_empty hq2 (j := m') (by omega)
    have hvt : v.1.val = t.1.val := by rw [g1, h2, hct]
    obtain ⟨x', i', j', y', e', k1, k2, k3, k4⟩ := W.lane_late (t := t) (g := 8 * m' + s) Dc g2 (by rw [hvt, hct]; exact hw.2) (by rw [W.its_ld (c := v.1) (o := u.1) (by rw [g1, ld_idem])]; omega) ⟨g4, by omega⟩ (Fin.ext hvt.symm) hw1
    exact ⟨x', i', j', y', e', k1, by omega, k3, k4⟩
  | sf c s =>
    simp only [Wd.Ok, Wd.blk] at hw hct hwt
    obtain ⟨hw1, m', rfl, hn⟩ := hwt
    subst hct
    obtain ⟨u, ya, i0, ⟨h1, h2, h3, h4⟩, ⟨iu, yu, Du⟩, hlu, hlt⟩ := arr (p := 0) (by simp only [Wd.mode]; split <;> decide)
    have hnu : ya.n = 64 * (8 * (m' + 1) + s) + 4 := by rcases h4 with h | ⟨_, _, h⟩ <;> omega
    clear h4
    unfold len at hlt; rw [ite_eq_left (by omega)] at hlt
    obtain ⟨q2, iq2, xq2, s2, v2, hq2, -⟩ := W.waited Du (w := .empty t.1 s) (m := m' + 1) hw h2 (fun _ => hlu (by omega)) ⟨h3, by rw [show its k u.1 = its k t.1 from by rw [h2]] at hlt ⊢; omega⟩ fun x' h h' => lt_at h h1 (by simp only [Wd.step, Wd.skew] at h'; omega)
    obtain ⟨v, xc, ic, i1, sg, vv, g1, g2, g3, g4, g5, g6, Dc, -⟩ := W.heard_empty hq2 (j := m') (by omega)
    have hiv : its k v.1 = its k t.1 := W.its_ld (by rw [g1, ld_idem])
    obtain ⟨qf, iqf, xqf, sf, vf, hqf, -⟩ := W.waited Dc (w := .full (ld t.1) s) (m := m' + 1) ⟨hw, by unfold ld; omega⟩ g1 (fun h => by omega) ⟨g2, m', rfl, by rw [hiv]; omega⟩ fun x' h h' => lt_at h g4 (by simp only [Wd.step, Wd.skew] at h'; omega)
    obtain ⟨xa, ia, a, ya', h4, h5, Da, -⟩ := W.heard_turn (u := t) hqf (j := m') (by omega) rfl hw1
    exact ofDo Da h4 (by omega)
  | empty c s =>
    simp only [Wd.Ok, Wd.blk] at hw hct hwt
    obtain ⟨hw1, hn⟩ := hwt
    subst hct
    obtain ⟨u, ya, i0, ⟨h1, h2, h3, h3', h4, -⟩, ⟨iu, yu, Du⟩, hlu, hlt⟩ := arr (p := 0) Nat.one_pos
    unfold len at hlt; rw [ite_eq_left (by omega)] at hlt
    have hiu : its k u.1 = its k t.1 := W.its_ld h2
    obtain ⟨qf, iqf, xqf, sf, vf, hqf, -⟩ := W.waited Du (w := .full (ld t.1) s) (m := m + 1) ⟨hw, by unfold ld; omega⟩ (by change u.1.val = ld t.1; unfold ld at h2 ⊢; omega) (fun h => by omega) ⟨h3, m, rfl, by omega⟩ fun x' h h' => lt_at h h1 (by simp only [Wd.step, Wd.skew] at h'; omega)
    obtain ⟨xa, ia, i1, a, v, n, h5, h6, Da, -⟩ := W.heard_tile (u := t) hqf (j := m) (by omega) rfl hw1 (hl hw1) (b := 0) (by decide)
    exact ofDo Da h5 (by omega)
  | tfull c s =>
    simp only [Wd.Ok, Wd.blk] at hw hct hwt
    obtain ⟨hw1, m', rfl, hn⟩ := hwt
    subst hct
    obtain ⟨u, ya, i0, ⟨h1, h2, h3, h3', h4, -⟩, ⟨iu, yu, Du⟩, hlu, hlt⟩ := arr (p := 0) Nat.one_pos
    unfold len at hlt; rw [ite_eq_left (by omega)] at hlt
    have hiu : its k u.1 = its k t.1 := W.its_ld h2
    obtain ⟨qf, iqf, xqf, sf, vf, hqf, -⟩ := W.waited Du (w := .tempty (ld t.1) s) (m := m' + 1) ⟨hw, by unfold ld; omega⟩ (by change u.1.val = ld t.1; unfold ld at h2 ⊢; omega) (fun h => by omega) ⟨h3, by omega⟩ fun x' h h' => lt_at h h1 (by simp only [Wd.step, Wd.skew] at h'; omega)
    obtain ⟨xa, ia, a, ya', h5, h6, Da, -⟩ := W.heard_tempty (u := t) hqf (j := m') (by omega) rfl (by omega)
    exact ofDo Da h5 (by omega)
  | tempty L s =>
    simp only [Wd.Ok, Wd.blk] at hw hct hwt
    obtain ⟨hw1, hn⟩ := hwt
    obtain ⟨u, ya, i0, ⟨h1, h2, h3, h4, h5⟩, ⟨iu, yu, Du⟩, -, hlt⟩ := arr (p := 0) (by change 0 < 256; decide)
    unfold len at hlt; rw [ite_eq_right (by omega)] at hlt
    have hiu : its k u.1 = its k t.1 := W.its_ld (by rw [h2, hct]; unfold ld; omega)
    have hn : x.n = 64 * (16 * (2 * m + s)) := by rcases hn with h | h <;> omega
    obtain ⟨qf, iqf, xqf, sf, vf, hqf, -⟩ := W.waited Du (w := .tfull u.1 s) (m := m + 1) hw.1 rfl (fun h => by omega) ⟨h3, m, rfl, by omega⟩ fun x' h h' => lt_at h h1 (by simp only [Wd.step, Wd.skew] at h'; omega)
    obtain ⟨v, xc, ic, i1, sg, vv, g1, g2, g3, g4, g5, Dc, -⟩ := W.heard_tfull hqf (j := m) (by omega)
    have hvt : v.1.val = t.1.val := by rw [g1, h2, hct]
    obtain ⟨x', i', j', y', e', k1, k2, k3, k4⟩ := W.lane_late (t := t) (g := 16 * (2 * m + s)) Dc g2 (by rw [hvt, hct]; exact hw.2) (by rw [hvt]; omega) ⟨g4, by omega⟩ (Fin.ext hvt.symm) hw1
    exact ⟨x', i', j', y', e', k1, by omega, k3, k4⟩

/-- **The entry of a seat.** -/
theorem seat_entry (hw : w.Ok) (hp : p < w.mode.slots) (hc : w.blk < 148) (hg : w.Feas k m) :
    ∃ (u : Thread k) (y : Entry), y ∈ plan u ∧ w.At m p u y ∧ (wp u ≤ 1 → Lead u) ∧ ((∃ tx s, y.act = .arrive w.blk w.off tx s) ∨ (∃ n o0 f0, y.act = .load n o0 w.blk w.off f0) ∨ y.act = .commit w.off ∧ wp u = 1 ∧ u.1.val = ld w.blk) := by
  have lead {c g : Nat} {y : Entry} (hc : c < 148) (hg : g < 16 * its k c) (h : ∀ e [Decidable e], e → y ∈ step1 e g) : ∃ u : Thread k, u.1.val = ld c ∧ wp u = 1 ∧ Lead u ∧ y ∈ plan u := by
    have he := elected_lt (k := k) (ld c) 1
    obtain ⟨u, h1, h2⟩ := W.thread (ld c) (32 + Elected k (ld c) 1) (by unfold ld; omega) (by omega)
    have hw : wp u = 1 := by change u.2.val / 32 = 1; omega
    have hl : ln u = Elected k u.1 (wp u) := by rw [hw, h1]; change u.2.val % 32 = _; omega
    exact ⟨u, h1, hw, hl, in1 k u.1 (wp u) _ hw (by rw [h1]; unfold ld; omega) (by rw [W.its_ld (c := u.1) (o := c) (by rw [h1, ld_idem])]; exact hg) (h _ hl)⟩
  have cop {c g : Nat} {y : Entry} (hc : c < 148) (hg : g < 16 * its k c) (h : y ∈ step0 k c g) : ∃ u : Thread k, u.1.val = c ∧ wp u = 0 ∧ Lead u ∧ y ∈ plan u := by
    obtain ⟨u, h1, h2, h3⟩ := W.copier (runs := runs) c hc
    exact ⟨u, h1, h2, h3, in0 k u.1 (wp u) (ln u = Elected k u.1 (wp u)) h2 h3 (by rw [h1]; exact hg) (by rw [h1]; exact h)⟩
  cases w with
  | full L s =>
    simp only [Wd.Ok, Wd.blk, Wd.Feas] at hw hc hg
    change p < 70 at hp
    have e1 : (8 * m + s) % 8 = s := by omega
    have e2 : (8 * m + s) / 8 = m := by omega
    have hib (r : Nat) (hr : r < 2) : its k (L + r) = its k L ∧ ld (L + r) = L := by have : ld (L + r) = L := by unfold ld; omega
                                                                                     exact ⟨W.its_ld (by rw [this]; unfold ld; omega), this⟩
    by_cases h2 : p < 2
    · obtain ⟨u, h1, h3, h4, h5⟩ := cop (c := L + p) (g := 8 * m + s) (y := ⟨1, 64 * (8 * m + s) + 7, 6, .arrive (ld (L + p)) (fullAt ((8 * m + s) % 8)) (if (L + p) % 2 = 0 then 49152 else 0) .cta⟩) (by omega) (by rw [(hib p h2).1]; exact hg) (by unfold step0; simp)
      exact ⟨u, _, h5, ⟨rfl, by rw [h1]; exact (hib p h2).2, .inl ⟨h3, rfl, by omega⟩⟩, fun _ => h4, .inl ⟨_, _, by rw [(hib p h2).2, e1]; rfl⟩⟩
    by_cases h66 : p < 66
    · obtain ⟨u, h1, h3⟩ := W.thread (L + (p - 2) / 32) (64 + (p - 2) % 32) (by omega) (by omega)
      have hw2 : wp u = 2 := by change u.2.val / 32 = 2; omega
      have hl : ln u = (p - 2) % 32 := by change u.2.val % 32 = _; omega
      have hr : (p - 2) / 32 < 2 := by omega
      refine ⟨u, ⟨1, 64 * (8 * m + s) + 14, 6 + 2 * ((8 * m + s) / 4) + 2, .arrive (ld u.1) (fullAt ((8 * m + s) % 8)) 0 .cluster⟩, in2 k u.1 (wp u) _ hw2 (by rw [h1, (hib _ hr).1]; exact hg) (by unfold step2; simp), ⟨rfl, by rw [h1]; exact (hib _ hr).2, .inr (.inl ⟨hw2, rfl, by omega⟩)⟩, fun h => by omega, .inl ⟨_, _, by rw [h1, (hib _ hr).2, e1]; rfl⟩⟩
    · have hr : (p - 66) / 2 < 2 := by omega
      obtain h9 | h9 : (p - 66) % 2 = 0 ∨ (p - 66) % 2 = 1 := by omega
      · obtain ⟨u, h1, h3, h4, h5⟩ := cop (c := L + (p - 66) / 2) (g := 8 * m + s) (y := ⟨1, 64 * (8 * m + s) + 5, 6, .load 8192 (tokAt ((8 * m + s) % 8)) (ld (L + (p - 66) / 2)) (fullAt ((8 * m + s) % 8)) (srcOf k (L + (p - 66) / 2) (8 * m + s) .tokens)⟩) (by omega) (by rw [(hib _ hr).1]; exact hg) (by unfold step0; simp)
        exact ⟨u, _, h5, ⟨rfl, by rw [h1]; exact (hib _ hr).2, .inr (.inr ⟨0, by decide, h3, rfl, by omega⟩)⟩, fun _ => h4, .inr (.inl ⟨_, _, _, by rw [(hib _ hr).2, e1]; rfl⟩)⟩
      · obtain ⟨u, h1, h3, h4, h5⟩ := cop (c := L + (p - 66) / 2) (g := 8 * m + s) (y := ⟨1, 64 * (8 * m + s) + 6, 6, .load 16384 (wtAt ((8 * m + s) % 8)) (ld (L + (p - 66) / 2)) (fullAt ((8 * m + s) % 8)) (srcOf k (L + (p - 66) / 2) (8 * m + s) .weights)⟩) (by omega) (by rw [(hib _ hr).1]; exact hg) (by unfold step0; simp)
        exact ⟨u, _, h5, ⟨rfl, by rw [h1]; exact (hib _ hr).2, .inr (.inr ⟨1, by decide, h3, rfl, by omega⟩)⟩, fun _ => h4, .inr (.inl ⟨_, _, _, by rw [(hib _ hr).2, e1]; rfl⟩)⟩
  | sf c s =>
    simp only [Wd.Ok, Wd.blk, Wd.Feas] at hw hc hg
    have e1 : (8 * m + s) % 8 = s := by omega
    have e4 : (8 * m + s) % 4 = s % 4 := by omega
    by_cases h0 : p = 0
    · obtain ⟨u, h1, h3, h4, h5⟩ := cop (c := c) (g := 8 * m + s) (y := ⟨1, 64 * (8 * m + s) + 4, 6, .arrive c (sfAt ((8 * m + s) % 8)) (if (8 * m + s) % 4 = 0 then 1024 else 0) .cta⟩) hc hg (by unfold step0; simp)
      exact ⟨u, _, h5, ⟨rfl, h1, h3, .inl ⟨rfl, h0⟩⟩, fun _ => h4, .inl ⟨_, _, by rw [e1]; rfl⟩⟩
    · have h4 : s % 4 = 0 := by
        by_contra h; simp only [Wd.mode, h, ↓reduceIte] at hp; change p < 1 at hp; omega
      simp only [Wd.mode, h4, ↓reduceIte] at hp
      change p < 3 at hp
      obtain rfl | rfl : p = 1 ∨ p = 2 := by omega
      · obtain ⟨u, h1, h3, h4', h5⟩ := cop (c := c) (g := 8 * m + s) (y := ⟨1, 64 * (8 * m + s) + 2, 6, .load 512 (sfaAt ((8 * m + s) % 8)) c (sfAt ((8 * m + s) % 8)) (srcOf k c (8 * m + s) .tokenScales)⟩) hc hg (by unfold step0; simp [e4, h4])
        exact ⟨u, _, h5, ⟨rfl, h1, h3, .inr ⟨0, by decide, h4, rfl, rfl⟩⟩, fun _ => h4', .inr (.inl ⟨_, _, _, by rw [e1]; rfl⟩)⟩
      · obtain ⟨u, h1, h3, h4', h5⟩ := cop (c := c) (g := 8 * m + s) (y := ⟨1, 64 * (8 * m + s) + 3, 6, .load 512 (sfbAt ((8 * m + s) % 8)) c (sfAt ((8 * m + s) % 8)) (srcOf k c (8 * m + s) .weightScales)⟩) hc hg (by unfold step0; simp [e4, h4])
        exact ⟨u, _, h5, ⟨rfl, h1, h3, .inr ⟨1, by decide, h4, rfl, rfl⟩⟩, fun _ => h4', .inr (.inl ⟨_, _, _, by rw [e1]; rfl⟩)⟩
  | empty c s =>
    simp only [Wd.Ok, Wd.blk, Wd.Feas] at hw hc hg
    change p < 1 at hp
    have e1 : (8 * m + s) % 8 = s := by omega
    obtain ⟨u, h1, h3, h4, h5⟩ := lead (c := c) (g := 8 * m + s) (y := ⟨1, 64 * (8 * m + s) + 18, 6 + 8 * (8 * m + s) + (8 * m + s) / 16 + 7, .commit (emptyAt ((8 * m + s) % 8))⟩) hc hg (fun e _ he => by unfold step1 step1b MoeGemmSecond.only; simp [he])
    exact ⟨u, _, h5, ⟨rfl, by rw [h1, ld_idem], h3, by rw [h1]; unfold ld; omega, rfl, by omega⟩, fun _ => h4, .inr (.inr ⟨by rw [e1]; rfl, h3, h1⟩)⟩
  | tfull c a =>
    simp only [Wd.Ok, Wd.blk, Wd.Feas] at hw hc hg
    change p < 1 at hp
    have e1 : (16 * (2 * m + a) + 15) / 16 % 2 = a := by omega
    have e2 : (16 * (2 * m + a) + 15) % 16 = 15 := by omega
    obtain ⟨u, h1, h3, h4, h5⟩ := lead (c := c) (g := 16 * (2 * m + a) + 15) (y := ⟨1, 64 * (16 * (2 * m + a) + 15) + 20, 6 + 8 * (16 * (2 * m + a) + 15) + (16 * (2 * m + a) + 15) / 16 + 8, .commit (tfullAt ((16 * (2 * m + a) + 15) / 16 % 2))⟩) hc (by omega) (fun e _ he => by unfold step1 step1b MoeGemmSecond.only; simp [he, e2])
    exact ⟨u, _, h5, ⟨rfl, by rw [h1, ld_idem], h3, by rw [h1]; unfold ld; omega, rfl, by omega⟩, fun _ => h4, .inr (.inr ⟨by rw [e1]; rfl, h3, h1⟩)⟩
  | tempty L a =>
    simp only [Wd.Ok, Wd.blk, Wd.Feas] at hw hc hg
    change p < 256 at hp
    have hr : p / 128 < 2 := by omega
    have hL : ld (L + p / 128) = L := by unfold ld; omega
    have e1 : (8 * (2 * m + a) + 7) / 8 % 2 = a := by omega
    have e2 : (8 * (2 * m + a) + 7) % 8 = 7 := by omega
    obtain ⟨u, h1, h3⟩ := W.thread (L + p / 128) (128 + p % 128) (by omega) (by omega)
    have hw2 : 3 < wp u := by change 3 < u.2.val / 32; omega
    refine ⟨u, ⟨1, 64 * (8 * (2 * m + a) + 7) + 13, 5 + (if wp u = 4 then 12 else 11) * (8 * (2 * m + a) + 7) + 8, .arrive (ld u.1) (temptyAt ((8 * (2 * m + a) + 7) / 8 % 2)) 0 .cluster⟩, in3 k u.1 (wp u) _ hw2 (r := 8 * (2 * m + a) + 7) (by rw [h1, W.its_ld (c := L + p / 128) (o := L) (by rw [hL]; unfold ld; omega)]; omega) (by unfold step3; simp [e2]), ⟨rfl, by rw [h1]; exact hL, by omega, rfl, by omega⟩, fun h => by omega, .inl ⟨_, _, by rw [h1, hL, e1]; rfl⟩⟩
end Play
end Lachesis.MoeGemmSecond
