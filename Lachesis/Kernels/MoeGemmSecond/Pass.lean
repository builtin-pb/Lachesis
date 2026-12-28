import Kernels.MoeGemmSecond.Stage
import Kernels.MoeGemmSecond.Halt

/-! # A phase's arrivals, and who has gone when a phase is full -/

namespace Lachesis.MoeGemmSecond
open Front Exec GemmListener.Ring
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
theorem lane_late (D : Doo u x i j y e) (hw : wp u = 1) (h2 : u.1.val % 2 = 0) (hg : g < 16 * its k u.1) (hx : x.ph = 1 ∧ 64 * g + 11 < x.n) (hc : t.1 = u.1) (hw' : wp t = 1) : ∃ x' i' j' y' e', x'.ph = 1 ∧ x'.n = 64 * g + 11 ∧ Play.Came k d runs P ts F' t i' x' ∧ H.ev e' = .own t (t, i') j' y' := by
  obtain ⟨⟨_, hs⟩, hev⟩ := D
  obtain ⟨ib, rb, hlt, hsb⟩ := W.past_ hs (x' := ⟨1, 64 * g + 11, 6 + 8 * g + g / 16 + 3, .wbar (pick [646, 720, 790, 860] (g % 4))⟩) (in1 k _ _ _ hw h2 hg (by unfold step1 step1b; simp)) (lt_at rfl hx.1 hx.2)
  have hd := hsb.is
  unfold Is at hd
  obtain ⟨v, hv⟩ : ∃ v, (rb.own[1]?).bind (·[0]?) = some (Ev.acc ⟨[Loc.meet u.1 (wp u) full (6 + 8 * g + g / 16 + 3)], .read (.strong .acquire .cta) (.wait (.reached 32)) v⟩) := by cases hd; exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := W.there hsb hev (.inl hlt) hv
  obtain ⟨a, ia, ka, s', v', hea, hca, -⟩ := W.met_all (u := t) hsb hb rfl hc (hw'.trans hw.symm)
  exact ⟨_, ia, ka, _, a, rfl, rfl, hca, hea⟩

/-- **When a barrier's phase is full, whoever waited for the phase before has gone on.** -/
theorem gone (hw : w.Ok) (hwt : w.Wt m t x) (hl : wp t = 0 → Lead t) (hf : (bars k d runs P ts H).Filled w m) : ∃ x' i' j' y' e', x.at_ k t.1 < x'.at_ k t.1 ∧ Play.Came k d runs P ts F' t i' x' ∧ H.ev e' = .own t (t, i') j' y' := by
  obtain ⟨hph, hct, hwt⟩ := hwt
  have big (h : ∃ x' i' j' y' e', x'.ph = 1 ∧ x.n < x'.n ∧ Play.Came k d runs P ts F' t i' x' ∧ H.ev e' = .own t (t, i') j' y') : ∃ x' i' j' y' e', x.at_ k t.1 < x'.at_ k t.1 ∧ Play.Came k d runs P ts F' t i' x' ∧ H.ev e' = .own t (t, i') j' y' := by
    obtain ⟨x', i', j', y', e', h1, h2, h3, h4⟩ := h
    exact ⟨x', i', j', y', e', lt_at hph h1 h2, h3, h4⟩
  have ofDo {x' : Entry} {i' j' : Nat} {y' : Ev Loc} {e' : E} (D : Doo t x' i' j' y' e') (h1 : x'.ph = 1) (h2 : x.n < x'.n) : ∃ x' i' j' y' e', x'.ph = 1 ∧ x.n < x'.n ∧ Play.Came k d runs P ts F' t i' x' ∧ H.ev e' = .own t (t, i') j' y' :=
    ⟨x', i', j', y', e', h1, h2, .inl D.seen, D.ev⟩
  refine big ?_
  -- For each word a full phase includes its first seat.
  obtain ⟨a, ha⟩ := hf 0 (by change 0 < w.mode.slots; cases w <;> simp only [Wd.mode, Wd.count] <;> (try split) <;> decide)
  obtain ⟨u, ya, i0, _, hat, hh, -, hlu⟩ := W.arr_upd ha
  have hlt := W.hit_lt hh
  unfold len at hlt
  obtain ⟨iu, yu, Du⟩ := hh.do_
  have earlier : (bars k d runs P ts H).Earlier H a := fun _ _ q hq _ => ((W.rules.good W.ha q).wait hq).reached
  cases w with
  | full c s =>
    simp only [Wd.Ok, Wd.blk] at hw hct hwt
    obtain ⟨h1, h⟩ := hat
    have hc := Wd.full_count c s
    rcases h with ⟨h2, ⟨h3, h4, _⟩ | h | ⟨_, _, h⟩⟩ | h <;> try omega
    rw [ite_eq_left (by omega)] at hlt
    rcases hwt with ⟨hw1, hl1, m', rfl, hn⟩ | ⟨hw0, hn⟩
    · -- A new fill has heard the preceding commit in the pair's first block.
      obtain ⟨q, hq, hqa⟩ := W.after_hit hh h1 hlu (w := .empty c s) (m := m' + 1) hw h2 (8 * (m' + 1) + s) rfl (by simp only [Wd.skew]; omega) ⟨h3, by omega⟩
      rcases Nat.mod_two_eq_zero_or_one c with hc2 | hc2
      · obtain ⟨v, xc, ic, i1, sg, vv, g1, g2, g3, g4, g5, g6, Dc, -⟩ := W.heard_empty hq (j := m') (by omega)
        have hvt : v.1.val = t.1.val := by unfold ld at g1; omega
        obtain ⟨x', i', j', y', e', k1, k2, k3, k4⟩ := W.lane_late (t := t) (g := 8 * m' + s) Dc g2 (by omega) (by rw [hvt, hct]; exact g6) ⟨g4, by omega⟩ (Fin.ext hvt.symm) hw1
        exact ⟨x', i', j', y', e', k1, by omega, k3, k4⟩
      · -- That commit required the relay lane's arrival.
        obtain ⟨q', hq', -⟩ := W.c_empty_full (c := c) (m := m') earlier hw ⟨q, hq, hqa⟩
        obtain ⟨v, xv, iv, av, vv, g1, g2, g3, g4, g5, Dv, -⟩ := W.heard_relay hq' (j := m') (by omega) (by unfold ld; omega)
        obtain rfl : v = t := W.lead_ext g3 (hl1 hc2) (by unfold ld at g1; omega) (by omega)
        exact ofDo Dv g4 (by omega)
    · -- The loader has made the arrival itself.
      obtain rfl : u = t := W.lead_ext (hlu (by omega)) (hl hw0) (by omega) (by omega)
      exact ofDo Du h1 (by omega)
  | sf c s =>
    simp only [Wd.Ok, Wd.blk] at hw hct hwt
    obtain ⟨hw1, m', rfl, hn⟩ := hwt
    obtain ⟨h1, h2, h3, h4⟩ := hat
    have hnu : ya.n = 64 * (8 * (m' + 1) + s) + 7 := by rcases h4 with h | ⟨_, _, h⟩ <;> omega
    rw [ite_eq_left (by omega)] at hlt
    obtain ⟨q, iq, xq, v, hq, -⟩ := W.rewaited Du (m := m' + 1) hw h3 (hlu (by omega)) (by omega) fun x' h h' => lt_at h h1 (by omega)
    obtain ⟨xa, ia, a, ya', h4, h5, Da, -⟩ := W.heard_turn (u := t) hq (j := m') (by omega) (by omega) hw1
    exact ofDo Da h4 (by omega)
  | empty c s =>
    simp only [Wd.Ok, Wd.blk] at hw hct hwt
    obtain ⟨hw1, hn⟩ := hwt
    obtain ⟨h1, h2, h3, h3', h4, -⟩ := hat
    rw [ite_eq_left (by omega)] at hlt
    have hf := W.after_hit hh h1 hlu (w := .full (ld c) s) (m := m + 1) hw (by change u.1.val = ld c; unfold ld at h2 ⊢; omega) (8 * m + s) rfl (by simp only [Wd.skew]; omega) ⟨h3, m, rfl, by omega, fun h => by unfold ld at h; omega⟩
    obtain ⟨q, hq, -⟩ := W.c_full_local earlier hw hf
    obtain ⟨xa, ia, i1, a, v, n, h5, h6, Da, -⟩ := W.heard_tile (u := t) hq (j := m) (by omega) hct hw1 (hl hw1) (b := 0) (by decide)
    exact ofDo Da h5 (by omega)
  | tfull c s =>
    simp only [Wd.Ok, Wd.blk] at hw hct hwt
    obtain ⟨hw1, m', rfl, hn⟩ := hwt
    subst hct
    obtain ⟨h1, h2, h3, h3', h4, -⟩ := hat
    rw [ite_eq_left (by omega)] at hlt
    have hiu : its k u.1 = its k t.1 := W.its_ld h2
    obtain ⟨qf, iqf, xqf, rd, sf, vf, hqf, -⟩ := W.waited Du (w := .tempty (ld t.1) s) (m := m' + 1) ⟨hw, by unfold ld; omega⟩ (by change u.1.val = ld t.1; unfold ld at h2 ⊢; omega) (fun h => by omega) ⟨h3, by omega⟩ fun x' h h' => lt_at h h1 (by simp only [Wd.step, Wd.skew] at h'; omega)
    obtain ⟨xa, ia, a, ya', h5, h6, Da, -⟩ := W.heard_tempty (u := t) hqf (j := m') (by omega) rfl (by omega)
    exact ofDo Da h5 (by omega)
  | tempty L s =>
    simp only [Wd.Ok, Wd.blk] at hw hct hwt
    obtain ⟨hw1, hn⟩ := hwt
    obtain ⟨h1, h2, h3, h4, h5⟩ := hat
    rw [ite_eq_right (by omega)] at hlt
    have hiu : its k u.1 = its k t.1 := W.its_ld (by rw [h2, hct]; unfold ld; omega)
    obtain ⟨qf, iqf, xqf, rd, sf, vf, hqf, -⟩ := W.waited Du (w := .tfull u.1 s) (m := m + 1) hw.1 rfl (fun h => by omega) ⟨h3, m, rfl, by omega⟩ fun x' h h' => lt_at h h1 (by simp only [Wd.step, Wd.skew] at h'; omega)
    obtain ⟨v, xc, ic, i1, sg, vv, g1, g2, g3, g4, g5, Dc, -⟩ := W.heard_tfull hqf (j := m) (by omega)
    have hvt : v.1.val = t.1.val := by rw [g1, h2, hct]
    obtain ⟨x', i', j', y', e', k1, k2, k3, k4⟩ := W.lane_late (t := t) (g := 16 * (2 * m + s)) Dc g2 (by rw [hvt, hct]; exact hw.2) (by rw [hvt]; omega) ⟨g4, by omega⟩ (Fin.ext hvt.symm) hw1
    exact ⟨x', i', j', y', e', k1, by omega, k3, k4⟩

omit W in
/-- Every seat of a phase is earlier than any wait for that phase, including a loader's wait at the next use of the stage. -/
theorem _root_.Lachesis.MoeGemmSecond.Wd.At.early (hat : w.At j p u x') (hwt : w.Wt (j + 1) t x) : tau k u.1 (wp u) x' < tau k t.1 (wp t) x := by
  unfold tau; rw [hat.1, hwt.1]; simp only [one_ne_zero, ↓reduceIte]
  cases w with
  | full L s =>
    simp only [Wd.Wt, Wd.At, Wd.blk] at hwt hat
    obtain ⟨_, ht, hwt⟩ := hwt
    obtain ⟨_, hat⟩ := hat
    have tg : wp t ≤ 2 := by rcases hwt with h | h <;> omega
    have ug : wp u ≤ 2 := by rcases hat with ⟨_, h | h | ⟨_, _, h⟩⟩ | h <;> omega
    rw [ite_eq_left ug, ite_eq_left tg]
    rcases hwt with ⟨hw1, _, m', h2, h3⟩ | ⟨hw1, h3⟩ <;>
      rcases hat with ⟨_, ⟨hu, h⟩ | ⟨hu, h⟩ | ⟨_, _, hu, h⟩⟩ | ⟨hc, hl, hu, h⟩ <;>
      simp only [hw1, hu, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, one_ne_zero] <;> omega
  | sf c s =>
    simp only [Wd.Wt, Wd.At] at hwt hat
    obtain ⟨-, -, h1, m', h2, h3⟩ := hwt
    obtain ⟨-, -, h4, h5⟩ := hat
    have h5 : x'.n / 64 = 8 * j + s ∧ x'.n % 64 ≤ 7 := by rcases h5 with h5 | ⟨_, _, h5⟩ <;> omega
    simp only [h1, h4]; simp; omega
  | empty c s =>
    simp only [Wd.Wt, Wd.At] at hwt hat
    obtain ⟨-, -, h1, h3⟩ := hwt
    obtain ⟨-, -, h4, -, h5, -⟩ := hat
    simp only [h1, h4]; simp; omega
  | tfull c a =>
    simp only [Wd.Wt, Wd.At] at hwt hat
    obtain ⟨-, -, h1, m', h2, h3⟩ := hwt
    obtain ⟨-, -, h4, -, h5, -⟩ := hat
    rw [ite_eq_left (show wp u ≤ 2 by omega), ite_eq_right (show ¬wp t ≤ 2 by omega), ite_eq_right (show ¬wp u = 0 by omega), ite_eq_left h4]
    omega
  | tempty L a =>
    simp only [Wd.Wt, Wd.At] at hwt hat
    obtain ⟨-, h0, h1, h3⟩ := hwt
    obtain ⟨-, -, h4, h5, -⟩ := hat
    rw [ite_eq_right (show ¬wp u ≤ 2 by omega), ite_eq_left (show wp t ≤ 2 by omega), ite_eq_right (show ¬wp t = 0 by omega), ite_eq_left h1]
    omega

/-- **The entry of a seat.** -/
theorem seat_entry {rc : Rec} {rd : Rd} {scope : Scope} {q : Bool} (hw : w.Ok) (hp : p < w.mode.slots) (hwt : w.Wt (m + 1) t x) (hs : Seen k d runs P ts t i x rc) (ha : x.act = .wait o q rd scope) :
    ∃ (u : Thread k) (y : Entry), y ∈ plan u ∧ w.At m p u y ∧ ((∃ tx wr s, y.act = .arrive w.blk w.off tx wr s) ∨ (∃ n o0 f0, y.act = .load n o0 w.blk w.off f0) ∨ y.act = .commit w.off ∧ wp u = 1 ∧ u.1.val = ld w.blk) := by
  have hct : t.1.val = w.blk := hwt.2.1
  have hc : w.blk < 148 := by rw [← hct]; exact W.set.cta t
  have hg : w.Feas k m := by
    have hst := W.wait_lt hs ha
    cases w <;> simp only [Wd.Wt, Wd.blk, Wd.Feas] at hwt hct ⊢ <;> rw [hct] at hst
    · rcases hwt with ⟨_, _, ⟨h1, _, m', h2, h3⟩ | ⟨h1, h3⟩⟩
      · have := hst.2.2.1 (.inl ⟨h1, by omega⟩); omega
      · have := hst.1 h1; omega
    all_goals omega
  clear hct hwt hs ha
  have lead {c g : Nat} {y : Entry} (hc : c < 148) (hg : g < 16 * its k c) (h : ∀ e [Decidable e], e → y ∈ step1 e g) : ∃ u : Thread k, u.1.val = ld c ∧ wp u = 1 ∧ y ∈ plan u := by
    have he := elected_lt (k := k) (ld c) 1
    obtain ⟨u, h1, h2⟩ := W.thread (ld c) (32 + Elected k (ld c) 1) (by unfold ld; omega) (by omega)
    have hw : wp u = 1 := by change u.2.val / 32 = 1; omega
    have hl : ln u = Elected k u.1 (wp u) := by rw [hw, h1]; change u.2.val % 32 = _; omega
    exact ⟨u, h1, hw, in1 k u.1 (wp u) _ hw (by rw [h1]; unfold ld; omega) (by rw [W.its_ld (c := u.1) (o := c) (by rw [h1, ld_idem])]; exact hg) (h _ hl)⟩
  have cop {c g : Nat} {y : Entry} (hc : c < 148) (hg : g < 16 * its k c) (h : y ∈ step0 k c g) : ∃ u : Thread k, u.1.val = c ∧ wp u = 0 ∧ y ∈ plan u := by
    obtain ⟨u, h1, h2, h3⟩ := W.copier (runs := runs) c hc
    exact ⟨u, h1, h2, in0 k u.1 (wp u) (ln u = Elected k u.1 (wp u)) h2 h3 (by rw [h1]; exact hg) (by rw [h1]; exact h)⟩
  cases w with
  | full L s =>
    simp only [Wd.Ok, Wd.blk, Wd.Feas] at hw hc hg
    have e1 : (8 * m + s) % 8 = s := by omega
    have hslots : p < (Wd.full L s).count + 2 := hp
    have hcnt := Wd.full_count L s
    by_cases h0 : p = 0
    · obtain ⟨u, h1, h3, h5⟩ := cop hc hg (y := ⟨1, 64 * (8 * m + s) + 10, 6, .arrive L (fullAt ((8 * m + s) % 8)) 24576 .relaxed .cluster⟩) (by unfold step0; simp)
      exact ⟨u, _, h5, ⟨rfl, .inl ⟨h1, .inl ⟨h3, rfl, h0⟩⟩⟩, .inl ⟨_, _, _, by rw [e1]; rfl⟩⟩
    by_cases h33 : p < 33
    · obtain ⟨u, h1, h3⟩ := W.thread L (64 + (p - 1)) hc (by omega)
      have hw2 : wp u = 2 := by change u.2.val / 32 = 2; omega
      have hl : ln u = p - 1 := by change u.2.val % 32 = _; omega
      refine ⟨u, ⟨1, 64 * (8 * m + s) + 15, 6 + 2 * ((8 * m + s) / 4) + 2, .arrive u.1 (fullAt ((8 * m + s) % 8)) 0 .relaxed .cluster⟩, in2 k u.1 (wp u) _ hw2 (by rw [h1]; exact hg) (by unfold step2; simp), ⟨rfl, .inl ⟨h1, .inr (.inl ⟨hw2, rfl, by omega⟩)⟩⟩, .inl ⟨_, _, _, by rw [h1, e1]; rfl⟩⟩
    by_cases hr : p < (Wd.full L s).count
    · have h2 : L % 2 = 0 := by omega
      have he := elected_lt (k := k) (L + 1) 1
      obtain ⟨u, h1, h3⟩ := W.thread (L + 1) (32 + Elected k (L + 1) 1) (by omega) (by omega)
      have hw1 : wp u = 1 := by change u.2.val / 32 = 1; omega
      have hl : ln u = Elected k u.1 (wp u) := by rw [hw1, h1]; change u.2.val % 32 = _; omega
      have hld : ld u.1 = L := by unfold ld; omega
      refine ⟨u, ⟨1, 64 * (8 * m + s) + 7, 7, .arrive (ld u.1) (fullAt ((8 * m + s) % 8)) 0 .relaxed .cluster⟩, inR k u.1 (wp u) _ hw1 (by omega) hl (by rw [W.its_ld (c := u.1) (o := L) (by unfold ld; omega)]; exact hg) (by unfold stepR; simp), ⟨rfl, .inr ⟨h2, h1, hw1, rfl, by omega⟩⟩, .inl ⟨_, _, _, by rw [hld, e1]; rfl⟩⟩
    obtain h9 | h9 : p = (Wd.full L s).count ∨ p = (Wd.full L s).count + 1 := by omega
    · obtain ⟨u, h1, h3, h5⟩ := cop hc hg (y := ⟨1, 64 * (8 * m + s) + 8, 6, .load 8192 (tokAt ((8 * m + s) % 8)) L (fullAt ((8 * m + s) % 8)) (srcOf k L (8 * m + s) .tokens)⟩) (by unfold step0; simp)
      exact ⟨u, _, h5, ⟨rfl, .inl ⟨h1, .inr (.inr ⟨0, by decide, h3, rfl, h9⟩)⟩⟩, .inr (.inl ⟨_, _, _, by rw [e1]; rfl⟩)⟩
    · obtain ⟨u, h1, h3, h5⟩ := cop hc hg (y := ⟨1, 64 * (8 * m + s) + 9, 6, .load 16384 (wtAt ((8 * m + s) % 8)) L (fullAt ((8 * m + s) % 8)) (srcOf k L (8 * m + s) .weights)⟩) (by unfold step0; simp)
      exact ⟨u, _, h5, ⟨rfl, .inl ⟨h1, .inr (.inr ⟨1, by decide, h3, rfl, h9⟩)⟩⟩, .inr (.inl ⟨_, _, _, by rw [e1]; rfl⟩)⟩
  | sf c s =>
    simp only [Wd.Ok, Wd.blk, Wd.Feas] at hw hc hg
    have e1 : (8 * m + s) % 8 = s := by omega
    have e4 : (8 * m + s) % 4 = s % 4 := by omega
    by_cases h0 : p = 0
    · obtain ⟨u, h1, h3, h5⟩ := cop (c := c) (g := 8 * m + s) (y := ⟨1, 64 * (8 * m + s) + 7, 6, .arrive c (sfAt ((8 * m + s) % 8)) (if (8 * m + s) % 4 = 0 then 1024 else 0) .release .cta⟩) hc hg (by unfold step0; simp)
      exact ⟨u, _, h5, ⟨rfl, h1, h3, .inl ⟨rfl, h0⟩⟩, .inl ⟨_, _, _, by rw [e1]; rfl⟩⟩
    · have h4 : s % 4 = 0 := by
        by_contra h; simp only [Wd.mode, h, ↓reduceIte] at hp; change p < 1 at hp; omega
      simp only [Wd.mode, h4, ↓reduceIte] at hp
      change p < 3 at hp
      obtain rfl | rfl : p = 1 ∨ p = 2 := by omega
      · obtain ⟨u, h1, h3, h5⟩ := cop (c := c) (g := 8 * m + s) (y := ⟨1, 64 * (8 * m + s) + 5, 6, .load 512 (sfaAt ((8 * m + s) % 8)) c (sfAt ((8 * m + s) % 8)) (srcOf k c (8 * m + s) .tokenScales)⟩) hc hg (by unfold step0; simp [e4, h4])
        exact ⟨u, _, h5, ⟨rfl, h1, h3, .inr ⟨0, by decide, h4, rfl, rfl⟩⟩, .inr (.inl ⟨_, _, _, by rw [e1]; rfl⟩)⟩
      · obtain ⟨u, h1, h3, h5⟩ := cop (c := c) (g := 8 * m + s) (y := ⟨1, 64 * (8 * m + s) + 6, 6, .load 512 (sfbAt ((8 * m + s) % 8)) c (sfAt ((8 * m + s) % 8)) (srcOf k c (8 * m + s) .weightScales)⟩) hc hg (by unfold step0; simp [e4, h4])
        exact ⟨u, _, h5, ⟨rfl, h1, h3, .inr ⟨1, by decide, h4, rfl, rfl⟩⟩, .inr (.inl ⟨_, _, _, by rw [e1]; rfl⟩)⟩
  | empty c s =>
    simp only [Wd.Ok, Wd.blk, Wd.Feas] at hw hc hg
    change p < 1 at hp
    have e1 : (8 * m + s) % 8 = s := by omega
    obtain ⟨u, h1, h3, h5⟩ := lead (c := c) (g := 8 * m + s) (y := ⟨1, 64 * (8 * m + s) + 19, 6 + 8 * (8 * m + s) + (8 * m + s) / 16 + 7, .commit (emptyAt ((8 * m + s) % 8))⟩) hc hg (fun e _ he => by unfold step1 step1b MoeGemmSecond.only; simp [he])
    exact ⟨u, _, h5, ⟨rfl, by rw [h1, ld_idem], h3, by rw [h1]; unfold ld; omega, rfl, by omega⟩, .inr (.inr ⟨by rw [e1]; rfl, h3, h1⟩)⟩
  | tfull c a =>
    simp only [Wd.Ok, Wd.blk, Wd.Feas] at hw hc hg
    change p < 1 at hp
    have e1 : (16 * (2 * m + a) + 15) / 16 % 2 = a := by omega
    have e2 : (16 * (2 * m + a) + 15) % 16 = 15 := by omega
    obtain ⟨u, h1, h3, h5⟩ := lead (c := c) (g := 16 * (2 * m + a) + 15) (y := ⟨1, 64 * (16 * (2 * m + a) + 15) + 21, 6 + 8 * (16 * (2 * m + a) + 15) + (16 * (2 * m + a) + 15) / 16 + 8, .commit (tfullAt ((16 * (2 * m + a) + 15) / 16 % 2))⟩) hc (by omega) (fun e _ he => by unfold step1 step1b MoeGemmSecond.only; simp [he, e2])
    exact ⟨u, _, h5, ⟨rfl, by rw [h1, ld_idem], h3, by rw [h1]; unfold ld; omega, rfl, by omega⟩, .inr (.inr ⟨by rw [e1]; rfl, h3, h1⟩)⟩
  | tempty L a =>
    simp only [Wd.Ok, Wd.blk, Wd.Feas] at hw hc hg
    change p < 256 at hp
    have hr : p / 128 < 2 := by omega
    have hL : ld (L + p / 128) = L := by unfold ld; omega
    have e1 : (8 * (2 * m + a) + 7) / 8 % 2 = a := by omega
    have e2 : (8 * (2 * m + a) + 7) % 8 = 7 := by omega
    obtain ⟨u, h1, h3⟩ := W.thread (L + p / 128) (128 + p % 128) (by omega) (by omega)
    have hw2 : 3 < wp u := by change 3 < u.2.val / 32; omega
    refine ⟨u, ⟨1, 64 * (8 * (2 * m + a) + 7) + 14, 5 + (if wp u = 4 then 12 else 11) * (8 * (2 * m + a) + 7) + 8, .arrive (ld u.1) (temptyAt ((8 * (2 * m + a) + 7) / 8 % 2)) 0 .relaxed .cluster⟩, in3 k u.1 (wp u) _ hw2 (r := 8 * (2 * m + a) + 7) (by rw [h1, W.its_ld (c := L + p / 128) (o := L) (by rw [hL]; unfold ld; omega)]; omega) (by unfold step3; simp [e2]), ⟨rfl, by rw [h1]; exact hL, by omega, rfl, by omega⟩, .inl ⟨_, _, _, by rw [h1, hL, e1]; rfl⟩⟩
end Play
end Lachesis.MoeGemmSecond
