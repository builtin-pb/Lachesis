import Kernels.SparseScores.Answers

/-! # A phase's arrivals, and who has gone when a phase is full -/

namespace Lachesis.SparseScores.Pf
open Front Exec Exec.Ring Flow

variable {k : KLaunch} {d : KDecoded}

/-- Phase `m` of a barrier is in the loops. -/
def Wd.Feas (k : KLaunch) (w : Wd) (m : Nat) : Prop := match w with
  | .qFull c s | .qScale c s | .qFree c s => 3 * m + s < its k c
  | .kFull c s | .kScale c s | .kFree c s => ∃ i < its k c, Of k c i (3 * m + s)
  | .sFull c _ | .sFree c _ => ∃ i < its k c, Of k c i m

namespace Play
variable {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u v : Thread k} {i i' j j' k' c o m n p g s : Nat} {x x' : Entry} {e e' a b q f i0 i1 : E} {y y' : Ev Loc} {w : Wd}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

omit W in
theorem lone (hc : t.1.val = u.1.val) (hw : wp t = wp u) (h : Lead t) (h' : Lead u) : t = u := by
  refine thr_ext hc hw ?_
  unfold Lead at h h'; rw [h, h', hc, hw]

/-- **Whom a returned wait has heard**: each seat of each phase. -/
theorem all_come (h : (bars k d runs P ts H).wait w m q) (hj : j < m) (hp : p < w.mode.slots) : ∃ u ya i ya' i0, w.At j p u ya ∧ Doo u ya i 0 ya' i0 ∧ (12 ≤ wp u → Lead u) ∧ w.Ok := by
  obtain ⟨a, ha, -⟩ := ((W.rules.good W.ha q).wait h).reached j hj p hp
  obtain ⟨u, ya, i0, hw, hat, hh, -, hl⟩ := W.arr_upd ha
  obtain ⟨i, y, D⟩ := hh.do_
  exact ⟨u, ya, i, y, i0, hat, D, hl, hw⟩

/-- The step before: an arrival comes after a wait, and that has heard whom it waits for. -/
theorem back (D : Doo t x i j y e) (hw : w.Ok) (hl : 12 ≤ wp t → Lead t) (y0 : Entry) (h : w.Wt m t y0) (hph : x.ph = 1) (hn : y0.n < x.n) (hj : j' < m) (hp : p < w.mode.slots) :
    ∃ u ya i ya' i0, w.At j' p u ya ∧ Doo u ya i 0 ya' i0 ∧ (12 ≤ wp u → Lead u) := by
  obtain ⟨q, -, -, -, hq, -⟩ := W.waited D hw (fun h _ => hl h) h (fun _ => hn) (by omega)
  obtain ⟨u, ya, i, ya', i0, h1, h2, h3, -⟩ := W.all_come hq hj hp
  exact ⟨u, ya, i, ya', i0, h1, h2, h3⟩

/-- A lane has come to a meeting that orders memory when another has gone on from it. -/
theorem lane_late (D : Doo u x i j y e) (hx' : x' ∈ plan u) {l : Nat} (ha : x'.act = .wbar l) (hlt : x'.at_ k u.1 < x.at_ k u.1) (hc : t.1 = u.1) (hw : wp t = wp u) : ∃ i' j' y' e', Play.Came k d runs P ts F' t i' x' ∧ H.ev e' = .own t (t, i') j' y' := by
  obtain ⟨⟨_, hs⟩, hev⟩ := D
  obtain ⟨ib, rb, hi, hsb⟩ := W.past_ hs hx' hlt
  have hd := hsb.is
  unfold Is at hd; rw [ha] at hd
  obtain ⟨v, hv⟩ : ∃ v, (rb.own[1]?).bind (·[0]?) = some (Ev.acc ⟨[Loc.meet u.1 (wp u) full x'.m], .read (.strong .acquire .cta) (.wait (.reached 32)) v⟩) := by cases hd; exact ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := W.there hsb hev (.inl hi) hv
  obtain ⟨a, ia, ka, s', v', hea, hca, -⟩ := W.met_all (u := t) hsb hb (by rw [ha]; rfl) hc hw
  exact ⟨ia, ka, _, a, hca, hea⟩

/-- **When a barrier's phase is full, whoever waited for the phase before has gone on.** -/
theorem gone (hw : w.Ok) (hwt : w.Wt m t x) (hl : 12 ≤ wp t → wp t ≠ 14 → Lead t) (hf : (bars k d runs P ts H).Filled w m) : ∃ x' i' j' y' e', x.at_ k t.1 < x'.at_ k t.1 ∧ Play.Came k d runs P ts F' t i' x' ∧ H.ev e' = .own t (t, i') j' y' := by
  obtain ⟨hph, hct, hwt⟩ := hwt
  have ofDo {u : Thread k} {x' : Entry} {i' j' : Nat} {y' : Ev Loc} {e' : E} (D : Doo u x' i' j' y' e') (h1 : x'.ph = 1) (h2 : x.n < x'.n) (h : u = t) : ∃ x' i' j' y' e', x.at_ k t.1 < x'.at_ k t.1 ∧ Play.Came k d runs P ts F' t i' x' ∧ H.ev e' = .own t (t, i') j' y' := by
    subst h; exact ⟨x', i', j', y', e', lt_at hph h1 h2, .inl D.seen, D.ev⟩
  have arr {p : Nat} (hp : p < w.mode.slots) : ∃ u ya i y i0, w.At m p u ya ∧ Doo u ya i 0 y i0 ∧ (12 ≤ wp u → Lead u) := by
    obtain ⟨a, ha⟩ := hf p hp
    obtain ⟨u, ya, i0, -, hat, hh, -, hl⟩ := W.arr_upd ha
    obtain ⟨i, y, D⟩ := hh.do_
    exact ⟨u, ya, i, y, i0, hat, D, hl⟩
  have h9 : wp t = t.2.val / 32 := rfl
  have fin14 {u : Thread k} {ya : Entry} {i : Nat} {y : Ev Loc} {e : E} (D : Doo u ya i 0 y e) (hu : u.1.val = w.blk) (hw1 : wp u = 14) (hw2 : wp t = 14) {x' : Entry} {l : Nat} (hx' : x' ∈ plan u) (ha : x'.act = .wbar l) (h1 : x'.ph = 1) (h2 : ya.ph = 1) (h3 : x'.n < ya.n) (h4 : x.n < x'.n) :
      ∃ x' i' j' y' e', x.at_ k t.1 < x'.at_ k t.1 ∧ Play.Came k d runs P ts F' t i' x' ∧ H.ev e' = .own t (t, i') j' y' := by
    obtain ⟨i', j', y', e', h5, h6⟩ := W.lane_late (t := t) D hx' ha (lt_at h1 h2 h3) (Fin.ext (hct.trans hu.symm)) (hw2.trans hw1.symm)
    exact ⟨x', i', j', y', e', lt_at hph h1 h4, h5, h6⟩
  cases w with
  | qFull c s =>
    simp only [Wd.blk] at hct; subst hct
    obtain ⟨hw1, m', rfl, hi, hn⟩ := hwt
    have hp : (if wp t = 15 then 0 else 1 + t.2.val) < (Wd.qFree t.1 s).mode.slots := by change _ < 385; split <;> omega
    obtain ⟨u, ya, i1, y1, e1, ⟨p1, c1, h1, h2⟩, D1, l1⟩ := arr (p := 0) (by change 0 < 4; decide)
    have h2 : wp u = 12 ∧ ya.n = 128 * hd k t.1 (3 * (m' + 1) + s) + 8 := by rcases h2 with h | h | ⟨_, _, h⟩ <;> omega
    obtain ⟨v, yb, i2, y2, e2, ⟨p2, c2, h3, h4⟩, D2, l2⟩ := W.back D1 (w := .qFree t.1 s) hw l1 ⟨1, 128 * hd k t.1 (3 * (m' + 1) + s) + 1, 0, .ptr⟩ ⟨rfl, c1, h2.1, h1, rfl⟩ p1 (by dsimp only; omega) (j' := m') (by omega) hp
    have := hd_tl (k := k) (c := t.1) (i := 3 * m' + s)
    rcases h4 with ⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩
    · have h8 : wp t = 15 := by by_contra h; rw [ite_eq_right h] at h7; omega
      exact ofDo D2 p2 (by omega) (lone c2 (h5.trans h8.symm) (l2 (by omega)) (hl (by omega) (by omega)))
    · have h8 : ¬wp t = 15 := fun h => by rw [ite_eq_left h] at h7; omega
      rw [ite_eq_right h8] at h7
      exact ofDo D2 p2 (by omega) (Prod.ext (Fin.ext c2) (Fin.ext (by omega)))
  | qScale c s =>
    simp only [Wd.blk] at hct; subst hct
    obtain ⟨hw1, m', rfl, hi, hn⟩ := hwt
    obtain ⟨u, ya, i1, y1, e1, ⟨p1, c1, h1, h2, h2'⟩, D1, l1⟩ := arr (p := 0) (by change 0 < 2; decide)
    have h2' : ya.n = 128 * hd k t.1 (3 * (m' + 1) + s) + 5 := by omega
    obtain ⟨v, yb, i2, y2, e2, ⟨p2, c2, h3, h4⟩, D2, l2⟩ := W.back D1 (w := .qFree t.1 s) hw l1 ⟨1, 128 * hd k t.1 (3 * (m' + 1) + s) + 1, 0, .ptr⟩ ⟨rfl, c1, h2, h1, rfl⟩ p1 (by dsimp only; omega) (j' := m') (p := 0) (by omega) (by change 0 < 385; decide)
    have h4 : wp v = 15 ∧ yb.n = 128 * tl k t.1 (3 * m' + s) := by omega
    have := hd_tl (k := k) (c := t.1) (i := 3 * m' + s)
    obtain ⟨u3, yc, i3, y3, e3, ⟨p3, c3, h5, h6⟩, D3, l3⟩ := W.back D2 (w := .qFull t.1 s) hw l2 ⟨1, 128 * hd k t.1 (3 * m' + s), 0, .ptr⟩ ⟨rfl, c2, .inr h4.1, m', rfl, h3, rfl⟩ p2 (by dsimp only; omega) (j' := m') (p := 1) (by omega) (by change 1 < 4; decide)
    have h6 : wp u3 = 14 ∧ yc.n = 128 * hd k t.1 (3 * m' + s) + 22 := by rcases h6 with h | h | ⟨_, _, h⟩ <;> omega
    simp only [Wd.blk] at c3
    exact fin14 D3 c3 h6.1 hw1 (x' := ⟨1, 128 * hd k u3.1 (3 * m' + s) + 20, 5 + 3 * (3 * m' + s) + 5 * Pf.pre k u3.1 (3 * m' + s) + 1, .wbar 696⟩) (in14h h6.1 (by rw [c3]; exact h5) (by unfold head14; simp)) rfl rfl p3 (by dsimp only; rw [c3]; omega) (by dsimp only; rw [c3]; omega)
  | qFree c s =>
    simp only [Wd.blk] at hct; subst hct
    obtain ⟨hw1, hi, hn⟩ := hwt
    obtain ⟨u, ya, i1, y1, e1, ⟨p1, c1, h1, h2⟩, D1, l1⟩ := arr (p := 0) (by change 0 < 385; decide)
    have h2 : wp u = 15 ∧ ya.n = 128 * tl k t.1 (3 * m + s) := by omega
    have := hd_tl (k := k) (c := t.1) (i := 3 * m + s)
    obtain ⟨v, yb, i2, y2, e2, ⟨p2, c2, h3, h4⟩, D2, l2⟩ := W.back D1 (w := .qFull t.1 s) hw l1 ⟨1, 128 * hd k t.1 (3 * m + s), 0, .ptr⟩ ⟨rfl, c1, .inr h2.1, m, rfl, h1, rfl⟩ p1 (by dsimp only; omega) (j' := m) (p := 0) (by omega) (by change 0 < 4; decide)
    have h4 : wp v = 12 ∧ yb.n = 128 * hd k t.1 (3 * m + s) + 8 := by rcases h4 with h | h | ⟨_, _, h⟩ <;> omega
    exact ofDo D2 p2 (by omega) (lone c2 (h4.1.trans hw1.symm) (l2 (by omega)) (hl (by omega) (by omega)))
  | kFull c s =>
    simp only [Wd.blk] at hct; subst hct
    rcases hwt with ⟨hw1, m', rfl, i, hi, ho, hn⟩ | ⟨hw1, i, hi, ho, hn⟩
    · obtain ⟨u, ya, i1, y1, e1, ⟨p1, c1, i', h1, ho1, h2⟩, D1, l1⟩ := arr (p := 0) (by change 0 < 5; decide)
      have h2 : wp u = 13 ∧ ya.n = 128 * sj i' (3 * (m' + 1) + s) + 7 := by rcases h2 with h | h | ⟨_, _, h⟩ <;> omega
      obtain ⟨v, yb, i2, y2, e2, ⟨p2, c2, i3, h3, ho2, h4, h5, -⟩, D2, l2⟩ := W.back D1 (w := .kFree t.1 s) hw l1 ⟨1, 128 * sj i' (3 * (m' + 1) + s) + 1, 0, .ptr⟩ ⟨rfl, c1, .inr h2.1, i', h1, ho1, rfl⟩ p1 (by dsimp only; omega) (j' := m') (p := 0) (by omega) Nat.one_pos
      obtain rfl := ho.unique ho2
      exact ofDo D2 p2 (by omega) (lone c2 (h4.trans hw1.symm) (l2 (by omega)) (hl (by omega) (by omega)))
    rcases hw1 with hw1 | hw1
    · obtain ⟨u, ya, i1, y1, e1, ⟨p1, c1, i', h1, ho1, h2⟩, D1, l1⟩ := arr (p := 1) (by change 1 < 5; decide)
      have h2 : wp u = 14 ∧ ya.n = 128 * sj i' (3 * m + s) + 22 := by rcases h2 with h | h | ⟨_, _, h⟩ <;> omega
      obtain ⟨v, yb, i2, y2, e2, ⟨p2, c2, i3, h3, ho2, h4, h5⟩, D2, l2⟩ := W.back D1 (w := .kScale t.1 s) hw l1 ⟨1, 128 * sj i' (3 * m + s), 0, .ptr⟩ ⟨rfl, c1, h2.1, m, rfl, i', h1, ho1, rfl⟩ p1 (by dsimp only; omega) (j' := m) (p := 0) (by omega) (by change 0 < 4; decide)
      have h5 : yb.n = 128 * sj i3 (3 * m + s) + 7 := by rcases h5 with h | ⟨_, _, h⟩ <;> omega
      obtain rfl := ho.unique ho2
      exact ofDo D2 p2 (by omega) (lone c2 (h4.trans hw1.symm) (l2 (by omega)) (hl (by omega) (by omega)))
    · obtain ⟨u, ya, i1, y1, e1, ⟨p1, c1, i', h1, ho1, h2⟩, D1, l1⟩ := arr (p := 0) (by change 0 < 5; decide)
      have h2 : wp u = 13 ∧ ya.n = 128 * sj i' (3 * m + s) + 7 := by rcases h2 with h | h | ⟨_, _, h⟩ <;> omega
      obtain rfl := ho.unique ho1
      exact ofDo D1 p1 (by omega) (lone c1 (h2.1.trans hw1.symm) (l1 (by omega)) (hl (by omega) (by omega)))
  | kScale c s =>
    simp only [Wd.blk] at hct; subst hct
    obtain ⟨hw1, m', rfl, i, hi, ho, hn⟩ := hwt
    obtain ⟨u, ya, i1, y1, e1, ⟨p1, c1, i', h1, ho1, h2, h2'⟩, D1, l1⟩ := arr (p := 0) (by change 0 < 4; decide)
    have h2' : ya.n = 128 * sj i' (3 * (m' + 1) + s) + 7 := by rcases h2' with h | ⟨_, _, h⟩ <;> omega
    obtain ⟨v, yb, i2, y2, e2, ⟨p2, c2, i3, h3, ho2, h4⟩, D2, l2⟩ := W.back D1 (w := .kFull t.1 s) hw l1 ⟨1, 128 * sj i' (3 * (m' + 1) + s) + 2, 0, .ptr⟩ ⟨rfl, c1, .inr ⟨.inl h2, i', h1, ho1, rfl⟩⟩ p1 (by dsimp only; omega) (j' := m') (p := 1) (by omega) (by change 1 < 5; decide)
    have h4 : wp v = 14 ∧ yb.n = 128 * sj i3 (3 * m' + s) + 22 := by rcases h4 with h | h | ⟨_, _, h⟩ <;> omega
    obtain rfl := ho.unique ho2
    simp only [Wd.blk] at c2
    exact fin14 D2 c2 h4.1 hw1 (x' := ⟨1, 128 * sj i (3 * m' + s) + 20, 5 + 3 * (i + 1) + 5 * (3 * m' + s) + 3, .wbar 778⟩) (in14s h4.1 (by rw [c2]; exact h3) (by rw [c2]; exact ho2) (by unfold split14; simp)) rfl rfl p2 (by dsimp only; omega) (by dsimp only; omega)
  | kFree c s =>
    simp only [Wd.blk] at hct; subst hct
    obtain ⟨hw1, i, hi, ho, hn⟩ := hwt
    obtain ⟨u, ya, i1, y1, e1, ⟨p1, c1, i', h1, ho1, h2, h2', -⟩, D1, l1⟩ := arr (p := 0) Nat.one_pos
    rcases hw1 with hw1 | hw1
    · obtain ⟨v, yb, i2, y2, e2, ⟨p2, c2, i3, h3, ho2, h4⟩, D2, l2⟩ := W.back D1 (w := .kFull t.1 s) hw l1 ⟨1, 128 * sj i' (3 * m + s), 0, .ptr⟩ ⟨rfl, c1, .inl ⟨h2, m, rfl, i', h1, ho1, rfl⟩⟩ p1 (by dsimp only; omega) (j' := m) (p := 1) (by omega) (by change 1 < 5; decide)
      have h4 : wp v = 14 ∧ yb.n = 128 * sj i3 (3 * m + s) + 22 := by rcases h4 with h | h | ⟨_, _, h⟩ <;> omega
      obtain ⟨u3, yc, i4, y3, e3, ⟨p3, c3, i5, h5, ho3, h6, h7⟩, D3, l3⟩ := W.back D2 (w := .kScale t.1 s) hw l2 ⟨1, 128 * sj i3 (3 * m + s), 0, .ptr⟩ ⟨rfl, c2, h4.1, m, rfl, i3, h3, ho2, rfl⟩ p2 (by dsimp only; omega) (j' := m) (p := 0) (by omega) (by change 0 < 4; decide)
      have h7 : yc.n = 128 * sj i5 (3 * m + s) + 7 := by rcases h7 with h | ⟨_, _, h⟩ <;> omega
      obtain rfl := ho.unique ho3
      exact ofDo D3 p3 (by omega) (lone c3 (h6.trans hw1.symm) (l3 (by omega)) (hl (by omega) (by omega)))
    · obtain ⟨v, yb, i2, y2, e2, ⟨p2, c2, i3, h3, ho2, h4⟩, D2, l2⟩ := W.back D1 (w := .kFull t.1 s) hw l1 ⟨1, 128 * sj i' (3 * m + s), 0, .ptr⟩ ⟨rfl, c1, .inl ⟨h2, m, rfl, i', h1, ho1, rfl⟩⟩ p1 (by dsimp only; omega) (j' := m) (p := 0) (by omega) (by change 0 < 5; decide)
      have h4 : wp v = 13 ∧ yb.n = 128 * sj i3 (3 * m + s) + 7 := by rcases h4 with h | h | ⟨_, _, h⟩ <;> omega
      obtain rfl := ho.unique ho2
      exact ofDo D2 p2 (by omega) (lone c2 (h4.1.trans hw1.symm) (l2 (by omega)) (hl (by omega) (by omega)))
  | sFull c g =>
    simp only [Wd.blk] at hct; subst hct
    obtain ⟨hw1, hg, m', rfl, i, hi, ho, hn⟩ := hwt
    obtain ⟨u, ya, i1, y1, e1, ⟨p1, c1, i', h1, ho1, h2, h2', -⟩, D1, l1⟩ := arr (p := 0) Nat.one_pos
    obtain ⟨v, yb, i2, y2, e2, ⟨p2, c2, i3, h3, ho2, h4, h5, h6, h7⟩, D2, l2⟩ := W.back D1 (w := .sFree t.1 g) hw l1 ⟨1, 128 * sj i' (m' + 1) + 10 * g + 1, 0, .ptr⟩ ⟨rfl, c1, h2, i', h1, ho1, rfl⟩ p1 (by dsimp only; omega) (j' := m') (p := t.2.val - 128 * g) (by omega) (by change _ < 128; omega)
    obtain rfl := ho.unique ho2
    have h8 : wp v = v.2.val / 32 := rfl
    exact ofDo D2 p2 (by omega) (Prod.ext (Fin.ext c2) (Fin.ext (by omega)))
  | sFree c g =>
    simp only [Wd.blk, Wd.Ok, Wd.ix] at hct hw; subst hct
    obtain ⟨hw1, i, hi, ho, hn⟩ := hwt
    obtain ⟨u, ya, i1, y1, e1, ⟨p1, c1, i', h1, ho1, h2, h3, h4, -⟩, D1, l1⟩ := arr (p := 0) (by change 0 < 128; decide)
    obtain ⟨v, yb, i2, y2, e2, ⟨p2, c2, i3, h5, ho2, h6, h7, -⟩, D2, l2⟩ := W.back D1 (w := .sFull t.1 g) hw l1 ⟨1, 128 * sj i' m, 0, .ptr⟩ ⟨rfl, c1, h2, h3, m, rfl, i', h1, ho1, rfl⟩ p1 (by dsimp only; omega) (j' := m) (p := 0) (by omega) Nat.one_pos
    obtain rfl := ho.unique ho2
    exact ofDo D2 p2 (by omega) (lone c2 (h6.trans hw1.symm) (l2 (by omega)) (hl (by omega) (by omega)))

/-- An entry in a list that the text spells out. -/
syntax "seek" : tactic
macro_rules | `(tactic| seek) => `(tactic| first | exact List.Mem.head _ | (refine List.Mem.tail _ ?_; seek) | (refine List.mem_append_left _ ?_; seek) | (refine List.mem_append_right _ ?_; seek))

/-- **The entry of a seat.** -/
theorem seat_entry (hw : w.Ok) (hp : p < w.mode.slots) (hc : w.blk < 148) (hg : w.Feas k m) :
    ∃ (u : Thread k) (y : Entry), y ∈ plan u ∧ w.At m p u y ∧ ((∃ n tx, y.act = .arrive w.off n tx) ∨ (∃ n o0, y.act = .load n o0 w.off) ∨ y.act = .commit w.off) := by
  have lead {c : Nat} (hc : c < 148) (w0 : Nat) (h0 : w0 < 16) : ∃ u : Thread k, u.1.val = c ∧ wp u = w0 ∧ Lead u := by
    have he := elected_lt (k := k) c w0
    obtain ⟨u, h1, h2⟩ := W.thread c (32 * w0 + Elected k c w0) hc (by omega)
    have hw : wp u = w0 := by change u.2.val / 32 = w0; omega
    exact ⟨u, h1, hw, by unfold Lead; rw [hw, h1]; change u.2.val % 32 = _; omega⟩
  cases w with
  | qFull c s =>
    simp only [Wd.Ok, Wd.ix, Wd.blk, Wd.Feas] at hw hc hg
    change p < 4 at hp
    have e := div3 (m := m) hw
    by_cases h1 : p = 1
    · obtain ⟨u, rfl, hu, hl⟩ := lead hc 14 (by decide)
      have hl' := hl; unfold Lead at hl'
      exact ⟨u, ⟨1, 128 * hd k u.1 (3 * m + s) + 22, _, .arrive (qF ((3 * m + s) % 3)) 1 0⟩, in14h hu hg (by unfold head14 Pf.only; simp only [if_pos hl']; seek), ⟨rfl, rfl, hg, .inr (.inl ⟨hu, rfl, h1⟩)⟩, .inl ⟨_, _, by rw [e.1]; rfl⟩⟩
    · obtain ⟨u, rfl, hu, hl⟩ := lead hc 12 (by decide)
      have hl' := hl; unfold Lead at hl'
      obtain rfl | rfl | rfl : p = 0 ∨ p = 2 ∨ p = 3 := by omega
      · exact ⟨u, ⟨1, 128 * hd k u.1 (3 * m + s) + 8, _, .arrive (qF ((3 * m + s) % 3)) 1 16640⟩, in12h hu hg (by unfold head12 Pf.only; simp only [if_pos hl']; seek), ⟨rfl, rfl, hg, .inl ⟨hu, rfl, rfl⟩⟩, .inl ⟨_, _, by rw [e.1]; rfl⟩⟩
      · exact ⟨u, ⟨1, 128 * hd k u.1 (3 * m + s) + 6, _, .load 16384 (qAt ((3 * m + s) % 3)) (qF ((3 * m + s) % 3))⟩, in12h hu hg (by unfold head12 Pf.only; simp only [if_pos hl']; seek), ⟨rfl, rfl, hg, .inr (.inr ⟨0, by decide, hu, rfl, rfl⟩)⟩, .inr (.inl ⟨_, _, by rw [e.1]; rfl⟩)⟩
      · exact ⟨u, ⟨1, 128 * hd k u.1 (3 * m + s) + 7, _, .load 256 (wtAt ((3 * m + s) % 3)) (qF ((3 * m + s) % 3))⟩, in12h hu hg (by unfold head12 Pf.only; simp only [if_pos hl']; seek), ⟨rfl, rfl, hg, .inr (.inr ⟨1, by decide, hu, rfl, rfl⟩)⟩, .inr (.inl ⟨_, _, by rw [e.1]; rfl⟩)⟩
  | qScale c s =>
    simp only [Wd.Ok, Wd.ix, Wd.blk, Wd.Feas] at hw hc hg
    change p < 2 at hp
    have e := div3 (m := m) hw
    obtain ⟨u, rfl, hu, hl⟩ := lead hc 12 (by decide)
    have hl' := hl; unfold Lead at hl'
    obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    · exact ⟨u, ⟨1, 128 * hd k u.1 (3 * m + s) + 5, _, .arrive (sfqF ((3 * m + s) % 3)) 1 512⟩, in12h hu hg (by unfold head12 Pf.only; simp only [if_pos hl']; seek), ⟨rfl, rfl, hg, hu, .inl ⟨rfl, rfl⟩⟩, .inl ⟨_, _, by rw [e.1]; rfl⟩⟩
    · exact ⟨u, ⟨1, 128 * hd k u.1 (3 * m + s) + 4, _, .load 512 (sfqAt ((3 * m + s) % 3)) (sfqF ((3 * m + s) % 3))⟩, in12h hu hg (by unfold head12 Pf.only; simp only [if_pos hl']; seek), ⟨rfl, rfl, hg, hu, .inr ⟨rfl, rfl⟩⟩, .inr (.inl ⟨_, _, by rw [e.1]; rfl⟩)⟩
  | qFree c s =>
    simp only [Wd.Ok, Wd.ix, Wd.blk, Wd.Feas] at hw hc hg
    change p < 385 at hp
    have e := div3 (m := m) hw
    by_cases h0 : p = 0
    · obtain ⟨u, rfl, hu, hl⟩ := lead hc 15 (by decide)
      exact ⟨u, ⟨1, 128 * tl k u.1 (3 * m + s), 5, .arrive (qE ((3 * m + s) % 3)) 32 0⟩, in15t hu hl hg (.head _), ⟨rfl, rfl, hg, .inl ⟨hu, rfl, h0⟩⟩, .inl ⟨_, _, by rw [e.1]; rfl⟩⟩
    · obtain ⟨u, rfl, hu⟩ := W.thread c (p - 1) hc (by omega)
      have hw : wp u < 12 := by change u.2.val / 32 < 12; omega
      exact ⟨u, ⟨1, 128 * tl k u.1 (3 * m + s) + 1, _, .arrive (qE ((3 * m + s) % 3)) 1 0⟩, in0t hw hg (.tail _ (.head _)), ⟨rfl, rfl, hg, .inr ⟨hw, rfl, by omega⟩⟩, .inl ⟨_, _, by rw [e.1]; rfl⟩⟩
  | kFull c s =>
    simp only [Wd.Ok, Wd.ix, Wd.blk, Wd.Feas] at hw hc hg
    change p < 5 at hp
    obtain ⟨i, hi, ho⟩ := hg
    have e := div3 (m := m) hw
    by_cases h1 : p = 1
    · obtain ⟨u, rfl, hu, hl⟩ := lead hc 14 (by decide)
      have hl' := hl; unfold Lead at hl'
      exact ⟨u, ⟨1, 128 * sj i (3 * m + s) + 22, _, .arrive (kvF ((3 * m + s) % 3)) 1 0⟩, in14s hu hi ho (by unfold split14 Pf.only; simp only [if_pos hl']; seek), ⟨rfl, rfl, i, hi, ho, .inr (.inl ⟨hu, rfl, h1⟩)⟩, .inl ⟨_, _, by rw [e.1]; rfl⟩⟩
    · obtain ⟨u, rfl, hu, hl⟩ := lead hc 13 (by decide)
      have hl' := hl; unfold Lead at hl'
      obtain rfl | rfl | rfl | rfl : p = 0 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
      · exact ⟨u, ⟨1, 128 * sj i (3 * m + s) + 7, _, .arrive (kvF ((3 * m + s) % 3)) 1 49152⟩, in13s hu hi ho (by unfold split13 Pf.only; simp only [if_pos hl']; seek), ⟨rfl, rfl, i, hi, ho, .inl ⟨hu, rfl, rfl⟩⟩, .inl ⟨_, _, by rw [e.1]; rfl⟩⟩
      · exact ⟨u, ⟨1, 128 * sj i (3 * m + s) + 4, _, .load 16384 (kvAt ((3 * m + s) % 3)) (kvF ((3 * m + s) % 3))⟩, in13s hu hi ho (by unfold split13 Pf.only; simp only [if_pos hl']; seek), ⟨rfl, rfl, i, hi, ho, .inr (.inr ⟨0, by decide, hu, rfl, rfl⟩)⟩, .inr (.inl ⟨_, _, by rw [e.1]; rfl⟩)⟩
      · exact ⟨u, ⟨1, 128 * sj i (3 * m + s) + 5, _, .load 16384 (kvAt ((3 * m + s) % 3) + 16384) (kvF ((3 * m + s) % 3))⟩, in13s hu hi ho (by unfold split13 Pf.only; simp only [if_pos hl']; seek), ⟨rfl, rfl, i, hi, ho, .inr (.inr ⟨1, by decide, hu, rfl, rfl⟩)⟩, .inr (.inl ⟨_, _, by rw [e.1]; rfl⟩)⟩
      · exact ⟨u, ⟨1, 128 * sj i (3 * m + s) + 6, _, .load 16384 (kvAt ((3 * m + s) % 3) + 32768) (kvF ((3 * m + s) % 3))⟩, in13s hu hi ho (by unfold split13 Pf.only; simp only [if_pos hl']; seek), ⟨rfl, rfl, i, hi, ho, .inr (.inr ⟨2, by decide, hu, rfl, rfl⟩)⟩, .inr (.inl ⟨_, _, by rw [e.1]; rfl⟩)⟩
  | kScale c s =>
    simp only [Wd.Ok, Wd.ix, Wd.blk, Wd.Feas] at hw hc hg
    change p < 4 at hp
    obtain ⟨i, hi, ho⟩ := hg
    have e := div3 (m := m) hw
    obtain ⟨u, rfl, hu, hl⟩ := lead hc 12 (by decide)
    have hl' := hl; unfold Lead at hl'
    obtain rfl | rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := by omega
    · exact ⟨u, ⟨1, 128 * sj i (3 * m + s) + 7, _, .arrive (sfkF ((3 * m + s) % 3)) 1 1536⟩, in12s hu hi ho (by unfold split12 Pf.only; simp only [if_pos hl']; seek), ⟨rfl, rfl, i, hi, ho, hu, .inl ⟨rfl, rfl⟩⟩, .inl ⟨_, _, by rw [e.1]; rfl⟩⟩
    · exact ⟨u, ⟨1, 128 * sj i (3 * m + s) + 4, _, .load 512 (sfkAt ((3 * m + s) % 3)) (sfkF ((3 * m + s) % 3))⟩, in12s hu hi ho (by unfold split12 Pf.only; simp only [if_pos hl']; seek), ⟨rfl, rfl, i, hi, ho, hu, .inr ⟨0, by decide, rfl, rfl⟩⟩, .inr (.inl ⟨_, _, by rw [e.1]; rfl⟩)⟩
    · exact ⟨u, ⟨1, 128 * sj i (3 * m + s) + 5, _, .load 512 (sfkAt ((3 * m + s) % 3) + 512) (sfkF ((3 * m + s) % 3))⟩, in12s hu hi ho (by unfold split12 Pf.only; simp only [if_pos hl']; seek), ⟨rfl, rfl, i, hi, ho, hu, .inr ⟨1, by decide, rfl, rfl⟩⟩, .inr (.inl ⟨_, _, by rw [e.1]; rfl⟩)⟩
    · exact ⟨u, ⟨1, 128 * sj i (3 * m + s) + 6, _, .load 512 (sfkAt ((3 * m + s) % 3) + 1024) (sfkF ((3 * m + s) % 3))⟩, in12s hu hi ho (by unfold split12 Pf.only; simp only [if_pos hl']; seek), ⟨rfl, rfl, i, hi, ho, hu, .inr ⟨2, by decide, rfl, rfl⟩⟩, .inr (.inl ⟨_, _, by rw [e.1]; rfl⟩)⟩
  | kFree c s =>
    simp only [Wd.Ok, Wd.ix, Wd.blk, Wd.Feas] at hw hc hg
    obtain rfl : p = 0 := Nat.lt_one_iff.1 hp
    obtain ⟨i, hi, ho⟩ := hg
    have e := div3 (m := m) hw
    obtain ⟨u, rfl, hu, hl⟩ := lead hc 15 (by decide)
    exact ⟨u, ⟨1, 128 * sj i (3 * m + s) + 31, _, .commit (kvE ((3 * m + s) % 3))⟩, in15s hu hl hi ho (by unfold split15; seek), ⟨rfl, rfl, i, hi, ho, hu, rfl, rfl⟩, .inr (.inr (by rw [e.1]; rfl))⟩
  | sFull c g =>
    simp only [Wd.Ok, Wd.ix, Wd.blk, Wd.Feas] at hw hc hg
    obtain rfl : p = 0 := Nat.lt_one_iff.1 hp
    obtain ⟨i, hi, ho⟩ := hg
    obtain ⟨u, rfl, hu, hl⟩ := lead hc 15 (by decide)
    refine ⟨u, ⟨1, 128 * sj i m + 10 * g + 10, 5, .commit (tF g)⟩, in15s hu hl hi ho ?_, ⟨rfl, rfl, i, hi, ho, hu, rfl, rfl⟩, .inr (.inr rfl)⟩
    obtain rfl | rfl | rfl : g = 0 ∨ g = 1 ∨ g = 2 := by omega
    all_goals unfold split15 third; seek
  | sFree c g =>
    simp only [Wd.Ok, Wd.ix, Wd.blk, Wd.Feas] at hw hc hg
    change p < 128 at hp
    obtain ⟨i, hi, ho⟩ := hg
    obtain ⟨u, rfl, hu⟩ := W.thread c (128 * g + p) hc (by omega)
    have hw' : wp u < 12 ∧ wp u / 4 = g := by change u.2.val / 32 < 12 ∧ u.2.val / 32 / 4 = g; omega
    exact ⟨u, ⟨1, 128 * sj i m + 21, _, .arrive (tE (wp u / 4)) 1 0⟩, in0s hw'.1 hi ho (by unfold split0; seek), ⟨rfl, rfl, i, hi, ho, hw'.1, hw'.2, rfl, by omega⟩, .inl ⟨_, _, by rw [hw'.2]; rfl⟩⟩
end Play
end Lachesis.SparseScores.Pf
