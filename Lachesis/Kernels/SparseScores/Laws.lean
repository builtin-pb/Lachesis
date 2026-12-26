import Kernels.SparseScores.Law

/-! # The barriers' plan keeps the ring's rules: who waits for whom -/

namespace Lachesis.SparseScores.Pf
open Front Exec Exec.Ring Flow

section
variable {k : KLaunch} {t : Thread k} {w : Wd} {m : Nat} {y0 : Entry}
theorem div3 {m s : Nat} (hs : s < 3) : (3 * m + s) % 3 = s ∧ (3 * m + s) / 3 = m := by omega

/-- The waits of a thread's steps are in its plan. -/
theorem wait_entry (hw : w.Ok) (hl : 12 ≤ wp t → wp t ≠ 14 → Lead t) (h : w.Wt m t y0) : ∃ y ∈ plan t, y.act = .wait w.off (odd m) ∧ w.Wt m t y ∧ y.n = y0.n := by
  have fin {y : Entry} (hy : y ∈ plan t) (ha : y.act = .wait w.off (odd m)) (hp : y.ph = 1) (hn : y.n = y0.n) : ∃ y ∈ plan t, y.act = .wait w.off (odd m) ∧ w.Wt m t y ∧ y.n = y0.n := by
    refine ⟨y, hy, ha, ⟨hp, h.2.1, ?_⟩, hn⟩
    have h2 := h.2.2
    cases w <;> simp only [hn] at h2 ⊢ <;> exact h2
  obtain ⟨-, hc, h2⟩ := h
  cases w <;> simp only [Wd.Ok, Wd.ix, Wd.blk] at hw hc h2 <;> subst hc <;> have e := div3 (m := m) hw
  case qFull s =>
    obtain ⟨hw1, m', rfl, hi, hn⟩ := h2
    have e := div3 (m := m') hw
    rcases hw1 with hw1 | hw1
    · exact fin (in0h hw1 hi (y := ⟨1, 128 * hd k t.1 (3 * m' + s), 4 + 16 * pre k t.1 (3 * m' + s), .wait (qF ((3 * m' + s) % 3)) (odd ((3 * m' + s) / 3 + 1))⟩) (.head _)) (by simp only [e, Wd.off]) rfl hn.symm
    · exact fin (in15h hw1 (hl (by omega) (by omega)) hi (y := ⟨1, 128 * hd k t.1 (3 * m' + s), 5, .wait (qF ((3 * m' + s) % 3)) (odd ((3 * m' + s) / 3 + 1))⟩) (.head _)) (by simp only [e, Wd.off]) rfl hn.symm
  case qScale s =>
    obtain ⟨hw1, m', rfl, hi, hn⟩ := h2
    have e := div3 (m := m') hw
    exact fin (in14h hw1 hi (y := ⟨1, 128 * hd k t.1 (3 * m' + s), 5 + 3 * (3 * m' + s) + 5 * pre k t.1 (3 * m' + s), .wait (sfqF ((3 * m' + s) % 3)) (odd ((3 * m' + s) / 3 + 1))⟩) (.head _)) (by simp only [e, Wd.off]) rfl hn.symm
  case qFree s =>
    obtain ⟨hw1, hi, hn⟩ := h2
    have hld := hl (by omega) (by omega); unfold Lead at hld
    exact fin (in12h hw1 hi (y := ⟨1, 128 * hd k t.1 (3 * m + s) + 1, 4 + 3 * (3 * m + s) + 2 * pre k t.1 (3 * m + s) + 1, .wait (qE ((3 * m + s) % 3)) (odd ((3 * m + s) / 3))⟩) (by unfold head12 only; simp [hld])) (by simp only [e, Wd.off]) rfl hn.symm
  case kFull s =>
    rcases h2 with ⟨hw1, m', rfl, i, hi, ho, hn⟩ | ⟨hw1 | hw1, i, hi, ho, hn⟩
    · have e := div3 (m := m') hw
      exact fin (in15s hw1 (hl (by omega) (by omega)) hi ho (y := ⟨1, 128 * sj i (3 * m' + s), 5, .wait (kvF ((3 * m' + s) % 3)) (odd ((3 * m' + s) / 3 + 1))⟩) (.head _)) (by simp only [e, Wd.off]) rfl hn.symm
    · have hld := hl (by omega) (by omega); unfold Lead at hld
      exact fin (in12s hw1 hi ho (y := ⟨1, 128 * sj i (3 * m + s) + 2, 4 + 3 * (i + 1) + 2 * (3 * m + s) + 1, .wait (kvF ((3 * m + s) % 3)) (odd ((3 * m + s) / 3))⟩) (by unfold split12 only; simp [hld])) (by simp only [e, Wd.off]) rfl hn.symm
    · have hld := hl (by omega) (by omega); unfold Lead at hld
      exact fin (in13s hw1 hi ho (y := ⟨1, 128 * sj i (3 * m + s) + 2, 5 + 2 * (3 * m + s) + 1, .wait (kvF ((3 * m + s) % 3)) (odd ((3 * m + s) / 3))⟩) (by unfold split13 only; simp [hld])) (by simp only [e, Wd.off]) rfl hn.symm
  case kScale s =>
    obtain ⟨hw1, m', rfl, i, hi, ho, hn⟩ := h2
    have e := div3 (m := m') hw
    exact fin (in14s hw1 hi ho (y := ⟨1, 128 * sj i (3 * m' + s), 5 + 3 * (i + 1) + 5 * (3 * m' + s), .wait (sfkF ((3 * m' + s) % 3)) (odd ((3 * m' + s) / 3 + 1))⟩) (.head _)) (by simp only [e, Wd.off]) rfl hn.symm
  case kFree s =>
    obtain ⟨hw1 | hw1, i, hi, ho, hn⟩ := h2
    · have hld := hl (by omega) (by omega); unfold Lead at hld
      exact fin (in12s hw1 hi ho (y := ⟨1, 128 * sj i (3 * m + s) + 1, 4 + 3 * (i + 1) + 2 * (3 * m + s) + 1, .wait (kvE ((3 * m + s) % 3)) (odd ((3 * m + s) / 3))⟩) (by unfold split12 only; simp [hld])) (by simp only [e, Wd.off]) rfl hn.symm
    · have hld := hl (by omega) (by omega); unfold Lead at hld
      exact fin (in13s hw1 hi ho (y := ⟨1, 128 * sj i (3 * m + s) + 1, 5 + 2 * (3 * m + s) + 1, .wait (kvE ((3 * m + s) % 3)) (odd ((3 * m + s) / 3))⟩) (by unfold split13 only; simp [hld])) (by simp only [e, Wd.off]) rfl hn.symm
  case sFull g =>
    obtain ⟨hw1, rfl, m', rfl, i, hi, ho, hn⟩ := h2
    exact fin (in0s hw1 hi ho (y := ⟨1, 128 * sj i m', 4 + 16 * m', .wait (tF (wp t / 4)) (odd (m' + 1))⟩) (by unfold split0; simp)) rfl rfl hn.symm
  case sFree g =>
    obtain ⟨hw1, i, hi, ho, hn⟩ := h2
    refine fin (in15s hw1 (hl (by omega) (by omega)) hi ho (y := ⟨1, 128 * sj i m + 10 * g + 1, 5, .wait (tE g) (odd m)⟩) ?_) rfl rfl hn.symm
    obtain rfl | rfl | rfl : g = 0 ∨ g = 1 ∨ g = 2 := by omega
    all_goals unfold split15 third; simp
end

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j j' k' c' o m m' p p' : Nat} {x x' xq y0 : Entry} {r r' : Rec} {e e' a b i0 i1 : E} {up up' : Upd} {w w' : Wd} {y y' : Ev Loc}
include W

set_option quotPrecheck false in
local notation "Doo" => Do k d runs P ts H

/-! ## What a wait of the plan comes before -/

omit W in
theorem Hit.from_ (h : Hit k d runs P ts H t x o up a i0) : a = i0 ∨ H.Before i0 a := by
  cases h with
  | own => exact .inl rfl
  | sig hs ha hi he | com hs ha hi he => exact .inr (.single (.inl (.inr (.inl (by simp [issueOf, he])))))
omit W in
theorem Hit.do_ (h : Hit k d runs P ts H t x o up a i0) : ∃ i y, Doo t x i 0 y i0 := by
  obtain ⟨i, r, y, hs, hi⟩ := h.src; exact ⟨i, y, ⟨r, hs⟩, hi⟩

/-- **A wait earlier in the thread is over before the event.** `y0` says at which place the thread waits. -/
theorem waited (D : Doo t x i j y e) (hw : w.Ok) (hl : 12 ≤ wp t → wp t ≠ 14 → Lead t) (h : w.Wt m t y0) (hlt : x.ph = 1 → y0.n < x.n) (hx : 1 ≤ x.ph) :
    ∃ q iq xq v, (bars k d runs P ts H).wait w m q ∧ iq < i ∧ w.Wt m t xq ∧ xq.n = y0.n ∧ Doo t xq iq 1 (.acc ⟨mb t.1 w.off, .read (.strong .acquire .cta) (.wait (.parity (odd m))) v⟩) q ∧ H.Before q e := by
  obtain ⟨xq, hy, ha, hwt, hn⟩ := wait_entry hw hl h
  have hlt' : xq.at_ k t.1 < x.at_ k t.1 := by
    have hph := hwt.1
    rcases Nat.lt_or_ge 1 x.ph with h2 | h2
    · have hsp := (spanProg k t.1 (wp t) (ln t = Elected k t.1 (wp t)) (ln t)).2 xq hy
      have hkey : xq.n < past k t.1 := by
        have hp := hwt.2.2
        have hb : ∀ {n : Nat}, xq.n < 128 * (n + 1) → n + 1 ≤ 2 * its k t.1 + Pf.pre k t.1 (its k t.1) + 10 → xq.n < past k t.1 := fun h1 h2 => Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ h2)
        have h0 {i j : Nat} (ho : Of k t.1 i j) : 128 * sj i j = 128 * (2 * i + 1 + j) := rfl
        have h1 {i : Nat} (hi : i < its k t.1) : hd k t.1 i + 1 ≤ 2 * its k t.1 + Pf.pre k t.1 (its k t.1) + 10 := by have := pre_mono k (c := t.1) hi.le; unfold hd; omega
        have h3 {i j : Nat} (hi : i < its k t.1) (ho : Of k t.1 i j) : 2 * i + 1 + j + 1 ≤ 2 * its k t.1 + Pf.pre k t.1 (its k t.1) + 10 := by have := ho.lt hi; omega
        have hcb := hwt.2.1
        cases w <;> simp only [Wd.Ok, Wd.ix, Wd.blk] at hw hp hcb <;> subst hcb
        case qFull => obtain ⟨-, _, -, hi, h⟩ := hp; exact hb (by omega) (h1 hi)
        case qScale => obtain ⟨-, _, -, hi, h⟩ := hp; exact hb (by omega) (h1 hi)
        case qFree => obtain ⟨-, hi, h⟩ := hp; exact hb (by omega) (h1 hi)
        case kFull => rcases hp with ⟨-, _, -, _, hi, ho, h⟩ | ⟨-, _, hi, ho, h⟩ <;> exact hb (by have := h0 ho; omega) (h3 hi ho)
        case kScale => obtain ⟨-, _, -, _, hi, ho, h⟩ := hp; exact hb (by have := h0 ho; omega) (h3 hi ho)
        case kFree => obtain ⟨-, _, hi, ho, h⟩ := hp; exact hb (by have := h0 ho; omega) (h3 hi ho)
        case sFull => obtain ⟨-, -, _, -, _, hi, ho, h⟩ := hp; exact hb (by have := h0 ho; omega) (h3 hi ho)
        case sFree => obtain ⟨-, _, hi, ho, h⟩ := hp; exact hb (by have := h0 ho; omega) (h3 hi ho)
      unfold Entry.at_ Entry.key; rw [hph]
      have : 2 * past k t.1 ≤ x.ph * past k t.1 := Nat.mul_le_mul_right _ h2
      omega
    · have h1 : x.ph = 1 := by omega
      exact lt_at hph h1 (by rw [hn]; exact hlt h1)
  obtain ⟨⟨_, hs⟩, hev⟩ := D
  obtain ⟨iq, rq, hi, hsq⟩ := W.past_ hs hy hlt'
  have hd := hsq.is
  unfold Is at hd; rw [ha] at hd
  obtain ⟨v, hv⟩ : ∃ v, (rq.own[1]?).bind (·[0]?) = some (.acc ⟨mb t.1 w.off, .read (.strong .acquire .cta) (.wait (.parity (odd m))) v⟩) := by cases hd; exact ⟨_, rfl⟩
  obtain ⟨q, hq⟩ := W.there hsq hev (.inl hi) hv
  exact ⟨q, iq, xq, v, ⟨hw, t, xq, hwt, iq, rq, v, hsq, ha, hq⟩, hi, hwt, hn, ⟨⟨rq, hsq⟩, hq⟩, .single (.inl (.inl ⟨.inl (by simp [Exec.blocks, Exec.acc?, hq, Op.blocks]), W.po hq hev (.inl hi), .inl (by simp [Exec.acq, Exec.acc?, hq, Op.acq])⟩))⟩

/-- Event `a` comes after a wait for `m` phases of barrier `w`. -/
def After (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (H : Exec (ids (Thread k) Nat Nat Loc) E) (a : E) (w : Wd) (m : Nat) : Prop := ∃ q, (bars k d runs P ts H).wait w m q ∧ H.Before q a

theorem after_hit (h : Hit k d runs P ts H t x o up a i0) (hph : x.ph = 1) (hl : 12 ≤ wp t → Lead t) (hw : w.Ok) (y0 : Entry) (hwt : w.Wt m t y0) (hn : y0.n < x.n) : After k d runs P ts H a w m := by
  obtain ⟨i, y, D⟩ := h.do_
  obtain ⟨q, -, -, -, hq, -, -, -, -, hb⟩ := W.waited D hw (fun h _ => hl h) hwt (fun _ => hn) (by omega)
  exact ⟨q, hq, h.from_.elim (fun h => h ▸ hb) fun h => hb.trans h⟩

/-- A step of a chain: the wait hears a seat's arrival, which itself comes after a wait. -/
theorem after_step (E1 : (bars k d runs P ts H).Earlier H a) (h : After k d runs P ts H a w m) (j p : Nat) (hj : j < m) (hp : p < w.mode.slots) {w' : Wd} {m' : Nat}
    (next : ∀ (t : Thread k) (x : Entry) (a' i0 : E), w.Ok → w.At j p t x → Hit k d runs P ts H t x w.off (w.mode.upd p) a' i0 → (12 ≤ wp t → Lead t) → After k d runs P ts H a' w' m') : After k d runs P ts H a w' m' := by
  obtain ⟨q, hq, hb⟩ := h
  obtain ⟨a', ha', hb', -⟩ := E1 w m q hq hb j hj p hp
  obtain ⟨t, x, i0, hw, hat, hh, -, hl⟩ := W.arr_upd ha'
  obtain ⟨q', hq', hb''⟩ := next t x a' i0 hw hat hh hl
  exact ⟨q', hq', (hb''.trans hb').trans hb⟩

section
variable {c s : Nat} (E1 : (bars k d runs P ts H).Earlier H a)
include E1

theorem c_qFree_qFull (h : After k d runs P ts H a (.qFree c s) (m + 1)) : After k d runs P ts H a (.qFull c s) (m + 1) :=
  W.after_step E1 h m 1 (by omega) (by change 1 < 385; decide) fun t x a' i0 hw hat hh hl => by
    obtain ⟨hph, hc, hi, h | h⟩ := hat
    · omega
    · have := hd_tl (k := k) (c := c) (i := 3 * m + s)
      exact W.after_hit hh hph hl (w := .qFull c s) hw ⟨1, 128 * hd k c (3 * m + s), 0, .ptr⟩ ⟨rfl, hc, .inl h.1, m, rfl, hi, rfl⟩ (by dsimp only; omega)
theorem c_qFull_qScale (h : After k d runs P ts H a (.qFull c s) (m + 1)) : After k d runs P ts H a (.qScale c s) (m + 1) :=
  W.after_step E1 h m 1 (by omega) (by change 1 < 4; decide) fun t x a' i0 hw hat hh hl => by
    obtain ⟨hph, hc, hi, h | h | ⟨j, hj, h⟩⟩ := hat
    · omega
    · exact W.after_hit hh hph hl (w := .qScale c s) hw ⟨1, 128 * hd k c (3 * m + s), 0, .ptr⟩ ⟨rfl, hc, h.1, m, rfl, hi, rfl⟩ (by dsimp only; omega)
    · omega
theorem c_qFull_qFree (h : After k d runs P ts H a (.qFull c s) (m + 1)) : After k d runs P ts H a (.qFree c s) m :=
  W.after_step E1 h m 0 (by omega) (by change 0 < 4; decide) fun t x a' i0 hw hat hh hl => by
    obtain ⟨hph, hc, hi, h | h | ⟨j, hj, h⟩⟩ := hat
    · exact W.after_hit hh hph hl (w := .qFree c s) hw ⟨1, 128 * hd k c (3 * m + s) + 1, 0, .ptr⟩ ⟨rfl, hc, h.1, hi, rfl⟩ (by dsimp only; omega)
    · omega
    · omega
theorem c_qScale_qFree (h : After k d runs P ts H a (.qScale c s) (m + 1)) : After k d runs P ts H a (.qFree c s) m :=
  W.after_step E1 h m 0 (by omega) (by change 0 < 2; decide) fun t x a' i0 hw hat hh hl => by
    obtain ⟨hph, hc, hi, h1, h⟩ := hat
    exact W.after_hit hh hph hl (w := .qFree c s) hw ⟨1, 128 * hd k c (3 * m + s) + 1, 0, .ptr⟩ ⟨rfl, hc, h1, hi, rfl⟩ (by dsimp only; omega)
theorem c_kScale_kFull (h : After k d runs P ts H a (.kScale c s) (m + 1)) : After k d runs P ts H a (.kFull c s) m :=
  W.after_step E1 h m 0 (by omega) (by change 0 < 4; decide) fun t x a' i0 hw hat hh hl => by
    obtain ⟨hph, hc, i, hi, ho, h1, h⟩ := hat
    have : x.n = 128 * sj i (3 * m + s) + 7 := by rcases h with h | ⟨_, _, h⟩ <;> omega
    exact W.after_hit hh hph hl (w := .kFull c s) hw ⟨1, 128 * sj i (3 * m + s) + 2, 0, .ptr⟩ ⟨rfl, hc, .inr ⟨.inl h1, i, hi, ho, rfl⟩⟩ (by dsimp only; omega)
theorem c_kFull_kScale (h : After k d runs P ts H a (.kFull c s) (m + 1)) : After k d runs P ts H a (.kScale c s) (m + 1) :=
  W.after_step E1 h m 1 (by omega) (by change 1 < 5; decide) fun t x a' i0 hw hat hh hl => by
    obtain ⟨hph, hc, i, hi, ho, h | h | ⟨j, hj, h⟩⟩ := hat
    · omega
    · exact W.after_hit hh hph hl (w := .kScale c s) hw ⟨1, 128 * sj i (3 * m + s), 0, .ptr⟩ ⟨rfl, hc, h.1, m, rfl, i, hi, ho, rfl⟩ (by dsimp only; omega)
    · omega
theorem c_kFull_kFree (h : After k d runs P ts H a (.kFull c s) (m + 1)) : After k d runs P ts H a (.kFree c s) m :=
  W.after_step E1 h m 0 (by omega) (by change 0 < 5; decide) fun t x a' i0 hw hat hh hl => by
    obtain ⟨hph, hc, i, hi, ho, h | h | ⟨j, hj, h⟩⟩ := hat
    · exact W.after_hit hh hph hl (w := .kFree c s) hw ⟨1, 128 * sj i (3 * m + s) + 1, 0, .ptr⟩ ⟨rfl, hc, .inr h.1, i, hi, ho, rfl⟩ (by dsimp only; omega)
    · omega
    · omega
theorem c_sFree_sFull (hs : s < 3) (h : After k d runs P ts H a (.sFree c s) (m + 1)) : After k d runs P ts H a (.sFull c s) (m + 1) :=
  W.after_step E1 h m 0 (by omega) (by change 0 < 128; decide) fun t x a' i0 hw hat hh hl => by
    obtain ⟨hph, hc, i, hi, ho, h1, h2, h3, -⟩ := hat
    exact W.after_hit hh hph hl (w := .sFull c s) hs ⟨1, 128 * sj i m, 0, .ptr⟩ ⟨rfl, hc, h1, h2, m, rfl, i, hi, ho, rfl⟩ (by dsimp only; omega)
theorem c_sFull_sFree (hs : s < 3) (h : After k d runs P ts H a (.sFull c s) (m + 1)) : After k d runs P ts H a (.sFree c s) m :=
  W.after_step E1 h m 0 (by omega) Nat.one_pos fun t x a' i0 hw hat hh hl => by
    obtain ⟨hph, hc, i, hi, ho, h1, h2, -⟩ := hat
    exact W.after_hit hh hph hl (w := .sFree c s) hs ⟨1, 128 * sj i m + 10 * s + 1, 0, .ptr⟩ ⟨rfl, hc, h1, i, hi, ho, rfl⟩ (by dsimp only; omega)
end

/-- **A phase's arrivals come after a wait for the phase before.** -/
theorem reuse (h : (bars k d runs P ts H).arr w (m + 1) p a) (E1 : (bars k d runs P ts H).Earlier H a) : After k d runs P ts H a w (m + 1) := by
  obtain ⟨t, x, i0, hw, hat, hh, -, hl⟩ := W.arr_upd h
  cases w with
  | qFull c s =>
    obtain ⟨hph, hc, hi, h⟩ := hat
    have w12 (h1 : wp t = 12) (h2 : 128 * hd k c (3 * (m + 1) + s) + 1 < x.n) := W.c_qFree_qFull E1 (W.after_hit hh hph hl (w := .qFree c s) (m := m + 1) hw ⟨1, 128 * hd k c (3 * (m + 1) + s) + 1, 0, .ptr⟩ ⟨rfl, hc, h1, hi, rfl⟩ h2)
    rcases h with h | h | ⟨j, hj, h⟩
    · exact w12 h.1 (by omega)
    · exact W.c_qFree_qFull E1 (W.c_qScale_qFree E1 (W.after_hit hh hph hl (w := .qScale c s) (m := m + 1 + 1) hw ⟨1, 128 * hd k c (3 * (m + 1) + s), 0, .ptr⟩ ⟨rfl, hc, h.1, m + 1, rfl, hi, rfl⟩ (by dsimp only; omega)))
    · exact w12 h.1 (by omega)
  | qScale c s =>
    obtain ⟨hph, hc, hi, h1, h⟩ := hat
    exact W.c_qFull_qScale E1 (W.c_qFree_qFull E1 (W.after_hit hh hph hl (w := .qFree c s) (m := m + 1) hw ⟨1, 128 * hd k c (3 * (m + 1) + s) + 1, 0, .ptr⟩ ⟨rfl, hc, h1, hi, rfl⟩ (by dsimp only; omega)))
  | qFree c s =>
    obtain ⟨hph, hc, hi, h⟩ := hat
    have := hd_tl (k := k) (c := c) (i := 3 * (m + 1) + s)
    exact W.c_qFull_qFree E1 (W.after_hit hh hph hl (w := .qFull c s) (m := m + 1 + 1) hw ⟨1, 128 * hd k c (3 * (m + 1) + s), 0, .ptr⟩ ⟨rfl, hc, by omega, m + 1, rfl, hi, rfl⟩ (by dsimp only; omega))
  | kFull c s =>
    obtain ⟨hph, hc, i, hi, ho, h⟩ := hat
    have w13 (h1 : wp t = 13) (h2 : 128 * sj i (3 * (m + 1) + s) + 2 < x.n) := W.after_hit hh hph hl (w := .kFull c s) (m := m + 1) hw ⟨1, 128 * sj i (3 * (m + 1) + s) + 2, 0, .ptr⟩ ⟨rfl, hc, .inr ⟨.inr h1, i, hi, ho, rfl⟩⟩ h2
    rcases h with h | h | ⟨j, hj, h⟩
    · exact w13 h.1 (by omega)
    · exact W.c_kScale_kFull E1 (W.after_hit hh hph hl (w := .kScale c s) (m := m + 1 + 1) hw ⟨1, 128 * sj i (3 * (m + 1) + s), 0, .ptr⟩ ⟨rfl, hc, h.1, m + 1, rfl, i, hi, ho, rfl⟩ (by dsimp only; omega))
    · exact w13 h.1 (by omega)
  | kScale c s =>
    obtain ⟨hph, hc, i, hi, ho, h1, h⟩ := hat
    have : 128 * sj i (3 * (m + 1) + s) + 2 < x.n := by rcases h with h | ⟨_, _, h⟩ <;> omega
    exact W.c_kFull_kScale E1 (W.after_hit hh hph hl (w := .kFull c s) (m := m + 1) hw ⟨1, 128 * sj i (3 * (m + 1) + s) + 2, 0, .ptr⟩ ⟨rfl, hc, .inr ⟨.inl h1, i, hi, ho, rfl⟩⟩ this)
  | kFree c s =>
    obtain ⟨hph, hc, i, hi, ho, h1, h2, -⟩ := hat
    exact W.c_kFull_kFree E1 (W.after_hit hh hph hl (w := .kFull c s) (m := m + 1 + 1) hw ⟨1, 128 * sj i (3 * (m + 1) + s), 0, .ptr⟩ ⟨rfl, hc, .inl ⟨h1, m + 1, rfl, i, hi, ho, rfl⟩⟩ (by dsimp only; omega))
  | sFull c g =>
    obtain ⟨hph, hc, i, hi, ho, h1, h2, -⟩ := hat
    exact W.c_sFree_sFull E1 hw (W.after_hit hh hph hl (w := .sFree c g) (m := m + 1) hw ⟨1, 128 * sj i (m + 1) + 10 * g + 1, 0, .ptr⟩ ⟨rfl, hc, h1, i, hi, ho, rfl⟩ (by dsimp only; omega))
  | sFree c g =>
    obtain ⟨hph, hc, i, hi, ho, h1, h2, h3, -⟩ := hat
    exact W.c_sFull_sFree E1 hw (W.after_hit hh hph hl (w := .sFull c g) (m := m + 1 + 1) hw ⟨1, 128 * sj i (m + 1), 0, .ptr⟩ ⟨rfl, hc, h1, h2, m + 1, rfl, i, hi, ho, rfl⟩ (by dsimp only; omega))

/-- A split before one of the block's is one of the block's, in the same task or an earlier one. -/
theorem of_before {c i j j' : Nat} (hi : i < its k c) (ho : Of k c i j) (h : j' < j) : ∃ i' < its k c, Of k c i' j' ∧ sj i' j' < sj i j := by
  obtain ⟨i', hi', ho'⟩ := Of.exists k (c := c) (n := its k c) (Nat.lt_trans h (ho.lt hi))
  exact ⟨i', hi', ho', sj_lt ho' ho h⟩

theorem floor {q : E} (h : (bars k d runs P ts H).wait w (m + 2) q) : ∃ q', (bars k d runs P ts H).wait w (m + 1) q' ∧ H.po q' q := by
  obtain ⟨hw, t, x, hwt, i, r, v, hs, ha, hq⟩ := h
  obtain ⟨-, -, -, -, -, -, hl⟩ := W.stay_seat hs ha
  have key (y0 : Entry) (hy : w.Wt (m + 1) t y0) (hn : y0.n < x.n) : ∃ q', (bars k d runs P ts H).wait w (m + 1) q' ∧ H.po q' q := by
    obtain ⟨q', iq, xq, v', hq', hi, -, -, D, -⟩ := W.waited ⟨⟨r, hs⟩, hq⟩ hw hl hy (fun _ => hn) (by rw [hwt.1])
    exact ⟨q', hq', W.po D.ev hq (.inl hi)⟩
  obtain ⟨hph, hc, h⟩ := hwt
  have hh {c i i' : Nat} (h : i < i') : hd k c i < hd k c i' := by have := hd_lt (k := k) (c := c) h; have := hd_tl (k := k) (c := c) (i := i); omega
  cases w <;> simp only [Wd.blk, Wd.Ok, Wd.ix] at hc hw h
  case qFull c s =>
    obtain ⟨h1, m', h2, hi, hn⟩ := h
    have := hh (c := c) (show 3 * m + s < 3 * m' + s by omega)
    exact key ⟨1, 128 * hd k c (3 * m + s), 0, .ptr⟩ ⟨rfl, hc, h1, m, rfl, by omega, rfl⟩ (by dsimp only; omega)
  case qScale c s =>
    obtain ⟨h1, m', h2, hi, hn⟩ := h
    have := hh (c := c) (show 3 * m + s < 3 * m' + s by omega)
    exact key ⟨1, 128 * hd k c (3 * m + s), 0, .ptr⟩ ⟨rfl, hc, h1, m, rfl, by omega, rfl⟩ (by dsimp only; omega)
  case qFree c s =>
    obtain ⟨h1, hi, hn⟩ := h
    have := hh (c := c) (show 3 * (m + 1) + s < 3 * (m + 2) + s by omega)
    exact key ⟨1, 128 * hd k c (3 * (m + 1) + s) + 1, 0, .ptr⟩ ⟨rfl, hc, h1, by omega, rfl⟩ (by dsimp only; omega)
  case kFull c s =>
    rcases h with ⟨h1, m', h2, i1, hi, ho, hn⟩ | ⟨h1, i1, hi, ho, hn⟩
    · obtain ⟨i2, hi2, ho2, hlt⟩ := W.of_before hi ho (show 3 * m + s < 3 * m' + s by omega)
      exact key ⟨1, 128 * sj i2 (3 * m + s), 0, .ptr⟩ ⟨rfl, hc, .inl ⟨h1, m, rfl, i2, hi2, ho2, rfl⟩⟩ (by dsimp only; omega)
    · obtain ⟨i2, hi2, ho2, hlt⟩ := W.of_before hi ho (show 3 * (m + 1) + s < 3 * (m + 2) + s by omega)
      exact key ⟨1, 128 * sj i2 (3 * (m + 1) + s) + 2, 0, .ptr⟩ ⟨rfl, hc, .inr ⟨h1, i2, hi2, ho2, rfl⟩⟩ (by dsimp only; omega)
  case kScale c s =>
    obtain ⟨h1, m', h2, i1, hi, ho, hn⟩ := h
    obtain ⟨i2, hi2, ho2, hlt⟩ := W.of_before hi ho (show 3 * m + s < 3 * m' + s by omega)
    exact key ⟨1, 128 * sj i2 (3 * m + s), 0, .ptr⟩ ⟨rfl, hc, h1, m, rfl, i2, hi2, ho2, rfl⟩ (by dsimp only; omega)
  case kFree c s =>
    obtain ⟨h1, i1, hi, ho, hn⟩ := h
    obtain ⟨i2, hi2, ho2, hlt⟩ := W.of_before hi ho (show 3 * (m + 1) + s < 3 * (m + 2) + s by omega)
    exact key ⟨1, 128 * sj i2 (3 * (m + 1) + s) + 1, 0, .ptr⟩ ⟨rfl, hc, h1, i2, hi2, ho2, rfl⟩ (by dsimp only; omega)
  case sFull c g =>
    obtain ⟨h1, h2, m', h3, i1, hi, ho, hn⟩ := h
    obtain ⟨i2, hi2, ho2, hlt⟩ := W.of_before hi ho (show m < m' by omega)
    exact key ⟨1, 128 * sj i2 m, 0, .ptr⟩ ⟨rfl, hc, h1, h2, m, rfl, i2, hi2, ho2, rfl⟩ (by dsimp only; omega)
  case sFree c g =>
    obtain ⟨h1, i1, hi, ho, hn⟩ := h
    obtain ⟨i2, hi2, ho2, hlt⟩ := W.of_before hi ho (show m + 1 < m + 2 by omega)
    exact key ⟨1, 128 * sj i2 (m + 1) + 10 * g + 1, 0, .ptr⟩ ⟨rfl, hc, h1, i2, hi2, ho2, rfl⟩ (by dsimp only; omega)

/-- **The barriers' plan keeps the ring's rules.** -/
theorem rules : (bars k d runs P ts H).Rules H where
  finite := W.he.finite_noninitial
  valid := Wd.valid
  word w h := by
    obtain ⟨e, ⟨m, p, h⟩ | ⟨m, h⟩⟩ := h
    · obtain ⟨t, x, i0, hw, hat, hh, -⟩ := W.arr_upd h
      obtain ⟨i, y, D⟩ := hh.do_
      exact (W.word_ hw D hat.1 hat.2.1).imp fun _ h => h.1
    · obtain ⟨hw, t, x, hwt, i, r, v, hs, ha, hq⟩ := h
      exact (W.word_ hw ⟨⟨r, hs⟩, hq⟩ hwt.1 hwt.2.1).imp fun _ h => h.1
  bounds h := let ⟨_, _, _, _, _, _, hp, _⟩ := W.arr_upd h; hp
  unique h h' := by
    obtain ⟨t, x, i0, hw, hat, hh, -, hl⟩ := W.arr_upd h
    obtain ⟨t', x', i0', -, hat', hh', -, hl'⟩ := W.arr_upd h'
    obtain ⟨rfl, h1, h2⟩ := at_unique hw hat hat' hl hl'
    obtain ⟨i, r, y, hs, -⟩ := hh.src
    obtain ⟨i', r', y', hs', -⟩ := hh'.src
    obtain ⟨-, rfl, -⟩ := W.once hs hs' (by unfold Entry.key; rw [h1, h2])
    exact (Hit.unique W hh hh').1
  seat h h' := by
    obtain ⟨t, x, i0, hw, hat, hh, -⟩ := W.arr_upd h
    obtain ⟨t', x', i0', -, hat', hh', -⟩ := W.arr_upd h'
    obtain ⟨rfl, rfl⟩ := Hit.one W hh hh'
    exact Wd.At.inj hw hat hat'
  update h := by
    obtain ⟨t, x, i0, hw, hat, hh, -⟩ := W.arr_upd h
    obtain ⟨p, s, b, v, h1, h2, -⟩ := hh.acc
    exact ⟨p, s, b, v, h1, h2⟩
  test h := by
    obtain ⟨hw, t, x, hwt, i, r, v, hs, ha, hq⟩ := h
    exact .inl ⟨Wd.named _, _, _, _, _, _, _, hq⟩
  reuse h E1 := W.reuse h E1
  floor h _ := W.floor h
end Play
end Lachesis.SparseScores.Pf
