import Kernels.SparseScores.Hits

/-! # The barriers' plan

Each barrier's phases, and who arrives in which. Task `3 m + s` of a block fills phase `m` of the barriers of the queries' stage `s`, split `3 m + s` those of the keys' stage `s`; split `m` fills phase `m` of the barriers of each third of the sums.
-/

namespace Lachesis.SparseScores.Pf
open Front Exec Exec.Ring Flow

/-- Closes the places where an action does not stand. -/
macro "elsewhere" ha:ident : tactic => `(tactic| first
  | (rename_i h; unfold H0 at h; rw [$ha:ident] at h; exact h.2.elim) | (rename_i h; unfold S0 at h; rw [$ha:ident] at h; exact h.2.elim)
  | (rename_i h; unfold T0 at h; rw [$ha:ident] at h; exact h.2.elim) | (rename_i h; unfold H12 at h; rw [$ha:ident] at h; exact h.2.elim)
  | (rename_i h; unfold S12 at h; rw [$ha:ident] at h; exact h.2.elim) | (rename_i h; unfold S13 at h; rw [$ha:ident] at h; exact h.2.elim)
  | (rename_i h; unfold H14 at h; rw [$ha:ident] at h; exact h.2.elim) | (rename_i h; unfold S14 at h; rw [$ha:ident] at h; exact h.2.elim)
  | (rename_i h; unfold H15 at h; rw [$ha:ident] at h; exact h.2.elim) | (rename_i h; unfold S15 at h; rw [$ha:ident] at h; exact h.2.elim)
  | (rename_i h; unfold T15 at h; rw [$ha:ident] at h; exact h.2.elim) | (rename_i h; unfold BS at h; rw [$ha:ident] at h; exact h.2.elim)
  | (rename_i h; unfold BF at h; rw [$ha:ident] at h; exact h.2.elim))

/-! ## The steps' numbers -/

section
variable {k : KLaunch} {c i i' j j' : Nat}
theorem hd_lt (h : i < i') : tl k c i < hd k c i' := by have := pre_mono k (c := c) (show i + 1 ≤ i' from h); unfold tl hd; omega
theorem hd_tl : hd k c i < tl k c i := by have := pre_succ k c i; unfold tl hd; omega
theorem hd_inj (h : hd k c i = hd k c i') : i = i' := by
  rcases Nat.lt_trichotomy i i' with hl | hl | hl
  · have := hd_lt (k := k) (c := c) hl; have := hd_tl (k := k) (c := c) (i := i); omega
  · exact hl
  · have := hd_lt (k := k) (c := c) hl; have := hd_tl (k := k) (c := c) (i := i'); omega
theorem tl_inj (h : tl k c i = tl k c i') : i = i' := by
  rcases Nat.lt_trichotomy i i' with hl | hl | hl
  · have := hd_lt (k := k) (c := c) hl; have := hd_tl (k := k) (c := c) (i := i'); omega
  · exact hl
  · have := hd_lt (k := k) (c := c) hl; have := hd_tl (k := k) (c := c) (i := i); omega
theorem hd_sj (h : Of k c i j) : hd k c i < 2 * i + 1 + j ∧ 2 * i + 1 + j < tl k c i := by unfold Of at h; unfold hd tl; omega
theorem sj_lt (h : Of k c i j) (h' : Of k c i' j') (hj : j < j') : sj i j < sj i' j' := by have := h.mono h' hj.le; simp only [sj]; omega
theorem sj_inj (h : Of k c i j) (h' : Of k c i' j') (e : sj i j = sj i' j') : i = i' ∧ j = j' := by
  rcases Nat.lt_trichotomy j j' with hl | hl | hl
  · have := sj_lt h h' hl; omega
  · subst hl; exact ⟨h.unique h', rfl⟩
  · have := sj_lt h' h hl; omega
end

/-- The barriers that threads use. -/
inductive Wd | qFull (c s : Nat) | qScale (c s : Nat) | qFree (c s : Nat) | kFull (c s : Nat) | kScale (c s : Nat) | kFree (c s : Nat) | sFull (c g : Nat) | sFree (c g : Nat)
  deriving DecidableEq

/-- Thread `t` is the lane of its warp that does what one lane does. -/
def Lead {k : KLaunch} (t : Thread k) : Prop := ln t = Elected k t.1 (wp t)

namespace Wd
def blk : Wd → Nat | qFull c _ | qScale c _ | qFree c _ | kFull c _ | kScale c _ | kFree c _ | sFull c _ | sFree c _ => c
def ix : Wd → Nat | qFull _ s | qScale _ s | qFree _ s | kFull _ s | kScale _ s | kFree _ s | sFull _ s | sFree _ s => s
def off : Wd → Nat | qFull _ s => qF s | qScale _ s => sfqF s | qFree _ s => qE s | kFull _ s => kvF s | kScale _ s => sfkF s | kFree _ s => kvE s | sFull _ s => tF s | sFree _ s => tE s
def Ok (w : Wd) : Prop := w.ix < 3
def mode : Wd → Mode
  | qFull _ _ => .ring 2 [16384, 256]
  | qScale _ _ => .ring 1 [512]
  | qFree _ _ => .ring 385 [] 31
  | kFull _ _ => .ring 2 [16384, 16384, 16384]
  | kScale _ _ => .ring 1 [512, 512, 512]
  | kFree _ _ | sFull _ _ => .ring 1 []
  | sFree _ _ => .ring 128 []

theorem ext {w w' : Wd} (h : w.Ok) (h' : w'.Ok) (hb : w.blk = w'.blk) (ho : w.off = w'.off) : w = w' := by
  cases w <;> cases w' <;> simp only [Ok, ix, blk, off, qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] at h h' hb ho <;> first | (exfalso; omega) | (subst hb; congr 1; omega)
theorem bar {w : Wd} (h : w.Ok) : Bar w.off := by
  cases w <;> simp only [Ok, ix, off, Bar, qF, sfqF, qE, kvF, sfkF, kvE, tF, tE] at h ⊢ <;> omega
theorem named (w : Wd) : w.mode.named = false := by cases w <;> rfl
theorem valid (w : Wd) : w.mode.Valid := by cases w <;> exact ⟨by decide, by decide, by decide⟩

/-- The seat `p` of phase `m`: thread `t` at entry `x`. -/
def At {k : KLaunch} (w : Wd) (m p : Nat) (t : Thread k) (x : Entry) : Prop := x.ph = 1 ∧ t.1.val = w.blk ∧ match w with
  | qFull c s => 3 * m + s < its k c ∧ ((wp t = 12 ∧ x.n = 128 * hd k c (3 * m + s) + 8 ∧ p = 0) ∨ (wp t = 14 ∧ x.n = 128 * hd k c (3 * m + s) + 22 ∧ p = 1) ∨ ∃ j < 2, wp t = 12 ∧ x.n = 128 * hd k c (3 * m + s) + 6 + j ∧ p = 2 + j)
  | qScale c s => 3 * m + s < its k c ∧ wp t = 12 ∧ ((x.n = 128 * hd k c (3 * m + s) + 5 ∧ p = 0) ∨ (x.n = 128 * hd k c (3 * m + s) + 4 ∧ p = 1))
  | qFree c s => 3 * m + s < its k c ∧ ((wp t = 15 ∧ x.n = 128 * tl k c (3 * m + s) ∧ p = 0) ∨ (wp t < 12 ∧ x.n = 128 * tl k c (3 * m + s) + 1 ∧ p = 1 + t.2.val))
  | kFull c s => ∃ i < its k c, Of k c i (3 * m + s) ∧ ((wp t = 13 ∧ x.n = 128 * sj i (3 * m + s) + 7 ∧ p = 0) ∨ (wp t = 14 ∧ x.n = 128 * sj i (3 * m + s) + 22 ∧ p = 1) ∨ ∃ j < 3, wp t = 13 ∧ x.n = 128 * sj i (3 * m + s) + 4 + j ∧ p = 2 + j)
  | kScale c s => ∃ i < its k c, Of k c i (3 * m + s) ∧ wp t = 12 ∧ ((x.n = 128 * sj i (3 * m + s) + 7 ∧ p = 0) ∨ ∃ j < 3, x.n = 128 * sj i (3 * m + s) + 4 + j ∧ p = 1 + j)
  | kFree c s => ∃ i < its k c, Of k c i (3 * m + s) ∧ wp t = 15 ∧ x.n = 128 * sj i (3 * m + s) + 31 ∧ p = 0
  | sFull c g => ∃ i < its k c, Of k c i m ∧ wp t = 15 ∧ x.n = 128 * sj i m + 10 * g + 10 ∧ p = 0
  | sFree c g => ∃ i < its k c, Of k c i m ∧ wp t < 12 ∧ wp t / 4 = g ∧ x.n = 128 * sj i m + 21 ∧ p = t.2.val - 128 * g

/-- A wait of thread `t` at entry `x` for `m` phases. -/
def Wt {k : KLaunch} (w : Wd) (m : Nat) (t : Thread k) (x : Entry) : Prop := x.ph = 1 ∧ t.1.val = w.blk ∧ match w with
  | qFull c s => (wp t < 12 ∨ wp t = 15) ∧ ∃ m', m = m' + 1 ∧ 3 * m' + s < its k c ∧ x.n = 128 * hd k c (3 * m' + s)
  | qScale c s => wp t = 14 ∧ ∃ m', m = m' + 1 ∧ 3 * m' + s < its k c ∧ x.n = 128 * hd k c (3 * m' + s)
  | qFree c s => wp t = 12 ∧ 3 * m + s < its k c ∧ x.n = 128 * hd k c (3 * m + s) + 1
  | kFull c s => (wp t = 15 ∧ ∃ m', m = m' + 1 ∧ ∃ i < its k c, Of k c i (3 * m' + s) ∧ x.n = 128 * sj i (3 * m' + s)) ∨ ((wp t = 12 ∨ wp t = 13) ∧ ∃ i < its k c, Of k c i (3 * m + s) ∧ x.n = 128 * sj i (3 * m + s) + 2)
  | kScale c s => wp t = 14 ∧ ∃ m', m = m' + 1 ∧ ∃ i < its k c, Of k c i (3 * m' + s) ∧ x.n = 128 * sj i (3 * m' + s)
  | kFree c s => (wp t = 12 ∨ wp t = 13) ∧ ∃ i < its k c, Of k c i (3 * m + s) ∧ x.n = 128 * sj i (3 * m + s) + 1
  | sFull c g => wp t < 12 ∧ wp t / 4 = g ∧ ∃ m', m = m' + 1 ∧ ∃ i < its k c, Of k c i m' ∧ x.n = 128 * sj i m'
  | sFree c g => wp t = 15 ∧ ∃ i < its k c, Of k c i m ∧ x.n = 128 * sj i m + 10 * g + 1
end Wd

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j k' c' o : Nat} {x x' : Entry} {r r' : Rec} {e e' i0 i1 : E} {up up' : Upd}
include W

omit W in
theorem three (i : Nat) : 3 * (i / 3) + i % 3 = i := Nat.div_add_mod i 3

/-- **What reaches a barrier has its seat there.** -/
theorem seat (h : Hit k d runs P ts H t x o up e i0) : ∃ (w : Wd) (m p : Nat), w.Ok ∧ w.At m p t x ∧ o = w.off ∧ up = w.mode.upd p ∧ p < w.mode.slots ∧ (12 ≤ wp t → Lead t) := by
  have h3 (i : Nat) : i % 3 < 3 := Nat.mod_lt _ (by decide)
  have h9 : wp t = t.2.val / 32 := rfl
  cases h with
  | @own i r e n tx v hs ha he =>
    cases W.st hs <;> try elsewhere ha
    case s0 hw i j hi hj h =>
      unfold S0 at h; rw [ha] at h; obtain ⟨hph, hn, rfl, rfl, rfl⟩ := h
      refine ⟨.sFree t.1 (wp t / 4), j, t.2.val - 128 * (wp t / 4), by change wp t / 4 < 3; omega, ⟨hph, rfl, i, hi, hj, hw, rfl, hn, rfl⟩, rfl, ?_, by change _ < 128; omega, fun h => by omega⟩
      simp only [Wd.mode, Mode.upd]; split
      · rfl
      · rw [ite_eq_left (by omega)]; rfl
    case t0 hw i hi h =>
      unfold T0 at h; rw [ha] at h; obtain ⟨hph, hn, rfl, rfl, rfl⟩ := h
      refine ⟨.qFree t.1 (i % 3), i / 3, 1 + t.2.val, h3 i, ⟨hph, rfl, by (try dsimp only); rw [three]; exact ⟨hi, .inr ⟨hw, hn, rfl⟩⟩⟩, rfl, ?_, by change _ < 385; omega, fun h => by omega⟩
      simp only [Wd.mode, Mode.upd]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
    case h12 hw i hi h =>
      unfold H12 at h; rw [ha] at h; obtain ⟨hph, hel, rfl, ⟨hn, rfl, rfl⟩ | ⟨hn, rfl, rfl⟩⟩ := h
      · exact ⟨.qScale t.1 (i % 3), i / 3, 0, h3 i, ⟨hph, rfl, by (try dsimp only); rw [three]; exact ⟨hi, hw, .inl ⟨hn, rfl⟩⟩⟩, rfl, rfl, by simp [Wd.mode, Mode.slots], fun _ => hel⟩
      · exact ⟨.qFull t.1 (i % 3), i / 3, 0, h3 i, ⟨hph, rfl, by (try dsimp only); rw [three]; exact ⟨hi, .inl ⟨hw, hn, rfl⟩⟩⟩, rfl, rfl, by simp [Wd.mode, Mode.slots], fun _ => hel⟩
    case s12 hw i j hi hj h =>
      unfold S12 at h; rw [ha] at h; obtain ⟨hph, hel, rfl, hn, rfl, rfl⟩ := h
      exact ⟨.kScale t.1 (j % 3), j / 3, 0, h3 j, ⟨hph, rfl, i, hi, by (try dsimp only); rw [three]; exact ⟨hj, hw, .inl ⟨hn, rfl⟩⟩⟩, rfl, rfl, by simp [Wd.mode, Mode.slots], fun _ => hel⟩
    case s13 hw i j hi hj h =>
      unfold S13 at h; rw [ha] at h; obtain ⟨hph, hel, rfl, hn, rfl, rfl⟩ := h
      exact ⟨.kFull t.1 (j % 3), j / 3, 0, h3 j, ⟨hph, rfl, i, hi, by (try dsimp only); rw [three]; exact ⟨hj, .inl ⟨hw, hn, rfl⟩⟩⟩, rfl, rfl, by simp [Wd.mode, Mode.slots], fun _ => hel⟩
    case h14 hw i hi h =>
      unfold H14 at h; rw [ha] at h; obtain ⟨hph, hel, rfl, hn, rfl, rfl⟩ := h
      exact ⟨.qFull t.1 (i % 3), i / 3, 1, h3 i, ⟨hph, rfl, by (try dsimp only); rw [three]; exact ⟨hi, .inr (.inl ⟨hw, hn, rfl⟩)⟩⟩, rfl, rfl, by simp [Wd.mode, Mode.slots], fun _ => hel⟩
    case s14 hw i j hi hj h =>
      unfold S14 at h; rw [ha] at h; obtain ⟨hph, hel, rfl, hn, rfl, rfl⟩ := h
      exact ⟨.kFull t.1 (j % 3), j / 3, 1, h3 j, ⟨hph, rfl, i, hi, by (try dsimp only); rw [three]; exact ⟨hj, .inr (.inl ⟨hw, hn, rfl⟩)⟩⟩, rfl, rfl, by simp [Wd.mode, Mode.slots], fun _ => hel⟩
    case t15 hw hel i hi h =>
      unfold T15 at h; rw [ha] at h; obtain ⟨hph, hn, rfl, rfl, rfl⟩ := h
      exact ⟨.qFree t.1 (i % 3), i / 3, 0, h3 i, ⟨hph, rfl, by (try dsimp only); rw [three]; exact ⟨hi, .inl ⟨hw, hn, rfl⟩⟩⟩, rfl, rfl, by simp [Wd.mode, Mode.slots], fun _ => hel⟩
  | @sig i r e i0 n o0 v hs ha hi he =>
    cases W.st hs <;> try elsewhere ha
    case h12 hw i hi h =>
      unfold H12 at h; rw [ha] at h; obtain ⟨hph, hel, ⟨hn, rfl, -, rfl⟩ | ⟨hn, rfl, -, rfl⟩ | ⟨hn, rfl, -, rfl⟩⟩ := h
      · exact ⟨.qScale t.1 (i % 3), i / 3, 1, h3 i, ⟨hph, rfl, by (try dsimp only); rw [three]; exact ⟨hi, hw, .inr ⟨hn, rfl⟩⟩⟩, rfl, rfl, by simp [Wd.mode, Mode.slots], fun _ => hel⟩
      · exact ⟨.qFull t.1 (i % 3), i / 3, 2, h3 i, ⟨hph, rfl, by (try dsimp only); rw [three]; exact ⟨hi, .inr (.inr ⟨0, by decide, hw, hn, rfl⟩)⟩⟩, rfl, rfl, by simp [Wd.mode, Mode.slots], fun _ => hel⟩
      · exact ⟨.qFull t.1 (i % 3), i / 3, 3, h3 i, ⟨hph, rfl, by (try dsimp only); rw [three]; exact ⟨hi, .inr (.inr ⟨1, by decide, hw, hn, rfl⟩)⟩⟩, rfl, rfl, by simp [Wd.mode, Mode.slots], fun _ => hel⟩
    case s12 hw i j hi hj h =>
      unfold S12 at h; rw [ha] at h; obtain ⟨hph, hel, rfl, rfl, a, ha3, hn, -⟩ := h
      refine ⟨.kScale t.1 (j % 3), j / 3, 1 + a, h3 j, ⟨hph, rfl, i, hi, by (try dsimp only); rw [three]; exact ⟨hj, hw, .inr ⟨a, ha3, hn, rfl⟩⟩⟩, rfl, ?_, by change _ < 4; omega, fun _ => hel⟩
      obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      all_goals rfl
    case s13 hw i j hi hj h =>
      unfold S13 at h; rw [ha] at h; obtain ⟨hph, hel, rfl, rfl, a, ha3, hn, -⟩ := h
      refine ⟨.kFull t.1 (j % 3), j / 3, 2 + a, h3 j, ⟨hph, rfl, i, hi, by (try dsimp only); rw [three]; exact ⟨hj, .inr (.inr ⟨a, ha3, hw, hn, rfl⟩)⟩⟩, rfl, ?_, by change _ < 5; omega, fun _ => hel⟩
      obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      all_goals rfl
  | @com i r e i0 v hs ha hi he =>
    cases W.st hs <;> try elsewhere ha
    case s15 hw hel i j hi hj h =>
      unfold S15 at h; rw [ha] at h; obtain ⟨hph, ⟨g, hg, hn, rfl⟩ | ⟨hn, rfl⟩⟩ := h
      · exact ⟨.sFull t.1 g, j, 0, hg, ⟨hph, rfl, i, hi, hj, hw, hn, rfl⟩, rfl, rfl, by simp [Wd.mode, Mode.slots], fun _ => hel⟩
      · exact ⟨.kFree t.1 (j % 3), j / 3, 0, h3 j, ⟨hph, rfl, i, hi, by (try dsimp only); rw [three]; exact ⟨hj, hw, hn, rfl⟩⟩, rfl, rfl, by simp [Wd.mode, Mode.slots], fun _ => hel⟩

/-- **What each wait waits for.** -/
theorem stay_seat {q : Bool} (hs : Seen k d runs P ts t i x r) (ha : x.act = .wait o q) : ∃ (w : Wd) (m : Nat), w.Ok ∧ w.Wt m t x ∧ o = w.off ∧ q = odd m ∧ (12 ≤ wp t → wp t ≠ 14 → Lead t) := by
  have h3 (i : Nat) : i % 3 < 3 := Nat.mod_lt _ (by decide)
  cases W.st hs <;> try elsewhere ha
  case h0 hw i hi h =>
    unfold H0 at h; rw [ha] at h; obtain ⟨hph, hn, rfl, rfl⟩ := h
    exact ⟨.qFull t.1 (i % 3), i / 3 + 1, h3 i, ⟨hph, rfl, .inl hw, i / 3, rfl, by (try dsimp only); rw [three]; exact ⟨hi, hn⟩⟩, rfl, rfl, fun h => by omega⟩
  case s0 hw i j hi hj h =>
    unfold S0 at h; rw [ha] at h; obtain ⟨hph, hn, rfl, rfl⟩ := h
    exact ⟨.sFull t.1 (wp t / 4), j + 1, by change wp t / 4 < 3; omega, ⟨hph, rfl, hw, rfl, j, rfl, i, hi, hj, hn⟩, rfl, rfl, fun h => by omega⟩
  case h12 hw i hi h =>
    unfold H12 at h; rw [ha] at h; obtain ⟨hph, hel, hn, rfl, rfl⟩ := h
    exact ⟨.qFree t.1 (i % 3), i / 3, h3 i, ⟨hph, rfl, hw, by (try dsimp only); rw [three]; exact ⟨hi, hn⟩⟩, rfl, rfl, fun _ _ => hel⟩
  case s12 hw i j hi hj h =>
    unfold S12 at h; rw [ha] at h; obtain ⟨hph, hel, rfl, ⟨hn, rfl⟩ | ⟨hn, rfl⟩⟩ := h
    · exact ⟨.kFree t.1 (j % 3), j / 3, h3 j, ⟨hph, rfl, .inl hw, i, hi, by (try dsimp only); rw [three]; exact ⟨hj, hn⟩⟩, rfl, rfl, fun _ _ => hel⟩
    · exact ⟨.kFull t.1 (j % 3), j / 3, h3 j, ⟨hph, rfl, .inr ⟨.inl hw, i, hi, by (try dsimp only); rw [three]; exact ⟨hj, hn⟩⟩⟩, rfl, rfl, fun _ _ => hel⟩
  case s13 hw i j hi hj h =>
    unfold S13 at h; rw [ha] at h; obtain ⟨hph, hel, rfl, ⟨hn, rfl⟩ | ⟨hn, rfl⟩⟩ := h
    · exact ⟨.kFree t.1 (j % 3), j / 3, h3 j, ⟨hph, rfl, .inr hw, i, hi, by (try dsimp only); rw [three]; exact ⟨hj, hn⟩⟩, rfl, rfl, fun _ _ => hel⟩
    · exact ⟨.kFull t.1 (j % 3), j / 3, h3 j, ⟨hph, rfl, .inr ⟨.inr hw, i, hi, by (try dsimp only); rw [three]; exact ⟨hj, hn⟩⟩⟩, rfl, rfl, fun _ _ => hel⟩
  case h14 hw i hi h =>
    unfold H14 at h; rw [ha] at h; obtain ⟨hph, hn, rfl, rfl⟩ := h
    exact ⟨.qScale t.1 (i % 3), i / 3 + 1, h3 i, ⟨hph, rfl, hw, i / 3, rfl, by (try dsimp only); rw [three]; exact ⟨hi, hn⟩⟩, rfl, rfl, fun _ h => (h hw).elim⟩
  case s14 hw i j hi hj h =>
    unfold S14 at h; rw [ha] at h; obtain ⟨hph, hn, rfl, rfl⟩ := h
    exact ⟨.kScale t.1 (j % 3), j / 3 + 1, h3 j, ⟨hph, rfl, hw, j / 3, rfl, i, hi, by (try dsimp only); rw [three]; exact ⟨hj, hn⟩⟩, rfl, rfl, fun _ h => (h hw).elim⟩
  case h15 hw hel i hi h =>
    unfold H15 at h; rw [ha] at h; obtain ⟨hph, hn, rfl, rfl⟩ := h
    exact ⟨.qFull t.1 (i % 3), i / 3 + 1, h3 i, ⟨hph, rfl, .inr hw, i / 3, rfl, by (try dsimp only); rw [three]; exact ⟨hi, hn⟩⟩, rfl, rfl, fun _ _ => hel⟩
  case s15 hw hel i j hi hj h =>
    unfold S15 at h; rw [ha] at h; obtain ⟨hph, ⟨hn, rfl, rfl⟩ | ⟨g, hg, hn, rfl, rfl⟩⟩ := h
    · exact ⟨.kFull t.1 (j % 3), j / 3 + 1, h3 j, ⟨hph, rfl, .inl ⟨hw, j / 3, rfl, i, hi, by (try dsimp only); rw [three]; exact ⟨hj, hn⟩⟩⟩, rfl, rfl, fun _ _ => hel⟩
    · exact ⟨.sFree t.1 g, j, hg, ⟨hph, rfl, hw, i, hi, hj, hn⟩, rfl, rfl, fun _ _ => hel⟩
end Play

/-- **The barriers' plan** in an execution. -/
def bars (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) {E : Type} (H : Exec (ids (Thread k) Nat Nat Loc) E) : Ring.Plan Wd E where
  mode := Wd.mode
  arr w m p e := w.Ok ∧ ∃ t x u i0, w.At m p t x ∧ Play.Hit k d runs P ts H t x w.off u e i0
  wait w m q := w.Ok ∧ ∃ t x, w.Wt m t x ∧ Play.Stay k d runs P ts H t x w.off (odd m) q

section
variable {k : KLaunch} {t u : Thread k} {m m' p p' : Nat} {x x' : Entry} {w : Wd}

/-- A place has one phase and one seat. -/
theorem Wd.At.inj (hw : w.Ok) (h : w.At m p t x) (h' : w.At m' p' t x) : m = m' ∧ p = p' := by
  have h0 := h; have h0' := h'
  obtain ⟨-, -, h⟩ := h; obtain ⟨-, -, h'⟩ := h'
  have key {c i i' m m' s a b : Nat} (hs : s < 3) (ho : Of k c i (3 * m + s)) (ho' : Of k c i' (3 * m' + s)) (ha : a < 128) (hb : b < 128) (h : x.n = 128 * sj i (3 * m + s) + a) (h' : x.n = 128 * sj i' (3 * m' + s) + b) : m = m' ∧ a = b := by
    have := sj_inj ho ho' (by omega); omega
  have key1 {c i i' m m' a b : Nat} (ho : Of k c i m) (ho' : Of k c i' m') (ha : a < 128) (hb : b < 128) (h : x.n = 128 * sj i m + a) (h' : x.n = 128 * sj i' m' + b) : m = m' ∧ a = b := by
    have := sj_inj ho ho' (by omega); omega
  have key2 {c m m' s a b : Nat} (hs : s < 3) (ha : a < 128) (hb : b < 128) (h : x.n = 128 * hd k c (3 * m + s) + a) (h' : x.n = 128 * hd k c (3 * m' + s) + b) : m = m' ∧ a = b := by
    have := hd_inj (k := k) (c := c) (i := 3 * m + s) (i' := 3 * m' + s) (by omega); omega
  have key3 {c m m' s a b : Nat} (hs : s < 3) (ha : a < 128) (hb : b < 128) (h : x.n = 128 * tl k c (3 * m + s) + a) (h' : x.n = 128 * tl k c (3 * m' + s) + b) : m = m' ∧ a = b := by
    have := tl_inj (k := k) (c := c) (i := 3 * m + s) (i' := 3 * m' + s) (by omega); omega
  cases w with
  | qFull c s =>
    have f {m p} (h7 : (Wd.qFull c s).At m p t x) : ∃ a < 128, x.n = 128 * hd k c (3 * m + s) + a ∧ (a = 8 ∧ p = 0 ∨ a = 22 ∧ p = 1 ∨ (6 ≤ a ∧ a < 8) ∧ p + 4 = a) := by
      rcases h7.2.2.2 with ⟨-, h, rfl⟩ | ⟨-, h, rfl⟩ | ⟨j, hj, -, h, rfl⟩
      exacts [⟨8, by decide, h, by omega⟩, ⟨22, by decide, h, by omega⟩, ⟨6 + j, by omega, by omega, by omega⟩]
    obtain ⟨a, ha, h1, h2⟩ := f h0; obtain ⟨b, hb, h1', h2'⟩ := f h0'
    have := key2 hw ha hb h1 h1'; omega
  | qScale c s =>
    have f {m p} (h7 : (Wd.qScale c s).At m p t x) : ∃ a < 128, x.n = 128 * hd k c (3 * m + s) + a ∧ p + a = 5 := by
      rcases h7.2.2.2.2 with ⟨h, rfl⟩ | ⟨h, rfl⟩
      exacts [⟨5, by decide, h, by omega⟩, ⟨4, by decide, h, by omega⟩]
    obtain ⟨a, ha, h1, h2⟩ := f h0; obtain ⟨b, hb, h1', h2'⟩ := f h0'
    have := key2 hw ha hb h1 h1'; omega
  | qFree c s =>
    have f {m p} (h7 : (Wd.qFree c s).At m p t x) : ∃ a < 128, x.n = 128 * tl k c (3 * m + s) + a ∧ (a = 0 ∧ p = 0 ∨ a = 1 ∧ p = 1 + t.2.val) := by
      rcases h7.2.2.2 with ⟨-, h, rfl⟩ | ⟨-, h, rfl⟩
      exacts [⟨0, by decide, h, by omega⟩, ⟨1, by decide, h, by omega⟩]
    obtain ⟨a, ha, h1, h2⟩ := f h0; obtain ⟨b, hb, h1', h2'⟩ := f h0'
    have := key3 hw ha hb h1 h1'; omega
  | kFull c s =>
    have f {m p} (h7 : (Wd.kFull c s).At m p t x) : ∃ i, Of k c i (3 * m + s) ∧ ∃ a < 128, x.n = 128 * sj i (3 * m + s) + a ∧ (a = 7 ∧ p = 0 ∨ a = 22 ∧ p = 1 ∨ (4 ≤ a ∧ a < 7) ∧ p + 2 = a) := by
      obtain ⟨i, -, ho, h⟩ := h7.2.2
      refine ⟨i, ho, ?_⟩
      rcases h with ⟨-, h, rfl⟩ | ⟨-, h, rfl⟩ | ⟨j, hj, -, h, rfl⟩
      exacts [⟨7, by decide, h, by omega⟩, ⟨22, by decide, h, by omega⟩, ⟨4 + j, by omega, by omega, by omega⟩]
    obtain ⟨i, ho, a, ha, h1, h2⟩ := f h0; obtain ⟨i', ho', b, hb, h1', h2'⟩ := f h0'
    have := key hw ho ho' ha hb h1 h1'; omega
  | kScale c s =>
    have f {m p} (h7 : (Wd.kScale c s).At m p t x) : ∃ i, Of k c i (3 * m + s) ∧ ∃ a < 128, x.n = 128 * sj i (3 * m + s) + a ∧ (a = 7 ∧ p = 0 ∨ (4 ≤ a ∧ a < 7) ∧ p + 3 = a) := by
      obtain ⟨i, -, ho, -, h⟩ := h7.2.2
      refine ⟨i, ho, ?_⟩
      rcases h with ⟨h, rfl⟩ | ⟨j, hj, h, rfl⟩
      exacts [⟨7, by decide, h, by omega⟩, ⟨4 + j, by omega, by omega, by omega⟩]
    obtain ⟨i, ho, a, ha, h1, h2⟩ := f h0; obtain ⟨i', ho', b, hb, h1', h2'⟩ := f h0'
    have := key hw ho ho' ha hb h1 h1'; omega
  | kFree c s =>
    obtain ⟨i, -, ho, -, h1, h2⟩ := h; obtain ⟨i', -, ho', -, h1', h2'⟩ := h'
    have := key hw ho ho' (by decide) (by decide) h1 h1'; omega
  | sFull c s =>
    simp only [Wd.Ok, Wd.ix] at hw
    obtain ⟨i, -, ho, -, h1, h2⟩ := h; obtain ⟨i', -, ho', -, h1', h2'⟩ := h'
    have := key1 ho ho' (a := 10 * s + 10) (b := 10 * s + 10) (by omega) (by omega) h1 h1'; omega
  | sFree c s =>
    obtain ⟨i, -, ho, -, -, h1, h2⟩ := h; obtain ⟨i', -, ho', -, -, h1', h2'⟩ := h'
    have := key1 ho ho' (by decide) (by decide) h1 h1'; omega

/-- A seat of a phase is one thread's, at one entry. -/
theorem at_unique (hw : w.Ok) (h : w.At m p t x) (h' : w.At m p u x') (hl : 12 ≤ wp t → Lead t) (hl' : 12 ≤ wp u → Lead u) : t = u ∧ x.ph = x'.ph ∧ x.n = x'.n := by
  have h9 : wp t = t.2.val / 32 := rfl; have h8 : ln t = t.2.val % 32 := rfl
  have h9' : wp u = u.2.val / 32 := rfl; have h8' : ln u = u.2.val % 32 := rfl
  obtain ⟨hp, hc, h⟩ := h; obtain ⟨hp', hc', h'⟩ := h'
  have hct : t.1.val = u.1.val := hc.trans hc'.symm
  have lone (hw : wp t = wp u) (h12 : 12 ≤ wp t) : t = u := by
    refine Prod.ext (Fin.ext hct) (Fin.ext ?_)
    have a := hl h12; have b := hl' (hw ▸ h12); unfold Lead at a b
    rw [hct, hw] at a; omega
  have same (hw : t.2.val = u.2.val) : t = u := Prod.ext (Fin.ext hct) (Fin.ext hw)
  refine (show t = u ∧ x.n = x'.n from ?_).imp_right fun h => ⟨hp.trans hp'.symm, h⟩
  cases w <;> simp only [Wd.Ok, Wd.ix] at hw h h'
  case qFull => rcases h.2 with h | h | ⟨j, hj, h⟩ <;> rcases h'.2 with h' | h' | ⟨j', hj', h'⟩ <;> first | (exfalso; omega) | exact ⟨lone (by omega) (by omega), by omega⟩
  case qScale => rcases h.2.2 with h1 | h1 <;> rcases h'.2.2 with h1' | h1' <;> first | (exfalso; omega) | exact ⟨lone (by omega) (by omega), by omega⟩
  case qFree => rcases h.2 with h | h <;> rcases h'.2 with h' | h' <;> first | (exfalso; omega) | exact ⟨lone (by omega) (by omega), by omega⟩ | exact ⟨same (by omega), by omega⟩
  case kFull =>
    obtain ⟨i, hi, ho, h⟩ := h; obtain ⟨i', hi', ho', h'⟩ := h'; obtain rfl := ho.unique ho'
    rcases h with h | h | ⟨j, hj, h⟩ <;> rcases h' with h' | h' | ⟨j', hj', h'⟩ <;> first | (exfalso; omega) | exact ⟨lone (by omega) (by omega), by omega⟩
  case kScale =>
    obtain ⟨i, hi, ho, hw1, h⟩ := h; obtain ⟨i', hi', ho', hw1', h'⟩ := h'; obtain rfl := ho.unique ho'
    rcases h with h | ⟨j, hj, h⟩ <;> rcases h' with h' | ⟨j', hj', h'⟩ <;> first | (exfalso; omega) | exact ⟨lone (by omega) (by omega), by omega⟩
  case kFree | sFull =>
    obtain ⟨i, hi, ho, h⟩ := h; obtain ⟨i', hi', ho', h'⟩ := h'; obtain rfl := ho.unique ho'
    exact ⟨lone (by omega) (by omega), by omega⟩
  case sFree =>
    obtain ⟨i, hi, ho, h⟩ := h; obtain ⟨i', hi', ho', h'⟩ := h'; obtain rfl := ho.unique ho'
    exact ⟨same (by omega), by omega⟩
end
end Lachesis.SparseScores.Pf
