import Kernels.MoeGemmSecond.Cross

/-! # The barriers' plan

Each barrier's phases, and who arrives in which. A step `g = 8 m + s` of the loops fills phase `m` of stage `s`'s barriers, an iteration `2 m + a` phase `m` of accumulator `a`'s.
-/

namespace Lachesis.MoeGemmSecond
open Front Exec GemmListener.Ring
open Flow (State)

/-- The barriers that threads use. -/
inductive Wd | full (c s : Nat) | sf (c s : Nat) | empty (c s : Nat) | tfull (c a : Nat) | tempty (c a : Nat)
  deriving DecidableEq

def Lead {k : KLaunch} (t : Thread k) : Prop := ln t = Elected k t.1 (wp t)

namespace Wd
def blk : Wd → Nat | full c _ | sf c _ | empty c _ | tfull c _ | tempty c _ => c
def off : Wd → Nat | full _ s => fullAt s | sf _ s => sfAt s | empty _ s => emptyAt s | tfull _ a => tfullAt a | tempty _ a => temptyAt a
def Ok : Wd → Prop | full _ s | sf _ s | empty _ s => s < 8 | tfull _ a => a < 2 | tempty c a => a < 2 ∧ c % 2 = 0
def count : Wd → Nat | full c _ => if c % 2 = 0 then 34 else 33 | tempty _ _ => 256 | _ => 1
def mode : Wd → Mode
  | full c s => .ring (full c s).count [8192, 16384]
  | sf _ s => if s % 4 = 0 then .ring 1 [512, 512] else .ring 1 []
  | empty _ _ | tfull _ _ => .ring 1 []
  | tempty _ _ => .ring 256 []

theorem full_count (c s : Nat) : (full c s).count + c % 2 = 34 := by simp only [count]; split <;> omega

theorem ext {w w' : Wd} (h : w.Ok) (h' : w'.Ok) (hb : w.blk = w'.blk) (ho : w.off = w'.off) : w = w' := by
  cases w <;> cases w' <;> simp only [Ok, blk, off, fullAt, sfAt, emptyAt, tfullAt, temptyAt] at h h' hb ho <;> first | (exfalso; omega) | (subst hb; congr 1; omega)
theorem bar {w : Wd} (h : w.Ok) : Bar w.off := by
  cases w <;> simp only [Ok, off, Bar, fullAt, sfAt, emptyAt, tfullAt, temptyAt] at h ⊢ <;> omega
theorem named (w : Wd) : w.mode.named = false := by cases w <;> simp only [mode] <;> first | rfl | (split <;> rfl)
theorem valid (w : Wd) : w.mode.Valid := by cases w <;> simp only [mode, count] <;> (try split) <;> exact ⟨by decide, by decide, by decide⟩

/-- The seat `p` of phase `m`: thread `t` at entry `x`. -/
def At {k : KLaunch} (w : Wd) (m p : Nat) (t : Thread k) (x : Entry) : Prop := x.ph = 1 ∧ match w with
  | full c s => (t.1.val = c ∧ ((wp t = 0 ∧ x.n = 64 * (8 * m + s) + 10 ∧ p = 0) ∨ (wp t = 2 ∧ x.n = 64 * (8 * m + s) + 15 ∧ p = 1 + ln t) ∨ ∃ j < 2, wp t = 0 ∧ x.n = 64 * (8 * m + s) + 8 + j ∧ p = (full c s).count + j)) ∨
      (c % 2 = 0 ∧ t.1.val = c + 1 ∧ wp t = 1 ∧ x.n = 64 * (8 * m + s) + 7 ∧ p = 33)
  | sf c s => t.1.val = c ∧ wp t = 0 ∧ ((x.n = 64 * (8 * m + s) + 7 ∧ p = 0) ∨ ∃ j < 2, s % 4 = 0 ∧ x.n = 64 * (8 * m + s) + 5 + j ∧ p = 1 + j)
  | empty c s => ld t.1 = ld c ∧ wp t = 1 ∧ t.1.val % 2 = 0 ∧ x.n = 64 * (8 * m + s) + 19 ∧ p = 0
  | tfull c a => ld t.1 = ld c ∧ wp t = 1 ∧ t.1.val % 2 = 0 ∧ x.n = 64 * (16 * (2 * m + a) + 15) + 21 ∧ p = 0
  | tempty c a => ld t.1 = c ∧ 4 ≤ wp t ∧ x.n = 64 * (8 * (2 * m + a) + 7) + 14 ∧ p = 128 * (t.1.val % 2) + (t.2.val - 128)

/-- A wait of thread `t` at entry `x` for `m` phases. -/
def Wt {k : KLaunch} (w : Wd) (m : Nat) (t : Thread k) (x : Entry) : Prop := x.ph = 1 ∧ t.1.val = w.blk ∧ match w with
  | full c s => (wp t = 1 ∧ (c % 2 = 1 → Lead t) ∧ ∃ m', m = m' + 1 ∧ x.n = 64 * (8 * m' + s) + 5) ∨ (wp t = 0 ∧ x.n = 64 * (8 * m + s) + 2)
  | sf _ s => wp t = 2 ∧ ∃ m', m = m' + 1 ∧ x.n = 64 * (8 * m' + s)
  | empty _ s => wp t = 0 ∧ x.n = 64 * (8 * m + s)
  | tfull _ a => 4 ≤ wp t ∧ ∃ m', m = m' + 1 ∧ x.n = 64 * (8 * (2 * m' + a))
  | tempty _ a => wp t = 1 ∧ x.n = 64 * (16 * (2 * m + a))
end Wd

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j k' c' o : Nat} {x x' : Entry} {r r' : Rec} {e e' i0 i1 : E} {up up' : Upd}
include W

/-- **What reaches a barrier has its seat there.** -/
theorem seat (h : Hit k d runs P ts H t x c' o up e i0) : ∃ (w : Wd) (m p : Nat), w.Ok ∧ w.At m p t x ∧ c' = w.blk ∧ o = w.off ∧ up = w.mode.upd p ∧ p < w.mode.slots ∧ (wp t ≤ 1 → ln t = Elected k t.1 (wp t)) := by
  have hln : ln t < 32 := Nat.mod_lt _ (by decide)
  cases h with
  | @own i r e tx wr s v hs ha he =>
    cases stands _ _ _ _ hs.mem with
    | s0 hw hel g hg h =>
      unfold B0 at h; rw [ha] at h; simp only at h
      obtain ⟨hph, rfl, ⟨hn, rfl, rfl, rfl, rfl⟩ | ⟨hn, rfl, rfl, rfl, rfl⟩⟩ := h
      · refine ⟨.sf t.1 (g % 8), g / 8, 0, Nat.mod_lt _ (by decide), ⟨hph, rfl, hw, .inl ⟨by omega, rfl⟩⟩, rfl, rfl, ?_, ?_, fun _ => hel⟩
        · simp only [Wd.mode, show g % 8 % 4 = g % 4 by omega]; split <;> rfl
        · simp only [Wd.mode]; split <;> decide
      · refine ⟨.full t.1 (g % 8), g / 8, 0, Nat.mod_lt _ (by decide), ⟨hph, .inl ⟨rfl, .inl ⟨hw, by omega, rfl⟩⟩⟩, rfl, rfl, rfl, ?_, fun _ => hel⟩
        simp only [Wd.mode, Wd.count]; split <;> decide
    | sR hw hc hel g hg h =>
      unfold BR at h; rw [ha] at h; simp only at h
      obtain ⟨hph, hn, rfl, rfl, rfl, rfl, rfl⟩ := h
      have h2 : ld t.1 % 2 = 0 := by unfold ld; omega
      refine ⟨.full (ld t.1) (g % 8), g / 8, 33, Nat.mod_lt _ (by decide), ⟨hph, .inr ⟨h2, by unfold ld; omega, hw, by omega, rfl⟩⟩, rfl, rfl, ?_, ?_, fun _ => hel⟩ <;> simp only [Wd.mode, Wd.count, h2, ↓reduceIte] <;> first | rfl | decide
    | s2 hw g hg h =>
      unfold B2 at h; rw [ha] at h; simp only at h
      obtain ⟨hph, hn, rfl, rfl, rfl, rfl, rfl⟩ := h
      refine ⟨.full t.1 (g % 8), g / 8, 1 + ln t, Nat.mod_lt _ (by decide), ⟨hph, .inl ⟨rfl, .inr (.inl ⟨hw, by omega, rfl⟩)⟩⟩, rfl, rfl, ?_, ?_, fun h => by omega⟩
      · simp only [Wd.mode, Wd.count, Mode.upd]; rw [ite_eq_right (by omega), ite_eq_left (by split <;> omega)]; rfl
      · simp only [Wd.mode, Wd.count, Mode.slots, List.length_cons, List.length_nil]; split <;> omega
    | s3 hw r hr h =>
      unfold B3 at h; rw [ha] at h; simp only at h
      obtain ⟨hph, hn, hq, rfl, rfl, rfl, rfl, rfl⟩ := h
      have h1 := t.2.isLt; have h2 := W.set.nthreads; have h3 : wp t = t.2.val / 32 := rfl
      refine ⟨.tempty (ld t.1) (r / 8 % 2), r / 16, 128 * (t.1.val % 2) + (t.2.val - 128), ⟨Nat.mod_lt _ (by decide), by unfold ld; omega⟩, ⟨hph, rfl, by omega, by omega, rfl⟩, rfl, rfl, ?_, ?_, fun h => by omega⟩
      · simp only [Wd.mode, Mode.upd]; split
        · rfl
        · rw [ite_eq_left (by omega)]; rfl
      · simp only [Wd.mode, Mode.slots, List.length_nil]; omega
    | s1 hw hc g hg h => unfold B1 at h; rw [ha] at h; exact h.2.elim
    | start h => unfold BS at h; rw [ha] at h; exact h.2.elim
    | fin h => unfold BF at h; rw [ha] at h; exact h.2.elim
    | elect _ h | eR _ _ h | d0 _ _ _ _ h | d1 _ _ _ _ h | d3 _ h | ptr _ h => rw [h] at ha; cases ha
  | @sig i r e i0 n o0 f0 v hs ha hi he =>
    cases stands _ _ _ _ hs.mem with
    | s0 hw hel g hg h =>
      unfold B0 at h; rw [ha] at h; simp only at h
      obtain ⟨hph, h⟩ := h
      have sf (j : Nat) (hj : j < 2) (hn : x.n = 64 * g + 5 + j) (h4 : g % 4 = 0) (hN : n = 512) (hc : c' = t.1) (ho : o = sfAt (g % 8)) : ∃ (w : Wd) (m p : Nat), w.Ok ∧ w.At m p t x ∧ c' = w.blk ∧ o = w.off ∧ Upd.mb 0 (-(n : Nat)) = w.mode.upd p ∧ p < w.mode.slots ∧ (wp t ≤ 1 → ln t = Elected k t.1 (wp t)) := by
        subst hN hc ho
        refine ⟨.sf t.1 (g % 8), g / 8, 1 + j, Nat.mod_lt _ (by decide), ⟨hph, rfl, hw, .inr ⟨j, hj, by omega, by omega, rfl⟩⟩, rfl, rfl, ?_, ?_, fun _ => hel⟩ <;> simp only [Wd.mode, show g % 8 % 4 = 0 by omega, ↓reduceIte]
        · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
          all_goals rfl
        · change 1 + j < 3; omega
      have full (j : Nat) (hj : j < 2) (hn : x.n = 64 * g + 8 + j) (hN : n = 8192 * (1 + j)) (hc : c' = t.1) (ho : o = fullAt (g % 8)) : ∃ (w : Wd) (m p : Nat), w.Ok ∧ w.At m p t x ∧ c' = w.blk ∧ o = w.off ∧ Upd.mb 0 (-(n : Nat)) = w.mode.upd p ∧ p < w.mode.slots ∧ (wp t ≤ 1 → ln t = Elected k t.1 (wp t)) := by
        subst hN hc ho
        refine ⟨.full t.1 (g % 8), g / 8, (Wd.full t.1 (g % 8)).count + j, Nat.mod_lt _ (by decide), ⟨hph, .inl ⟨rfl, .inr (.inr ⟨j, hj, hw, by omega, rfl⟩)⟩⟩, rfl, rfl, ?_, ?_, fun _ => hel⟩
        · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
          all_goals simp only [Wd.mode, Wd.count]; split <;> rfl
        · simp only [Wd.mode, Mode.slots, List.length_cons, List.length_nil]; omega
      rcases h with ⟨hn, h4, h1, -, h2, h3⟩ | ⟨hn, h4, h1, -, h2, h3⟩ | ⟨hn, h1, -, h2, h3⟩ | ⟨hn, h1, -, h2, h3⟩
      · exact sf 0 (by decide) hn h4 h1 h2 h3
      · exact sf 1 (by decide) hn h4 h1 h2 h3
      · exact full 0 (by decide) hn h1 h2 h3
      · exact full 1 (by decide) hn h1 h2 h3
    | s1 _ _ _ _ h => unfold B1 at h; rw [ha] at h; exact h.2.elim
    | sR _ _ _ _ _ h => unfold BR at h; rw [ha] at h; exact h.2.elim
    | s2 _ _ _ h => unfold B2 at h; rw [ha] at h; exact h.2.elim
    | s3 _ _ _ h => unfold B3 at h; rw [ha] at h; exact h.2.elim
    | start h => unfold BS at h; rw [ha] at h; exact h.2.elim
    | fin h => unfold BF at h; rw [ha] at h; exact h.2.elim
    | elect _ h | eR _ _ h | d0 _ _ _ _ h | d1 _ _ _ _ h | d3 _ h | ptr _ h => rw [h] at ha; cases ha
  | @com i r e i0 v hs ha hc hi he =>
    cases stands _ _ _ _ hs.mem with
    | s1 hw h2 g hg h =>
      unfold B1 at h; rw [ha] at h; simp only at h
      obtain ⟨hph, hel, ⟨hn, rfl⟩ | ⟨hn, h55, rfl⟩⟩ := h
      · exact ⟨.empty c' (g % 8), g / 8, 0, Nat.mod_lt _ (by decide), ⟨hph, hc, hw, h2, by omega, rfl⟩, rfl, rfl, rfl, Nat.one_pos, fun _ => hel⟩
      · exact ⟨.tfull c' (g / 16 % 2), g / 32, 0, Nat.mod_lt _ (by decide), ⟨hph, hc, hw, h2, by omega, rfl⟩, rfl, rfl, rfl, Nat.one_pos, fun _ => hel⟩
    | s0 _ _ _ _ h => unfold B0 at h; rw [ha] at h; exact h.2.elim
    | sR _ _ _ _ _ h => unfold BR at h; rw [ha] at h; exact h.2.elim
    | s2 _ _ _ h => unfold B2 at h; rw [ha] at h; exact h.2.elim
    | s3 _ _ _ h => unfold B3 at h; rw [ha] at h; exact h.2.elim
    | start h => unfold BS at h; rw [ha] at h; exact h.2.elim
    | fin h => unfold BF at h; rw [ha] at h; exact h.2.elim
    | elect _ h | eR _ _ h | d0 _ _ _ _ h | d1 _ _ _ _ h | d3 _ h | ptr _ h => rw [h] at ha; cases ha

/-- **What each wait waits for.** -/
theorem stay_seat {q : Bool} {rd : Rd} {s : Scope} (hs : Seen k d runs P ts t i x r) (ha : x.act = .wait o q rd s) : ∃ (w : Wd) (m : Nat), w.Ok ∧ w.Wt m t x ∧ o = w.off ∧ q = odd m ∧ (wp t = 0 → ln t = Elected k t.1 (wp t)) := by
  cases stands _ _ _ _ hs.mem with
  | s0 hw hel g hg h =>
    unfold B0 at h; rw [ha] at h; simp only at h
    obtain ⟨hph, rfl, rfl, rfl, ⟨hn, rfl⟩ | ⟨hn, rfl⟩⟩ := h
    · exact ⟨.empty t.1 (g % 8), g / 8, Nat.mod_lt _ (by decide), ⟨hph, rfl, hw, by omega⟩, rfl, rfl, fun _ => hel⟩
    · exact ⟨.full t.1 (g % 8), g / 8, Nat.mod_lt _ (by decide), ⟨hph, rfl, .inr ⟨hw, by omega⟩⟩, rfl, rfl, fun _ => hel⟩
  | d0 hw hel j hj h =>
    subst h; cases ha
    exact ⟨.empty t.1 j, 2 * its k t.1, hj, ⟨rfl, rfl, hw, by simp only; omega⟩, rfl, rfl, fun _ => hel⟩
  | s1 hw h2 g hg h =>
    unfold B1 at h; rw [ha] at h; simp only at h
    obtain ⟨hph, rfl, rfl, ⟨hn, h0, rfl, rfl⟩ | ⟨hn, rfl, rfl⟩⟩ := h
    · exact ⟨.tempty t.1 (g / 16 % 2), g / 16 / 2, ⟨Nat.mod_lt _ (by decide), h2⟩, ⟨hph, rfl, hw, by omega⟩, rfl, rfl, fun h => by omega⟩
    · exact ⟨.full t.1 (g % 8), g / 8 + 1, Nat.mod_lt _ (by decide), ⟨hph, rfl, .inl ⟨hw, by intro; omega, g / 8, rfl, by omega⟩⟩, rfl, rfl, fun h => by omega⟩
  | d1 hw h2 j hj h =>
    subst h; cases ha
    exact ⟨.tempty t.1 ((its k t.1 + j) % 2), (its k t.1 + j) / 2, ⟨Nat.mod_lt _ (by decide), h2⟩, ⟨rfl, rfl, hw, by simp only; omega⟩, rfl, rfl, fun h => by omega⟩
  | sR hw h2 hel g hg h =>
    unfold BR at h; rw [ha] at h; simp only at h
    obtain ⟨hph, hn, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨.full t.1 (g % 8), g / 8 + 1, Nat.mod_lt _ (by decide), ⟨hph, rfl, .inl ⟨hw, fun _ => hel, g / 8, rfl, by omega⟩⟩, rfl, rfl, fun h => by omega⟩
  | s2 hw g hg h =>
    unfold B2 at h; rw [ha] at h; simp only at h
    obtain ⟨hph, hn, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨.sf t.1 (g % 8), g / 8 + 1, Nat.mod_lt _ (by decide), ⟨hph, rfl, hw, g / 8, rfl, by omega⟩, rfl, rfl, fun h => by omega⟩
  | s3 hw r hr h =>
    unfold B3 at h; rw [ha] at h; simp only at h
    obtain ⟨hph, hn, h0, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨.tfull t.1 (r / 8 % 2), r / 8 / 2 + 1, Nat.mod_lt _ (by decide), ⟨hph, rfl, by omega, r / 8 / 2, rfl, by omega⟩, rfl, rfl, fun h => by omega⟩
  | start h => unfold BS at h; rw [ha] at h; exact h.2.elim
  | fin h => unfold BF at h; rw [ha] at h; exact h.2.elim
  | elect _ h | eR _ _ h | ptr _ h | d3 _ h => rw [h] at ha; cases ha
end Play

/-- **The barriers' plan** in an execution. -/
def bars (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) {E : Type} (H : Exec (ids (Thread k) Nat Nat Loc) E) : GemmListener.Ring.Plan Wd E where
  mode := Wd.mode
  arr w m p e := w.Ok ∧ ∃ t x u i0, w.At m p t x ∧ Play.Hit k d runs P ts H t x w.blk w.off u e i0
  wait w m q := w.Ok ∧ ∃ t x rd s, w.Wt m t x ∧ Play.Stay k d runs P ts H t x w.off (odd m) rd s q

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j k' c' o m m' p p' : Nat} {x x' : Entry} {r r' : Rec} {e e' i0 i1 : E} {up up' : Upd} {w w' : Wd}

/-- A place has one phase and one seat. -/
theorem _root_.Lachesis.MoeGemmSecond.Wd.At.inj (hw : w.Ok) (h : w.At m p t x) (h' : w.At m' p' t x) : m = m' ∧ p = p' := by
  obtain ⟨-, h⟩ := h; obtain ⟨-, h'⟩ := h'
  cases w <;> simp only [Wd.Ok] at hw h h'
  · rcases h with ⟨_, h | h | ⟨j, hj, h⟩⟩ | h <;> rcases h' with ⟨_, h' | h' | ⟨j', hj', h'⟩⟩ | h' <;> omega
  · rcases h.2.2 with h | ⟨j, hj, h⟩ <;> rcases h'.2.2 with h' | ⟨j', hj', h'⟩ <;> omega
  all_goals omega

include W
/-- A seat of a phase is one thread's, at one entry. -/
theorem at_unique (h : w.At m p t x) (h' : w.At m p u x') (hW : wp t ≤ 1 → ln t = Elected k t.1 (wp t)) (hW' : wp u ≤ 1 → ln u = Elected k u.1 (wp u)) (hw : w.Ok) :
    t = u ∧ x.ph = x'.ph ∧ x.n = x'.n := by
  have h1 := t.2.isLt; have h2 := W.set.nthreads; have h3 : wp t = t.2.val / 32 := rfl; have h4 : ln t = t.2.val % 32 := rfl
  have h1' := u.2.isLt; have h3' : wp u = u.2.val / 32 := rfl; have h4' : ln u = u.2.val % 32 := rfl
  obtain ⟨hp, h⟩ := h; obtain ⟨hp', h'⟩ := h'
  have key (hc : t.1.val = u.1.val) (hw : wp t = wp u) (hl : 1 < wp t → ln t = ln u) : t = u := by
    refine Prod.ext (Fin.ext hc) (Fin.ext ?_)
    have : ln t = ln u := by
      by_cases h : 1 < wp t
      · exact hl h
      · rw [hW (by omega), hW' (by omega), hc, hw]
    omega
  cases w <;> simp only [Wd.Ok] at hw h h' <;> (try unfold ld at h h')
  · rename_i c s
    have := Wd.full_count c s
    rcases h with ⟨hc, h | h | ⟨j, hj, h⟩⟩ | h <;> rcases h' with ⟨hc', h' | h' | ⟨j', hj', h'⟩⟩ | h' <;> first | (exfalso; omega) | exact ⟨key (by omega) (by omega) (by omega), by omega, by omega⟩
  · rcases h with ⟨hc, hw1, h | ⟨j, hj, h⟩⟩ <;> rcases h' with ⟨hc', hw1', h' | ⟨j', hj', h'⟩⟩ <;> first | (exfalso; omega) | exact ⟨key (by omega) (by omega) (by omega), by omega, by omega⟩
  · exact ⟨key (by omega) (by omega) (by omega), by omega, by omega⟩
  · exact ⟨key (by omega) (by omega) (by omega), by omega, by omega⟩
  · exact ⟨key (by omega) (by omega) (by omega), by omega, by omega⟩
end Play
end Lachesis.MoeGemmSecond
