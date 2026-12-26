import Kernels.MoeGemmSecond.Law

/-! # The barriers' plan keeps the ring's rules: who waits for whom -/

namespace Lachesis.MoeGemmSecond
open Front Exec Exec.Ring
open Flow (State)

/-- When thread `t` has a step in which it waits for `m` phases of the barrier, and which step it is. -/
def Wd.Due {k : KLaunch} (w : Wd) (m : Nat) (t : Thread k) : Prop := match w with
  | .full _ s => wp t = 1 ∧ ∃ m', m = m' + 1 ∧ 8 * m' + s < 16 * its k t.1
  | .sf _ s => wp t = 2 ∧ ∃ m', m = m' + 1 ∧ 8 * m' + s < 16 * its k t.1
  | .empty _ s => wp t = 0 ∧ 8 * m + s < 16 * its k t.1
  | .tfull _ a => 4 ≤ wp t ∧ ∃ m', m = m' + 1 ∧ 2 * m' + a < its k t.1
  | .tempty _ a => wp t = 1 ∧ 2 * m + a < its k t.1
def Wd.step (w : Wd) (m : Nat) : Nat := match w with | .full _ s | .sf _ s => 8 * (m - 1) + s | .empty _ s => 8 * m + s | .tfull _ a => 8 * (2 * (m - 1) + a) | .tempty _ a => 16 * (2 * m + a)
def Wd.skew : Wd → Nat | .full .. => 4 | _ => 0

namespace Play
variable {k : KLaunch} {d : KDecoded} {pre runs : Thread k → List Rec} {E : Type} {H : Exec (ids (Thread k) Nat Nat Loc) E} {P Q : Thread k → List Rec} {ts : Thread k → List (Option Entry)} {F' : Thread k → List Entry} {z : Thread k → State}
variable (W : Play k d pre runs H P Q ts F' z) {t u : Thread k} {i i' j k' c' o m m' p p' : Nat} {x x' : Entry} {r r' : Rec} {e e' a b i0 i1 : E} {up up' : Upd} {w w' : Wd} {y0 : Ev Loc}
include W

/-- How many steps a thread's loops have. -/
def len (k : KLaunch) (t : Thread k) : Nat := (if wp t ≤ 2 then 16 else 8) * its k t.1

/-- What reaches a barrier is in a loop's step, and of a warp that multiplies in the pair's first block. -/
theorem hit_lt (h : Hit k d runs P ts H t x c' o up e i0) : x.n / 64 < len k t ∧ (wp t = 1 → t.1.val % 2 = 0) := by
  unfold len
  have key {i : Nat} {r : Rec} (hs : Seen k d runs P ts t i x r) (ha : (∃ o tx s, x.act = .arrive c' o tx s) ∨ (∃ n o0 o' f0, x.act = .load n o0 c' o' f0) ∨ ∃ o, x.act = .commit o) : x.n / 64 < (if wp t ≤ 2 then 16 else 8) * its k t.1 ∧ (wp t = 1 → t.1.val % 2 = 0) := by
    cases stands _ _ _ _ hs.mem with
    | s0 hw _ g hg h =>
      unfold B0 at h
      rcases ha with ⟨_, _, _, ha⟩ | ⟨_, _, _, _, ha⟩ | ⟨_, ha⟩ <;> rw [ha] at h <;> simp only at h
      · rw [ite_eq_left (by omega)]; exact ⟨by omega, by omega⟩
      · rw [ite_eq_left (by omega)]; exact ⟨by omega, by omega⟩
      · exact h.2.elim
    | s1 hw h2 g hg h =>
      unfold B1 at h
      rcases ha with ⟨_, _, _, ha⟩ | ⟨_, _, _, _, ha⟩ | ⟨_, ha⟩ <;> rw [ha] at h <;> simp only at h
      · exact h.2.elim
      · exact h.2.elim
      · rw [ite_eq_left (by omega)]; exact ⟨by omega, fun _ => h2⟩
    | s2 hw g hg h =>
      unfold B2 at h
      rcases ha with ⟨_, _, _, ha⟩ | ⟨_, _, _, _, ha⟩ | ⟨_, ha⟩ <;> rw [ha] at h <;> simp only at h
      · rw [ite_eq_left (by omega)]; exact ⟨by omega, by omega⟩
      · exact h.2.elim
      · exact h.2.elim
    | s3 hw r hr h =>
      unfold B3 at h
      rcases ha with ⟨_, _, _, ha⟩ | ⟨_, _, _, _, ha⟩ | ⟨_, ha⟩ <;> rw [ha] at h <;> simp only at h
      · rw [ite_eq_right (by omega)]; exact ⟨by omega, by omega⟩
      · exact h.2.elim
      · exact h.2.elim
    | start h => unfold BS at h; rcases ha with ⟨_, _, _, ha⟩ | ⟨_, _, _, _, ha⟩ | ⟨_, ha⟩ <;> rw [ha] at h <;> exact h.2.elim
    | fin h => unfold BF at h; rcases ha with ⟨_, _, _, ha⟩ | ⟨_, _, _, _, ha⟩ | ⟨_, ha⟩ <;> rw [ha] at h <;> exact h.2.elim
    | elect _ h | d0 _ _ _ _ _ h | d1 _ _ _ h | ptr _ h => rw [h] at ha; rcases ha with ⟨_, _, _, ha⟩ | ⟨_, _, _, _, ha⟩ | ⟨_, ha⟩ <;> cases ha
  cases h with
  | own hs ha he => exact key hs (.inl ⟨_, _, _, ha⟩)
  | sig hs ha hi he => exact key hs (.inr (.inl ⟨_, _, _, _, ha⟩))
  | com hs ha hc hi he => exact key hs (.inr (.inr ⟨_, ha⟩))

/-- The waits of a thread's steps. -/
theorem wait_entry (hw : w.Ok) (hl : wp t = 0 → ln t = Elected k t.1 (wp t)) (hc : t.1.val = w.blk) (h : w.Due m t) :
    ∃ y ∈ plan t, ∃ s, y.act = .wait w.off (odd m) s ∧ w.Wt m t y ∧ y.n = 64 * w.step m + w.skew := by
  cases w with
  | full c s =>
    obtain ⟨hw1, m', rfl, hg⟩ := h
    simp only [Wd.Ok, Wd.blk] at hw hc
    refine ⟨⟨1, 64 * (8 * m' + s) + 4, 6 + 8 * (8 * m' + s) + (8 * m' + s) / 16 + 2, .wait (fullAt ((8 * m' + s) % 8)) (odd ((8 * m' + s) / 8 + 1)) .cluster⟩, in1 k _ _ _ hw1 (by omega) hg ?_, .cluster, ?_, ⟨rfl, hc, hw1, m', rfl, rfl⟩, by simp only [Wd.step, Wd.skew]; omega⟩
    · unfold step1 step1b; refine List.mem_append_right _ ?_; simp only [List.append_assoc]; exact List.mem_append_left _ (.tail _ (.tail _ (.head _)))
    · simp only [Wd.off]; rw [show (8 * m' + s) % 8 = s by omega, show (8 * m' + s) / 8 = m' by omega]
  | sf c s =>
    obtain ⟨hw1, m', rfl, hg⟩ := h
    simp only [Wd.Ok, Wd.blk] at hw hc
    refine ⟨⟨1, 64 * (8 * m' + s), 6 + 2 * ((8 * m' + s + 3) / 4), .wait (sfAt ((8 * m' + s) % 8)) (odd ((8 * m' + s) / 8 + 1)) .cta⟩, in2 k _ _ _ hw1 hg (.head _), .cta, ?_, ⟨rfl, hc, hw1, m', rfl, rfl⟩, by simp only [Wd.step, Wd.skew]; omega⟩
    simp only [Wd.off]; rw [show (8 * m' + s) % 8 = s by omega, show (8 * m' + s) / 8 = m' by omega]
  | empty c s =>
    obtain ⟨hw1, hg⟩ := h
    simp only [Wd.Ok, Wd.blk] at hw hc
    refine ⟨⟨1, 64 * (8 * m + s), 6, .wait (emptyAt ((8 * m + s) % 8)) (odd ((8 * m + s) / 8)) .cluster⟩, in0 k _ _ _ hw1 (hl hw1) hg (.head _), .cluster, ?_, ⟨rfl, hc, hw1, rfl⟩, by simp only [Wd.step, Wd.skew]; omega⟩
    simp only [Wd.off]; rw [show (8 * m + s) % 8 = s by omega, show (8 * m + s) / 8 = m by omega]
  | tfull c a =>
    obtain ⟨hw1, m', rfl, hg⟩ := h
    simp only [Wd.Ok, Wd.blk] at hw hc
    refine ⟨⟨1, 64 * (8 * (2 * m' + a)), 5 + (if wp t = 4 then 12 else 11) * (8 * (2 * m' + a)), .wait (tfullAt (8 * (2 * m' + a) / 8 % 2)) (odd (8 * (2 * m' + a) / 8 / 2 + 1)) .cta⟩, in3 k _ _ _ (by omega) (r := 8 * (2 * m' + a)) (by omega) ?_, .cta, ?_, ⟨rfl, hc, hw1, m', rfl, rfl⟩, by simp only [Wd.step, Wd.skew]; omega⟩
    · unfold step3
      simp only [show 8 * (2 * m' + a) % 8 = 0 by omega, ↓reduceIte, List.append_assoc]
      exact List.mem_append_left _ (.head _)
    · simp only [Wd.off]; rw [show 8 * (2 * m' + a) / 8 % 2 = a by omega, show 8 * (2 * m' + a) / 8 / 2 = m' by omega]
  | tempty c a =>
    obtain ⟨hw1, hg⟩ := h
    simp only [Wd.Ok, Wd.blk] at hw hc
    refine ⟨⟨1, 64 * (16 * (2 * m + a)), 6 + 8 * (16 * (2 * m + a)) + 16 * (2 * m + a) / 16, .wait (temptyAt (16 * (2 * m + a) / 16 % 2)) (odd (16 * (2 * m + a) / 16 / 2)) .cluster⟩, in1 k _ _ _ hw1 (by omega) (g := 16 * (2 * m + a)) (by omega) ?_, .cluster, ?_, ⟨rfl, hc, hw1, .inl rfl⟩, by simp only [Wd.step, Wd.skew]; omega⟩
    · unfold step1
      simp only [show 16 * (2 * m + a) % 16 = 0 by omega, ↓reduceIte]
      exact List.mem_append_left _ (.head _)
    · simp only [Wd.off]; rw [show 16 * (2 * m + a) / 16 % 2 = a by omega, show 16 * (2 * m + a) / 16 / 2 = m by omega]

/-! ## What a wait of the plan comes before -/

omit W in
theorem Hit.from_ (h : Hit k d runs P ts H t x c' o up a i0) : a = i0 ∨ H.Before i0 a := by
  cases h with
  | own => exact .inl rfl
  | sig hs ha hi he | com hs ha hc hi he => exact .inr (.single (.inl (.inr (.inl (by simp [issueOf, he])))))

/-- A wait earlier in the thread is over before the event. -/
theorem prior {s : Scope} (hw : w.Ok) (hy : x' ∈ plan t) (ha : x'.act = .wait w.off (odd m) s) (hwt : w.Wt m t x') (hs : Seen k d runs P ts t i x r) (hi : H.ev i0 = .own t (t, i) k' y0) (hlt : x'.key (past k t.1) < x.key (past k t.1)) :
    ∃ (q : E) (iq : Nat) (v : Val), (bars k d runs P ts H).wait w m q ∧ iq < i ∧ (∃ r', Seen k d runs P ts t iq x' r') ∧ H.ev q = .own t (t, iq) 1 (.acc ⟨mb t.1 w.off, .read (.strong .acquire s) (.wait (.parity (odd m))) v⟩) ∧ H.po q i0 ∧ H.Before q i0 := by
  obtain ⟨iq, rq, hlt', hsq⟩ := W.past_ hs hy hlt
  have hd := hsq.is
  unfold Is at hd; rw [ha] at hd
  obtain ⟨v, hv⟩ : ∃ v, (rq.own[1]?).bind (·[0]?) = some (.acc ⟨mb t.1 w.off, .read (.strong .acquire s) (.wait (.parity (odd m))) v⟩) := by cases hd; exact ⟨_, rfl⟩
  obtain ⟨q, hq⟩ := W.there hsq hi (.inl hlt') hv
  have hpo := W.po hq hi (.inl hlt')
  exact ⟨q, iq, v, ⟨hw, t, x', s, hwt, iq, rq, v, hsq, ha, hq⟩, hlt', ⟨rq, hsq⟩, hq, hpo, .single (.inl (.inl ⟨.inl (by simp [Exec.blocks, Exec.acc?, hq, Op.blocks]), hpo, .inl (by simp [Exec.acq, Exec.acc?, hq, Op.acq])⟩))⟩

/-- Event `a` comes after a wait for `m` phases of barrier `w`. -/
def After (k : KLaunch) (d : KDecoded) (runs P : Thread k → List Rec) (ts : Thread k → List (Option Entry)) (H : Exec (ids (Thread k) Nat Nat Loc) E) (a : E) (w : Wd) (m : Nat) : Prop := ∃ q, (bars k d runs P ts H).wait w m q ∧ H.Before q a

theorem after_hit (h : Hit k d runs P ts H t x c' o up a i0) (hph : x.ph = 1) (hl : wp t ≤ 1 → ln t = Elected k t.1 (wp t)) (hw : w.Ok) (hc : t.1.val = w.blk) (g : Nat) (hg : w.step m = g)
    (hn : 64 * g + w.skew < x.n) (he : w.Due m t) : After k d runs P ts H a w m := by
  obtain ⟨y, hy, s, ha, hwt, h1⟩ := W.wait_entry hw (fun h => hl (by omega)) hc he
  obtain ⟨i, r, y0, hs, hi⟩ := h.src
  rw [hg] at h1
  obtain ⟨q, -, -, hq, -, -, -, -, hb⟩ := W.prior hw hy ha hwt hs hi (by
    unfold Entry.key; rw [hph, hwt.1]; omega)
  exact ⟨q, hq, h.from_.elim (fun h => h ▸ hb) fun h => hb.trans h⟩

/-- A step of a chain: the wait hears a seat's arrival, which itself comes after a wait. -/
theorem after_step (E1 : (bars k d runs P ts H).Earlier H a) (h : After k d runs P ts H a w m) (j p : Nat) (hj : j < m) (hp : p < w.mode.slots) {w' : Wd} {m' : Nat}
    (next : ∀ (t : Thread k) (x : Entry) (a' i0 : E), w.Ok → w.At j p t x → Hit k d runs P ts H t x w.blk w.off (w.mode.upd p) a' i0 → (wp t ≤ 1 → ln t = Elected k t.1 (wp t)) → After k d runs P ts H a' w' m') : After k d runs P ts H a w' m' := by
  obtain ⟨q, hq, hb⟩ := h
  obtain ⟨a', ha', hb', -⟩ := E1 w m q hq hb j hj p hp
  obtain ⟨t, x, i0, hw, hat, hh, -, hl⟩ := W.arr_upd ha'
  obtain ⟨q', hq', hb''⟩ := next t x a' i0 hw hat hh hl
  exact ⟨q', hq', (hb''.trans hb').trans hb⟩

section
variable {c s : Nat} (E1 : (bars k d runs P ts H).Earlier H a)
include E1

theorem c_empty_full (hs : s < 8) (h : After k d runs P ts H a (.empty c s) (m + 1)) : After k d runs P ts H a (.full (ld c) s) (m + 1) :=
  W.after_step E1 h m 0 (by omega) Nat.one_pos fun t x a' i0 hw hat hh hl => by
    obtain ⟨hph, h1, h2, h3, h4, -⟩ := hat
    obtain ⟨hlt, -⟩ := W.hit_lt hh
    unfold len at hlt; rw [ite_eq_left (by omega)] at hlt
    exact W.after_hit hh hph hl ⟨hs, by unfold ld; omega⟩ (by change t.1.val = ld c; unfold ld at h1 ⊢; omega) (8 * m + s) rfl (by simp only [Wd.skew]; omega) ⟨h2, m, rfl, by omega⟩
theorem c_full_sf {L : Nat} (hs : s < 8) (hL : ld c = L) (h : After k d runs P ts H a (.full L s) (m + 1)) : After k d runs P ts H a (.sf c s) (m + 1) :=
  W.after_step E1 h m (2 + 32 * (c % 2)) (by omega) (by change _ < 70; omega) fun t x a' i0 hw hat hh hl => by
    have h9 : ln t < 32 := Nat.mod_lt _ (by decide)
    obtain ⟨hph, h1, h | h | ⟨j, hj, h⟩⟩ := hat
    · omega
    · obtain ⟨hlt, -⟩ := W.hit_lt hh
      unfold len at hlt; rw [ite_eq_left (by omega)] at hlt
      exact W.after_hit hh hph hl (w := .sf c s) hs (by change t.1.val = c; unfold ld at h1 hL; omega) (8 * m + s) rfl (by simp only [Wd.skew]; omega) ⟨h.1, m, rfl, by omega⟩
    · omega
theorem c_full_empty {L : Nat} (hs : s < 8) (hL : ld c = L) (h : After k d runs P ts H a (.full L s) (m + 1)) : After k d runs P ts H a (.empty c s) m :=
  W.after_step E1 h m (c % 2) (by omega) (by change _ < 70; omega) fun t x a' i0 hw hat hh hl => by
    obtain ⟨hph, h1, h | h | ⟨j, hj, h⟩⟩ := hat
    · obtain ⟨hlt, -⟩ := W.hit_lt hh
      unfold len at hlt; rw [ite_eq_left (by omega)] at hlt
      exact W.after_hit hh hph hl (w := .empty c s) hs (by change t.1.val = c; unfold ld at h1 hL; omega) (8 * m + s) rfl (by simp only [Wd.skew]; omega) ⟨h.1, by omega⟩
    · omega
    · omega
theorem c_sf_empty (hs : s < 8) (h : After k d runs P ts H a (.sf c s) (m + 1)) : After k d runs P ts H a (.empty c s) m :=
  W.after_step E1 h m 0 (by omega) (by simp only [Wd.mode]; split <;> decide) fun t x a' i0 hw hat hh hl => by
    obtain ⟨hph, h1, h2, h | ⟨j, hj, h⟩⟩ := hat
    · obtain ⟨hlt, -⟩ := W.hit_lt hh
      unfold len at hlt; rw [ite_eq_left (by omega)] at hlt
      exact W.after_hit hh hph hl (w := .empty c s) hs h1 (8 * m + s) rfl (by simp only [Wd.skew]; omega) ⟨h2, by omega⟩
    · omega
theorem c_tempty_tfull {L : Nat} (hs : s < 2) (hL : ld c = L) (h : After k d runs P ts H a (.tempty L s) (m + 1)) : After k d runs P ts H a (.tfull c s) (m + 1) :=
  W.after_step E1 h m (128 * (c % 2)) (by omega) (by change _ < 256; omega) fun t x a' i0 hw hat hh hl => by
    have h8 := W.lt8 t; have h9 : wp t = t.2.val / 32 := rfl
    obtain ⟨hph, h1, h2, h3, h4⟩ := hat
    obtain ⟨hlt, -⟩ := W.hit_lt hh
    unfold len at hlt; rw [ite_eq_right (by omega)] at hlt
    exact W.after_hit hh hph hl (w := .tfull c s) hs (by change t.1.val = c; unfold ld at h1 hL; omega) (8 * (2 * m + s)) rfl (by simp only [Wd.skew]; omega) ⟨h2, m, rfl, by omega⟩
theorem c_tfull_tempty (hs : s < 2) (h : After k d runs P ts H a (.tfull c s) (m + 1)) : After k d runs P ts H a (.tempty (ld c) s) m :=
  W.after_step E1 h m 0 (by omega) Nat.one_pos fun t x a' i0 hw hat hh hl => by
    obtain ⟨hph, h1, h2, h3, h4, -⟩ := hat
    obtain ⟨hlt, -⟩ := W.hit_lt hh
    unfold len at hlt; rw [ite_eq_left (by omega)] at hlt
    exact W.after_hit hh hph hl (w := .tempty (ld c) s) ⟨hs, by unfold ld; omega⟩ (by change t.1.val = ld c; unfold ld at h1 ⊢; omega) (16 * (2 * m + s)) rfl (by simp only [Wd.skew]; omega) ⟨h2, by omega⟩
end

/-- **A phase's arrivals come after a wait for the phase before.** -/
theorem reuse (h : (bars k d runs P ts H).arr w (m + 1) p a) (E1 : (bars k d runs P ts H).Earlier H a) : After k d runs P ts H a w (m + 1) := by
  obtain ⟨t, x, i0, hw, hat, hh, -, hl⟩ := W.arr_upd h
  obtain ⟨hlt, hr⟩ := W.hit_lt hh
  unfold len at hlt
  cases w with
  | full L s =>
    have hs := hw.1
    obtain ⟨hph, h1, h | h | ⟨j, hj, h⟩⟩ := hat
    · rw [ite_eq_left (by omega)] at hlt
      have := W.c_empty_full E1 hs (W.after_hit hh hph hl (w := .empty t.1 s) (m := m + 1) hs rfl (8 * (m + 1) + s) rfl (by simp only [Wd.skew]; omega) ⟨h.1, by omega⟩)
      rwa [h1] at this
    · rw [ite_eq_left (by omega)] at hlt
      have := W.c_empty_full E1 hs (W.c_sf_empty E1 hs (W.after_hit hh hph hl (w := .sf t.1 s) (m := m + 1 + 1) hs rfl (8 * (m + 1) + s) rfl (by simp only [Wd.skew]; omega) ⟨h.1, m + 1, rfl, by omega⟩))
      rwa [h1] at this
    · rw [ite_eq_left (by omega)] at hlt
      have := W.c_empty_full E1 hs (W.after_hit hh hph hl (w := .empty t.1 s) (m := m + 1) hs rfl (8 * (m + 1) + s) rfl (by simp only [Wd.skew]; omega) ⟨h.1, by omega⟩)
      rwa [h1] at this
  | sf c s =>
    have hs : s < 8 := hw
    obtain ⟨hph, h1, h2, h⟩ := hat
    rw [ite_eq_left (by omega)] at hlt
    have hn : 64 * (8 * (m + 1) + s) < x.n ∧ x.n < 64 * (8 * (m + 1) + s) + 64 := by rcases h with h | ⟨j, hj, h⟩ <;> omega
    exact W.c_full_sf E1 hs rfl (W.c_empty_full E1 hs (W.after_hit hh hph hl (w := .empty c s) (m := m + 1) hs h1 (8 * (m + 1) + s) rfl (by simp only [Wd.skew]; omega) ⟨h2, by omega⟩))
  | empty c s =>
    have hs : s < 8 := hw
    obtain ⟨hph, h1, h2, h3, h4, -⟩ := hat
    rw [ite_eq_left (by omega)] at hlt
    exact W.c_full_empty E1 hs rfl (W.after_hit hh hph hl (w := .full (ld c) s) (m := m + 1 + 1) ⟨hs, by unfold ld; omega⟩ (by change t.1.val = ld c; unfold ld at h1 ⊢; omega) (8 * (m + 1) + s) rfl (by simp only [Wd.skew]; omega) ⟨h2, m + 1, rfl, by omega⟩)
  | tfull c s =>
    have hs : s < 2 := hw
    obtain ⟨hph, h1, h2, h3, h4, -⟩ := hat
    rw [ite_eq_left (by omega)] at hlt
    exact W.c_tempty_tfull E1 hs rfl (W.after_hit hh hph hl (w := .tempty (ld c) s) (m := m + 1) ⟨hs, by unfold ld; omega⟩ (by change t.1.val = ld c; unfold ld at h1 ⊢; omega) (16 * (2 * (m + 1) + s)) rfl (by simp only [Wd.skew]; omega) ⟨h2, by omega⟩)
  | tempty c s =>
    have hs := hw.1
    obtain ⟨hph, h1, h2, h3, h4⟩ := hat
    rw [ite_eq_right (by omega)] at hlt
    have := W.c_tfull_tempty E1 hs (W.after_hit hh hph hl (w := .tfull t.1 s) (m := m + 1 + 1) hs rfl (8 * (2 * (m + 1) + s)) rfl (by simp only [Wd.skew]; omega) ⟨h2, m + 1, rfl, by omega⟩)
    rwa [h1] at this

theorem wait_lt {q : Bool} {s : Scope} (hs : Seen k d runs P ts t i x r) (ha : x.act = .wait o q s) : (wp t ≤ 2 → x.n / 64 ≤ 16 * its k t.1 + 7) ∧ (wp t = 1 → x.n / 64 ≤ 16 * its k t.1) ∧ (0 < wp t → wp t ≤ 2 → x.n % 64 ≠ 0 ∨ wp t = 2 → x.n / 64 < 16 * its k t.1) ∧ (3 < wp t → x.n / 64 < 8 * its k t.1) := by
  cases stands _ _ _ _ hs.mem with
  | s0 hw _ g hg h => unfold B0 at h; rw [ha] at h; simp only at h; omega
  | d0 hw _ _ j hj h => subst h; simp only; omega
  | s1 hw h2 g hg h => unfold B1 at h; rw [ha] at h; simp only at h; omega
  | d1 hw h2 hn h => subst h; simp only; omega
  | s2 hw g hg h => unfold B2 at h; rw [ha] at h; simp only at h; omega
  | s3 hw r hr h => unfold B3 at h; rw [ha] at h; simp only at h; omega
  | start h => unfold BS at h; rw [ha] at h; exact h.2.elim
  | fin h => unfold BF at h; rw [ha] at h; exact h.2.elim
  | elect _ h | ptr _ h => rw [h] at ha; cases ha

theorem floor {q : E} (h : (bars k d runs P ts H).wait w (m + 2) q) : ∃ q', (bars k d runs P ts H).wait w (m + 1) q' ∧ H.po q' q := by
  obtain ⟨hw, t, x, s, hwt, i, r, v, hs, ha, hq⟩ := h
  obtain ⟨-, -, -, -, -, -, hl⟩ := W.stay_seat hs ha
  have hlt := W.wait_lt hs ha
  have hd : w.Due (m + 1) t ∧ 64 * w.step (m + 1) + w.skew < x.n := by
    obtain ⟨hph, hc, h⟩ := hwt
    cases w <;> simp only [Wd.Due, Wd.step, Wd.skew, Wd.Ok] at hw h ⊢
    · obtain ⟨h1, m', h2, h3⟩ := h; exact ⟨⟨h1, m, rfl, by omega⟩, by omega⟩
    · obtain ⟨h1, m', h2, h3⟩ := h; exact ⟨⟨h1, m, rfl, by omega⟩, by omega⟩
    · exact ⟨⟨h.1, by omega⟩, by omega⟩
    · obtain ⟨h1, m', h2, h3⟩ := h; exact ⟨⟨h1, m, rfl, by omega⟩, by omega⟩
    · exact ⟨⟨h.1, by omega⟩, by omega⟩
  obtain ⟨y, hy, s', hya, hyw, hyn⟩ := W.wait_entry hw hl hwt.2.1 hd.1
  obtain ⟨q', -, -, hq', -, -, -, hpo, -⟩ := W.prior hw hy hya hyw hs hq (by unfold Entry.key; rw [hwt.1, hyw.1]; omega)
  exact ⟨q', hq', hpo⟩

/-- **The barriers' plan keeps the ring's rules.** -/
theorem rules : (bars k d runs P ts H).Rules H where
  finite := by have := W.he.finite_noninitial; exact this
  valid := Wd.valid
  word w h := by
    obtain ⟨e, ⟨m, p, h⟩ | ⟨m, h⟩⟩ := h
    · obtain ⟨t, x, i0, hw, hat, hh, -⟩ := W.arr_upd h
      obtain ⟨i, r, y, hs, hi⟩ := hh.src
      exact (W.word_ hw hs hi hat.1 (Wd.At.ld hw hat)).imp fun _ h => h.1
    · obtain ⟨hw, t, x, s, hwt, i, r, v, hs, ha, hq⟩ := h
      exact (W.word_ hw hs hq hwt.1 (by rw [hwt.2.1])).imp fun _ h => h.1
  bounds h := let ⟨_, _, _, _, _, _, hp, _⟩ := W.arr_upd h; hp
  unique h h' := by
    obtain ⟨t, x, i0, hw, hat, hh, -, hl⟩ := W.arr_upd h
    obtain ⟨t', x', i0', -, hat', hh', -, hl'⟩ := W.arr_upd h'
    obtain ⟨rfl, h1, h2⟩ := W.at_unique hat hat' hl hl' hw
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
    obtain ⟨hw, t, x, s, hwt, i, r, v, hs, ha, hq⟩ := h
    exact .inl ⟨Wd.named _, _, _, _, _, _, _, hq⟩
  reuse h E1 := W.reuse h E1
  floor h _ := W.floor h
end Play
end Lachesis.MoeGemmSecond
