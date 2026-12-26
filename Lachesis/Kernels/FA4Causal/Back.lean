import Kernels.FA4Causal.Turns

/-! # Who arrives has the phase before behind it

Each arrival for a phase comes after a wait for the phase before it, of its own thread or of one it has waited for: so no phase is begun before the last is over and seen to be.
-/

namespace Lachesis.FA4Causal
open Front Flow

/-- The order of places in a thread. -/
def Place.lt (a b : Place) : Prop := a.1 < b.1 ∨ a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)
theorem Entry.lt_place {x y : Entry} : x.lt y ↔ x.place.lt y.place := Iff.rfl
macro "plt" : tactic => `(tactic| (simp only [Place.lt, Entry.place, true_and, lt_irrefl, false_or]; first | omega | (split_ifs <;> omega)))

variable {k : KLaunch} {q : Call} {c : Nat} {W : World} {w l w' l' : Nat}

/-- A thread at place `pl` has behind it a wait for `m` phases of `wd`: its own, or one that is behind an arrival that it has waited for. -/
inductive Past (k : KLaunch) (q : Call) (c : Nat) (W : World) (wd : Wd) (m : Nat) : Nat → Nat → Place → Prop
  | here {w l pl en} (h : Waits_ k q c W w l wd m en) (hlt : en.place.lt pl) : Past k q c W wd m w l pl
  | hop {w l pl en wd2 m2 n2 p2} (h : Waits_ k q c W w l wd2 m2 en) (hlt : en.place.lt pl) (hn : n2 < m2) (hp : p2 < wd2.mode.slots) (hb : ∀ w' l' pl', w' < 16 → l' < 32 → Arrives_ k q c W w' l' wd2 n2 p2 pl' → Past k q c W wd m w' l' pl') : Past k q c W wd m w l pl

theorem slot0 (wd : Wd) : 0 < wd.mode.slots := by cases wd <;> simp only [Wd.mode, Exec.Ring.Mode.slots] <;> omega

/-- The block of keys number `r`. -/
theorem K_split : ∀ {T r : Nat}, r < W.K k q c T → ∃ t j, t < T ∧ j < W.n k q c t ∧ W.K k q c t + j = r
  | 0, r, h => by simp [World.K, cum] at h
  | T + 1, r, h => by
    rw [K_succ] at h
    rcases Nat.lt_or_ge r (W.K k q c T) with h1 | h1
    · obtain ⟨t, j, h2, h3⟩ := K_split h1; exact ⟨t, j, by omega, h3⟩
    · exact ⟨T, r - W.K k q c T, by omega, by omega, by omega⟩
theorem K_split' {T r : Nat} (h0 : 1 ≤ r) (h : r ≤ W.K k q c T) : ∃ t j, t < T ∧ 1 ≤ j ∧ j ≤ W.n k q c t ∧ W.K k q c t + j = r := by
  obtain ⟨t, j, h1, h2, h3⟩ := K_split (k := k) (q := q) (c := c) (W := W) (T := T) (r := r - 1) (by omega)
  exact ⟨t, j + 1, h1, by omega, by omega, by omega⟩
theorem K_top {t T j : Nat} (ht : t < T) (hj : j ≤ W.n k q c t) : W.K k q c t + j ≤ W.K k q c T := by have := K_lt (k := k) (q := q) (c := c) (W := W) ht; omega
theorem K_pos (k : KLaunch) (q : Call) (c : Nat) (W : World) (t : Nat) : 1 ≤ t → 1 ≤ W.K k q c t := fun h => by have := K_lt (k := k) (q := q) (c := c) (W := W) (show 0 < t from h); have := n_pos (k := k) (q := q) (c := c) (W := W) 0; omega

/-- Before the scores of a block of keys are committed the last one's probabilities were waited for. -/
theorem sc_after {u n p : Nat} {pl : Place} (h : Arrives_ k q c W w l (.sc u) (n + 1) p pl) : u < 2 ∧ (∃ en, Waits_ k q c W w l (.rd u) (n + 1) en ∧ en.place.lt pl) ∧ ∃ en, Waits_ k q c W w l (.tl u) (n + 1) en ∧ en.place.lt pl := by
  obtain ⟨t, j, rfl, hl, hu, ht, hj, rfl, hn, rfl⟩ := h.inv
  refine ⟨hu, ?_⟩
  have h1 := n_pos (k := k) (q := q) (c := c) (W := W) t
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · obtain ⟨t0, rfl⟩ : ∃ t0, t = t0 + 1 := ⟨t - 1, by rcases t with _ | t <;> [(simp [World.K, cum] at hn); omega]⟩
    rw [Nat.add_zero, K_succ] at hn
    rw [hn]
    have h2 := n_pos (k := k) (q := q) (c := c) (W := W) t0
    refine ⟨⟨_, Waits_.rd rfl (by omega) h2 le_rfl hu, ?_⟩, ⟨_, Waits_.tl rfl (by omega) h2 le_rfl hu, ?_⟩⟩ <;> plt
  · rw [hn]; refine ⟨⟨_, .rd rfl ht hj0 hj.le hu, ?_⟩, ⟨_, .tl rfl ht hj0 hj.le hu, ?_⟩⟩ <;> plt

/-- Before a warp of scores is at a round of its barrier it has waited for the readings of the last. -/
theorem hd_before {t j n : Nat} (hw : w < 8) (ht : t < W.T) (hj : j ≤ W.n k q c t) (hn : n + 1 = W.K k q c t + t + j) {s : Nat} (hs : 1 ≤ s) : ∃ en, Waits_ k q c W w l (.hd (w / 4)) (n + 1) en ∧ en.place.lt (t + 1, j, s) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [hn]; exact ⟨_, .hd0 hw ht, by plt⟩
  · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have : n + 1 = W.K k q c t + j + t + 1 := by omega
    rw [this]; exact ⟨_, .hd hw ht (by omega), by plt⟩

/-- The round of its barrier behind which a warp says that it has read. -/
theorem bar_before {t j u : Nat} (hw : 8 ≤ w ∧ w < 12) (ht : t < W.T) (hj : j ≤ W.n k q c t) (hu : u < 2) {s : Nat} (hs : if j = 0 then 2 * u < s else 50 * u < s) : ∃ en, Waits_ k q c W w l (.bar (w - 8 + 4 * u)) (W.K k q c t + t + j + 1) en ∧ en.place.lt (t + 1, j, s) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [ite_eq_left rfl] at hs; exact ⟨_, .bar0 hw ht hu, by plt⟩
  · rw [ite_eq_right (by omega)] at hs; exact ⟨_, .bar hw ht hj0 hj hu, by plt⟩

/-- What a round of `bar z` brings: its warp of scores, at the same block of keys. -/
theorem bar_at {z t j : Nat} (hz : z < 8) {pl : Place} (hw : w < 16) (hl : l < 32) (h : Arrives_ k q c W w l (.bar z) (W.K k q c t + t + j) 0 pl) (hj : j ≤ W.n k q c t) : w = z ∧ pl = (t + 1, j, if j < W.n k q c t then 8 else 2) := by
  obtain ⟨t', j', ht', hj', hn, ⟨h1, rfl, h3, rfl⟩ | ⟨h1, h2, h3, -⟩⟩ := h.inv
  · rcases K_cmp k q c W t t' with ⟨h0, h9⟩ | rfl | ⟨h0, h9⟩ <;> [omega; skip; omega]
    obtain rfl : j = j' := by omega
    exact ⟨rfl, rfl⟩
  · omega

/-- **An arrival for a phase comes after a wait for the one before.** -/
theorem Arrives_.past (hw : w < 16) (hl : l < 32) {wd : Wd} {n p : Nat} {pl : Place} (h : Arrives_ k q c W w l wd (n + 1) p pl) : Past k q c W wd (n + 1) w l pl := by
  have h1 := h.inv
  cases wd <;> simp only [ArrivesInv] at h1
  case qF u =>
    obtain ⟨rfl, h2, h3, ⟨h4, h5, rfl⟩ | ⟨h4, rfl, h6, rfl⟩⟩ := h1
    · exact .here (.qF rfl h4 h3) (by plt)
    · rw [h4]; exact .here (.qFE rfl) (by plt)
  case kF s =>
    obtain ⟨t, j, a, rfl, h2, h3, h4, h5, h6, rfl, h8, rfl⟩ := h1
    rw [h8]; exact .here (.kF rfl h3 h4 h5) (by plt)
  case an =>
    obtain ⟨rfl, h2, h3⟩ := h1
    refine .hop (.nt rfl h2) (by rcases h3 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> plt) (Nat.lt_succ_self n) (p2 := 0) (slot0 _) fun w' l' pl' hw' hl' h' => ?_
    obtain ⟨h4, h5, rfl⟩ := h'.inv
    exact .here (.an h4) (by plt)
  case nt =>
    obtain ⟨h2, h3, rfl⟩ := h1
    refine .hop (.an h2) (by plt) (Nat.lt_succ_self _) (p2 := 0) (slot0 _) fun w' l' pl' hw' hl' h' => ?_
    obtain ⟨rfl, h5, ⟨h6, h7, rfl⟩ | ⟨h6, -⟩⟩ := h'.inv
    · exact .here (.nt rfl h5) (by plt)
    · cases h6
  case qU u =>
    obtain ⟨rfl, h2, h3, h4, h5, rfl⟩ := h1
    have := n_pos (k := k) (q := q) (c := c) (W := W) (n + 1)
    refine .hop (.qFm rfl h4 h3) (by plt) (Nat.lt_succ_self _) (p2 := 0) (slot0 _) fun w' l' pl' hw' hl' h' => ?_
    obtain ⟨rfl, h5, h6, ⟨h7, h8, rfl⟩ | ⟨h7, -⟩⟩ := h'.inv
    · exact .here (.qU rfl h7 h3) (by plt)
    · omega
  case kU s =>
    obtain ⟨t, j, rfl, h2, h3, h4, ⟨h5, h6, h7, rfl⟩ | ⟨h5, h5', h6, h7, rfl⟩⟩ := h1
    · refine .hop (.kFm rfl h3 h5) (by plt) (Nat.lt_succ_self _) (p2 := 0) (slot0 _) fun w' l' pl' hw' hl' h' => ?_
      obtain ⟨t', j', a', rfl, h9, h10, h11, h12, h13, h14, h15, rfl⟩ := h'.inv
      rw [h6, h14, h7, h15]; exact .here (.kU rfl h10 h11 h12) (by plt)
    · refine .hop (.vFm rfl h3 h5 h5') (by plt) (Nat.lt_succ_self _) (p2 := 0) (slot0 _) fun w' l' pl' hw' hl' h' => ?_
      obtain ⟨t', j', a', rfl, h9, h10, h11, h12, h13, h14, h15, rfl⟩ := h'.inv
      rw [h6, h14, h7, h15]; exact .here (.kU rfl h10 h11 h12) (by plt)
  case sc u =>
    obtain ⟨hu, ⟨en, h2, h3⟩, -⟩ := sc_after h
    refine .hop h2 h3 (Nat.lt_succ_self _) (p2 := 0) (slot0 _) fun w' l' pl' hw' hl' h' => ?_
    obtain ⟨t, j, h4, rfl, h6, h7, h8, h9, rfl⟩ | ⟨h4, h5, h6, h7, -⟩ := h'.inv
    · rw [h8]; exact .here (.sc h4 h6 h7) (by plt)
    · omega
  case tl u =>
    obtain ⟨t, j, h2, h3, rfl, h4, h5, h6, h7, rfl⟩ := h1
    refine .hop (.sc h2 h4 h5) (by plt) (Nat.lt_succ_self _) (p2 := 0) (slot0 _) fun w' l' pl' hw' hl' h' => ?_
    rw [← h6] at h'
    obtain ⟨-, -, en, h8, h9⟩ := sc_after h'
    exact .here h8 h9
  case rd u =>
    rcases h1 with ⟨t, j, h2, rfl, h4, h5, h6, h7, rfl⟩ | ⟨h2, h3, h4, h5, ⟨h6, -⟩ | ⟨t, j, h6, h7, h8, h9, rfl⟩⟩
    · refine .hop (.sc h2 h4 h5) (by plt) (Nat.lt_succ_self _) (p2 := 0) (slot0 _) fun w' l' pl' hw' hl' h' => ?_
      rw [← h6] at h'
      obtain ⟨-, ⟨en, h8, h9⟩, -⟩ := sc_after h'
      exact .here h8 h9
    · cases h6
    · rcases Nat.lt_or_ge j (W.n k q c t) with hj | hj
      · obtain ⟨en, h10, h11⟩ := bar_before (k := k) (q := q) (c := c) (W := W) (l := l) ⟨h2, h3⟩ h6 h8 h4 (s := 50 * u + 28) (by rw [ite_eq_right (by omega)]; omega)
        rw [ite_eq_left hj]
        refine .hop h10 h11 (Nat.lt_succ_self _) (p2 := 0) (slot0 _) fun w' l' pl' hw' hl' h' => ?_
        obtain ⟨h12, rfl⟩ := bar_at (by omega) hw' hl' h' h8
        have hu : w' / 4 = u := by omega
        rw [ite_eq_left hj]
        refine .hop (.sc (by omega) h6 hj) (by plt) (Nat.lt_succ_self _) (p2 := 0) (slot0 _) fun w2 l2 pl2 hw2 hl2 h13 => ?_
        rw [← h9, hu] at h13
        obtain ⟨-, ⟨en, h14, h15⟩, -⟩ := sc_after h13
        exact .here h14 h15
      · obtain rfl : j = W.n k q c t := by omega
        rw [ite_eq_right (by omega)]
        refine .hop (.sd ⟨h2, h3⟩ h6 h4) (by plt) (Nat.lt_succ_self _) (p2 := 0) (slot0 _) fun w' l' pl' hw' hl' h' => ?_
        obtain ⟨rfl, -, -, -, -, rfl⟩ := h'.inv
        rw [h9]; exact .here (.rd rfl h6 h7 le_rfl h4) (by plt)
  case sd u =>
    obtain ⟨rfl, h2, h3, h4, h5, rfl⟩ := h1
    have h0 := n_pos (k := k) (q := q) (c := c) (W := W) (n + 1)
    refine .hop (.rd (j := 1) rfl h4 le_rfl h0 h3) (by plt) (Nat.lt_succ_self _) (p2 := 128) (show 128 < 256 + 0 by omega) fun w' l' pl' hw' hl' h' => ?_
    have h9 := K_pos k q c W (n + 1) (by omega)
    obtain ⟨t, j, h6, -, -, -, -, h7, -⟩ | ⟨h6, h7, -, h8, ⟨h10, -⟩ | ⟨t, j, h10, h11, h12, h13, rfl⟩⟩ := h'.inv
    · omega
    · omega
    · rw [K_succ] at h13
      have hn1 := n_pos (k := k) (q := q) (c := c) (W := W) n
      rcases K_cmp k q c W n t with ⟨h0, h14⟩ | rfl | ⟨h0, h14⟩ <;> [omega; skip; omega]
      obtain rfl : j = W.n k q c n := by omega
      exact .here (.sd ⟨h6, h7⟩ h10 h3) (by plt)
  case hd u =>
    obtain ⟨t, j, h2, h3, h4, h5, h6, h7, h8, rfl⟩ := h1
    obtain ⟨en, h10, h11⟩ := bar_before (k := k) (q := q) (c := c) (W := W) (l := l) ⟨h2, h3⟩ h5 h6 h4 (s := if j = 0 then 1 + 2 * u else 50 * u + if j < W.n k q c t then 2 else 3) (by split_ifs <;> omega)
    refine .hop h10 h11 (Nat.lt_succ_self _) (p2 := 0) (slot0 _) fun w' l' pl' hw' hl' h' => ?_
    obtain ⟨h12, rfl⟩ := bar_at (by omega) hw' hl' h' h6
    obtain ⟨en, h13, h14⟩ := hd_before (k := k) (q := q) (c := c) (W := W) (w := w') (l := l') (by omega) h5 h6 h7 (s := if j < W.n k q c t then 8 else 2) (by split_ifs <;> omega)
    rw [show w' / 4 = u by omega] at h13
    exact .here h13 h14
  case ly u =>
    obtain ⟨h2, h3, h4, h5, h6, rfl⟩ := h1
    refine .hop (.sn ⟨h2, h3⟩ h5 h4) (by plt) (Nat.lt_succ_self _) (p2 := 0) (slot0 _) fun w' l' pl' hw' hl' h' => ?_
    obtain ⟨rfl, -, h7, -, rfl⟩ := h'.inv
    exact .here (.ly rfl h7 h4) (by plt)
  case sn u =>
    obtain ⟨rfl, h3, h4, h5, rfl⟩ := h1
    refine .hop (.ly rfl h4 h3) (by plt) (Nat.lt_succ_self _) (p2 := 0) (slot0 _) fun w' l' pl' hw' hl' h' => ?_
    obtain ⟨h6, h7, -, h8, -, rfl⟩ := h'.inv
    exact .here (.sn ⟨h6, h7⟩ h8 h3) (by plt)
  case bar z =>
    obtain ⟨t, j, h2, h3, h4, ⟨h5, rfl, h7, rfl⟩ | ⟨h5, h6, h7, a, h8, rfl, rfl⟩⟩ := h1
    · obtain ⟨en, h13, h14⟩ := hd_before (k := k) (q := q) (c := c) (W := W) (l := l) h5 h2 h3 h4 (s := if j < W.n k q c t then 8 else 2) (by split_ifs <;> omega)
      refine .hop h13 h14 (Nat.lt_succ_self _) (p2 := 32 * (z % 4)) (show 32 * (z % 4) < 128 + 0 by omega) fun w' l' pl' hw' hl' h' => ?_
      obtain ⟨t', j', h8, h9, h10, h11, h12, h15, h16, rfl⟩ := h'.inv
      obtain ⟨en', h17, h18⟩ := bar_before (k := k) (q := q) (c := c) (W := W) (l := l') ⟨h8, h9⟩ h11 h12 h10 (s := if j' = 0 then 1 + 2 * (z / 4) else 50 * (z / 4) + if j' < W.n k q c t' then 2 else 3) (by split_ifs <;> omega)
      rw [← h15, show w' - 8 + 4 * (z / 4) = z by omega] at h17
      exact .here h17 h18
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · obtain ⟨t0, rfl⟩ : ∃ t0, t = t0 + 1 := ⟨t - 1, by rcases t with _ | t <;> [(simp [World.K, cum] at h4); omega]⟩
        have h0 := n_pos (k := k) (q := q) (c := c) (W := W) t0
        rw [K_succ] at h4
        rw [show n + 1 = W.K k q c t0 + t0 + W.n k q c t0 + 1 by omega]
        exact .here (.bar ⟨h5, h6⟩ (by omega) h0 le_rfl h8) (by plt)
      · obtain ⟨en, h17, h18⟩ := bar_before (k := k) (q := q) (c := c) (W := W) (l := l) (j := j - 1) ⟨h5, h6⟩ h2 (by omega) h8 (s := 100) (by split_ifs <;> omega)
        rw [show n + 1 = W.K k q c t + t + (j - 1) + 1 by omega]
        exact .here h17 (by simp only [Place.lt] at h18 ⊢; omega)

theorem Waits_.at_eq {wd wd' : Wd} {m m' : Nat} {en : Entry} (h : Waits_ k q c W w l wd m en) (h1 : wd = wd') (h2 : m = m') : Waits_ k q c W w l wd' m' en := h1 ▸ h2 ▸ h

/-- The copies of keys and values, one by one: the loader's waits for copy `i`, warp 12's for it. -/
theorem kf14 {i : Nat} (hw : w = 14) (hi : i < 2 * W.K k q c W.T) : ∃ t j a, t < W.T ∧ j < W.n k q c t ∧ a < 2 ∧ i = 2 * (W.K k q c t + j) + a := by
  obtain ⟨t, j, h1, h2, h3⟩ := K_split (k := k) (q := q) (c := c) (W := W) (T := W.T) (r := i / 2) (by omega)
  exact ⟨t, j, i % 2, h1, h2, by omega, by omega⟩
theorem kf12 {i : Nat} (hw : w = 12) (hi : i < 2 * W.K k q c W.T) : ∃ en r, Waits_ k q c W w l (.kF (i % 3)) (i / 3 + 1) en ∧ ∃ t j, en.t = t + 1 ∧ en.j = j ∧ t < W.T ∧ j ≤ W.n k q c t ∧ r = W.K k q c t + j ∧ (i = 2 * r ∧ j < W.n k q c t ∧ en.s = (if j = 0 then 2 else 20) ∨ i + 1 = 2 * r ∧ 1 ≤ j ∧ en.s = if j < W.n k q c t then 0 else 4) := by
  rcases Nat.mod_two_eq_zero_or_one i with h0 | h0
  · obtain ⟨t, j, h1, h2, h3⟩ := K_split (k := k) (q := q) (c := c) (W := W) (T := W.T) (r := i / 2) (by omega)
    exact ⟨_, i / 2, (Waits_.kFm hw h1 h2).at_eq (by congr 1; omega) (by omega), t, j, rfl, rfl, h1, h2.le, h3.symm, .inl ⟨by omega, h2, rfl⟩⟩
  · obtain ⟨t, j, h1, h2, h2', h3⟩ := K_split' (k := k) (q := q) (c := c) (W := W) (T := W.T) (r := (i + 1) / 2) (by omega) (by omega)
    exact ⟨_, (i + 1) / 2, (Waits_.vFm hw h1 h2 h2').at_eq (by congr 1; omega) (by omega), t, j, rfl, rfl, h1, h2', h3.symm, .inr ⟨by omega, h2, rfl⟩⟩

/-- **A thread waits for the phases of a barrier one after another.** -/
theorem Waits_.floor {wd : Wd} {m : Nat} {en : Entry} (hb : wd.isBar = false) (h : Waits_ k q c W w l wd (m + 2) en) : ∃ en', Waits_ k q c W w l wd (m + 1) en' ∧ en'.place.lt en.place := by
  generalize hm : m + 2 = m2 at h
  cases h with
  | @an t ht => obtain rfl : t = m + 1 := by omega
                exact ⟨_, .an (by omega), by plt⟩
  | @nt t hw ht => subst hm; exact ⟨_, .nt hw (by omega), by plt⟩
  | ntE hw => rw [← hm]; exact ⟨_, .nt hw (by omega), by plt⟩
  | @kF t j a hw ht hj ha =>
    have := K_top (k := k) (q := q) (c := c) ht hj.le
    obtain ⟨t', j', a', h1, h2, h3, h4⟩ := kf14 (k := k) (q := q) (c := c) (W := W) (i := 2 * (W.K k q c t + j) + a - 3) hw (by omega)
    refine ⟨_, (Waits_.kF hw h1 h2 h3).at_eq (by congr 1; omega) (by omega), ?_⟩
    rcases K_cmp k q c W t t' with ⟨h0, h9⟩ | rfl | ⟨h0, h9⟩ <;> plt
  | @kU t j a hw ht hj ha =>
    have := K_top (k := k) (q := q) (c := c) ht hj.le
    obtain ⟨t', j', a', h1, h2, h3, h4⟩ := kf14 (k := k) (q := q) (c := c) (W := W) (i := 2 * (W.K k q c t + j) + a - 3) hw (by omega)
    refine ⟨_, (Waits_.kU hw h1 h2 h3).at_eq (by congr 1; omega) (by omega), ?_⟩
    rcases K_cmp k q c W t t' with ⟨h0, h9⟩ | rfl | ⟨h0, h9⟩ <;> plt
  | @kUE a hw ha =>
    obtain ⟨t', j', a', h1, h2, h3, h4⟩ := kf14 (k := k) (q := q) (c := c) (W := W) (i := 2 * W.K k q c W.T + a - 3) hw (by omega)
    exact ⟨_, (Waits_.kU hw h1 h2 h3).at_eq (by congr 1; omega) (by omega), by plt⟩
  | @qF t u hw ht hu => subst hm; exact ⟨_, .qF hw (by omega) hu, by plt⟩
  | @qU t u hw ht hu => subst hm; exact ⟨_, .qU hw (by omega) hu, by plt⟩
  | qFE hw => rw [← hm]; exact ⟨_, .qF hw (by omega) (by omega), by plt⟩
  | qUE hw => rw [← hm]; exact ⟨_, .qU hw (by omega) (by omega), by plt⟩
  | @qFm t u hw ht hu => obtain rfl : t = m + 1 := by omega
                         exact ⟨_, .qFm hw (by omega) hu, by plt⟩
  | @kFm t j hw ht hj =>
    have := K_top (k := k) (q := q) (c := c) ht hj.le
    obtain ⟨en, r, h1, t', j', h2, h3, h4, h5, h6, h7⟩ := kf12 (k := k) (q := q) (c := c) (W := W) (l := l) (i := 2 * (W.K k q c t + j) - 3) hw (by omega)
    refine ⟨en, h1.at_eq (by congr 1; omega) (by omega), ?_⟩
    have h8 : en.place = (t' + 1, j', en.s) := by simp only [Entry.place, h2, h3]
    rw [h8]
    rcases K_cmp k q c W t t' with ⟨h0, h9⟩ | rfl | ⟨h0, h9⟩ <;> plt
  | @vFm t j hw ht h1' hj =>
    have := K_top (k := k) (q := q) (c := c) ht hj
    obtain ⟨en, r, h1, t', j', h2, h3, h4, h5, h6, h7⟩ := kf12 (k := k) (q := q) (c := c) (W := W) (l := l) (i := 2 * (W.K k q c t + j) - 1 - 3) hw (by omega)
    refine ⟨en, h1.at_eq (by congr 1; omega) (by omega), ?_⟩
    have h8 : en.place = (t' + 1, j', en.s) := by simp only [Entry.place, h2, h3]
    rw [h8]
    rcases K_cmp k q c W t t' with ⟨h0, h9⟩ | rfl | ⟨h0, h9⟩ <;> plt
  | @rd t j u hw ht h1 hj hu =>
    have := K_top (k := k) (q := q) (c := c) ht hj
    obtain ⟨t', j', h2, h3, h4, h5⟩ := K_split' (k := k) (q := q) (c := c) (W := W) (T := W.T) (r := m + 1) (by omega) (by omega)
    refine ⟨_, (Waits_.rd hw h2 h3 h4 hu).at_eq rfl h5, ?_⟩
    rcases K_cmp k q c W t t' with ⟨h0, h9⟩ | rfl | ⟨h0, h9⟩ <;> plt
  | @tl t j u hw ht h1 hj hu =>
    have := K_top (k := k) (q := q) (c := c) ht hj
    obtain ⟨t', j', h2, h3, h4, h5⟩ := K_split' (k := k) (q := q) (c := c) (W := W) (T := W.T) (r := m + 1) (by omega) (by omega)
    refine ⟨_, (Waits_.tl hw h2 h3 h4 hu).at_eq rfl h5, ?_⟩
    rcases K_cmp k q c W t t' with ⟨h0, h9⟩ | rfl | ⟨h0, h9⟩ <;> plt
  | @hd0 t hw ht =>
    obtain ⟨t0, rfl⟩ : ∃ t0, t = t0 + 1 := ⟨t - 1, by rcases t with _ | t <;> [(simp [World.K, cum] at hm); omega]⟩
    have h0 := n_pos (k := k) (q := q) (c := c) (W := W) t0
    rw [K_succ] at hm
    exact ⟨_, (Waits_.hd (t := t0) (j := W.n k q c t0 - 1) hw (by omega) (by omega)).at_eq rfl (by omega), by plt⟩
  | hdE hw =>
    obtain ⟨t0, h1⟩ : ∃ t0, W.T = t0 + 1 := ⟨W.T - 1, by rcases Nat.eq_zero_or_pos W.T with h | h <;> [(rw [h] at hm; simp [World.K, cum] at hm); omega]⟩
    have h0 := n_pos (k := k) (q := q) (c := c) (W := W) t0
    rw [h1, K_succ] at hm
    exact ⟨_, (Waits_.hd (t := t0) (j := W.n k q c t0 - 1) hw (by omega) (by omega)).at_eq rfl (by omega), by plt⟩
  | @hd t j hw ht hj =>
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact ⟨_, (Waits_.hd0 hw ht).at_eq rfl (by omega), by plt⟩
    · exact ⟨_, (Waits_.hd (j := j - 1) hw ht (by omega)).at_eq rfl (by omega), by plt⟩
  | @sc t j hw ht hj =>
    have := K_top (k := k) (q := q) (c := c) ht hj.le
    obtain ⟨t', j', h2, h3, h5⟩ := K_split (k := k) (q := q) (c := c) (W := W) (T := W.T) (r := m) (by omega)
    refine ⟨_, (Waits_.sc hw h2 h3).at_eq rfl (by omega), ?_⟩
    rcases K_cmp k q c W t t' with ⟨h0, h9⟩ | rfl | ⟨h0, h9⟩ <;> plt
  | bar0 | bar => cases hb
  | @sd t u hw ht hu => obtain rfl : t = m + 1 := by omega
                        exact ⟨_, .sd hw (by omega) hu, by plt⟩
  | @sn t u hw ht hu => subst hm; exact ⟨_, .sn hw (by omega) hu, by plt⟩
  | snE hw => rw [← hm]; exact ⟨_, .sn hw (by omega) (by omega), by plt⟩
  | @ly t u hw ht hu => obtain rfl : t = m + 1 := by omega
                        exact ⟨_, .ly hw (by omega) hu, by plt⟩
end Lachesis.FA4Causal
