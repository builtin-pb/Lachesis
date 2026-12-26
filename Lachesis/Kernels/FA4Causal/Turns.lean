import Kernels.FA4Causal.Sync

/-! # The arithmetic of the phases

One entry for each seat of each phase, one phase and seat for each entry; and who arrives for a phase of a barrier has the one before behind it (`Back`), by the barriers of the tiles themselves.
-/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {q : Call} {c : Nat} {W : World} {w l w' l' : Nat}

theorem K_succ (t : Nat) : W.K k q c (t + 1) = W.K k q c t + W.n k q c t := rfl
theorem K_mono {t t' : Nat} (h : t ≤ t') : W.K k q c t ≤ W.K k q c t' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [K_succ]; omega
theorem K_lt {t t' : Nat} (h : t < t') : W.K k q c t + W.n k q c t ≤ W.K k q c t' := by rw [← K_succ]; exact K_mono h

/-- Two tiles compared, with what that says of the blocks before them. -/
theorem K_cmp (k : KLaunch) (q : Call) (c : Nat) (W : World) (t t' : Nat) : (t < t' ∧ W.K k q c t + W.n k q c t ≤ W.K k q c t') ∨ t = t' ∨ (t' < t ∧ W.K k q c t' + W.n k q c t' ≤ W.K k q c t) := by
  rcases Nat.lt_trichotomy t t' with h | h | h
  · exact .inl ⟨h, K_lt h⟩
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨h, K_lt h⟩)

theorem Arrives_.ok (hw : w < 16) (hl : l < 32) (hL : ∀ w, W.lead w < 32) {wd : Wd} {n p : Nat} {pl : Place} (h : Arrives_ k q c W w l wd n p pl) : wd.Ok ∧ p < wd.mode.slots := by
  cases h <;> simp only [Wd.Ok, Wd.mode, Exec.Ring.Mode.slots, List.length_nil, List.length_cons] <;> (try omega)
  all_goals (first | exact ⟨trivial, by omega⟩ | exact ⟨Nat.mod_lt _ (by decide), by omega⟩)

theorem Waits_.ok (hw : w < 16) {wd : Wd} {m : Nat} {x : Entry} (h : Waits_ k q c W w l wd m x) : wd.Ok := by
  cases h <;> simp only [Wd.Ok] <;> first | trivial | omega | exact Nat.mod_lt _ (by decide)

/-- Who arrives, by the barrier. -/
def ArrivesInv (k : KLaunch) (q : Call) (c : Nat) (W : World) (w l : Nat) (n p : Nat) (pl : Place) : Wd → Prop
  | .kF s => ∃ t j a, w = 14 ∧ l = W.lead 14 ∧ t < W.T ∧ j < W.n k q c t ∧ a < 2 ∧ p < 3 ∧ s = (2 * (W.K k q c t + j) + a) % 3 ∧ n = (2 * (W.K k q c t + j) + a) / 3 ∧ pl = (t + 1, j, 30 * a + 3 + 2 * p)
  | .qF u => w = 14 ∧ l = W.lead 14 ∧ u < 2 ∧ (n < W.T ∧ p < 3 ∧ pl = (n + 1, 0, 13 + 10 * u + 2 * p) ∨ n = W.T ∧ u = 1 ∧ p = 0 ∧ pl = (W.T + 1, 0, 7))
  | .an => w = 14 ∧ n < W.T ∧ (p = 0 ∧ l = 0 ∧ pl = (n + 1, W.n k q c n, 1) ∨ p = 1 ∧ l = W.lead 14 ∧ pl = (n + 1, W.n k q c n, 3))
  | .nt => n < W.T ∧ p = 32 * w + l ∧ pl = (n + 1, (ansAt w (W.n k q c n)).1, (ansAt w (W.n k q c n)).2 + 3)
  | .sc u => ∃ t j, w = 12 ∧ l = W.lead 12 ∧ u < 2 ∧ t < W.T ∧ j < W.n k q c t ∧ p = 0 ∧ n = W.K k q c t + j ∧ pl = (t + 1, j, if j = 0 then 21 + 20 * u else 33 + 32 * u)
  | .kU s => ∃ t j, w = 12 ∧ l = W.lead 12 ∧ t < W.T ∧ p = 0 ∧ ((j < W.n k q c t ∧ s = 2 * (W.K k q c t + j) % 3 ∧ n = 2 * (W.K k q c t + j) / 3 ∧ pl = (t + 1, j, if j = 0 then 43 else 67)) ∨
      (1 ≤ j ∧ j ≤ W.n k q c t ∧ s = (2 * (W.K k q c t + j) - 1) % 3 ∧ n = (2 * (W.K k q c t + j) - 1) / 3 ∧ pl = (t + 1, j, if j < W.n k q c t then 53 else 47)))
  | .qU u => w = 12 ∧ l = W.lead 12 ∧ u < 2 ∧ n < W.T ∧ p = 0 ∧ pl = (n + 1, W.n k q c n, 1 + 2 * u)
  | .sd u => w = 12 ∧ l = W.lead 12 ∧ u < 2 ∧ n < W.T ∧ p = 0 ∧ pl = (n + 1, W.n k q c n, 25 + 20 * u)
  | .rd u => (∃ t j, w < 8 ∧ u = w / 4 ∧ t < W.T ∧ j < W.n k q c t ∧ n = W.K k q c t + j ∧ p = 32 * (w % 4) + l ∧ pl = (t + 1, j, 14)) ∨
      (8 ≤ w ∧ w < 12 ∧ u < 2 ∧ p = 128 + 32 * (w % 4) + l ∧ (n = 0 ∧ pl = (0, 30, 3 + 2 * u) ∨ ∃ t j, t < W.T ∧ 1 ≤ j ∧ j ≤ W.n k q c t ∧ n = W.K k q c t + j ∧ pl = (t + 1, j, 50 * u + if j < W.n k q c t then 28 else 43)))
  | .tl u => ∃ t j, w < 8 ∧ l = W.lead w ∧ u = w / 4 ∧ t < W.T ∧ j < W.n k q c t ∧ n = W.K k q c t + j ∧ p = w % 4 ∧ pl = (t + 1, j, 22)
  | .hd u => ∃ t j, 8 ≤ w ∧ w < 12 ∧ u < 2 ∧ t < W.T ∧ j ≤ W.n k q c t ∧ n = W.K k q c t + t + j ∧ p = 32 * (w % 4) + l ∧ pl = (t + 1, j, if j = 0 then 1 + 2 * u else 50 * u + if j < W.n k q c t then 2 else 3)
  | .ly u => 8 ≤ w ∧ w < 12 ∧ u < 2 ∧ n < W.T ∧ p = 32 * (w % 4) + l ∧ pl = (n + 1, W.n k q c n, 50 * u + 44)
  | .sn u => w = 13 ∧ u < 2 ∧ n < W.T ∧ p = l ∧ pl = (n + 1, 0, 10 + 3 * u)
  | .bar z => ∃ t j, t < W.T ∧ j ≤ W.n k q c t ∧ n = W.K k q c t + t + j ∧ ((w < 8 ∧ z = w ∧ p = l ∧ pl = (t + 1, j, if j < W.n k q c t then 8 else 2)) ∨
      (8 ≤ w ∧ w < 12 ∧ p = 32 + l ∧ ∃ a, a < 2 ∧ z = w - 8 + 4 * a ∧ pl = (t + 1, j, if j = 0 then 2 * a else 50 * a)))

theorem Arrives_.inv {wd : Wd} {n p : Nat} {pl : Place} (h : Arrives_ k q c W w l wd n p pl) : ArrivesInv k q c W w l n p pl wd := by
  cases h with
  | nt ht => exact ⟨ht, rfl, rfl⟩
  | @kF t j a p hw hl ht hj ha hp => subst hw; exact ⟨t, j, a, rfl, hl, ht, hj, ha, hp, rfl, rfl, rfl⟩
  | qF hw hl ht hu hp => subst hw; exact ⟨rfl, hl, hu, .inl ⟨ht, hp, rfl⟩⟩
  | qFE hw hl => subst hw; exact ⟨rfl, hl, by omega, .inr ⟨rfl, rfl, rfl, rfl⟩⟩
  | an hw hl ht => exact ⟨hw, ht, .inl ⟨rfl, hl, rfl⟩⟩
  | ask hw hl ht => subst hw; exact ⟨rfl, ht, .inr ⟨rfl, hl, rfl⟩⟩
  | @sc t j u hw hl ht hj hu => subst hw; exact ⟨t, j, rfl, hl, hu, ht, hj, rfl, rfl, rfl⟩
  | @kU t j hw hl ht hj => subst hw; exact ⟨t, j, rfl, hl, ht, rfl, .inl ⟨hj, rfl, rfl, rfl⟩⟩
  | @vU t j hw hl ht h1 hj => subst hw; exact ⟨t, j, rfl, hl, ht, rfl, .inr ⟨h1, hj, rfl, rfl, rfl⟩⟩
  | qU hw hl ht hu => subst hw; exact ⟨rfl, hl, hu, ht, rfl, rfl⟩
  | sd hw hl ht hu => subst hw; exact ⟨rfl, hl, hu, ht, rfl, rfl⟩
  | @rd t j hw ht hj => exact .inl ⟨t, j, hw, rfl, ht, hj, rfl, rfl, rfl⟩
  | @tl t j hw hl ht hj => exact ⟨t, j, hw, hl, rfl, ht, hj, rfl, rfl, rfl⟩
  | @bar t j hw ht hj => exact ⟨t, j, ht, hj, rfl, .inl ⟨hw, rfl, rfl, rfl⟩⟩
  | rd0 hw hu => exact .inr ⟨hw.1, hw.2, hu, rfl, .inl ⟨rfl, rfl⟩⟩
  | @rd' t j u hw ht h1 hj hu => exact .inr ⟨hw.1, hw.2, hu, rfl, .inr ⟨t, j, ht, h1, hj, rfl, rfl⟩⟩
  | @hd0 t u hw ht hu => exact ⟨t, 0, hw.1, hw.2, hu, ht, Nat.zero_le _, rfl, rfl, rfl⟩
  | @hd t j u hw ht h1 hj hu => exact ⟨t, j, hw.1, hw.2, hu, ht, hj, rfl, rfl, by rw [ite_eq_right (show ¬j = 0 by omega)]⟩
  | @bar0' t a hw ht ha => exact ⟨t, 0, ht, Nat.zero_le _, rfl, .inr ⟨hw.1, hw.2, rfl, a, ha, rfl, rfl⟩⟩
  | @bar' t j a hw ht h1 hj ha => exact ⟨t, j, ht, hj, rfl, .inr ⟨hw.1, hw.2, rfl, a, ha, rfl, by rw [ite_eq_right (show ¬j = 0 by omega)]⟩⟩
  | ly hw ht hu => exact ⟨hw.1, hw.2, hu, ht, rfl, rfl⟩
  | sn hw ht hu => exact ⟨hw, hu, ht, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
/-- A seat of a phase is one thread's, at one place. -/
theorem Arrives_.uniq (hw : w < 16) (hw' : w' < 16) (hl : l < 32) (hl' : l' < 32) {wd : Wd} {n p : Nat} {pl pl' : Place} (h : Arrives_ k q c W w l wd n p pl) (h' : Arrives_ k q c W w' l' wd n p pl') : w = w' ∧ l = l' ∧ pl = pl' := by
  have h := h.inv; have h' := h'.inv
  cases wd <;> simp only [ArrivesInv] at h h'
  case kF s =>
    obtain ⟨t, j, a, h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩ := h
    obtain ⟨t', j', a', h1', h2', h3', h4', h5', h6', h7', h8', rfl⟩ := h'
    rcases K_cmp k q c W t t' with ⟨h0, h9⟩ | rfl | ⟨h0, h9⟩
    · omega
    · obtain rfl : j = j' := by omega
      obtain rfl : a = a' := by omega
      exact ⟨by omega, by omega, rfl⟩
    · omega
  case kU s =>
    obtain ⟨t, j, h1, h2, h3, h4, h5⟩ := h
    obtain ⟨t', j', h1', h2', h3', h4', h5'⟩ := h'
    refine ⟨by omega, by omega, ?_⟩
    rcases h5 with ⟨h6, h7, h8, rfl⟩ | ⟨h6, h6b, h7, h8, rfl⟩ <;> rcases h5' with ⟨h6', h7', h8', rfl⟩ | ⟨h6', h6b', h7', h8', rfl⟩ <;> rcases K_cmp k q c W t t' with ⟨h0, h9⟩ | rfl | ⟨h0, h9⟩ <;> first
      | (exfalso; omega)
      | (obtain rfl : j = j' := by omega
         rfl)
  case sc u =>
    obtain ⟨t, j, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := h
    obtain ⟨t', j', h1', h2', h3', h4', h5', h6', h7', rfl⟩ := h'
    refine ⟨by omega, by omega, ?_⟩
    rcases K_cmp k q c W t t' with ⟨h0, h9⟩ | rfl | ⟨h0, h9⟩ <;> [omega; skip; omega]
    obtain rfl : j = j' := by omega
    rfl
  case tl u =>
    obtain ⟨t, j, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := h
    obtain ⟨t', j', h1', h2', h3', h4', h5', h6', h7', rfl⟩ := h'
    obtain rfl : w = w' := by omega
    refine ⟨rfl, by omega, ?_⟩
    rcases K_cmp k q c W t t' with ⟨h0, h9⟩ | rfl | ⟨h0, h9⟩ <;> [omega; skip; omega]
    obtain rfl : j = j' := by omega
    rfl
  case hd u =>
    obtain ⟨t, j, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := h
    obtain ⟨t', j', h1', h2', h3', h4', h5', h6', h7', rfl⟩ := h'
    obtain rfl : w = w' := by omega
    refine ⟨rfl, by omega, ?_⟩
    rcases K_cmp k q c W t t' with ⟨h0, h9⟩ | rfl | ⟨h0, h9⟩ <;> [omega; skip; omega]
    obtain rfl : j = j' := by omega
    rfl
  case bar z =>
    obtain ⟨t, j, h1, h2, h3, h4⟩ := h
    obtain ⟨t', j', h1', h2', h3', h4'⟩ := h'
    rcases K_cmp k q c W t t' with ⟨h0, h9⟩ | rfl | ⟨h0, h9⟩ <;> [omega; skip; omega]
    obtain rfl : j = j' := by omega
    rcases h4 with ⟨h5, h6, h7, rfl⟩ | ⟨h5, h6, h7, a, h8, h9, rfl⟩ <;> rcases h4' with ⟨h5', h6', h7', rfl⟩ | ⟨h5', h6', h7', a', h8', h9', rfl⟩
    · exact ⟨by omega, by omega, rfl⟩
    · omega
    · omega
    · obtain rfl : a = a' := by omega
      exact ⟨by omega, by omega, rfl⟩
  case rd u =>
    rcases h with ⟨t, j, h1, h2, h3, h4, h5, h6, rfl⟩ | ⟨h1, h2, h3, h4, ⟨h5, rfl⟩ | ⟨t, j, h5, h6, h7, h8, rfl⟩⟩ <;> rcases h' with ⟨t', j', h1', h2', h3', h4', h5', h6', rfl⟩ | ⟨h1', h2', h3', h4', ⟨h5', rfl⟩ | ⟨t', j', h5', h6', h7', h8', rfl⟩⟩ <;> (try (exfalso; omega))
    · obtain rfl : w = w' := by omega
      refine ⟨rfl, by omega, ?_⟩
      rcases K_cmp k q c W t t' with ⟨h0, h9⟩ | rfl | ⟨h0, h9⟩ <;> [omega; skip; omega]
      obtain rfl : j = j' := by omega
      rfl
    · exact ⟨by omega, by omega, rfl⟩
    · refine ⟨by omega, by omega, ?_⟩
      rcases K_cmp k q c W t t' with ⟨h0, h9⟩ | rfl | ⟨h0, h9⟩ <;> [omega; skip; omega]
      obtain rfl : j = j' := by omega
      rfl
  case an =>
    obtain ⟨h1, h2, h3⟩ := h; obtain ⟨h1', h2', h3'⟩ := h'
    rcases h3 with ⟨h4, h5, rfl⟩ | ⟨h4, h5, rfl⟩ <;> rcases h3' with ⟨h4', h5', rfl⟩ | ⟨h4', h5', rfl⟩ <;> first | (exfalso; omega) | exact ⟨by omega, by omega, rfl⟩
  case nt =>
    obtain ⟨h1, h2, rfl⟩ := h; obtain ⟨h1', h2', rfl⟩ := h'
    obtain rfl : w = w' := by omega
    exact ⟨rfl, by omega, rfl⟩
  case qF u =>
    obtain ⟨h1, h2, h3, h4⟩ := h; obtain ⟨h1', h2', h3', h4'⟩ := h'
    rcases h4 with ⟨h4, h5, rfl⟩ | ⟨h4, h5, h6, rfl⟩ <;> rcases h4' with ⟨h4', h5', rfl⟩ | ⟨h4', h5', h6', rfl⟩ <;> first | (exfalso; omega) | exact ⟨by omega, by omega, rfl⟩
  case qU u | sd u => obtain ⟨h1, h2, h3, h4, h5, rfl⟩ := h; obtain ⟨h1', h2', h3', h4', h5', rfl⟩ := h'; exact ⟨by omega, by omega, rfl⟩
  case ly u => obtain ⟨h1, h2, h3, h4, h5, rfl⟩ := h; obtain ⟨h1', h2', h3', h4', h5', rfl⟩ := h'; obtain rfl : w = w' := by omega
               exact ⟨rfl, by omega, rfl⟩
  case sn u => obtain ⟨h1, h2, h3, h4, rfl⟩ := h; obtain ⟨h1', h2', h3', h4', rfl⟩ := h'; exact ⟨by omega, by omega, rfl⟩

set_option maxHeartbeats 1000000 in
/-- An entry takes one seat of one phase of a barrier. -/
theorem Arrives_.fun_ (hw : w < 16) {wd : Wd} {n p n' p' : Nat} {pl : Place} (h : Arrives_ k q c W w l wd n p pl) (h' : Arrives_ k q c W w l wd n' p' pl) : n = n' ∧ p = p' := by
  have h := h.inv; have h' := h'.inv
  cases wd <;> simp only [ArrivesInv] at h h'
  case kF s =>
    obtain ⟨t, j, a, h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩ := h
    obtain ⟨t', j', a', h1', h2', h3', h4', h5', h6', h7', h8', e⟩ := h'
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, rfl, e3⟩ := e
    obtain rfl : t = t' := by omega
    omega
  case kU s =>
    obtain ⟨t, j, h1, h2, h3, h4, h5⟩ := h
    obtain ⟨t', j', h1', h2', h3', h4', h5'⟩ := h'
    refine ⟨?_, by omega⟩
    rcases h5 with ⟨h6, h7, h8, rfl⟩ | ⟨h6, h6b, h7, h8, rfl⟩ <;> rcases h5' with ⟨h6', h7', h8', e⟩ | ⟨h6', h6b', h7', h8', e⟩ <;> simp only [Prod.mk.injEq] at e <;> obtain ⟨e1, rfl, e3⟩ := e <;> obtain rfl : t = t' := by omega
    · omega
    · split_ifs at e3 <;> omega
    · split_ifs at e3 <;> omega
    · omega
  case sc u | tl u | hd u =>
    obtain ⟨t, j, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := h
    obtain ⟨t', j', h1', h2', h3', h4', h5', h6', h7', e⟩ := h'
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, rfl, e3⟩ := e
    obtain rfl : t = t' := by omega
    omega
  case bar z =>
    obtain ⟨t, j, h1, h2, h3, h4⟩ := h
    obtain ⟨t', j', h1', h2', h3', h4'⟩ := h'
    rcases h4 with ⟨h5, h6, h7, rfl⟩ | ⟨h5, h6, h7, a, h8, h9, rfl⟩ <;> rcases h4' with ⟨h5', h6', h7', e⟩ | ⟨h5', h6', h7', a', h8', h9', e⟩ <;> (try (exfalso; omega)) <;> simp only [Prod.mk.injEq] at e <;> obtain ⟨e1, rfl, e3⟩ := e <;> obtain rfl : t = t' := by omega
    all_goals omega
  case rd u =>
    rcases h with ⟨t, j, h1, h2, h3, h4, h5, h6, rfl⟩ | ⟨h1, h2, h3, h4, ⟨h5, rfl⟩ | ⟨t, j, h5, h6, h7, h8, rfl⟩⟩ <;> rcases h' with ⟨t', j', h1', h2', h3', h4', h5', h6', e⟩ | ⟨h1', h2', h3', h4', ⟨h5', e⟩ | ⟨t', j', h5', h6', h7', h8', e⟩⟩ <;> simp only [Prod.mk.injEq] at e <;> (try (exfalso; omega))
    · obtain ⟨e1, rfl, e3⟩ := e; obtain rfl : t = t' := by omega
      omega
    · omega
    · obtain ⟨e1, rfl, e3⟩ := e; obtain rfl : t = t' := by omega
      omega
  case an =>
    obtain ⟨h1, h2, h3⟩ := h; obtain ⟨h1', h2', h3'⟩ := h'
    rcases h3 with ⟨h4, h5, rfl⟩ | ⟨h4, h5, rfl⟩ <;> rcases h3' with ⟨h4', h5', e⟩ | ⟨h4', h5', e⟩ <;> simp only [Prod.mk.injEq] at e <;> omega
  case nt => obtain ⟨h1, h2, rfl⟩ := h; obtain ⟨h1', h2', e⟩ := h'; simp only [Prod.mk.injEq] at e; omega
  case qF u =>
    obtain ⟨h1, h2, h3, h4⟩ := h; obtain ⟨h1', h2', h3', h4'⟩ := h'
    rcases h4 with ⟨h4, h5, rfl⟩ | ⟨h4, h5, h6, rfl⟩ <;> rcases h4' with ⟨h4', h5', e⟩ | ⟨h4', h5', h6', e⟩ <;> simp only [Prod.mk.injEq] at e <;> omega
  case qU u | sd u | ly u => obtain ⟨h1, h2, h3, h4, h5, rfl⟩ := h; obtain ⟨h1', h2', h3', h4', h5', e⟩ := h'; simp only [Prod.mk.injEq] at e; omega
  case sn u => obtain ⟨h1, h2, h3, h4, rfl⟩ := h; obtain ⟨h1', h2', h3', h4', e⟩ := h'; simp only [Prod.mk.injEq] at e; omega
end Lachesis.FA4Causal
