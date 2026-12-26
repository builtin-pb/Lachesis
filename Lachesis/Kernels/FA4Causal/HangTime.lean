import Kernels.FA4Causal.Back
import Kernels.FA4Causal.Each

/-! # In what order the threads of a block come to their waits

Each entry has a time, so that what a wait asks for is done by entries of smaller time: so the first wait of all that is never over has all it asks for. And who arrives for the next phase of a barrier has behind it what each thread does that waited for this one.
-/

namespace Lachesis.FA4Causal
open Front Flow

variable {k : KLaunch} {q : Call} {c : Nat} {W : World} {w l w' l' : Nat}

/-! ## Times -/

/-- Within a block of keys: the loader, warp 12, the softmax up to its barrier, warps 8 to 11, the softmax, the storer, warp 15. -/
def slotOf (w s : Nat) : Nat := if w = 14 then s else if w = 12 then 100 + s else if w < 8 then (if s ≤ 8 then 200 + s else 500 + s) else if w < 12 then 300 + s else if w = 13 then 600 + s else 700 + s
/-- When a thread of warp `w` comes to a place: warps 13 and 15 at a tile's end, warp 12 to its last lines after all others. -/
def tau (k : KLaunch) (q : Call) (c : Nat) (W : World) (w : Nat) (p : Place) : Nat :=
  if p.1 = 0 then 100 * p.2.1 + p.2.2 else 1000 * (W.K k q c (p.1 - 1) + (p.1 - 1) + (if (w = 13 ∨ w = 15) ∧ p.1 ≤ W.T then W.n k q c (p.1 - 1) else p.2.1) + (if w = 12 ∧ p.1 = W.T + 1 then 1 else 0) + 10) + slotOf w p.2.2

/-- How far the numbers of a place go. -/
def Rng (k : KLaunch) (q : Call) (c : Nat) (W : World) (w : Nat) (x : Entry) : Prop :=
  x.t = 0 ∧ x.j ≤ 30 ∧ x.s ≤ 5 ∨ (∃ t, x.t = t + 1 ∧ t < W.T ∧ x.j ≤ W.n k q c t ∧ x.s ≤ 105 ∧ ((w < 8 ∨ 12 ≤ w) → x.s ≤ 90) ∧ ((w = 13 ∨ w = 15) → x.j = 0)) ∨ x.t = W.T + 1 ∧ x.j = 0 ∧ x.s ≤ 7

theorem inits_len : inits.length = 14 ∧ ∀ a ∈ inits, a.2.1.length ≤ 3 := by decide

set_option maxHeartbeats 4000000 in
theorem rng (hw : w < 16) : Each (Rng k q c W w) (prog k q c W w l) := by
  refine each_prog hw ?_ ?_ ?_ ?_ ?_ ?_
  · unfold start; each
    all_goals first
      | exact .inl ⟨rfl, by simp, by simp⟩
      | (rename_i a i h _; have := (List.getElem?_eq_some_iff.1 h).1; rw [inits_len.1] at this; exact .inl ⟨rfl, by simp only; omega, by simp⟩)
      | (rename_i a i h _ _ j h'
         have h1 := (List.getElem?_eq_some_iff.1 h).1; rw [inits_len.1] at h1
         have h2 := inits_len.2 _ (List.mem_of_getElem? h)
         have h3 := (List.getElem?_eq_some_iff.1 h').1
         exact .inl ⟨rfl, by simp only at h2 h3 ⊢; omega, by simp only at h2 h3 ⊢; omega⟩)
  · intro h; unfold start0; each
    all_goals exact .inl ⟨rfl, by simp, by simp⟩
  · intro h h'; unfold start8; each
    all_goals exact .inl ⟨rfl, by simp, by simp⟩
  · intro h; unfold start12; each
    all_goals exact .inl ⟨rfl, by simp, by simp⟩
  · intro t ht m
    have n1 := n_pos (k := k) (q := q) (c := c) (W := W) t
    unfold step
    split_ifs with h1 h2 h3 h4 h5
    · unfold step0 part0 soft answer; each
      all_goals exact .inr (.inl ⟨t, rfl, ht, by simp only; omega, by simp, by simp, by omega⟩)
    · unfold step8 part8 scale_ again layOut answer; each
      all_goals refine .inr (.inl ⟨t, rfl, ht, by simp only; omega, ?_, by omega, by omega⟩)
      all_goals first
        | (simp; done)
        | (rename_i h; have := (List.getElem?_eq_some_iff.1 h).1; simp only [List.length_cons, List.length_nil] at this ⊢; omega)
    · unfold step12 part12 weigh eight six done_ answer; each
      all_goals exact .inr (.inl ⟨t, rfl, ht, by simp only; omega, by simp, by simp, by omega⟩)
    · unfold step13 answer; each
      all_goals exact .inr (.inl ⟨t, rfl, ht, by simp, by simp, by simp, fun _ => rfl⟩)
    · unfold step14 part14 bring bringQ answer; each
      all_goals exact .inr (.inl ⟨t, rfl, ht, by simp only; omega, by simp, by simp, by omega⟩)
    · unfold step15 answer; each
      all_goals exact .inr (.inl ⟨t, rfl, ht, by simp, by simp, by simp, fun _ => rfl⟩)
  · unfold fin; split_ifs
    · unfold fin0; each
      all_goals exact .inr (.inr ⟨rfl, rfl, by simp⟩)
    · unfold fin8; each
      all_goals exact .inr (.inr ⟨rfl, rfl, by simp⟩)
    · unfold fin12; each
      all_goals exact .inr (.inr ⟨rfl, rfl, by simp⟩)
    · unfold fin14; each
      all_goals exact .inr (.inr ⟨rfl, rfl, by simp⟩)
    · exact .nil

theorem slotOf_lt {w s : Nat} (h : s ≤ 105) (h' : w < 8 ∨ 12 ≤ w → s ≤ 90) : slotOf w s < 1000 := by unfold slotOf; split_ifs <;> omega
theorem slotOf_mono {w s s' : Nat} (h : s < s') : slotOf w s < slotOf w s' := by unfold slotOf; split_ifs <;> omega
theorem tau_tile {t j s : Nat} (ht : t < W.T) : tau k q c W w (t + 1, j, s) = 1000 * (W.K k q c t + t + (if w = 13 ∨ w = 15 then W.n k q c t else j) + 10) + slotOf w s := by
  unfold tau
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, show t + 1 ≤ W.T from ht, and_true, show ¬t + 1 = W.T + 1 by omega, and_false, Nat.add_zero]
theorem tau_fin {j s : Nat} : tau k q c W w (W.T + 1, j, s) = 1000 * (W.K k q c W.T + W.T + j + (if w = 12 then 1 else 0) + 10) + slotOf w s := by
  unfold tau
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, show ¬W.T + 1 ≤ W.T by omega, and_true, and_false]
theorem tau_pre {j s : Nat} : tau k q c W w (0, j, s) = 100 * j + s := rfl

/-- **Times go up along a thread.** -/
theorem tau_lt (hw : w < 16) {x y : Entry} (hx : x ∈ prog k q c W w l) (hy : y ∈ prog k q c W w l') (h : x.lt y) : tau k q c W w x.place < tau k q c W w y.place := by
  have h1 := (rng hw).all x hx; have h2 := (rng hw).all y hy
  obtain ⟨xt, xj, xs, xa⟩ := x; obtain ⟨yt, yj, ys, ya⟩ := y
  unfold Rng at h1 h2; unfold Entry.lt at h; simp only [Entry.place] at *
  have hm : xs < ys → slotOf w xs < slotOf w ys := slotOf_mono
  rcases h1 with ⟨rfl, a1, a2⟩ | ⟨t, rfl, a1, a2, a3, a4, a5⟩ | ⟨rfl, rfl, a1⟩ <;> rcases h2 with ⟨rfl, b1, b2⟩ | ⟨t', rfl, b1, b2, b3, b4, b5⟩ | ⟨rfl, rfl, b1⟩
  · rw [tau_pre, tau_pre]; omega
  · rw [tau_pre, tau_tile b1]; omega
  · rw [tau_pre, tau_fin]; omega
  · omega
  · have := slotOf_lt a3 a4
    rw [tau_tile a1, tau_tile b1]
    rcases K_cmp k q c W t t' with ⟨g1, g2⟩ | rfl | ⟨g1, g2⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · omega
  · have := slotOf_lt a3 a4
    have := K_lt (k := k) (q := q) (c := c) (W := W) a1
    rw [tau_tile a1, tau_fin]
    split_ifs <;> omega
  · omega
  · omega
  · rw [tau_fin, tau_fin]; omega

/-! ## What a wait asks for is done by smaller times -/

/-- Phase `n` of a barrier is one of the block's. -/
def Within (k : KLaunch) (q : Call) (c : Nat) (W : World) (n : Nat) : Wd → Prop
  | .qF _ | .qU _ | .sd _ | .ly _ | .sn _ | .an | .nt => n < W.T
  | .kF s | .kU s => 3 * n + s < 2 * W.K k q c W.T
  | .sc _ | .rd _ | .tl _ => n < W.K k q c W.T
  | .hd _ | .bar _ => n < W.K k q c W.T + W.T

theorem Waits_.due {wd : Wd} {n : Nat} {en : Entry} (h : Waits_ k q c W w l wd (n + 1) en) : Within k q c W n wd := by
  generalize hm : n + 1 = m at h
  cases h <;> simp only [Within]
  case kF ht hj ha | kU ht hj ha => have := K_lt (k := k) (q := q) (c := c) (W := W) ht; omega
  case kFm ht hj | sc ht hj | hd ht hj => have := K_lt (k := k) (q := q) (c := c) (W := W) ht; omega
  case vFm ht h1 hj | rd ht h1 hj _ | tl ht h1 hj _ | bar ht h1 hj _ => have := K_top (k := k) (q := q) (c := c) ht hj; omega
  case hd0 ht | bar0 ht _ => have := K_lt (k := k) (q := q) (c := c) (W := W) ht; omega
  all_goals omega

theorem K_split2 : ∀ {T r : Nat}, r < W.K k q c T + T → ∃ t j, t < T ∧ j ≤ W.n k q c t ∧ W.K k q c t + t + j = r
  | 0, r, h => by simp [World.K, cum] at h
  | T + 1, r, h => by
    rw [K_succ] at h
    rcases Nat.lt_or_ge r (W.K k q c T + T) with h1 | h1
    · obtain ⟨t, j, h2, h3⟩ := K_split2 h1; exact ⟨t, j, by omega, h3⟩
    · exact ⟨T, r - (W.K k q c T + T), by omega, by omega, by omega⟩

theorem Arrives_.at_eq {wd wd' : Wd} {n n' p p' : Nat} {pl : Place} (h : Arrives_ k q c W w l wd n p pl) (h1 : wd = wd') (h2 : n = n') (h3 : p = p') : Arrives_ k q c W w l wd' n' p' pl := h1 ▸ h2 ▸ h3 ▸ h

/-- **Each seat of a phase is some lane's.** -/
theorem seat_ex (hL : ∀ w, W.lead w < 32) {wd : Wd} {n p : Nat} (hO : wd.Ok) (hD : Within k q c W n wd) (hp : p < wd.mode.slots) : ∃ w l pl, w < 16 ∧ l < 32 ∧ Arrives_ k q c W w l wd n p pl := by
  cases wd <;> simp only [Wd.mode, Exec.Ring.Mode.slots, List.length_nil, List.length_cons, Within, Wd.Ok] at hp hD hO
  case qF u => exact ⟨14, _, _, by omega, hL 14, .qF rfl rfl hD hO (by omega)⟩
  case qU u => obtain rfl : p = 0 := by omega
               exact ⟨12, _, _, by omega, hL 12, .qU rfl rfl hD hO⟩
  case kF s =>
    obtain ⟨t, j, a, h1, h2, h3, h4⟩ := kf14 (k := k) (q := q) (c := c) (W := W) (w := 14) (i := 3 * n + s) rfl hD
    exact ⟨14, _, _, by omega, hL 14, (Arrives_.kF rfl rfl h1 h2 h3 (show p < 3 by omega)).at_eq (by congr 1; omega) (by omega) rfl⟩
  case kU s =>
    obtain rfl : p = 0 := by omega
    rcases Nat.mod_two_eq_zero_or_one (3 * n + s) with h0 | h0
    · obtain ⟨t, j, h1, h2, h3⟩ := K_split (k := k) (q := q) (c := c) (W := W) (T := W.T) (r := (3 * n + s) / 2) (by omega)
      exact ⟨12, _, _, by omega, hL 12, (Arrives_.kU rfl rfl h1 h2).at_eq (by congr 1; omega) (by omega) rfl⟩
    · obtain ⟨t, j, h1, h2, h2', h3⟩ := K_split' (k := k) (q := q) (c := c) (W := W) (T := W.T) (r := (3 * n + s + 1) / 2) (by omega) (by omega)
      exact ⟨12, _, _, by omega, hL 12, (Arrives_.vU rfl rfl h1 h2 h2').at_eq (by congr 1; omega) (by omega) rfl⟩
  case sc u =>
    obtain rfl : p = 0 := by omega
    obtain ⟨t, j, h1, h2, rfl⟩ := K_split hD
    exact ⟨12, _, _, by omega, hL 12, .sc rfl rfl h1 h2 hO⟩
  case rd u =>
    by_cases h8 : p < 128
    · obtain ⟨t, j, h1, h2, h3⟩ := K_split hD
      exact ⟨4 * u + p / 32, p % 32, _, by omega, by omega, (Arrives_.rd (by omega) h1 h2).at_eq (by congr 1; omega) h3 (by omega)⟩
    · by_cases h0 : n = 0
      · subst h0
        exact ⟨8 + (p - 128) / 32, p % 32, _, by omega, by omega, (Arrives_.rd0 (by omega) hO).at_eq rfl rfl (by omega)⟩
      · obtain ⟨t, j, h1, h2, h2', h3⟩ := K_split' (k := k) (q := q) (c := c) (W := W) (T := W.T) (r := n) (by omega) hD.le
        exact ⟨8 + (p - 128) / 32, p % 32, _, by omega, by omega, (Arrives_.rd' (by omega) h1 h2 h2' hO).at_eq rfl h3 (by omega)⟩
  case tl u =>
    obtain ⟨t, j, h1, h2, h3⟩ := K_split hD
    exact ⟨4 * u + p, _, _, by omega, hL _, (Arrives_.tl (by omega) rfl h1 h2).at_eq (by congr 1; omega) h3 (by omega)⟩
  case sd u => obtain rfl : p = 0 := by omega
               exact ⟨12, _, _, by omega, hL 12, .sd rfl rfl hD hO⟩
  case hd u =>
    obtain ⟨t, j, h1, h2, h3⟩ := K_split2 hD
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨8 + p / 32, p % 32, _, by omega, by omega, (Arrives_.hd0 (by omega) h1 hO).at_eq rfl h3 (by omega)⟩
    · exact ⟨8 + p / 32, p % 32, _, by omega, by omega, (Arrives_.hd (by omega) h1 hj h2 hO).at_eq rfl h3 (by omega)⟩
  case ly u => exact ⟨8 + p / 32, p % 32, _, by omega, by omega, (Arrives_.ly (by omega) hD hO).at_eq rfl rfl (by omega)⟩
  case sn u => exact ⟨13, p, _, by omega, by omega, .sn rfl hD hO⟩
  case an =>
    rcases show p = 0 ∨ p = 1 by omega with rfl | rfl
    · exact ⟨14, 0, _, by omega, by omega, .an rfl rfl hD⟩
    · exact ⟨14, _, _, by omega, hL 14, .ask rfl rfl hD⟩
  case nt => exact ⟨p / 32, p % 32, _, by omega, by omega, (Arrives_.nt hD).at_eq rfl rfl (by omega)⟩
  case bar z =>
    obtain ⟨t, j, h1, h2, h3⟩ := K_split2 hD
    by_cases h8 : p < 32
    · exact ⟨z, p, _, by omega, h8, (Arrives_.bar hO h1 h2).at_eq rfl h3 rfl⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact ⟨8 + z % 4, p - 32, _, by omega, by omega, (Arrives_.bar0' (a := z / 4) (by omega) h1 (by omega)).at_eq (by congr 1; omega) h3 (by omega)⟩
      · exact ⟨8 + z % 4, p - 32, _, by omega, by omega, (Arrives_.bar' (a := z / 4) (by omega) h1 hj h2 (by omega)).at_eq (by congr 1; omega) h3 (by omega)⟩

theorem slotAt14 (s : Nat) : slotOf 14 s = s := rfl
theorem slotAt12 (s : Nat) : slotOf 12 s = 100 + s := rfl
theorem slotAt13 (s : Nat) : slotOf 13 s = 600 + s := rfl
theorem slotAt15 (s : Nat) : slotOf 15 s = 700 + s := rfl
theorem slotAt8 {w s : Nat} (h : 8 ≤ w ∧ w < 12) : slotOf w s = 300 + s := by unfold slotOf; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h.2]
theorem slotAtS {w s : Nat} (h : w < 8) : slotOf w s = if s ≤ 8 then 200 + s else 500 + s := by unfold slotOf; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]

/-- An earlier tile's entries come before a later one's, and before the last lines. -/
theorem tau_early {t t' j j' s s' : Nat} (ht : t ≤ W.T) (hj : j' ≤ W.n k q c t') (h : t' < t) (hs : slotOf w' s' < 1000) : tau k q c W w' (t' + 1, j', s') < tau k q c W w (t + 1, j, s) := by
  have h1 := K_lt (k := k) (q := q) (c := c) (W := W) h
  rw [tau_tile (show t' < W.T by omega)]
  rcases Nat.lt_or_eq_of_le ht with ht | rfl
  · rw [tau_tile ht]; split_ifs <;> omega
  · rw [tau_fin]; split_ifs <;> omega
/-- In one tile an earlier block of keys, or an earlier slot, comes before. -/
theorem tau_in {t j j' s s' : Nat} (ht : t < W.T) (h1 : ¬(w' = 13 ∨ w' = 15)) (h2 : ¬(w = 13 ∨ w = 15)) (h : j' < j ∧ slotOf w' s' < 1000 ∨ j' = j ∧ slotOf w' s' < slotOf w s) : tau k q c W w' (t + 1, j', s') < tau k q c W w (t + 1, j, s) := by
  rw [tau_tile ht, tau_tile ht, ite_eq_right h1, ite_eq_right h2]; omega
/-- What warps 13 and 15 do in a tile stands at its end. -/
theorem tau_end {t j j' s s' : Nat} (ht : t < W.T) (hj : j' ≤ W.n k q c t) (h1 : ¬(w' = 13 ∨ w' = 15)) (h2 : w = 13 ∨ w = 15) (h : slotOf w' s' < slotOf w s) : tau k q c W w' (t + 1, j', s') < tau k q c W w (t + 1, j, s) := by
  rw [tau_tile ht, tau_tile ht, ite_eq_right h1, ite_eq_left h2]; omega

theorem ans_at {w n : Nat} (hw : w < 16) : w = 14 ∧ ansAt w n = (n, 4) ∨ w = 12 ∧ ansAt w n = (n, 48) ∨ w < 8 ∧ ansAt w n = (n, 3) ∨ (8 ≤ w ∧ w < 12) ∧ ansAt w n = (n, 102) ∨ w = 13 ∧ ansAt w n = (0, 14) ∨ w = 15 ∧ ansAt w n = (0, 0) := by
  rcases show w = 14 ∨ w = 12 ∨ w < 8 ∨ (8 ≤ w ∧ w < 12) ∨ w = 13 ∨ w = 15 by omega with rfl | rfl | h | h | rfl | rfl
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨h, by unfold ansAt; split_ifs <;> first | rfl | omega⟩))
  · exact .inr (.inr (.inr (.inl ⟨h, by unfold ansAt; split_ifs <;> first | rfl | omega⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))

/-- Closes a comparison of slots. -/
macro "slt" : tactic => `(tactic| ((try simp only [slotAt14, slotAt12, slotAt13, slotAt15]); (try split_ifs) <;> omega))

/-- **What a wait asks for has a smaller time**, or, at `bar.sync`, is of the same entry of its warp. -/
theorem need_lt (hw : w < 16) (hw' : w' < 16) {wd : Wd} {n p : Nat} {pl : Place} {en : Entry} (h : Waits_ k q c W w l wd (n + 1) en) (h' : Arrives_ k q c W w' l' wd n p pl) : tau k q c W w' pl < tau k q c W w en.place ∨ wd.isBar = true ∧ w' = w ∧ pl = en.place := by
  have hi := h'.inv
  have hnp := n_pos (k := k) (q := q) (c := c) (W := W)
  have tile {t t' j j' s s' : Nat} (ht : t ≤ W.T) (ht' : t' < W.T) (hj' : j' ≤ W.n k q c t') (h1 : ¬(w' = 13 ∨ w' = 15)) (h2 : ¬(w = 13 ∨ w = 15)) (hs : slotOf w' s' < 1000)
      (h : W.K k q c t' + t' + j' < W.K k q c t + t + j ∨ t' = t ∧ j' = j ∧ slotOf w' s' < slotOf w s) (hj : j ≤ W.n k q c t) : tau k q c W w' (t' + 1, j', s') < tau k q c W w (t + 1, j, s) := by
    rcases K_cmp k q c W t t' with ⟨g1, g2⟩ | rfl | ⟨g1, g2⟩
    · omega
    · exact tau_in ht' h1 h2 (by omega)
    · exact tau_early ht hj' g1 hs
  -- a note of a tile
  have note {t j s : Nat} (hn : n < t) (ht : t ≤ W.T) : tau k q c W w' (n + 1, (ansAt w' (W.n k q c n)).1, (ansAt w' (W.n k q c n)).2 + 3) < tau k q c W w (t + 1, j, s) := by
    rcases ans_at (n := W.n k q c n) hw' with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e] <;> refine tau_early ht (by omega) hn ?_
    · slt
    · slt
    · rw [slotAtS h]; slt
    · rw [slotAt8 h]; slt
    · slt
    · slt
  generalize hm : n + 1 = m at h
  cases h with
  | @an t ht =>
    left
    obtain ⟨rfl, h2, h3⟩ := hi
    obtain rfl : n = t := by omega
    obtain ⟨s', hs', rfl⟩ : ∃ s', s' ≤ 3 ∧ pl = (n + 1, W.n k q c n, s') := by rcases h3 with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> [exact ⟨1, by omega, h⟩; exact ⟨3, le_rfl, h⟩]
    dsimp only [Entry.place]
    rcases ans_at (n := W.n k q c n) hw with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> rw [e]
    · exact tau_in ht (by omega) (by omega) (.inr ⟨rfl, by slt⟩)
    · exact tau_in ht (by omega) (by omega) (.inr ⟨rfl, by slt⟩)
    · exact tau_in ht (by omega) (by omega) (.inr ⟨rfl, by rw [slotAtS h]; slt⟩)
    · exact tau_in ht (by omega) (by omega) (.inr ⟨rfl, by rw [slotAt8 h]; slt⟩)
    · exact tau_end ht le_rfl (by omega) (.inl rfl) (by slt)
    · exact tau_end ht le_rfl (by omega) (.inr rfl) (by slt)
  | nt hw ht => obtain ⟨h1, h2, rfl⟩ := hi; exact .inl (note (by omega) ht.le)
  | ntE hw => obtain ⟨h1, h2, rfl⟩ := hi; exact .inl (note (by omega) le_rfl)
  | @kF t j a hw ht hj ha =>
    obtain ⟨t', j', a', rfl, h9, h10, h11, h12, h13, h14, h15, rfl⟩ := hi
    left; subst hw
    dsimp only [Entry.place]
    refine tile ht.le h10 h11.le (by omega) (by omega) (by slt) (.inl ?_) hj.le
    rcases K_cmp k q c W t t' with ⟨g1, g2⟩ | rfl | ⟨g1, g2⟩ <;> omega
  | @kU t j a hw ht hj ha =>
    obtain ⟨t', j', rfl, h9, h10, h11, ⟨h12, h13, h14, rfl⟩ | ⟨h12, h12', h13, h14, rfl⟩⟩ := hi
    all_goals
      left; subst hw
      dsimp only [Entry.place]
      refine tile ht.le h10 (by omega) (by omega) (by omega) (by slt) (.inl ?_) hj.le
      rcases K_cmp k q c W t t' with ⟨g1, g2⟩ | rfl | ⟨g1, g2⟩ <;> omega
  | @kUE a hw ha =>
    obtain ⟨t', j', rfl, h9, h10, h11, ⟨h12, h13, h14, rfl⟩ | ⟨h12, h12', h13, h14, rfl⟩⟩ := hi
    · exact .inl (tau_early le_rfl h12.le h10 (by slt))
    · exact .inl (tau_early le_rfl h12' h10 (by slt))
  | @qF t u hw ht hu =>
    obtain ⟨rfl, h2, h3, ⟨h4, h5, rfl⟩ | ⟨h4, -⟩⟩ := hi
    · exact .inl (tau_early ht.le (Nat.zero_le _) (by omega) (by slt))
    · omega
  | qFE hw =>
    obtain ⟨rfl, h2, h3, ⟨h4, h5, rfl⟩ | ⟨h4, -⟩⟩ := hi
    · exact .inl (tau_early le_rfl (Nat.zero_le _) (by omega) (by slt))
    · omega
  | @qU t u hw ht hu => obtain ⟨rfl, h2, h3, h4, h5, rfl⟩ := hi; exact .inl (tau_early ht.le le_rfl (by omega) (by slt))
  | qUE hw => obtain ⟨rfl, h2, h3, h4, h5, rfl⟩ := hi; exact .inl (tau_early le_rfl le_rfl (by omega) (by slt))
  | @qFm t u hw ht hu =>
    obtain ⟨rfl, h2, h3, ⟨h4, h5, rfl⟩ | ⟨h4, -⟩⟩ := hi
    · obtain rfl : n = t := by omega
      subst hw; exact .inl (tau_in ht (by omega) (by omega) (.inr ⟨rfl, by slt⟩))
    · omega
  | @kFm t j hw ht hj =>
    obtain ⟨t', j', a', rfl, h9, h10, h11, h12, h13, h14, h15, rfl⟩ := hi
    left; subst hw
    dsimp only [Entry.place]
    refine tile ht.le h10 h11.le (by omega) (by omega) (by slt) ?_ hj.le
    rcases K_cmp k q c W t t' with ⟨g1, g2⟩ | rfl | ⟨g1, g2⟩
    · omega
    · exact .inr ⟨rfl, by omega, by slt⟩
    · omega
  | @vFm t j hw ht h1 hj =>
    obtain ⟨t', j', a', rfl, h9, h10, h11, h12, h13, h14, h15, rfl⟩ := hi
    left; subst hw
    dsimp only [Entry.place]
    refine tile ht.le h10 h11.le (by omega) (by omega) (by slt) (.inl ?_) hj
    rcases K_cmp k q c W t t' with ⟨g1, g2⟩ | rfl | ⟨g1, g2⟩ <;> omega
  | @rd t j u hw ht h1 hj hu =>
    left; subst hw
    dsimp only [Entry.place]
    rcases hi with ⟨t', j', h2, rfl, h4, h5, h6, h7, rfl⟩ | ⟨h2, h3, h4, h5, ⟨h6, rfl⟩ | ⟨t', j', h6, h7, h8, h9, rfl⟩⟩
    · refine tile ht.le h4 h5.le (by omega) (by omega) (by rw [slotAtS h2]; slt) (.inl ?_) hj
      rcases K_cmp k q c W t t' with ⟨g1, g2⟩ | rfl | ⟨g1, g2⟩ <;> omega
    · rw [tau_pre, tau_tile ht]; omega
    · refine tile ht.le h6 h8 (by omega) (by omega) (by rw [slotAt8 ⟨h2, h3⟩]; slt) (.inl ?_) hj
      rcases K_cmp k q c W t t' with ⟨g1, g2⟩ | rfl | ⟨g1, g2⟩ <;> omega
  | @tl t j u hw ht h1 hj hu =>
    left; subst hw
    obtain ⟨t', j', h2, h3, rfl, h4, h5, h6, h7, rfl⟩ := hi
    dsimp only [Entry.place]
    refine tile ht.le h4 h5.le (by omega) (by omega) (by rw [slotAtS h2]; slt) (.inl ?_) hj
    rcases K_cmp k q c W t t' with ⟨g1, g2⟩ | rfl | ⟨g1, g2⟩ <;> omega
  | @hd0 t hw0 ht =>
    left
    obtain ⟨t', j', h2, h3, h4, h5, h6, h7, h8, rfl⟩ := hi
    dsimp only [Entry.place]
    refine tile ht.le h5 h6 (by omega) (by omega) (by rw [slotAt8 ⟨h2, h3⟩]; slt) (.inl ?_) (Nat.zero_le _)
    rcases K_cmp k q c W t t' with ⟨g1, g2⟩ | rfl | ⟨g1, g2⟩ <;> omega
  | hdE hw0 =>
    left
    obtain ⟨t', j', h2, h3, h4, h5, h6, h7, h8, rfl⟩ := hi
    exact tau_early le_rfl h6 h5 (by rw [slotAt8 ⟨h2, h3⟩]; slt)
  | @hd t j hw0 ht hj =>
    left
    obtain ⟨t', j', h2, h3, h4, h5, h6, h7, h8, rfl⟩ := hi
    dsimp only [Entry.place]
    refine tile ht.le h5 h6 (by omega) (by omega) (by rw [slotAt8 ⟨h2, h3⟩]; slt) ?_ hj.le
    rcases K_cmp k q c W t t' with ⟨g1, g2⟩ | rfl | ⟨g1, g2⟩
    · omega
    · obtain rfl : j' = j := by omega
      exact .inr ⟨rfl, rfl, by rw [slotAt8 ⟨h2, h3⟩, slotAtS hw0]; slt⟩
    · omega
  | @sc t j hw0 ht hj =>
    left
    obtain ⟨t', j', rfl, h3, h4, h5, h6, h7, h8, rfl⟩ := hi
    dsimp only [Entry.place]
    refine tile ht.le h5 h6.le (by omega) (by omega) (by slt) ?_ hj.le
    rcases K_cmp k q c W t t' with ⟨g1, g2⟩ | rfl | ⟨g1, g2⟩
    · omega
    · obtain rfl : j' = j := by omega
      exact .inr ⟨rfl, rfl, by rw [slotAtS hw0]; slt⟩
    · omega
  | @bar0 t a hw0 ht ha =>
    obtain ⟨t', j', h2, h3, h4, ⟨h5, h6, h7, rfl⟩ | ⟨h5, h6, h7, a', h8, h9, rfl⟩⟩ := hi <;> rcases K_cmp k q c W t t' with ⟨g1, g2⟩ | rfl | ⟨g1, g2⟩ <;> first
      | (exfalso; omega)
      | (left; exact tau_early ht.le h3 g1 (by rw [slotAtS h5]; slt))
      | skip
    · obtain rfl : j' = 0 := by omega
      exact .inl (tau_in ht (by omega) (by omega) (.inr ⟨rfl, by rw [slotAtS h5, slotAt8 hw0]; slt⟩))
    · obtain rfl : j' = 0 := by omega
      obtain rfl : a' = a := by omega
      exact .inr ⟨rfl, by omega, rfl⟩
  | @bar t j a hw0 ht h1 hj ha =>
    obtain ⟨t', j', h2, h3, h4, ⟨h5, h6, h7, rfl⟩ | ⟨h5, h6, h7, a', h8, h9, rfl⟩⟩ := hi <;> rcases K_cmp k q c W t t' with ⟨g1, g2⟩ | rfl | ⟨g1, g2⟩ <;> first
      | (exfalso; omega)
      | (left; exact tau_early ht.le h3 g1 (by rw [slotAtS h5]; slt))
      | skip
    · obtain rfl : j' = j := by omega
      exact .inl (tau_in ht (by omega) (by omega) (.inr ⟨rfl, by rw [slotAtS h5, slotAt8 hw0]; slt⟩))
    · obtain rfl : j' = j := by omega
      obtain rfl : a' = a := by omega
      exact .inr ⟨rfl, by omega, by rw [ite_eq_right (by omega)]⟩
  | @sd t u hw0 ht hu =>
    obtain ⟨rfl, h2, h3, h4, h5, rfl⟩ := hi
    obtain rfl : n = t := by omega
    exact .inl (tau_in ht (by omega) (by omega) (.inr ⟨rfl, by rw [slotAt8 hw0]; slt⟩))
  | @sn t u hw0 ht hu =>
    left
    obtain ⟨rfl, h2, h3, h4, rfl⟩ := hi
    exact tau_early ht.le (Nat.zero_le _) (by omega) (by slt)
  | snE hw0 =>
    left
    obtain ⟨rfl, h2, h3, h4, rfl⟩ := hi
    exact tau_early le_rfl (Nat.zero_le _) (by omega) (by slt)
  | @ly t u hw0 ht hu =>
    obtain ⟨h2, h3, h4, h5, h6, rfl⟩ := hi
    obtain rfl : n = t := by omega
    subst hw0; exact .inl (tau_end ht le_rfl (by omega) (.inl rfl) (by rw [slotAt8 ⟨h2, h3⟩]; slt))

/-! ## Who waited has gone on before the next phase is full -/

/-- What lane `(w, l)` does behind place `p0` stands behind what lane `(w', l')` does at a place: it is that, or it is behind an arrival waited for there, or all lanes of the warp met there. -/
inductive Needs (k : KLaunch) (q : Call) (c : Nat) (W : World) (w l : Nat) (p0 : Place) : Nat → Nat → Place → Prop
  | here {pl} (h : p0.lt pl) : Needs k q c W w l p0 w l pl
  | meet {l' pl en} (h : ∀ l, en ∈ prog k q c W w l) (hs : en.act.site.isSome) (h0 : p0.lt en.place) (hlt : en.place.lt pl) : Needs k q c W w l p0 w l' pl
  | hop {w' l' pl en wd m n p} (h : Waits_ k q c W w' l' wd m en) (hlt : en.place.lt pl) (hn : n < m) (hp : p < wd.mode.slots) (hb : ∀ w2 l2 pl2, w2 < 16 → l2 < 32 → Arrives_ k q c W w2 l2 wd n p pl2 → Needs k q c W w l p0 w2 l2 pl2) : Needs k q c W w l p0 w' l' pl

/-- The elections before a commit of warp 12, and before the loader's work. -/
theorem commit_met {t j u : Nat} (ht : t < W.T) (hj : j < W.n k q c t) (hu : u < 2) : (∃ p, ∀ l, ⟨t + 1, j, if j = 0 then 20 + 20 * u else 32 + 32 * u, .elect p⟩ ∈ prog k q c W 12 l) ∧ (∃ p, ∀ l, ⟨t + 1, j, if j = 0 then 42 else 66, .elect p⟩ ∈ prog k q c W 12 l) := by
  constructor
  · by_cases h0 : j = 0
    · subst h0; rw [ite_eq_left rfl]
      interval_cases u
      · refine ⟨898, fun l => in12 rfl ht (.inl ⟨0, hj, ?_⟩)⟩; unfold part12; dsimp only; rw [ite_eq_left rfl]; unfold done_; mm
      · refine ⟨959, fun l => in12 rfl ht (.inl ⟨0, hj, ?_⟩)⟩; unfold part12; dsimp only; rw [ite_eq_left rfl]; unfold done_; mm
    · rw [ite_eq_right h0]
      interval_cases u
      · refine ⟨1098, fun l => in12 rfl ht (.inl ⟨j, hj, ?_⟩)⟩; unfold part12; dsimp only; rw [ite_eq_right h0]; unfold done_; mm
      · refine ⟨1197, fun l => in12 rfl ht (.inl ⟨j, hj, ?_⟩)⟩; unfold part12; dsimp only; rw [ite_eq_right h0]; unfold done_; mm
  · by_cases h0 : j = 0
    · subst h0; rw [ite_eq_left rfl]
      refine ⟨963, fun l => in12 rfl ht (.inl ⟨0, hj, ?_⟩)⟩; unfold part12; dsimp only; rw [ite_eq_left rfl]; unfold done_; mm
    · rw [ite_eq_right h0]
      refine ⟨1201, fun l => in12 rfl ht (.inl ⟨j, hj, ?_⟩)⟩; unfold part12; dsimp only; rw [ite_eq_right h0]; unfold done_; mm
theorem value_met {t j : Nat} (ht : t < W.T) (h1 : 1 ≤ j) (hj : j ≤ W.n k q c t) : ∃ p, ∀ l, ⟨t + 1, j, if j < W.n k q c t then 52 else 46, .elect p⟩ ∈ prog k q c W 12 l := by
  rcases Nat.lt_or_eq_of_le hj with h | rfl
  · rw [ite_eq_left h]
    refine ⟨1140, fun l => in12 rfl ht (.inl ⟨j, h, ?_⟩)⟩; unfold part12; dsimp only; rw [ite_eq_right (by omega)]; unfold done_; mm
  · rw [ite_eq_right (Nat.lt_irrefl _)]
    refine ⟨1320, fun l => in12 rfl ht (.inr fun m => ?_)⟩; unfold step12; dsimp only; unfold done_; mm
theorem query_met {t u : Nat} (ht : t < W.T) (hu : u < 2) : ∃ p, ∀ l, ⟨t + 1, W.n k q c t, 2 * u, .elect p⟩ ∈ prog k q c W 12 l := by
  interval_cases u
  · refine ⟨1216, fun l => in12 rfl ht (.inr fun m => ?_)⟩; unfold step12; dsimp only; unfold done_; mm
  · refine ⟨1220, fun l => in12 rfl ht (.inr fun m => ?_)⟩; unfold step12; dsimp only; unfold done_; mm
theorem load_met {t j a : Nat} (ht : t < W.T) (hj : j < W.n k q c t) (ha : a < 2) : ∃ p, ∀ l, ⟨t + 1, j, 30 * a + 2, .elect p⟩ ∈ prog k q c W 14 l := by
  by_cases h0 : j = 0
  · subst h0
    interval_cases a
    · refine ⟨422, fun l => in14 rfl ht (.inl ⟨0, hj, ?_⟩)⟩; unfold part14; dsimp only; rw [ite_eq_left rfl]; unfold bring; mm
    · refine ⟨523, fun l => in14 rfl ht (.inl ⟨0, hj, ?_⟩)⟩; unfold part14; dsimp only; rw [ite_eq_left rfl]; unfold bring; mm
  · interval_cases a
    · refine ⟨567, fun l => in14 rfl ht (.inl ⟨j, hj, ?_⟩)⟩; unfold part14; dsimp only; rw [ite_eq_right h0]; unfold bring; mm
    · refine ⟨609, fun l => in14 rfl ht (.inl ⟨j, hj, ?_⟩)⟩; unfold part14; dsimp only; rw [ite_eq_right h0]; unfold bring; mm
theorem loadQ_met {t u : Nat} (ht : t < W.T) (hu : u < 2) : ∃ p, ∀ l, ⟨t + 1, 0, 12 + 10 * u, .elect p⟩ ∈ prog k q c W 14 l := by
  have hj := n_pos (k := k) (q := q) (c := c) (W := W) t
  interval_cases u
  · refine ⟨454, fun l => in14 rfl ht (.inl ⟨0, hj, ?_⟩)⟩; unfold part14; dsimp only; rw [ite_eq_left rfl]; unfold bringQ; mm
  · refine ⟨488, fun l => in14 rfl ht (.inl ⟨0, hj, ?_⟩)⟩; unfold part14; dsimp only; rw [ite_eq_left rfl]; unfold bringQ; mm
theorem last_met : ∀ l, (⟨W.T + 1, 0, 6, .elect 736⟩ : Entry) ∈ prog k q c W 14 l := fun l => by
  refine in_fin ?_; unfold fin; simp only [show ¬14 < 8 by decide, show ¬14 < 12 by decide, show ¬14 = 12 by decide, ↓reduceIte]; unfold fin14; dsimp only; mm

/-- The readings of a block of keys come after each softmax lane's coming to its barrier there. -/
theorem hd_next (hw : w < 8) (hl : l < 32) {t j m : Nat} (ht : t < W.T) (hj : j ≤ W.n k q c t) (hm : m = W.K k q c t + t + j) {p0 : Place} (h0 : p0.lt (t + 1, j, if j < W.n k q c t then 8 else 2)) :
    ∃ p < (Wd.hd (w / 4)).mode.slots, ∀ w2 l2 pl2, w2 < 16 → l2 < 32 → Arrives_ k q c W w2 l2 (.hd (w / 4)) m p pl2 → Needs k q c W w l p0 w2 l2 pl2 := by
  refine ⟨32 * (w % 4), by change _ < 128 + 0; omega, fun w2 l2 pl2 hw2 hl2 h2 => ?_⟩
  obtain ⟨t', j', h3, h4, h5, h6, h7, h8, h9, rfl⟩ := h2.inv
  obtain ⟨rfl, rfl⟩ : t' = t ∧ j' = j := by rcases K_cmp k q c W t t' with ⟨g1, g2⟩ | rfl | ⟨g1, g2⟩ <;> [omega; exact ⟨rfl, by omega⟩; omega]
  obtain ⟨en, h10, h11⟩ := bar_before (k := k) (q := q) (c := c) (W := W) (l := l2) ⟨h3, h4⟩ ht hj h5 (s := if j' = 0 then 1 + 2 * (w / 4) else 50 * (w / 4) + if j' < W.n k q c t' then 2 else 3) (by split_ifs <;> omega)
  refine .hop h10 h11 (Nat.lt_succ_self _) (p := l) (by change _ < 64; omega) fun w3 l3 pl3 hw3 hl3 h12 => ?_
  obtain ⟨t2, j2, g2, g3, g4, ⟨g5, g6, g7, rfl⟩ | ⟨g5, g6, g7, -⟩⟩ := h12.inv
  swap; · omega
  obtain rfl : w3 = w := by omega
  subst g7
  obtain ⟨rfl, rfl⟩ : t2 = t' ∧ j2 = j' := by rcases K_cmp k q c W t' t2 with ⟨g1, g2⟩ | rfl | ⟨g1, g2⟩ <;> [omega; exact ⟨rfl, by omega⟩; omega]
  exact .here h0

/-- **Before the next phase of a barrier is full each thread that waited for this one has gone on.** -/
theorem Waits_.next (hw : w < 16) (hl : l < 32) {wd : Wd} {m : Nat} {en : Entry} (hb : wd.isBar = false) (h : Waits_ k q c W w l wd m en) :
    ∃ p < wd.mode.slots, ∀ w2 l2 pl2, w2 < 16 → l2 < 32 → Arrives_ k q c W w2 l2 wd m p pl2 → Needs k q c W w l en.place w2 l2 pl2 := by
  have hnp := n_pos (k := k) (q := q) (c := c) (W := W)
  cases h with
  | @an t ht =>
    refine ⟨0, slot0 _, fun w2 l2 pl2 hw2 hl2 h2 => ?_⟩
    obtain ⟨rfl, h3, ⟨-, -, rfl⟩ | ⟨h, -⟩⟩ := h2.inv
    swap; · cases h
    refine .hop (.nt rfl h3) (by plt) (Nat.lt_succ_self t) (p := 32 * w + l) (by change _ < 512; omega) fun w3 l3 pl3 hw3 hl3 h4 => ?_
    obtain ⟨-, h5, rfl⟩ := h4.inv
    obtain rfl : w3 = w := by omega
    obtain rfl : l3 = l := by omega
    exact .here (by plt)
  | @nt t hw0 ht =>
    refine ⟨32 * w + l, by change _ < 512; omega, fun w2 l2 pl2 hw2 hl2 h2 => ?_⟩
    obtain ⟨-, h5, rfl⟩ := h2.inv
    obtain rfl : w2 = w := by omega
    obtain rfl : l2 = l := by omega
    subst hw0; exact .here (by simp only [ansAt]; plt)
  | ntE hw0 => exact ⟨0, slot0 _, fun w2 l2 pl2 hw2 hl2 h2 => by obtain ⟨h, -⟩ := h2.inv; omega⟩
  | @kF t j a hw0 ht hj ha =>
    refine ⟨0, slot0 _, fun w2 l2 pl2 hw2 hl2 h2 => ?_⟩
    obtain ⟨t', j', a', rfl, h9, h10, h11, h12, h13, h14, h15, rfl⟩ := h2.inv
    subst hw0
    obtain ⟨p, hm⟩ := load_met (k := k) (q := q) (c := c) (W := W) ht hj ha
    obtain ⟨rfl, rfl, rfl⟩ : t' = t ∧ j' = j ∧ a' = a := by rcases K_cmp k q c W t t' with ⟨g1, g2⟩ | rfl | ⟨g1, g2⟩ <;> [omega; exact ⟨rfl, by omega, by omega⟩; omega]
    exact .meet hm rfl (by plt) (by plt)
  | @kU t j a hw0 ht hj ha =>
    refine ⟨0, slot0 _, fun w2 l2 pl2 hw2 hl2 h2 => ?_⟩
    subst hw0
    obtain ⟨p, hm⟩ := load_met (k := k) (q := q) (c := c) (W := W) ht hj ha
    have fin {i t' j' a' : Nat} (hi : i = 2 * (W.K k q c t + j) + a) (hj' : j' < W.n k q c t') (ha' : a' < 2) (h1 : i % 3 = (2 * (W.K k q c t' + j') + a') % 3) (h2 : i / 3 = (2 * (W.K k q c t' + j') + a') / 3) {l3 p3 : Nat} (hp : p3 = 30 * a' + 3 + 2 * 0) : Needs k q c W 14 l (⟨t + 1, j, 30 * a + 1, .wait (kUsed 0) true⟩ : Entry).place 14 l3 (t' + 1, j', p3) := by
      obtain ⟨rfl, rfl, rfl⟩ : t' = t ∧ j' = j ∧ a' = a := by rcases K_cmp k q c W t t' with ⟨g1, g2⟩ | rfl | ⟨g1, g2⟩ <;> [omega; exact ⟨rfl, by omega, by omega⟩; omega]
      exact .meet hm rfl (by plt) (by subst hp; plt)
    obtain ⟨t', j', rfl, h9, h10, h11, ⟨h12, h13, h14, rfl⟩ | ⟨h12, h12', h13, h14, rfl⟩⟩ := h2.inv
    · refine .hop (.kFm rfl h10 h12) (by plt) (Nat.lt_succ_self _) (p := 0) (slot0 _) fun w3 l3 pl3 hw3 hl3 h4 => ?_
      obtain ⟨t2, j2, a2, rfl, g9, g10, g11, g12, g13, g14, g15, rfl⟩ := h4.inv
      exact fin rfl g11 g12 (by omega) (by omega) rfl
    · refine .hop (.vFm rfl h10 h12 h12') (by plt) (Nat.lt_succ_self _) (p := 0) (slot0 _) fun w3 l3 pl3 hw3 hl3 h4 => ?_
      obtain ⟨t2, j2, a2, rfl, g9, g10, g11, g12, g13, g14, g15, rfl⟩ := h4.inv
      exact fin rfl g11 g12 (by omega) (by omega) rfl
  | @kUE a hw0 ha =>
    refine ⟨0, slot0 _, fun w2 l2 pl2 hw2 hl2 h2 => ?_⟩
    exfalso
    obtain ⟨t', j', rfl, h9, h10, h11, ⟨h12, h13, h14, rfl⟩ | ⟨h12, h12', h13, h14, rfl⟩⟩ := h2.inv <;> have := K_lt (k := k) (q := q) (c := c) (W := W) h10 <;> omega
  | @qF t u hw0 ht hu =>
    refine ⟨0, slot0 _, fun w2 l2 pl2 hw2 hl2 h2 => ?_⟩
    obtain ⟨rfl, h3, h4, ⟨h5, h6, rfl⟩ | ⟨h5, -⟩⟩ := h2.inv
    swap; · omega
    subst hw0
    obtain ⟨p, hm⟩ := loadQ_met (k := k) (q := q) (c := c) (W := W) ht hu
    exact .meet hm rfl (by plt) (by plt)
  | qFE hw0 =>
    refine ⟨0, slot0 _, fun w2 l2 pl2 hw2 hl2 h2 => ?_⟩
    obtain ⟨rfl, h3, h4, ⟨h5, -⟩ | ⟨h5, h6, h7, rfl⟩⟩ := h2.inv
    · omega
    subst hw0
    exact .meet last_met rfl (by plt) (by plt)
  | @qU t u hw0 ht hu =>
    refine ⟨0, slot0 _, fun w2 l2 pl2 hw2 hl2 h2 => ?_⟩
    obtain ⟨rfl, h3, h4, h5, h6, rfl⟩ := h2.inv
    subst hw0
    obtain ⟨p, hm⟩ := loadQ_met (k := k) (q := q) (c := c) (W := W) ht hu
    have := hnp m
    refine .hop (.qFm rfl ht hu) (by plt) (Nat.lt_succ_self _) (p := 0) (slot0 _) fun w3 l3 pl3 hw3 hl3 h4 => ?_
    obtain ⟨rfl, g3, g4, ⟨g5, g6, rfl⟩ | ⟨g5, -⟩⟩ := h4.inv
    swap; · omega
    exact .meet hm rfl (by plt) (by plt)
  | qUE hw0 => exact ⟨0, slot0 _, fun w2 l2 pl2 hw2 hl2 h2 => by obtain ⟨-, -, -, h, -⟩ := h2.inv; omega⟩
  | @qFm t u hw0 ht hu =>
    refine ⟨0, slot0 _, fun w2 l2 pl2 hw2 hl2 h2 => ?_⟩
    subst hw0
    obtain ⟨p, hm⟩ := query_met (k := k) (q := q) (c := c) (W := W) ht hu
    have h1 := hnp t
    have fin : ∀ w3 l3 pl3, w3 < 16 → l3 < 32 → Arrives_ k q c W w3 l3 (.qU u) t 0 pl3 → Needs k q c W 12 l (t + 1, 0, 22 * u) w3 l3 pl3 := fun w3 l3 pl3 _ _ h4 => by
      obtain ⟨rfl, -, -, -, -, rfl⟩ := h4.inv
      exact .meet hm rfl (by plt) (by plt)
    obtain ⟨rfl, h3, h4, ⟨h5, h6, rfl⟩ | ⟨h5, h6, h7, rfl⟩⟩ := h2.inv
    · exact .hop (.qU rfl h5 hu) (by plt) (Nat.lt_succ_self _) (p := 0) (slot0 _) fin
    · subst h6; refine .hop (.qUE rfl) (by plt) (n := t) (by omega) (p := 0) (slot0 _) fin
  | @kFm t j hw0 ht hj =>
    refine ⟨0, slot0 _, fun w2 l2 pl2 hw2 hl2 h2 => ?_⟩
    subst hw0
    obtain ⟨-, p, hm⟩ := commit_met (k := k) (q := q) (c := c) (W := W) ht hj (u := 0) (by omega)
    obtain ⟨t', j', a', rfl, h9, h10, h11, h12, h13, h14, h15, rfl⟩ := h2.inv
    refine .hop (.kU rfl h10 h11 h12) (by plt) (n := 2 * (W.K k q c t + j) / 3) (by omega) (p := 0) (slot0 _) fun w3 l3 pl3 _ _ h4 => ?_
    obtain ⟨t2, j2, rfl, g9, g10, g11, ⟨g12, g13, g14, rfl⟩ | ⟨g12, g12', g13, g14, rfl⟩⟩ := h4.inv
    · obtain ⟨rfl, rfl⟩ : t2 = t ∧ j2 = j := by rcases K_cmp k q c W t t2 with ⟨g1, g2⟩ | rfl | ⟨g1, g2⟩ <;> [omega; exact ⟨rfl, by omega⟩; omega]
      exact .meet hm rfl (by plt) (by plt)
    · omega
  | @vFm t j hw0 ht h1 hj =>
    refine ⟨0, slot0 _, fun w2 l2 pl2 hw2 hl2 h2 => ?_⟩
    subst hw0
    obtain ⟨p, hm⟩ := value_met (k := k) (q := q) (c := c) (W := W) ht h1 hj
    obtain ⟨t', j', a', rfl, h9, h10, h11, h12, h13, h14, h15, rfl⟩ := h2.inv
    refine .hop (.kU rfl h10 h11 h12) (by plt) (n := (2 * (W.K k q c t + j) - 1) / 3) (by omega) (p := 0) (slot0 _) fun w3 l3 pl3 _ _ h4 => ?_
    obtain ⟨t2, j2, rfl, g9, g10, g11, ⟨g12, g13, g14, rfl⟩ | ⟨g12, g12', g13, g14, rfl⟩⟩ := h4.inv
    · omega
    · obtain ⟨rfl, rfl⟩ : t2 = t ∧ j2 = j := by rcases K_cmp k q c W t t2 with ⟨g1, g2⟩ | rfl | ⟨g1, g2⟩ <;> [omega; exact ⟨rfl, by omega⟩; omega]
      exact .meet hm rfl (by plt) (by plt)
  | @rd t j u hw0 ht h1 hj hu =>
    refine ⟨0, slot0 _, fun w2 l2 pl2 hw2 hl2 h2 => ?_⟩
    subst hw0
    rcases h2.inv with ⟨t', j', h3, rfl, h4, h5, h6, h7, rfl⟩ | ⟨-, -, -, h5, -⟩
    swap; · omega
    obtain ⟨⟨p, hm⟩, -⟩ := commit_met (k := k) (q := q) (c := c) (W := W) h4 h5 (u := w2 / 4) hu
    refine .hop (.sc h3 h4 h5) (by plt) (Nat.lt_succ_self _) (p := 0) (slot0 _) fun w3 l3 pl3 _ _ h8 => ?_
    obtain ⟨t2, j2, rfl, g3, g4, g5, g6, g7, g8, rfl⟩ := h8.inv
    obtain ⟨rfl, rfl⟩ : t2 = t' ∧ j2 = j' := by rcases K_cmp k q c W t' t2 with ⟨g1, g2⟩ | rfl | ⟨g1, g2⟩ <;> [omega; exact ⟨rfl, by omega⟩; omega]
    refine .meet hm rfl ?_ (by plt)
    rcases K_cmp k q c W t t2 with ⟨g1, g2⟩ | rfl | ⟨g1, g2⟩ <;> plt
  | @tl t j u hw0 ht h1 hj hu =>
    refine ⟨0, slot0 _, fun w2 l2 pl2 hw2 hl2 h2 => ?_⟩
    subst hw0
    obtain ⟨t', j', h3, h3', rfl, h4, h5, h6, h7, rfl⟩ := h2.inv
    obtain ⟨⟨p, hm⟩, -⟩ := commit_met (k := k) (q := q) (c := c) (W := W) h4 h5 (u := w2 / 4) hu
    refine .hop (.sc h3 h4 h5) (by plt) (Nat.lt_succ_self _) (p := 0) (slot0 _) fun w3 l3 pl3 _ _ h8 => ?_
    obtain ⟨t2, j2, rfl, g3, g4, g5, g6, g7, g8, rfl⟩ := h8.inv
    obtain ⟨rfl, rfl⟩ : t2 = t' ∧ j2 = j' := by rcases K_cmp k q c W t' t2 with ⟨g1, g2⟩ | rfl | ⟨g1, g2⟩ <;> [omega; exact ⟨rfl, by omega⟩; omega]
    refine .meet hm rfl ?_ (by plt)
    rcases K_cmp k q c W t t2 with ⟨g1, g2⟩ | rfl | ⟨g1, g2⟩ <;> plt
  | @hd0 t hw0 ht => exact hd_next hw0 hl ht (Nat.zero_le _) rfl (by plt)
  | @hd t j hw0 ht hj =>
    have e : W.K k q c t + j + t + 1 = W.K k q c t + t + (j + 1) := by omega
    rw [e]; exact hd_next hw0 hl ht (show j + 1 ≤ W.n k q c t from hj) rfl (by plt)
  | hdE hw0 =>
    refine ⟨0, slot0 _, fun w2 l2 pl2 hw2 hl2 h2 => ?_⟩
    obtain ⟨t', j', h3, h4, h5, h6, h7, h8, -⟩ := h2.inv
    have := K_lt (k := k) (q := q) (c := c) (W := W) h6; omega
  | @sc t j hw0 ht hj =>
    refine ⟨0, slot0 _, fun w2 l2 pl2 hw2 hl2 h2 => ?_⟩
    obtain ⟨-, ⟨en, h3, h4⟩, -⟩ := sc_after h2
    refine .hop h3 h4 (Nat.lt_succ_self _) (p := 32 * (w % 4) + l) (by change _ < 256 + 0; omega) fun w3 l3 pl3 _ _ h8 => ?_
    rcases h8.inv with ⟨t', j', g3, g4, g5, g6, g7, g8, rfl⟩ | ⟨-, -, -, h5, -⟩
    swap; · omega
    obtain rfl : w3 = w := by omega
    obtain rfl : l3 = l := by omega
    obtain ⟨rfl, rfl⟩ : t' = t ∧ j' = j := by rcases K_cmp k q c W t t' with ⟨g1, g2⟩ | rfl | ⟨g1, g2⟩ <;> [omega; exact ⟨rfl, by omega⟩; omega]
    exact .here (by plt)
  | bar0 | bar => cases hb
  | @sd t u hw0 ht hu =>
    refine ⟨0, slot0 _, fun w2 l2 pl2 hw2 hl2 h2 => ?_⟩
    obtain ⟨rfl, h3, h4, h5, h6, rfl⟩ := h2.inv
    have h1 := hnp t
    refine .hop (.rd (j := 1) rfl h5 le_rfl (hnp _) hu) (by have := hnp (t + 1); plt) (Nat.lt_succ_self _) (p := 128 + 32 * (w % 4) + l) (by change _ < 256 + 0; omega) fun w3 l3 pl3 _ _ h8 => ?_
    have h9 := K_pos k q c W (t + 1) (by omega)
    rcases h8.inv with ⟨t', j', g3, g4, g5, g6, g7, g8, rfl⟩ | ⟨g3, g4, g5, g6, ⟨g7, -⟩ | ⟨t', j', g7, g8, g9, g10, rfl⟩⟩
    · omega
    · omega
    obtain rfl : w3 = w := by omega
    obtain rfl : l3 = l := by omega
    rw [K_succ] at g10
    obtain ⟨rfl, rfl⟩ : t' = t ∧ j' = W.n k q c t := by rcases K_cmp k q c W t t' with ⟨g1, g2⟩ | rfl | ⟨g1, g2⟩ <;> [omega; exact ⟨rfl, by omega⟩; omega]
    exact .here (by plt)
  | @sn t u hw0 ht hu =>
    refine ⟨0, slot0 _, fun w2 l2 pl2 hw2 hl2 h2 => ?_⟩
    obtain ⟨rfl, h3, h4, h5, rfl⟩ := h2.inv
    refine .hop (.ly rfl ht hu) (by plt) (Nat.lt_succ_self _) (p := 32 * (w % 4) + l) (by change _ < 128 + 0; omega) fun w3 l3 pl3 _ _ h8 => ?_
    obtain ⟨g3, g4, g5, g6, g7, rfl⟩ := h8.inv
    obtain rfl : w3 = w := by omega
    obtain rfl : l3 = l := by omega
    exact .here (by plt)
  | snE hw0 => exact ⟨0, slot0 _, fun w2 l2 pl2 hw2 hl2 h2 => by obtain ⟨-, -, h, -⟩ := h2.inv; omega⟩
  | @ly t u hw0 ht hu =>
    refine ⟨0, slot0 _, fun w2 l2 pl2 hw2 hl2 h2 => ?_⟩
    obtain ⟨h3, h4, h5, h6, h7, rfl⟩ := h2.inv
    refine .hop (.sn ⟨h3, h4⟩ h6 hu) (by plt) (Nat.lt_succ_self _) (p := l) (by change _ < 32 + 0; omega) fun w3 l3 pl3 _ _ h8 => ?_
    obtain ⟨rfl, g3, g4, g5, rfl⟩ := h8.inv
    subst hw0
    subst g5
    exact .here (by plt)
end Lachesis.FA4Causal
