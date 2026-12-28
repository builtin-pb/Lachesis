import Kernels.GemmListener.LawsPrior

/-! # The barriers' plan keeps the ring's rules

What is left here is who waits for whom: before a barrier's next phase begins, its thread has come back from a wait elsewhere, whose arrivals came after a wait for this phase.
-/

namespace Lachesis.GemmListener
open Front Ring

variable {k : KLaunch} {d : KDecoded}

theorem Wd.valid (w : Wd) : (w.mode k).Valid := by
  cases w <;> simp only [Wd.mode] <;> (try split) <;> simp [Mode.Valid] <;> omega

/-- Before a meeting of the storing threads at the block's barrier there is another, but for the first. -/
theorem lap_prev {x : Entry} {m : Nat} (hx : 0 < x.v) (h1 : field k 1304 1 = 1 ∧ x.i = 1369 ∨ x.i ∈ [1513, 1523, 1623, 1634, 1734, 1745, 1851, 1864]) (h : Wd.lap k x = m + 1) :
    ∃ v i, (field k 1304 1 = 1 ∧ i = 1369 ∨ i ∈ [1513, 1523, 1623, 1634, 1734, 1745, 1851, 1864]) ∧ (v + 1 < x.v ∨ v + 1 = x.v ∧ i < x.i) ∧ ∀ {m' : Nat} {a : Act} {b : Bool}, Wd.lap k ⟨v + 1, 0, i, m', a, b⟩ = m := by
  unfold Wd.lap at h ⊢; dsimp only at h ⊢
  generalize hL : ((if field k 1304 1 = 1 then [1369] else []) ++ [1513, 1523, 1623, 1634, 1734, 1745, 1851, 1864] : List Nat) = L at h
  have sorted : L.Pairwise (· < ·) := by rw [← hL]; split <;> decide
  have nd : L.Nodup := sorted.imp fun h => Nat.ne_of_lt h
  have back {i : Nat} (h : i ∈ L) : field k 1304 1 = 1 ∧ i = 1369 ∨ i ∈ [1513, 1523, 1623, 1634, 1734, 1745, 1851, 1864] := by
    rw [← hL, List.mem_append] at h
    refine h.imp_left fun h => ?_
    split at h
    · exact ⟨‹_›, List.mem_singleton.1 h⟩
    · cases h
  have mem : x.i ∈ L := by
    rw [← hL]; rcases h1 with ⟨h, e⟩ | h
    · simp [h, e]
    · exact List.mem_append_right _ h
  have l1 := List.idxOf_lt_length_iff.2 mem
  by_cases h0 : L.idxOf x.i = 0
  · obtain ⟨v, hv⟩ : ∃ v, x.v = v + 2 := ⟨x.v - 2, by
      rcases Nat.lt_or_ge x.v 2 with h2 | h2
      · rw [h0, show x.v - 1 = 0 by omega] at h; omega
      · omega⟩
    refine ⟨v, L[L.length - 1], back (List.getElem_mem _), .inl (by omega), ?_⟩
    rw [nd.idxOf_getElem, Nat.add_sub_cancel]
    rw [h0, hv, show v + 2 - 1 = v + 1 by omega, Nat.succ_mul] at h; omega
  · refine ⟨x.v - 1, L[L.idxOf x.i - 1], back (List.getElem_mem _), .inr ⟨by omega, ?_⟩, ?_⟩
    · have := List.pairwise_iff_getElem.1 sorted (L.idxOf x.i - 1) (L.idxOf x.i) (by omega) l1 (by omega)
      rwa [List.getElem_idxOf] at this
    · rw [nd.idxOf_getElem, Nat.add_sub_cancel]; omega

/-- The step before which `n` steps are over. -/
theorem step_at (S : Setup k d) {v j n : Nat} (hn : n < v * steps k + j) (hj : j ≤ steps k) : ∃ v' j', v' * steps k + j' = n ∧ j' < steps k ∧ (v' < v ∨ v' = v ∧ j' < j) := by
  have hS := S.steps_pos
  have h1 := Nat.div_add_mod n (steps k)
  have h2 := Nat.mod_lt n hS
  rw [Nat.mul_comm] at h1
  refine ⟨n / steps k, n % steps k, h1, h2, ?_⟩
  rcases Nat.lt_trichotomy (n / steps k) v with h | h | h
  · exact .inl h
  · rw [h] at h1; exact .inr ⟨h, by omega⟩
  · have := Nat.mul_le_mul_right (steps k) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this; omega

namespace World
variable {E : Type} {W : World k d E} {t : Thread k} {i j m p c s : Nat} {x : Entry} {e a i0 : E} {y : Ev Loc} {w w' : Wd}

/-- Event `a` comes after a wait for `m` phases of barrier `w`. -/
def After (W : World k d E) (a : E) (w : Wd) (m : Nat) : Prop := ∃ q, W.bars.wait w m q ∧ W.H.Before q a

/-- An arrival comes from an entry in its place, and after every wait that its thread is through with. -/
theorem Right.arrival (R : W.Right) (h : W.bars.arr w m p a) : ∃ (t : Thread k) (i j : Nat) (x : Entry) (y : Ev Loc) (i0 : E), w.Ok k ∧ w.Seat m p t x ∧ w.Spot k (W.sq (clu t)) t x ∧ W.Do t i x j y i0 ∧ ∀ {w' m'}, W.Prior t i w' m' → W.After a w' m' := by
  obtain ⟨hw, -, t, i, x, i0, hs, h⟩ := h
  obtain ⟨l, hl⟩ := (Wd.whole hw).some
  obtain ⟨-, -, -, ⟨j, y, D⟩, hi, he, hr⟩ := R.hit h hl ((Wd.whole hw).word hl)
  refine ⟨t, i, j, x, y, i0, hw, hs, seat_spot hw (R.stand D) hs, D, fun ⟨q, n, j', y', fp, rd, s, c, v, hq, hn, Dq⟩ => ⟨q, hq, ?_⟩⟩
  have hb := R.before Dq D hn he hr
  rcases hi with rfl | hi
  · exact hb
  · exact hb.trans (.single (.inl (.inr (.inl hi))))

/-- A step of the way back: a wait heard an arrival, whose thread was through with a wait. -/
theorem Right.back_step (R : W.Right) (E1 : W.bars.Earlier W.H a) (h : W.After a w m) (j p : Nat) (hj : j < m) (hp : p < (w.mode k).slots) {m' : Nat}
    (next : ∀ {t : Thread k} {i n : Nat} {x : Entry} {y : Ev Loc} {i0 : E}, w.Ok k → w.Seat j p t x → w.Spot k (W.sq (clu t)) t x → W.Do t i x n y i0 → W.Prior t i w' m') : W.After a w' m' := by
  obtain ⟨q, hq, hb⟩ := h
  obtain ⟨a', ha', hb', -⟩ := E1 w m q hq hb j hj p hp
  obtain ⟨t, i, n, x, y, i0, hw, hs, hsp, D, hP⟩ := R.arrival ha'
  obtain ⟨q', hq', hb''⟩ := hP (next hw hs hsp D)
  exact ⟨q', hq', (hb''.trans hb').trans hb⟩

section
variable (R : W.Right) (E1 : W.bars.Earlier W.H a)
include R E1

/-- Whoever has waited until a stage is free has heard, by the pair's first block or by the listener of the stage's own, that every stage was full that hangs on it. -/
theorem from_empty {L : Nat} (hc : c < k.nctas) (hL : (Wd.full L s).Ok k) (hn : bl k c 0 = bl k L 0) (hr : rk k L % 2 = 0 ∨ rk k L % 2 = rk k c % 2) (h : W.After a (.empty c s) (m + 1)) : W.After a (.full L s) (m + 1) := by
  have h4 := W.set.rk_lt L
  have hp : (if rk k L % 2 = 0 then rk k L / 2 else 2 + rk k L / 2) < 2 + 2 * (rk k c % 2) := by split <;> omega
  refine R.back_step E1 h m _ (Nat.lt_succ_self m) hp fun {t i n x y i0} hw hs hsp D => ?_
  obtain ⟨n1, h3, h5, h6, h7⟩ := hs
  obtain ⟨⟨⟨-, q1⟩, -, q2⟩, q3⟩ := hsp
  have h8 := W.set.rk_lt t.1
  dsimp only [Wd.blk] at h7
  have e : t.1.val = L := block_ext W.set t.1.isLt hL.1 (n1.trans hn) (by split at h7 <;> omega)
  refine R.prior_full hL D e (i' := if wp t = 0 then 903 else 1904) ?_ (v := x.v - 1) (j' := x.j - 1) (by omega) (by omega) (by omega) (.inr ⟨by omega, .inr ⟨by omega, by split <;> omega⟩⟩)
  rcases h7 with ⟨h, -, h7, -⟩ | ⟨h, -⟩
  · exact .inl ⟨h, by omega, ite_eq_left h⟩
  · rcases q3 with ⟨h', -⟩ | ⟨-, h', h2, -⟩
    · omega
    · exact .inr ⟨h, h', h2, ite_eq_right (by omega)⟩
/-- What fills a stage comes after the wait until it is free, in each of the two blocks that fill it. -/
theorem from_full {L : Nat} (hc : c < k.nctas) (hn : bl k c 0 = bl k L 0) (hr : rk k c % 2 = rk k L % 2) (h : W.After a (.full L s) (m + 1)) : W.After a (.empty c s) m := by
  have h4 := W.set.rk_lt c
  refine R.back_step E1 h m (2 - rk k L % 2 + rk k c / 2) (Nat.lt_succ_self m) (by simp only [Wd.mode, Mode.slots, List.length_cons, List.length_nil]; omega) fun {t i n x y i0} hw hs' hsp D => ?_
  obtain ⟨n1, h3, h5, h6, ⟨h, -⟩ | ⟨h, h', -⟩ | ⟨q, h, h1, -, h7⟩⟩ := hs'
  · omega
  · dsimp only [Wd.blk] at h'; omega
  obtain ⟨⟨⟨-, q1⟩, -, q2⟩, q3⟩ := hsp
  dsimp only [Wd.blk] at h h7
  obtain rfl : q = rk k c / 2 := by omega
  have h8 : rk k t.1 = rk k c := by
    unfold Wd.sources at h7
    obtain h9 | h9 : rk k c / 2 = 0 ∨ rk k c / 2 = 1 := by omega
    all_goals rw [h9] at h7; simp at h7; omega
  have e : t.1.val = c := block_ext W.set t.1.isLt hc (n1.trans hn.symm) h8
  refine R.prior_empty ⟨hc, hw.2⟩ D e h1 (v := x.v - 1) (j' := x.j - 1) (by omega) (by omega) (by omega) (.inr ⟨by omega, .inr ⟨by omega, ?_⟩⟩)
  rcases q3 with ⟨-, q3⟩ | ⟨h, -⟩
  · split at q3 <;> split <;> omega
  · omega
/-- A pair's first block is told that a stage is full when it is so in the second. -/
theorem from_mate {L P : Nat} (hP : (Wd.full P s).Ok k) (hn : bl k P 0 = bl k L 0) (hr : rk k L % 2 = 0 ∧ rk k P = rk k L + 1) (h : W.After a (.full L s) (m + 1)) : W.After a (.full P s) (m + 1) := by
  refine R.back_step E1 h m 1 (Nat.lt_succ_self m) (by simp only [Wd.mode, Mode.slots, List.length_cons, List.length_nil]; omega) fun {t i n x y i0} hw hs hsp D => ?_
  obtain ⟨n1, h3, h5, h6, ⟨h, -⟩ | ⟨-, -, h1, h2, -⟩ | ⟨q, h, -⟩⟩ := hs
  · omega
  · obtain ⟨⟨⟨-, q1⟩, -, q2⟩, ⟨h, -⟩ | ⟨-, q3, q4', q4⟩⟩ := hsp
    · omega
    · have e : t.1.val = P := block_ext W.set t.1.isLt hP.1 (n1.trans hn.symm) (h2.trans hr.2.symm)
      exact R.prior_full hP D e (.inr ⟨h1, q3, q4', rfl⟩) (v := x.v - 1) (j' := x.j - 1) (by omega) (by omega) (by omega) (.inr ⟨by omega, .inr ⟨by omega, q4⟩⟩)
  · dsimp only [Wd.blk] at h; omega
theorem from_tempty {L : Nat} (hc : c < k.nctas) (hn : bl k c 0 = bl k L 0) (hr : lead (rk k c) = rk k L) (h : W.After a (.tempty L s) (m + 1)) : W.After a (.tfull c s) (m + 1) := by
  refine R.back_step E1 h m (128 * (rk k c - rk k L)) (Nat.lt_succ_self m) (show _ < 256 by unfold lead at hr; omega) fun {t i n x y i0} hw hs hsp D => ?_
  obtain ⟨n1, h1, h3, h5, h6, h7, -⟩ := hs
  obtain ⟨⟨-, q1⟩, q2, q3⟩ := hsp
  have h8 : ln t < 32 := Nat.mod_lt _ (by decide)
  have h9 : wp t < 8 := W.set.wp_lt t
  dsimp only [Wd.blk] at h6 h7
  have e : t.1.val = c := block_ext W.set t.1.isLt hc (n1.trans hn.symm) (by unfold lead at h6 hr; omega)
  exact R.prior_tfull ⟨hc, hw.2.2⟩ D e h1 (v := x.v - 1) (by omega) (by omega) (by omega)
theorem from_tfull {L : Nat} (hL : (Wd.tempty L s).Ok k) (hn : bl k c 0 = bl k L 0) (hr : lead (rk k c) = rk k L) (h : W.After a (.tfull c s) (m + 1)) : W.After a (.tempty L s) m := by
  refine R.back_step E1 h m 0 (Nat.lt_succ_self m) (show 0 < 1 by decide) fun {t i n x y i0} hw hs hsp D => ?_
  obtain ⟨n1, h1, h3, h5, h6, -⟩ := hs
  obtain ⟨⟨-, q1⟩, q2⟩ := hsp
  have e : t.1.val = L := block_ext W.set t.1.isLt hL.1 (n1.trans hn) (h6.trans hr)
  exact R.prior_tempty hL D e h1 (v := x.v - 1) (by omega) (by omega) (by omega)
theorem from_back {L : Nat} (hc : c < k.nctas) (hn : bl k c 0 = bl k L 0) (h : W.After a (.back L s) (m + 1)) : W.After a (.ans c s) (m + 1) := by
  have h4 := W.set.rk_lt c
  refine R.back_step E1 h m (Wd.readAt (rk k c) 2 0) (Nat.lt_succ_self m) (show _ < 802 by unfold Wd.readAt; split_ifs <;> omega) fun {t i n x y i0} hw hs hsp D => ?_
  obtain ⟨n1, h3, h5, h6, -⟩ := hs
  obtain ⟨⟨-, q1⟩, q2⟩ := hsp
  have h8 : ln t < 32 := Nat.mod_lt _ (by decide)
  have h9 : wp t < 8 := W.set.wp_lt t
  obtain ⟨h7, -⟩ := seat_inj (by decide) h8 h4 (W.set.rk_lt t.1) (by decide) h9 (by omega) (by omega) (by omega) (by omega) h6
  have e : t.1.val = c := block_ext W.set t.1.isLt hc (n1.trans hn.symm) h7.symm
  exact R.prior_ans ⟨hc, hw.2.2⟩ D e q2 (v := x.v - 1) (by omega) (by omega) (by omega)
theorem from_ans {L : Nat} (hL : (Wd.back L s).Ok k) (hn : bl k c 0 = bl k L 0) (h : W.After a (.ans c s) (m + 1)) : W.After a (.back L s) m := by
  refine R.back_step E1 h m 1 (Nat.lt_succ_self m) (show 1 < 2 by decide) fun {t i n x y i0} hw hs hsp D => ?_
  obtain ⟨n1, h1, h3, h5, h6, -⟩ := hs
  obtain ⟨⟨-, q1⟩, q2, q3⟩ := hsp
  have e : t.1.val = L := block_ext W.set t.1.isLt hL.1 (n1.trans hn) (h1.trans hL.2.1.symm)
  exact R.prior_back hL D e h3 (v := x.v - 1) (by omega) (by omega) (by omega)
theorem from_asked (h : W.After a (.asked c s) (m + 1)) : W.After a (.go c s) (m + 1) := by
  refine R.back_step E1 h m 0 (Nat.lt_succ_self m) (show 0 < 32 by decide) fun {t i n x y i0} hw hs hsp D => ?_
  obtain ⟨n1, h1, h3, h5, -⟩ := hs
  obtain ⟨⟨-, q1⟩, q2, q3⟩ := hsp
  exact R.prior_go hw D n1 h1 (v := x.v - 1) (by omega) (by omega) (by omega)
theorem from_go (h : W.After a (.go c s) (m + 1)) : W.After a (.asked c s) m := by
  refine R.back_step E1 h m 0 (Nat.lt_succ_self m) (show 0 < 32 by decide) fun {t i n x y i0} hw hs hsp D => ?_
  obtain ⟨n1, h1, h3, h5, -⟩ := hs
  obtain ⟨⟨-, q1⟩, q2, q3⟩ := hsp
  exact R.prior_asked hw D n1 h1 (v := x.v - 1) (by omega) (by omega) (by omega)

/-- **A phase begins after a wait for the phase before.** -/
theorem reuse (h : W.bars.arr w (m + 1) p a) : W.After a w (m + 1) := by
  obtain ⟨t, i, n, x, y, i0, hw, hs, hsp, D, hP⟩ := R.arrival h
  have h4 := W.set.rk_lt t.1
  cases w <;> simp only [Wd.Seat, Wd.Spot, Wd.blk] at hs hsp
  case full L s =>
    obtain ⟨n1, h3, h5, h6, h7⟩ := hs
    obtain ⟨⟨⟨-, q1⟩, -, q2⟩, q3⟩ := hsp
    have load (h1 : wp t = 2) (h8 : rk k t.1 % 2 = rk k L % 2) : W.After a (.full L s) (m + 1) := by
      clear h7
      have h9 : (if x.j - 1 < 8 then 442 else 499) < x.i := by
        rcases q3 with ⟨-, q3⟩ | ⟨h, -⟩
        · split at q3 <;> split <;> omega
        · omega
      have h := R.prior_empty (m := m + 1) ⟨t.1.isLt, hw.2⟩ D rfl h1 (v := x.v - 1) (j' := x.j - 1) (by omega) (by omega) (by omega) (.inr ⟨by omega, .inr ⟨by omega, h9⟩⟩)
      exact from_empty R E1 t.1.isLt hw n1 (.inr h8.symm) (hP h)
    rcases h7 with ⟨-, h1, h8, -⟩ | ⟨-, h8, h1, h9, -⟩ | ⟨q, -, h1, -, h8⟩
    · exact load h1 (by rw [h8])
    · obtain ⟨h, -⟩ | ⟨-, q4, q4', q5⟩ := q3
      · omega
      have h := hP (R.prior_full ⟨t.1.isLt, hw.2⟩ D rfl (.inr ⟨h1, q4, q4', rfl⟩) (v := x.v - 1) (j' := x.j - 1) (m := m + 1 + 1) (by omega) (by omega) (by omega) (.inr ⟨by omega, .inr ⟨by omega, q5⟩⟩))
      exact from_empty R E1 t.1.isLt hw n1 (.inl h8) (from_full R E1 t.1.isLt rfl rfl h)
    · refine load h1 ?_
      have := List.mem_of_getElem? h8
      simp [Wd.sources] at this; omega
  case empty c s =>
    obtain ⟨n1, h3, h5, h6, h7⟩ := hs
    obtain ⟨⟨⟨-, q1⟩, -, q2⟩, q3⟩ := hsp
    have h8 := W.set.rk_lt c
    have full (h : wp t = 0 ∧ rk k t.1 % 2 = 0 ∧ (if wp t = 0 then 903 else 1904) = 903 ∨ wp t = 3 ∧ ln t = el t ∧ rk k t.1 % 2 = 1 ∧ (if wp t = 0 then 903 else 1904) = 1904) : W.After a (.full t.1 s) (m + 1 + 1) :=
      hP (R.prior_full ⟨t.1.isLt, hw.2⟩ D rfl h (v := x.v - 1) (j' := x.j - 1) (by omega) (by omega) (by omega) (.inr ⟨by omega, .inr ⟨by omega, by split <;> omega⟩⟩))
    rcases h7 with ⟨h1, -, h2, -⟩ | ⟨h1, -, h2, -⟩
    · have h := full (.inl ⟨h1, by omega, ite_eq_left h1⟩)
      by_cases h9 : rk k c % 2 = 0
      · exact from_full R E1 hw.1 n1.symm (by omega) h
      · have h0 := t.1.isLt
        have hb : rk k t.1 + 1 < 4 := by omega
        have e1 := W.set.rk_bl h0 hb
        have e2 := W.set.bl_bl h0 hb (r' := 0) (by decide)
        exact from_full R E1 hw.1 (n1.symm.trans e2.symm) (by omega) (from_mate R E1 (P := bl k t.1 (rk k t.1 + 1)) ⟨W.set.bl_lt h0 hb, hw.2⟩ e2 ⟨by omega, e1⟩ h)
    · obtain ⟨h, -⟩ | ⟨-, q4, q4', q5⟩ := q3
      · omega
      exact from_full R E1 hw.1 n1.symm h2.symm (full (.inr ⟨h1, q4, q4', ite_eq_right (by omega)⟩))
  case tfull c s =>
    obtain ⟨n1, h1, h3, h5, h6, -⟩ := hs
    obtain ⟨⟨-, q1⟩, q2⟩ := hsp
    exact from_tempty R E1 hw.1 n1.symm h6.symm (hP (R.prior_tempty ⟨t.1.isLt, by rw [h6]; unfold lead; omega, hw.2⟩ D rfl h1 (v := x.v - 1) (by omega) (by omega) (by omega)))
  case tempty L s =>
    obtain ⟨n1, h1, h3, h5, h6, -⟩ := hs
    obtain ⟨⟨-, q1⟩, q2, q3⟩ := hsp
    exact from_tfull R E1 hw n1 h6 (hP (R.prior_tfull ⟨t.1.isLt, hw.2.2⟩ D rfl h1 (v := x.v - 1) (m := m + 1 + 1) (by omega) (by omega) (by omega)))
  case ans c s =>
    obtain ⟨n1, h1, h3, h5, h6, -⟩ := hs
    obtain ⟨⟨-, q1⟩, q2, q3⟩ := hsp
    exact from_back R E1 hw.1 n1.symm (hP (R.prior_back ⟨t.1.isLt, h1, hw.2⟩ D rfl h3 (v := x.v - 1) (by omega) (by omega) (by omega)))
  case back L s =>
    obtain ⟨n1, h3, h5, -⟩ := hs
    obtain ⟨⟨-, q1⟩, q2⟩ := hsp
    exact from_ans R E1 hw n1 (hP (R.prior_ans ⟨t.1.isLt, hw.2.2⟩ D rfl q2 (v := x.v - 1) (m := m + 1 + 1) (by omega) (by omega) (by omega)))
  case go c s =>
    obtain ⟨n1, h1, h3, h5, -⟩ := hs
    obtain ⟨⟨-, q1⟩, q2, q3⟩ := hsp
    exact from_asked R E1 (hP (R.prior_asked hw D n1 h1 (v := x.v - 1) (by omega) (by omega) (by omega)))
  case asked c s =>
    obtain ⟨n1, h1, h3, h5, -⟩ := hs
    obtain ⟨⟨-, q1⟩, q2, q3⟩ := hsp
    exact from_go R E1 (hP (R.prior_go hw D n1 h1 (v := x.v - 1) (m := m + 1 + 1) (by omega) (by omega) (by omega)))
  case gone c => omega
  case bar c b =>
    obtain ⟨n1, ⟨-, h, -⟩ | ⟨rfl, h1, -, ha, hl⟩⟩ := hs
    · omega
    have hx := R.stand D
    unfold Stand at hx; rw [ha] at hx; dsimp only at hx
    obtain ⟨-, x0, ⟨h, -⟩ | ⟨-, -, ⟨q0, q1⟩, hx⟩⟩ := hx
    · cases h
    obtain ⟨v, i', h3, h4, h5⟩ := lap_prev q0 hx hl
    obtain ⟨n', m', _, _, q, hn, Dq⟩ := R.prev_sync D (on_sync (v := v) (show v < W.sq (clu t) by omega) h1 h3) (by rw [x0]; omega)
    exact hP ⟨q, n', 3, _, _, _, _, _, _, ⟨hw, _, _, _, _, _, _, _, n1 ▸ Dq, n1, .inr ⟨rfl, h1, rfl, by rw [h5]⟩⟩, hn, Dq⟩
end

/-- What a wait at an `mbarrier` is. -/
theorem Right.wait_act (R : W.Right) {q : E} {s : Strength Rd} {c : Cond} {v : Val} {o : Nat} (D : W.Do t i x j (.acc ⟨mb t.1 o, .read s (.wait c) v⟩) q) (ho : o < 352) :
    ∃ odd rd sc, x.act = .wait o odd rd sc ∧ s = .strong rd sc ∧ c = .parity odd := by
  obtain ⟨i', x', h, D', ho, -⟩ := R.own_at D.ev (mb_self _ _) (.inl ⟨_, _, ho, rfl⟩)
  obtain rfl : i = i' := congrArg Prod.snd h
  obtain rfl := do_eq D D' rfl
  clear D D'
  generalize x.act = a at *
  generalize hf : mb t.1.val o = fp at ho
  cases ho with
  | wait => obtain ⟨-, rfl⟩ := mb_inj hf; exact ⟨_, _, _, rfl, rfl, rfl⟩
  | barWait => exact (by_bar hf).elim

/-- A thread has waited for each phase before. -/
theorem Right.floor (R : W.Right) {q : E} (h : W.bars.wait w (m + 2) q) (hn : (w.mode k).named = false) : ∃ r, W.bars.wait w (m + 1) r ∧ W.H.po r q := by
  obtain ⟨hw, t, i, x, j, s, c, v, D, hc, h⟩ := h
  suffices hP : W.Prior t i w (m + 1) by
    obtain ⟨r, n, _, _, _, _, _, _, _, hr, hlt, Dr⟩ := hP
    exact ⟨r, hr, W.po Dr.ev D.ev (.inl hlt)⟩
  have hs := R.stand D
  have hS := W.set.steps_pos
  unfold Stand at hs
  cases w <;> simp only [Wd.place, Wd.blk, Wd.Ok] at D hc h hw <;> try subst hc
  case bar b => simp only [Wd.mode] at hn; split at hn <;> cases hn
  all_goals
    obtain ⟨q', rd, sc, ha, rfl, rfl⟩ := R.wait_act D (by spots; omega)
    rw [ha] at hs; try rw [ha] at h
    dsimp only at hs h
    rcases hs with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs
  all_goals first | (exfalso; spots; omega) | skip
  all_goals try simp only [Entry.InStep, Entry.InSq] at hs
  case full.inl s =>
    obtain ⟨v', j', h1, h2, h3⟩ := step_at W.set (v := x.v - 1) (j := x.j - 1) (n := 8 * m + s) (by omega) (by omega)
    exact R.prior_full hw D rfl (.inl ⟨hs.1, hs.2.1, rfl⟩) (v := v') (j' := j') (by omega) h2 (by omega) (by omega)
  case full.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr s =>
    obtain ⟨v', j', h1, h2, h3⟩ := step_at W.set (v := x.v - 1) (j := x.j - 1) (n := 8 * m + s) (by omega) (by omega)
    exact R.prior_full hw D rfl (.inr ⟨hs.1, hs.2.1, hs.2.2.1, rfl⟩) (v := v') (j' := j') (by omega) h2 (by omega) (by omega)
  case empty.inr.inl s =>
    have h4 : (x.v - 1) * steps k + (x.j - 1) = 8 * (m + 2) + s := by have h := h.2.2; rwa [ite_eq_left (by omega)] at h
    obtain ⟨v', j', h1, h2, h3⟩ := step_at W.set (v := x.v - 1) (j := x.j - 1) (n := 8 * (m + 1) + s) (by omega) (by omega)
    exact R.prior_empty hw D rfl h.1 (v := v') (j' := j') (by omega) h2 h1 (by omega)
  case empty.inr.inr.inl s =>
    obtain ⟨i, hi, -, h4⟩ : ∃ i < 8, x.i = 649 + 9 * i ∧ (x.v - 1) * steps k + i = 8 * (m + 2) + s := by have h := h.2.2; rwa [ite_eq_right (by omega)] at h
    obtain ⟨v', j', h1, h2, h3⟩ := step_at W.set (v := x.v - 1) (j := 0) (n := 8 * (m + 1) + s) (by omega) (by omega)
    exact R.prior_empty hw D rfl h.1 (v := v') (j' := j') (by omega) h2 h1 (by omega)
  case tfull.inr.inr.inr.inl s => exact R.prior_tfull hw D rfl h.1 (v := x.v - 5) (by omega) (by omega) (by omega)
  case tempty.inr.inr.inr.inr.inl s =>
    rw [ite_eq_left hs.2.2.2.2.1] at h
    exact R.prior_tempty hw D rfl h.1 (v := x.v - 5) (by omega) (by omega) (by omega)
  case tempty.inr.inr.inr.inr.inr.inl s =>
    obtain ⟨-, -, h1, -, i, hi, h2, -⟩ := hs
    rw [ite_eq_right (by omega)] at h
    obtain ⟨h3, h4, i', hi', h5, h6⟩ := h
    exact R.prior_tempty hw D rfl h3 (v := 4 * (m + 1) + s) (by omega) rfl (by omega)
  case ans.inr.inr.inr.inr.inr.inr.inl s =>
    obtain ⟨j', i1, h1⟩ : ∃ j' i1, wp t = 2 ∧ j' = steps k + 1 ∧ i1 = 563 ∨ wp t = 1 ∧ rk k t.1 = 0 ∧ j' = 0 ∧ i1 = 787 ∨ wp t = 0 ∧ j' = 0 ∧ i1 = 872 ∨ 4 ≤ wp t ∧ j' = 0 ∧ i1 = 1160 ∨ wp t = 3 ∧ ln t = el t ∧ rk k t.1 % 2 = 1 ∧ j' = steps k + 1 ∧ i1 = 1949 := by
      rcases hs.2.1 with h | h | h | h | h
      · exact ⟨_, _, .inl ⟨h, rfl, rfl⟩⟩
      · exact ⟨_, _, .inr (.inl ⟨h.1, h.2, rfl, rfl⟩)⟩
      · exact ⟨_, _, .inr (.inr (.inl ⟨h, rfl, rfl⟩))⟩
      · exact ⟨_, _, .inr (.inr (.inr (.inl ⟨h, rfl, rfl⟩)))⟩
      · exact ⟨_, _, .inr (.inr (.inr (.inr ⟨h.1, h.2.1, h.2.2, rfl, rfl⟩)))⟩
    exact R.prior_ans hw D rfl h1 (v := x.v - 3) (by omega) (by omega) (by omega)
  case back.inr.inr.inr.inr.inr.inr.inr.inl s | back.inr.inr.inr.inr.inr.inr.inr.inr.inl s | back.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl s =>
    have h1 : 2 * (m + 1) + s + 1 < x.v ∧ x.v ≤ W.sq (clu t) + 1 := by have h := h.2.2; split at h <;> omega
    exact R.prior_back hw D rfl h.1 (v := 2 * (m + 1) + s) (by omega) rfl (by omega)
  case go.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl s => exact R.prior_go hw D rfl h.1 (v := x.v - 3) (by omega) (by omega) (by omega)
  case asked.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl s => exact R.prior_asked hw D rfl h.1 (v := x.v - 3) (by omega) (by omega) (by omega)

/-- **A wait asks for the parity of its phases**; one at the block's own barrier, for the phase of the thread's own arrival before it. -/
theorem Right.test (R : W.Right) {q : E} (h : W.bars.wait w m q) : W.bars.Test W.H w m q := by
  obtain ⟨hw, t, i, x, j, s, c, v, D, hc, h⟩ := h
  have hs := R.stand D
  unfold Stand at hs
  cases w <;> simp only [Wd.place, Wd.blk, Wd.Ok] at D hc h hw <;> try subst hc
  case bar b =>
    obtain ⟨n, a, u, Da, rfl, rfl, rfl⟩ : ∃ (n : Nat) (a : E) (u : Val), W.Do t i x 2 (.acc ⟨[.bar t.1 b], .rmw (.strong (.relaxed, .release) .cta) (.bar (n, none) 0 n 1) none u⟩) a ∧ j = 3 ∧ s = .strong .acquire .cta ∧ c = .past u.phase := by
      obtain ⟨i', rc, n, h', h1, h2, h3⟩ := R.own D.ev
      obtain rfl : i = i' := congrArg Prod.snd h'
      rcases h3 with ⟨h3, -⟩ | ⟨x', h3⟩ | ⟨x', -, -, -, ⟨_, _, h3⟩ | ⟨_, _, h3⟩⟩
      · rw [D.tag] at h3; cases h3
      · obtain rfl := Option.some.inj (D.tag.symm.trans h3.tag)
        obtain ⟨_, hd⟩ := h3.did
        have hp := h3.ptr
        obtain ⟨-, ho⟩ := hd.own_word (R.stand D).far hp h2 (.head _) (.inr ⟨_, _, rfl⟩)
        have back {z : Ev Loc} (hj : 2 < j) (hz : (rc.own[2]?).bind (·[0]?) = some z) : ∃ a, W.H.ev a = .own t (t, i) 2 z := W.back D.ev (n := 0) (.inr ⟨rfl, hj⟩) (by simp only [ownAt, h1, Option.bind_some]; exact hz)
        have tag := D.tag
        clear h3 h hs D
        generalize W.told t i = q0 at hd hp
        generalize W.told t (i + 1) = q1 at hd
        generalize hf : [Loc.bar t.1.val b] = fp at ho
        generalize x.act = act at ho hd
        cases ho with
        | wait => exact (by_bar hf.symm).elim
        | barWait =>
          cases hf
          cases hd with
          | loose h => exact (h hp).elim
          | bad => rcases n with _ | n <;> simp at h2
          | @barSync _ _ _ _ u v' =>
            obtain ⟨a, ha⟩ := back (by decide) rfl
            rcases n with _ | n <;> simp [met] at h2
            obtain ⟨rfl, rfl⟩ := h2
            exact ⟨_, a, u, ⟨tag, ha⟩, rfl, rfl, rfl⟩
      · cases h3
      · cases h3
    obtain ⟨m', p, harr, hs⟩ := R.arr_of (w := .bar t.1 b) hw (.own Da)
    obtain rfl : m = m' + 1 := by
      rcases hs.2 with ⟨h1, h2, -⟩ | ⟨h1, -, -, -, h2⟩ <;> rcases h with ⟨h3, h4⟩ | ⟨h3, -, -, h4⟩
      · omega
      · rw [h1] at h3; cases h3
      · rw [h1] at h3; cases h3
      · omega
    refine .inr ⟨by show (Wd.mode k (.bar t.1 b)).named = true; simp only [Wd.mode]; split <;> rfl, m', p, a, rfl, harr, W.ha.po_acc_cause (W.po Da.ev D.ev (.inr ⟨rfl, by decide⟩)) Da.ev D.ev (Exec.proxy_own Da.ev) (Exec.proxy_own D.ev), ?_⟩
    rw [show W.H.rv a = u by simp [Exec.rv, Exec.acc?, Da.ev, Op.mapR]]
    exact ⟨_, _, _, _, _, _, _, D.ev⟩
  all_goals
    obtain ⟨q', rd, sc, ha, rfl, rfl⟩ := R.wait_act D (by spots; omega)
    rw [ha] at hs; try rw [ha] at h
    dsimp only at hs h
    suffices e : q' = odd m by subst e; exact .inl ⟨rfl, _, _, _, _, _, _, _, D.ev⟩
    rcases hs with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs
  all_goals first | (exfalso; spots; omega) | skip
  all_goals try simp only [Entry.InStep, Entry.InSq] at hs
  case full.inl s =>
    rw [hs.2.2.2.2.2]; congr 1; unfold Entry.g; omega
  case full.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr s =>
    rw [hs.2.2.2.2.2.2]; congr 1; unfold Entry.g; omega
  case empty.inr.inl s =>
    have h4 : (x.v - 1) * steps k + (x.j - 1) = 8 * m + s := by have h := h.2.2; rwa [ite_eq_left (by omega)] at h
    rw [hs.2.2.2.2]; congr 1; unfold Entry.g; omega
  case empty.inr.inr.inl s =>
    obtain ⟨i, hi, h3, h4⟩ : ∃ i < 8, x.i = 649 + 9 * i ∧ (x.v - 1) * steps k + i = 8 * m + s := by have h := h.2.2; rwa [ite_eq_right (by omega)] at h
    obtain ⟨-, h5, -, i', hi', h6, -, h7⟩ := hs
    obtain rfl : i = i' := by omega
    rw [show x.v - 1 = W.sq (clu t) by omega] at h4
    rw [h7]; congr 1; omega
  case tfull.inr.inr.inr.inl s => rw [hs.2.2.2.2.2]; congr 1; omega
  case tempty.inr.inr.inr.inr.inl s =>
    rw [ite_eq_left hs.2.2.2.2.1] at h
    rw [hs.2.2.2.2.2.2]; congr 1; omega
  case tempty.inr.inr.inr.inr.inr.inl s =>
    obtain ⟨-, -, h1, -, i, hi, h2, -, h7⟩ := hs
    rw [ite_eq_right (by omega)] at h
    obtain ⟨h3, h4, i', hi', h5, h6⟩ := h
    rw [h7]; congr 1; omega
  case ans.inr.inr.inr.inr.inr.inr.inl s => rw [hs.2.2.2]; congr 1; omega
  case back.inr.inr.inr.inr.inr.inr.inr.inl s =>
    rw [ite_eq_right (by omega)] at h
    rw [hs.2.2.2.2.2.2]; congr 1; omega
  case back.inr.inr.inr.inr.inr.inr.inr.inr.inl s =>
    rw [ite_eq_right (by omega)] at h
    rw [hs.2.2.2.2.2.2]; congr 1; omega
  case back.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl s =>
    rw [ite_eq_left hs.2.2.2.2.1] at h
    rw [hs.2.2.2.2.2.2]; congr 1; omega
  case go.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl s => rw [hs.2.2.2.2.2.2]; congr 1; omega
  case asked.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl s => rw [hs.2.2.2.2.2.2]; congr 1; omega
  case gone.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl => rw [hs.2.2.2.2.2, h.2]

/-- **The barriers keep the ring's rules**, so whoever comes back from a wait has heard all the arrivals of the phases that it waited for (`Ring.Plan.Rules.good`). -/
theorem rules (R : W.Right) : W.bars.Rules W.H where
  finite := W.he.finite_noninitial
  valid := Wd.valid
  word w h := by
    obtain ⟨e, h⟩ := h
    have hw : w.Ok k := by rcases h with ⟨_, _, h⟩ | ⟨_, h⟩ <;> exact h.1
    have hW := Wd.whole hw
    obtain ⟨l, hl⟩ := hW.some
    obtain ⟨hr, hf⟩ : W.H.Reads e ∧ W.H.fp e = w.place := by
      rcases h with ⟨m, p, -, -, t, i, x, i0, -, h⟩ | ⟨m, -, t, i, x, j, s, c, v, D, -⟩
      · obtain ⟨-, h1, h2, -⟩ := R.hit h hl (hW.word hl)
        exact ⟨(h1.modifies (Mode.upd_obj ..)).reads, h2⟩
      · exact ⟨by simp [Exec.Reads, Exec.acc?, D.ev, Op.reads, Op.mapR], by simp [Exec.fp, D.ev, Ev.fp]⟩
    by_cases hb : ∀ c i, w ≠ .bar c i
    · obtain ⟨o, ho⟩ : ∃ o, w.place = mb w.blk o := by cases w <;> first | exact ⟨_, rfl⟩ | exact (hb _ _ rfl).elim
      cases R.at_barrier hr.not_init (by rwa [Exec.In, hf]) hl hW with
      | set D => simp [Exec.Reads, Exec.acc?, D.ev, Op.reads, Op.mapR] at hr
      | read D _ h =>
        obtain ⟨h1, h2⟩ := h _ _ ho
        exact (R.word_mb hw hb D h2 (by rw [h1])).imp fun _ h => h.1
      | hit h =>
        obtain ⟨hr, -, -, ⟨j, y, D⟩, -⟩ := R.hit h hl (hW.word hl)
        obtain ⟨m, p, hs, -⟩ := seat_of W.set hw (R.stand D) hr
        exact (R.word_mb hw hb D (Reaches.late (R.stand D) (ho ▸ hr)) (seat_near hs)).imp fun _ h => h.1
    · push Not at hb
      obtain ⟨c, b, rfl⟩ := hb
      exact R.word_bar hw hr (by rw [Exec.In, hf]; exact .head _)
  bounds h := h.2.1
  unique {w m p a b} h h' := by
    obtain ⟨hw, -, t, i, x, i0, hs, h⟩ := h
    obtain ⟨-, -, t', i', x', i0', hs', h'⟩ := h'
    obtain ⟨l, hl⟩ := (Wd.whole hw).some
    have hW := (Wd.whole hw).word hl
    obtain ⟨-, -, -, ⟨j, y, D⟩, -⟩ := R.hit h hl hW
    obtain ⟨-, -, -, ⟨j', y', D'⟩, -⟩ := R.hit h' hl hW
    obtain ⟨rfl, h1, h2, h3⟩ := seat_one W.set hw (L := chosen k) (V := W.sq) (R.stand D) (R.stand D') (R.mem D).2 (R.mem D').2 hs hs'
    obtain ⟨rfl, rfl⟩ := R.once D D' ⟨h1, h2, h3⟩
    exact R.hit_unique h h' hl hW
  seat h h' := by
    obtain ⟨hw, -, t, i, x, i0, hs, h⟩ := h
    obtain ⟨-, -, t', i', x', i0', hs', h'⟩ := h'
    obtain ⟨rfl, -, rfl⟩ := h.one h'
    exact seat_det hw hs hs'
  update h := by
    obtain ⟨hw, -, t, i, x, i0, hs, h⟩ := h
    obtain ⟨l, hl⟩ := (Wd.whole hw).some
    exact (R.hit h hl ((Wd.whole hw).word hl)).2.1
  test h := R.test h
  reuse h E1 := reuse R E1 h
  floor h hn := R.floor h hn
end World
end Lachesis.GemmListener
