import Kernels.GemmListener.HeldEvs

/-! # Where the entries of a list are, and which seat of the barriers' plan each takes -/

namespace Lachesis.GemmListener
open Front Ring

variable {k : KLaunch} {d : KDecoded}

/-- Entry `x` of thread `t` has a seat at the word `fp`, whose update is `up`. -/
def Sits (t : Thread k) (x : Entry) (fp : Fp) (up : Upd) : Prop :=
  ∃ (w : Wd) (m p : Nat), w.Ok k ∧ w.place = fp ∧ p < (w.mode k).slots ∧ (w.mode k).upd p = up ∧ w.Seat m p t x

namespace World
variable {E : Type} (W : World k d E)

/-- What the lists say of entry `x` of thread `t`, by its action: its places, its seats, its waits. -/
def Sit (t : Thread k) (x : Entry) : Prop := match x.act with
  | .init o _ => ∃ q, o = 8 * q ∧ setAt[q]? = some (wp t, x.i) ∧ x.v = 0 ∧ x.j = 0 ∧ (x.lead = true ∨ ln t = el t)
  | .query o _ _ => 362 < x.i ∧ o % 8 = 0 ∧ o < 344
  | .wait o _ _ _ => 362 < x.i ∧ (o % 8 = 0 ∧ o < 344) ∧ ∀ {i j s c v e}, W.Do t i x j (.acc ⟨mb t.1 o, .read s (.wait c) v⟩) e → ∃ w m, w.place = mb t.1 o ∧ W.bars.wait w m e
  | .arrive r o tx _ _ => (r < 4 ∧ o % 8 = 0 ∧ o < 352) ∧ Sits t x (mb (bl k t.1 r) o) (.mb 1 (tx : Nat))
  | .load ds o o' _ _ _ _ => ∀ r ∈ ds, (r < 4 ∧ 33792 ≤ o ∧ o + 8192 ≤ smBytes ∧ o' % 8 = 0 ∧ o' < 352) ∧ Sits t x (mb (bl k t.1 r) o') (.mb 0 (-(8192 : Nat)))
  | .ask s => s < 2 ∧ ∀ r < 4, Sits t x (mb (bl k t.1 r) (ansAt s)) (.mb 0 (-16))
  | .commit o ds => (o % 8 = 0 ∧ o < 352) ∧ ∀ r ∈ ds, r < 4 ∧ Sits t x (mb (bl k t.1 r) o) (.mb 1 0)
  | .barArr id n | .barSync id n => Sits t x [.bar t.1 id] (.bar (n, none) 0 n 1)
  | .clu true => x.v = 0 ∧ x.j = 0 ∧ x.i = 252
  | .answer s _ => s < 2 | .store q _ _ _ => q < 4 | .mma s _ _ _ => s < 8 | .stage i _ => i < 128 | .cols i => i < 32 | .put o _ _ _ => 512 ≤ o ∧ o + 16 ≤ 33280
  | _ => True

variable {W} {t : Thread k} {x : Entry} {v g : Nat}

section
variable (h : Setup k d)
include h

theorem nearby {r : Nat} (hr : r < 4) : bl k t.1 0 = bl k (bl k t.1 r) 0 := (h.bl_bl t.1.isLt hr (by decide)).symm

theorem sit_back {wr sc} (hv : x.v = v + 1) (ha : x.act = .arrive 0 (backAt (v % 2)) 0 wr sc) :
    Sits t x (mb (bl k t.1 0) (backAt (v % 2))) (.mb 1 ((0 : Nat) : Int)) := by
  have hr := h.rk_lt t.1; have := h.wp_lt t; have := ln_lt t
  have hp : Wd.readAt (rk k t.1) (wp t) (ln t) < 802 := by
    unfold Wd.readAt; split_ifs <;> omega
  exact ⟨.back (bl k t.1 0) (v % 2), v / 2, _, ⟨h.bl_lt t.1.isLt (by decide), h.rk_bl t.1.isLt (by decide), Nat.mod_lt _ (by decide)⟩, rfl, hp, Mode.upd_ring hp, nearby h (by decide), by omega, by omega, rfl, _, _, ha⟩

theorem sit_go {wr sc} (hv : x.v = v + 1) (ha : x.act = .arrive 0 (goAt (v % 2)) 0 wr sc) (hw : wp t = 2) (hr : rk k t.1 = 0) :
    Sits t x (mb (bl k t.1 0) (goAt (v % 2))) (.mb 1 ((0 : Nat) : Int)) := by
  have e : bl k t.1 0 = t.1 := by rw [← hr]; exact h.bl_rk t.1.isLt
  rw [e]
  exact ⟨.go t.1 (v % 2), v / 2, _, ⟨t.1.isLt, hr, Nat.mod_lt _ (by decide)⟩, rfl, ln_lt t, Mode.upd_ring (ln_lt t), rfl, hw, by omega, by omega, rfl, _, _, ha⟩
theorem sit_asked {wr sc} (hv : x.v = v + 1) (ha : x.act = .arrive 0 (askedAt (v % 2)) 0 wr sc) (hw : wp t = 1) (hr : rk k t.1 = 0) :
    Sits t x (mb (bl k t.1 0) (askedAt (v % 2))) (.mb 1 ((0 : Nat) : Int)) := by
  have e : bl k t.1 0 = t.1 := by rw [← hr]; exact h.bl_rk t.1.isLt
  rw [e]
  exact ⟨.asked t.1 (v % 2), v / 2, _, ⟨t.1.isLt, hr, Nat.mod_lt _ (by decide)⟩, rfl, ln_lt t, Mode.upd_ring (ln_lt t), rfl, hw, by omega, by omega, rfl, _, _, ha⟩
theorem sit_ans {wr sc} (hv : x.v = v + 1) (ha : x.act = .arrive (ln t) (ansAt (v % 2)) 16 wr sc) (hw : wp t = 1) (hr : rk k t.1 = 0) (hl : ln t < 4) :
    Sits t x (mb (bl k t.1 (ln t)) (ansAt (v % 2))) (.mb 1 ((16 : Nat) : Int)) :=
  ⟨.ans (bl k t.1 (ln t)) (v % 2), v / 2, 0, ⟨h.bl_lt t.1.isLt hl, Nat.mod_lt _ (by decide)⟩, rfl, Nat.le_of_ble_eq_true rfl, rfl, nearby h hl, hr, hw, by omega, by omega, .inl ⟨rfl, (h.rk_bl t.1.isLt hl).symm, _, _, ha⟩⟩
theorem sit_ask (hv : x.v = v + 1) (ha : x.act = .ask (v % 2)) (hw : wp t = 1) (hr : rk k t.1 = 0) {r : Nat} (hl : r < 4) :
    Sits t x (mb (bl k t.1 r) (ansAt (v % 2))) (.mb 0 (-16)) :=
  ⟨.ans (bl k t.1 r) (v % 2), v / 2, 1, ⟨h.bl_lt t.1.isLt hl, Nat.mod_lt _ (by decide)⟩, rfl, Nat.le_of_ble_eq_true rfl, rfl, nearby h hl, hr, hw, by omega, by omega, .inr ⟨rfl, ha⟩⟩
theorem sit_tempty {wr sc} (hv : x.v = v + 1) (ha : x.act = .arrive (lead (rk k t.1)) (temptyAt (v % 4)) 0 wr sc) (hw : 4 ≤ wp t) :
    Sits t x (mb (bl k t.1 (lead (rk k t.1))) (temptyAt (v % 4))) (.mb 1 ((0 : Nat) : Int)) := by
  have hr := h.rk_lt t.1; have := h.wp_lt t; have := ln_lt t
  have hl : lead (rk k t.1) < 4 := by unfold lead; omega
  have e := h.rk_bl t.1.isLt hl
  have hp : 128 * (rk k t.1 - lead (rk k t.1)) + 32 * (wp t - 4) + ln t < 256 := by unfold lead; omega
  refine ⟨.tempty (bl k t.1 (lead (rk k t.1))) (v % 4), v / 4, _, ⟨h.bl_lt t.1.isLt hl, by rw [e]; unfold lead; omega, Nat.mod_lt _ (by decide)⟩, rfl, hp, Mode.upd_ring hp, nearby h hl, hw, by omega, by omega, e.symm, by simp only [Wd.blk, e], ?_⟩
  simp only [Wd.blk, e]; exact ⟨_, _, ha⟩
theorem sit_gone {wr sc} (ha : x.act = .arrive (mate (rk k t.1)) doneAt 0 wr sc) (hw : wp t = 0) :
    Sits t x (mb (bl k t.1 (mate (rk k t.1))) doneAt) (.mb 1 ((0 : Nat) : Int)) := by
  have hr := h.rk_lt t.1
  have hl : mate (rk k t.1) < 4 := by unfold mate; split <;> omega
  have e := h.rk_bl t.1.isLt hl
  refine ⟨.gone (bl k t.1 (mate (rk k t.1))), 0, _, h.bl_lt t.1.isLt hl, rfl, ln_lt t, Mode.upd_ring (ln_lt t), nearby h hl, hw, rfl, ?_, rfl, ?_⟩ <;> simp only [Wd.blk, e]
  · unfold mate; split <;> split <;> omega
  · exact ⟨_, _, ha⟩

/-- The place of a step's number among the fillings of the stages. -/
theorem sit_full {wr sc} {j : Nat} (hv : x.v = v + 1) (hj : x.j = j + 1) (hg : v * steps k + j = g) (ha : x.act = .arrive (rk k t.1) (fullAt (g % 8)) 24576 wr sc) (hw : wp t = 2) :
    Sits t x (mb (bl k t.1 (rk k t.1)) (fullAt (g % 8))) (.mb 1 ((24576 : Nat) : Int)) := by
  rw [h.bl_rk t.1.isLt]
  refine ⟨.full t.1 (g % 8), g / 8, 0, ⟨t.1.isLt, Nat.mod_lt _ (by decide)⟩, rfl, by simp only [Wd.mode, Mode.slots]; omega, rfl, rfl, by omega, by omega, ?_, .inl ⟨rfl, hw, rfl, _, _, ha⟩⟩
  rw [hv, hj, Nat.add_sub_cancel, Nat.add_sub_cancel, hg]; omega
/-- The listener, at the barrier of its pair's first block. -/
theorem sit_heard {wr sc} {j : Nat} (hv : x.v = v + 1) (hj : x.j = j + 1) (hg : v * steps k + j = g) (ha : x.act = .arrive (lead (rk k t.1)) (fullAt (g % 8)) 0 wr sc) (hw : wp t = 3) (hr : rk k t.1 % 2 = 1) :
    Sits t x (mb (bl k t.1 (lead (rk k t.1))) (fullAt (g % 8))) (.mb 1 ((0 : Nat) : Int)) := by
  have h4 := h.rk_lt t.1
  have hl : lead (rk k t.1) < 4 := by unfold lead; omega
  have e := h.rk_bl t.1.isLt hl
  have e2 : lead (rk k t.1) % 2 = 0 := by unfold lead; omega
  refine ⟨.full (bl k t.1 (lead (rk k t.1))) (g % 8), g / 8, 1, ⟨h.bl_lt t.1.isLt hl, Nat.mod_lt _ (by decide)⟩, rfl, by simp only [Wd.mode, Mode.slots]; omega, by simp [Wd.mode, Mode.upd, e, e2], nearby h hl, by omega, by omega, ?_, .inr (.inl ⟨rfl, ?_, hw, ?_, ?_⟩)⟩
  · rw [hv, hj, Nat.add_sub_cancel, Nat.add_sub_cancel, hg]; omega
  all_goals simp only [Wd.blk, e]
  · exact e2
  · unfold lead; omega
  · exact ⟨_, _, ha⟩
theorem sit_load {j r : Nat} {ds o a X Y Z} (hv : x.v = v + 1) (hj : x.j = j + 1) (hg : v * steps k + j = g) (ha : x.act = .load ds o (fullAt (g % 8)) a X Y Z) (hw : wp t = 2) (hr : r < 4)
    (hs : ∃ q < 3, (Wd.sources r)[q]? = some (rk k t.1, Wd.part x.i)) : Sits t x (mb (bl k t.1 r) (fullAt (g % 8))) (.mb 0 (-((8192 : Nat) : Int))) := by
  obtain ⟨q, hq3, hq⟩ := hs
  have e := h.rk_bl t.1.isLt hr
  refine ⟨.full (bl k t.1 r) (g % 8), g / 8, 2 - rk k (bl k t.1 r) % 2 + q, ⟨h.bl_lt t.1.isLt hr, Nat.mod_lt _ (by decide)⟩, rfl, by simp only [Wd.mode, Mode.slots, List.length_cons, List.length_nil]; omega, Wd.upd_full hq3, nearby h hr, by omega, by omega, ?_, .inr (.inr ⟨q, rfl, hw, ⟨_, _, _, _, _, _, ha⟩, ?_⟩)⟩
  · rw [hv, hj, Nat.add_sub_cancel, Nat.add_sub_cancel, hg]; omega
  · simp only [Wd.blk, e]; exact hq
theorem sit_empty {j r : Nat} (hv : x.v = v + 1) (hj : x.j = j + 1) (hg : v * steps k + j = g) (ha : x.act = .commit (emptyAt (g % 8)) [0, 1, 2, 3]) (hw : wp t = 0) (hr2 : rk k t.1 % 2 = 0)
    (hr : r < 4) : Sits t x (mb (bl k t.1 r) (emptyAt (g % 8))) (.mb 1 0) := by
  have h4 := h.rk_lt t.1
  have hp : rk k t.1 / 2 < 2 + 2 * (rk k (bl k t.1 r) % 2) := by omega
  refine ⟨.empty (bl k t.1 r) (g % 8), g / 8, _, ⟨h.bl_lt t.1.isLt hr, Nat.mod_lt _ (by decide)⟩, rfl, hp, Mode.upd_ring hp, nearby h hr, by omega, by omega, ?_, .inl ⟨hw, ha, by omega, by omega⟩⟩
  rw [hv, hj, Nat.add_sub_cancel, Nat.add_sub_cancel, hg]; omega
/-- The listener, at the barriers of the blocks that fill its stage's second half. -/
theorem sit_hear {wr sc} {j r : Nat} (hv : x.v = v + 1) (hj : x.j = j + 1) (hg : v * steps k + j = g) (ha : x.act = .arrive r (emptyAt (g % 8)) 0 wr sc) (hw : wp t = 3) (hr : r < 4) (hr2 : rk k t.1 % 2 = 1 ∧ r % 2 = 1) :
    Sits t x (mb (bl k t.1 r) (emptyAt (g % 8))) (.mb 1 ((0 : Nat) : Int)) := by
  have h4 := h.rk_lt t.1
  have e := h.rk_bl t.1.isLt hr
  have hp : 2 + rk k t.1 / 2 < 2 + 2 * (rk k (bl k t.1 r) % 2) := by omega
  refine ⟨.empty (bl k t.1 r) (g % 8), g / 8, _, ⟨h.bl_lt t.1.isLt hr, Nat.mod_lt _ (by decide)⟩, rfl, hp, Mode.upd_ring hp, nearby h hr, by omega, by omega, ?_, .inr ⟨hw, ?_, ?_, rfl⟩⟩
  · rw [hv, hj, Nat.add_sub_cancel, Nat.add_sub_cancel, hg]; omega
  all_goals simp only [Wd.blk, e]
  · exact ⟨_, _, ha⟩
  · exact hr2.1.trans hr2.2.symm
theorem sit_tfull {r : Nat} (hv : x.v = v + 1) (ha : x.act = .commit (tfullAt (v % 4)) [rk k t.1, rk k t.1 + 1]) (hw : wp t = 0) (hr2 : rk k t.1 % 2 = 0) (hs : r = rk k t.1 ∨ r = rk k t.1 + 1) :
    r < 4 ∧ Sits t x (mb (bl k t.1 r) (tfullAt (v % 4))) (.mb 1 0) := by
  have h4 := h.rk_lt t.1
  have hr : r < 4 := by omega
  have e := h.rk_bl t.1.isLt hr
  exact ⟨hr, .tfull (bl k t.1 r) (v % 4), v / 4, 0, ⟨h.bl_lt t.1.isLt hr, Nat.mod_lt _ (by decide)⟩, rfl, Nat.le_of_ble_eq_true rfl, rfl, nearby h hr, hw, by omega, by omega, by simp only [Wd.blk, e]; unfold lead; omega, rfl, _, ha⟩
theorem sit_bar6 (ha : x.act = .barArr 6 160 ∨ x.act = .barSync 6 160) : Sits t x [.bar t.1 6] (.bar (160, none) 0 160 1) := by
  have := h.wp_lt t; have := ln_lt t
  exact ⟨.bar t.1 6, 0, if wp t = 0 then ln t else 32 * (wp t - 3) + ln t, ⟨t.1.isLt, .inr rfl⟩, rfl, by change _ < 160; split <;> omega, rfl, rfl, .inl ⟨rfl, rfl, rfl, ha⟩⟩
theorem sit_bar1 (ha : x.act = .barSync 1 128) (hw : 4 ≤ wp t) : Sits t x [.bar t.1 1] (.bar (128, none) 0 128 1) := by
  have := h.wp_lt t; have := ln_lt t
  exact ⟨.bar t.1 1, _, _, ⟨t.1.isLt, .inl rfl⟩, rfl, by change _ < 128; omega, rfl, rfl, .inr ⟨rfl, hw, rfl, ha, rfl⟩⟩

/-! ## Waits -/

variable {i j : Nat} {s : Strength Rd} {cd : Cond} {u : Val} {e : E}

theorem sits_ans (hv : x.v = v + 1) (D : W.Do t i x j (.acc ⟨mb t.1 (ansAt (v % 2)), .read s (.wait cd) u⟩) e) : ∃ w m, w.place = mb t.1 (ansAt (v % 2)) ∧ W.bars.wait w m e :=
  ⟨.ans t.1 (v % 2), v / 2 + 1, rfl, ⟨t.1.isLt, Nat.mod_lt _ (by decide)⟩, t, i, x, j, s, cd, u, D, rfl, by omega, by omega⟩
theorem sits_empty {j' : Nat} (hv : x.v = v + 1) (hj : x.j = j' + 1) (hg : v * steps k + j' = g) (hw : wp t = 2)
    (D : W.Do t i x j (.acc ⟨mb t.1 (emptyAt (g % 8)), .read s (.wait cd) u⟩) e) : ∃ w m, w.place = mb t.1 (emptyAt (g % 8)) ∧ W.bars.wait w m e := by
  refine ⟨.empty t.1 (g % 8), g / 8, rfl, ⟨t.1.isLt, Nat.mod_lt _ (by decide)⟩, t, i, x, j, s, cd, u, D, rfl, hw, by omega, ?_⟩
  rw [ite_eq_left (by omega), hv, hj, Nat.add_sub_cancel, Nat.add_sub_cancel, hg]; omega
theorem wait_empty_end {q : Nat} (hv : x.v = v + 1) (hj : x.j = 0) (hq : q < 8) (hi : x.i = 649 + 9 * q) (hw : wp t = 2)
    (D : W.Do t i x j (.acc ⟨mb t.1 (emptyAt ((v * steps k + q) % 8)), .read s (.wait cd) u⟩) e) : ∃ w m, w.place = mb t.1 (emptyAt ((v * steps k + q) % 8)) ∧ W.bars.wait w m e := by
  refine ⟨.empty t.1 ((v * steps k + q) % 8), (v * steps k + q) / 8, rfl, ⟨t.1.isLt, Nat.mod_lt _ (by decide)⟩, t, i, x, j, s, cd, u, D, rfl, hw, by omega, ?_⟩
  rw [ite_eq_right (by omega)]
  exact ⟨q, hq, hi, by rw [hv, Nat.add_sub_cancel]; omega⟩
theorem wait_asked (hv : x.v = v + 1) (hw : wp t = 2) (hr : rk k t.1 = 0) (D : W.Do t i x j (.acc ⟨mb t.1 (askedAt (v % 2)), .read s (.wait cd) u⟩) e) : ∃ w m, w.place = mb t.1 (askedAt (v % 2)) ∧ W.bars.wait w m e :=
  ⟨.asked t.1 (v % 2), v / 2, rfl, ⟨t.1.isLt, hr, Nat.mod_lt _ (by decide)⟩, t, i, x, j, s, cd, u, D, rfl, hw, by omega, by omega⟩
theorem wait_go (hv : x.v = v + 1) (hw : wp t = 1) (hr : rk k t.1 = 0) (D : W.Do t i x j (.acc ⟨mb t.1 (goAt (v % 2)), .read s (.wait cd) u⟩) e) : ∃ w m, w.place = mb t.1 (goAt (v % 2)) ∧ W.bars.wait w m e :=
  ⟨.go t.1 (v % 2), v / 2 + 1, rfl, ⟨t.1.isLt, hr, Nat.mod_lt _ (by decide)⟩, t, i, x, j, s, cd, u, D, rfl, hw, by omega, by omega⟩
/-- The wait for a slot's readers: before a request, and twice in the end. -/
theorem sits_back (hv : 0 < x.v) (hw : wp t = 1) (hr : rk k t.1 = 0) {n : Nat} (hn : if x.i = 811 then x.v = n else x.v - 1 = n) (D : W.Do t i x j (.acc ⟨mb t.1 (backAt (n % 2)), .read s (.wait cd) u⟩) e) :
    ∃ w m, w.place = mb t.1 (backAt (n % 2)) ∧ W.bars.wait w m e :=
  ⟨.back t.1 (n % 2), n / 2, rfl, ⟨t.1.isLt, hr, Nat.mod_lt _ (by decide)⟩, t, i, x, j, s, cd, u, D, rfl, hw, by omega, by split at hn <;> simp only [*, ↓reduceIte] <;> omega⟩
theorem sits_full {j' : Nat} (hv : x.v = v + 1) (hj : x.j = j' + 1) (hg : v * steps k + j' = g) (hw : wp t = 0 ∧ rk k t.1 % 2 = 0 ∨ wp t = 3)
    (D : W.Do t i x j (.acc ⟨mb t.1 (fullAt (g % 8)), .read s (.wait cd) u⟩) e) : ∃ w m, w.place = mb t.1 (fullAt (g % 8)) ∧ W.bars.wait w m e := by
  refine ⟨.full t.1 (g % 8), g / 8 + 1, rfl, ⟨t.1.isLt, Nat.mod_lt _ (by decide)⟩, t, i, x, j, s, cd, u, D, rfl, by omega, ?_, hw⟩
  rw [hv, hj, Nat.add_sub_cancel, Nat.add_sub_cancel, hg]; omega
/-- The wait for an accumulator to be read: before a square, and for each in the end. -/
theorem sits_tempty (hv : 0 < x.v) (hw : wp t = 0) (hr : rk k t.1 % 2 = 0) {n : Nat} (hn : if x.i = 890 then x.v - 1 = n else ∃ q < 4, x.i = 1041 + 9 * q ∧ x.v - 1 + q = n)
    (D : W.Do t i x j (.acc ⟨mb t.1 (temptyAt (n % 4)), .read s (.wait cd) u⟩) e) : ∃ w m, w.place = mb t.1 (temptyAt (n % 4)) ∧ W.bars.wait w m e := by
  refine ⟨.tempty t.1 (n % 4), n / 4, rfl, ⟨t.1.isLt, hr, Nat.mod_lt _ (by decide)⟩, t, i, x, j, s, cd, u, D, rfl, hw, by omega, ?_⟩
  rw [show 4 * (n / 4) + n % 4 = n by omega]; exact hn
theorem sits_tfull (hv : x.v = v + 1) (hw : 4 ≤ wp t) (D : W.Do t i x j (.acc ⟨mb t.1 (tfullAt (v % 4)), .read s (.wait cd) u⟩) e) : ∃ w m, w.place = mb t.1 (tfullAt (v % 4)) ∧ W.bars.wait w m e :=
  ⟨.tfull t.1 (v % 4), v / 4 + 1, rfl, ⟨t.1.isLt, Nat.mod_lt _ (by decide)⟩, t, i, x, j, s, cd, u, D, rfl, hw, by omega, by omega⟩
theorem sits_gone (hw : wp t = 0) (D : W.Do t i x j (.acc ⟨mb t.1 doneAt, .read s (.wait cd) u⟩) e) : ∃ w m, w.place = mb t.1 doneAt ∧ W.bars.wait w m e :=
  ⟨.gone t.1, 1, rfl, t.1.isLt, t, i, x, j, s, cd, u, D, rfl, hw, rfl⟩

/-! ## The parts of a list -/

omit h in
theorem nil : ∀ x ∈ ([] : List Entry), W.Sit t x := fun _ hx => absurd hx List.not_mem_nil

theorem all_reading {v j m : Nat} {f : Fin 5 → Nat} (hf : 362 < f 0) : ∀ x ∈ reading v j m f, W.Sit t x := by
  simp only [reading, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  have : v % 2 < 2 := Nat.mod_lt _ (by decide)
  refine ⟨⟨hf, by unfold ansAt; omega, fun D => sits_ans h rfl D⟩, this, trivial, trivial, ⟨by unfold backAt; omega, sit_back h rfl rfl⟩⟩

theorem all_opening : ∀ x ∈ opening k t.1 (wp t) (ln t) (el t), W.Sit t x := by
  have fence {i m : Nat} : W.Sit t (initFence i m) := trivial
  have set_ {w i m : Nat} {xs : List (Nat × Nat × Nat)} (hw : wp t = w) (hx : ∀ p ∈ xs, p.2.1 % 8 = 0 ∧ setAt[p.2.1 / 8]? = some (w, p.1)) : ∀ x ∈ setUp i m xs, W.Sit t x := by
    intro x hx'
    rcases List.mem_cons.1 hx' with rfl | hx'
    · trivial
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx'
      obtain ⟨h1, h2⟩ := hx p hp
      exact ⟨p.2.1 / 8, by change p.2.1 = _; omega, by rw [hw]; exact h2, rfl, rfl, .inl rfl⟩
  have if_ {p : Prop} [Decidable p] {l : List Entry} (hl : p → ∀ x ∈ l, W.Sit t x) : ∀ x ∈ (if p then l else []), W.Sit t x := by
    split
    · exact hl ‹_›
    · intro x hx; cases hx
  unfold opening
  repeat' first | refine List.forall_mem_append.2 ⟨?_, ?_⟩ | refine List.forall_mem_cons.2 ⟨?_, ?_⟩
  all_goals first
    | exact fun x hx => absurd hx List.not_mem_nil
    | exact trivial
    | exact ⟨rfl, rfl, rfl⟩
    | exact if_ fun hw => set_ hw (by first | decide | simp [inits0, loop, fullAt, emptyAt, setAt])
    | exact if_ fun hw => List.forall_mem_cons.2 ⟨⟨42, rfl, by rw [hw.1]; rfl, rfl, rfl, .inr hw.2⟩, fun x hx => absurd hx List.not_mem_nil⟩

theorem all_before : ∀ x ∈ before (wp t), W.Sit t x := by
  unfold before
  split
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨trivial, trivial, sit_bar6 h (.inl rfl), trivial⟩
  split
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨sit_bar6 h (.inr rfl), trivial⟩
  · intro x hx; cases hx

omit h in
theorem all_loop {st : Nat → List Entry} (hs : ∀ j, ∀ x ∈ st j, W.Sit t x) (f g : Nat) : ∀ x ∈ loop st f g, W.Sit t x := fun x hx => by
  obtain ⟨j, -, -, hx⟩ := mem_loop.1 hx; exact hs j x hx
omit h in
theorem all_if {p : Prop} [Decidable p] {l l' : List Entry} (hl : p → ∀ x ∈ l, W.Sit t x) (hl' : ¬p → ∀ x ∈ l', W.Sit t x) : ∀ x ∈ (if p then l else l'), W.Sit t x := by
  split
  · exact hl ‹_›
  · exact hl' ‹_›

theorem all_load1 {a : Nat → Nat} {v j m i : Nat} (hw : wp t = 2) (hi : i = 437 ∨ i = 494) : ∀ x ∈ load1 k t.1 (ln t) (el t) a v j (v * steps k + j) m i, W.Sit t x := by
  have hr := h.rk_lt t.1
  have hg : (v * steps k + j) % 8 < 8 := Nat.mod_lt _ (by decide)
  have hb : smBytes = 230400 := rfl
  unfold load1
  have q : (emptyAt ((v * steps k + j + 1) % 8)) % 8 = 0 ∧ emptyAt ((v * steps k + j + 1) % 8) < 344 := by unfold emptyAt; omega
  refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨?_, all_if (fun hl => ?_) fun _ => nil⟩, ?_⟩, all_if (fun _ => ?_) fun _ => nil⟩ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · exact ⟨⟨by change 362 < i + 5; omega, by unfold emptyAt; omega, fun D => sits_empty h rfl rfl rfl hw D⟩, trivial⟩
  · exact ⟨by unfold fullAt; omega, sit_full h rfl rfl rfl rfl hw⟩
  rotate_right
  · exact ⟨Nat.le_of_ble_eq_true rfl, q⟩
  · refine ⟨⟨by change 362 < i + 19; omega, q⟩, trivial, fun r hr' => ?_, fun r hr' => ?_⟩
    · have h4 : r < 4 := by simp at hr'; omega
      refine ⟨⟨h4, by unfold rowsAt; omega, by unfold rowsAt; omega, by unfold fullAt; omega, by unfold fullAt; omega⟩, sit_load h rfl rfl rfl rfl hw h4 ⟨rk k t.1 / 2, by omega, ?_⟩⟩
      rw [show Wd.part _ = 0 by rcases hi with rfl | rfl <;> rfl]
      generalize rk k t.1 = R at *
      simp at hr'; interval_cases R <;> rcases hr' with rfl | rfl <;> rfl
    · obtain rfl := List.mem_singleton.1 hr'
      refine ⟨⟨hr, by unfold colsAt; omega, by unfold colsAt; omega, by unfold fullAt; omega, by unfold fullAt; omega⟩, sit_load h rfl rfl rfl rfl hw hr ⟨2, by decide, ?_⟩⟩
      rw [show Wd.part _ = 1 by rcases hi with rfl | rfl <;> rfl]; rfl

theorem all_loading (hw : wp t = 2) {a : Nat → Nat} (v : Nat) : ∀ x ∈ loading k t.1 (wp t) (ln t) (el t) a v, W.Sit t x := by
  have : v % 2 < 2 := Nat.mod_lt _ (by decide)
  unfold loading
  refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨all_if (fun hr => ?_) fun _ => nil, ?_⟩, ?_⟩, ?_⟩, all_reading h (by decide)⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨⟨Nat.le_of_ble_eq_true rfl, by unfold askedAt; omega, fun D => wait_asked h rfl hw hr D⟩, by unfold goAt; omega, sit_go h rfl rfl hw hr⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨Nat.le_of_ble_eq_true rfl, by unfold emptyAt; omega⟩
  · exact all_loop (fun j => all_load1 h hw (by split <;> simp)) _ _
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; trivial

theorem all_listening (hw : wp t = 3) (hr2 : rk k t.1 % 2 = 1) (v : Nat) : ∀ x ∈ listening k t.1 (wp t) v, W.Sit t x := by
  have hr := h.rk_lt t.1
  unfold listening
  refine List.forall_mem_append.2 ⟨all_loop (fun j => ?_) _ _, all_reading h (by decide)⟩
  have hg : (v * steps k + j) % 8 < 8 := Nat.mod_lt _ (by decide)
  unfold hear1
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨Nat.le_of_ble_eq_true rfl, by unfold fullAt; omega, fun D => sits_full h rfl rfl rfl (.inr hw) D⟩, trivial, ⟨by unfold fullAt lead; omega, sit_heard h rfl rfl rfl rfl hw hr2⟩,
    ⟨by unfold emptyAt; omega, sit_hear h rfl rfl rfl rfl hw (by decide) ⟨hr2, rfl⟩⟩, by unfold emptyAt; omega, sit_hear h rfl rfl rfl rfl hw (by decide) ⟨hr2, rfl⟩⟩

theorem all_asking (hw : wp t = 1) (hr : rk k t.1 = 0) (v : Nat) : ∀ x ∈ asking (wp t) (ln t) v, W.Sit t x := by
  have : v % 2 < 2 := Nat.mod_lt _ (by decide)
  unfold asking
  refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨?_, all_if (fun hl => ?_) fun _ => nil⟩, ?_⟩, all_reading h (by decide)⟩ <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · exact ⟨⟨Nat.le_of_ble_eq_true rfl, by unfold goAt; omega, fun D => wait_go h rfl hw hr D⟩, ⟨by unfold askedAt; omega, sit_asked h rfl rfl hw hr⟩, ⟨Nat.le_of_ble_eq_true rfl, by unfold backAt; omega, fun D => sits_back h (n := v) (Nat.succ_pos _) hw hr (by exact rfl) D⟩, trivial⟩
  · exact ⟨by unfold ansAt; omega, sit_ans h rfl rfl hw hr hl⟩
  · exact ⟨trivial, trivial, this, fun r hr' => sit_ask h rfl rfl hw hr hr'⟩

theorem all_multiplying (hw : wp t = 0) (v : Nat) : ∀ x ∈ multiplying k t.1 (wp t) v, W.Sit t x := by
  unfold multiplying
  refine all_if (fun hr => ?_) fun _ => all_reading h (by decide)
  have : v % 4 < 4 := Nat.mod_lt _ (by decide)
  refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨all_reading h (by decide), ?_⟩, all_loop (fun j => ?_) _ _⟩, ?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨⟨Nat.le_of_ble_eq_true rfl, by unfold fullAt; omega⟩, Nat.le_of_ble_eq_true rfl, by unfold temptyAt; omega, fun D => sits_tempty h (n := v) (Nat.succ_pos _) hw hr (by exact rfl) D⟩
  · have hg : (v * steps k + j) % 8 < 8 := Nat.mod_lt _ (by decide)
    unfold mul1
    refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨?_, all_if (fun _ => ?_) fun _ => nil⟩, ?_⟩ <;> simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    · exact ⟨⟨Nat.le_of_ble_eq_true rfl, by unfold fullAt; omega, fun D => sits_full h rfl rfl rfl (.inl ⟨hw, hr⟩) D⟩, trivial, ⟨Nat.le_of_ble_eq_true rfl, by unfold fullAt; omega, fun D => sits_full h rfl rfl rfl (.inl ⟨hw, hr⟩) D⟩, trivial, trivial⟩
    · exact ⟨Nat.le_of_ble_eq_true rfl, by unfold fullAt; omega⟩
    exact ⟨trivial, hg, trivial, hg, trivial, hg, trivial, hg, trivial, by unfold emptyAt; omega, fun r hr' => ⟨by simp at hr'; omega, sit_empty h rfl rfl rfl rfl hw hr (by simp at hr'; omega)⟩⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨trivial, by unfold tfullAt; omega, fun r hr' => sit_tfull h rfl rfl hw hr (by simpa using hr')⟩

theorem all_storing (hw : 4 ≤ wp t) {a : Nat → Nat} (v : Nat) : ∀ x ∈ storing k t.1 (wp t) (ln t) a v, W.Sit t x := by
  have h8 := h.wp_lt t; have hl := ln_lt t
  have : v % 4 < 4 := Nat.mod_lt _ (by decide)
  have at_ : 32 * (wp t - 4) + ln t < 128 := by omega
  have hr : lead (rk k t.1) < 4 := by have := h.rk_lt t.1; unfold lead; omega
  have bar {v i m : Nat} : W.Sit t ⟨v, 0, i, m, .barSync 1 128, false⟩ := sit_bar1 h rfl hw
  have sc {q m i : Nat} (hq : q < 4) : ∀ x ∈ scales k v q m i, W.Sit t x := by
    unfold scales
    refine all_if (fun _ x hx => ?_) fun _ => nil
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have := List.mem_range.1 hj
    change 8 * q + j < 32; omega
  have sd {q m i i' i'' : Nat} (hq : q < 4) : ∀ x ∈ scaled k t.1 (wp t) (ln t) a v q m i i' i'', W.Sit t x := by
    unfold scaled
    refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨all_if (fun _ => ?_) fun _ => nil, ?_⟩, all_if (fun _ => ?_) fun _ => nil⟩, fun x hx => ?_⟩, ?_⟩
    case refine_4 =>
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      have hj := List.mem_range.1 hj
      have : (32 * (wp t - 4) + ln t) / 2 % 4 ^^^ j < 4 := Nat.xor_lt_two_pow (n := 2) (Nat.mod_lt _ (by decide)) hj
      change 512 ≤ bufAt q + _ ∧ bufAt q + _ + 16 ≤ 33280; unfold bufAt; omega
    all_goals simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    · exact ⟨⟨Nat.le_of_ble_eq_true rfl, by unfold tfullAt; omega, fun D => sits_tfull h rfl hw D⟩, trivial⟩
    · trivial
    · exact ⟨trivial, trivial, by unfold temptyAt; omega, sit_tempty h rfl rfl hw⟩
    · exact ⟨trivial, bar⟩
  have cp {q m i i' : Nat} (hq : q < 4) : ∀ x ∈ copied k t.1 (wp t) a v q m i i', W.Sit t x := by
    unfold copied
    refine List.forall_mem_append.2 ⟨all_if (fun _ => ?_) fun _ => nil, ?_⟩ <;> simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    · exact ⟨hq, trivial, trivial⟩
    · exact bar
  have row {m : Nat} : ∀ x ∈ scaleRow k t.1 (wp t) (ln t) a v m, W.Sit t x := by
    unfold scaleRow
    refine all_if (fun _ => all_if (fun _ => ?_) fun _ => nil) fun _ => ?_ <;> simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] <;> trivial
  have col {m : Nat} : ∀ x ∈ scaleCol k t.1 (wp t) (ln t) a v m, W.Sit t x := by
    unfold scaleCol
    refine all_if (fun _ => List.forall_mem_append.2 ⟨all_if (fun _ => ?_) fun _ => ?_, ?_⟩) fun _ => ?_ <;> simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    · exact ⟨trivial, at_⟩
    · exact at_
    · exact bar
    · trivial
  unfold storing
  exact List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨all_reading h (by decide), row⟩, col⟩, List.forall_mem_singleton.2 ⟨Nat.le_of_ble_eq_true rfl, by unfold tfullAt; omega⟩⟩, sc (q := 0) (by decide)⟩, sd (q := 0) (by decide)⟩, cp (q := 0) (by decide)⟩, sc (q := 1) (by decide)⟩, sd (q := 1) (by decide)⟩, cp (q := 1) (by decide)⟩, sc (q := 2) (by decide)⟩, sd (q := 2) (by decide)⟩, cp (q := 2) (by decide)⟩, sc (q := 3) (by decide)⟩, sd (q := 3) (by decide)⟩, cp (q := 3) (by decide)⟩

theorem all_closing (V : Nat) : ∀ x ∈ closing k t.1 (wp t) V, W.Sit t x := by
  have hr := h.rk_lt t.1
  unfold closing
  refine all_if (fun hw x hx => ?_) fun _ => all_if (fun hw => ?_) fun _ => all_if (fun hw => ?_) fun _ => nil
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    have hq := List.mem_range.1 hq
    exact ⟨by change 362 < 649 + 9 * q; omega, by unfold emptyAt; omega, fun D => wait_empty_end h rfl rfl hq rfl hw D⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨⟨Nat.le_of_ble_eq_true rfl, by unfold backAt; omega, fun D => sits_back h (n := V) (Nat.succ_pos _) hw.1 hw.2 (by exact rfl) D⟩, Nat.le_of_ble_eq_true rfl, by unfold backAt; omega, fun D => sits_back h (n := V + 1) (Nat.succ_pos _) hw.1 hw.2 (by exact rfl) D⟩
  · have hm : mate (rk k t.1) < 4 := by unfold mate; split <;> omega
    refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨?_, all_if (fun hr x hx => ?_) fun _ => ?_⟩, ?_⟩, all_if (fun hr => ?_) fun _ => nil⟩, ?_⟩
    case refine_2 =>
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      have hq := List.mem_range.1 hq
      exact ⟨by change 362 < 1041 + 9 * q; omega, by unfold temptyAt; omega, fun D => sits_tempty h (n := V + q) (Nat.succ_pos _) hw hr (by rw [ite_eq_right (by change ¬1041 + 9 * q = 890; omega)]; exact ⟨q, hq, rfl, rfl⟩) D⟩
    all_goals simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    · trivial
    · exact ⟨⟨hm, by decide⟩, sit_gone h rfl hw⟩
    · exact ⟨⟨Nat.le_of_ble_eq_true rfl, by decide, fun D => sits_gone h hw D⟩, trivial, trivial⟩
    · exact ⟨⟨hm, by decide⟩, sit_gone h rfl hw⟩
    · trivial

/-- **All that the lists say of places, seats and waits.** -/
theorem sit : ∀ x ∈ W.prog t, W.Sit t x := by
  unfold prog acts
  refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨all_opening h, ?_⟩, all_loop (fun v => ?_) _ _⟩, all_closing h _⟩
  · by_cases h3 : wp t = 3
    · unfold before; rw [h3]; exact nil
    · exact all_before h
  · unfold visit
    split
    · exact all_loading h ‹_› v
    split
    · obtain ⟨h1, h2, -⟩ := ‹wp t = 3 ∧ _›; exact all_listening h h1 h2 v
    split
    · obtain ⟨h1, h2⟩ := ‹wp t = 1 ∧ _›; exact all_asking h h1 h2 v
    split
    · exact all_multiplying h ‹_› v
    split
    · exact all_storing h ‹_› v
    · exact nil

omit h in
/-- Each barrier has its line in the opening of one lane. -/
theorem sets_up {c q w i : Nat} (hs : setAt[q]? = some (w, i)) (W' : Nat) : ∃ m n b, (⟨0, 0, i, m, .init (8 * q) n, b⟩ : Entry) ∈ opening k c w W' W' := by
  let at_ (xs : List (Nat × Nat × Nat)) : List (Nat × Nat) := xs.map fun p => (p.1, p.2.1)
  let parts (w : Nat) : List (Nat × Nat) := if w = 0 then loop (fun s => [(74 + 4 * s, fullAt s), (76 + 4 * s, emptyAt s)]) 8 0 ++ [(249, doneAt)] else
    if w = 1 then at_ inits1 else if w = 3 then at_ inits3 ++ at_ inits6 else if w = 4 then at_ inits4 else if w = 5 then at_ inits5 else []
  have key : ∀ q < 43, ∀ p ∈ setAt[q]?, (p.1 = 0 ∨ p.1 = 1 ∨ p.1 = 3 ∨ p.1 = 4 ∨ p.1 = 5) ∧ (p.2, 8 * q) ∈ parts p.1 := by decide +kernel
  have h0 : at_ (inits0 k c) = loop (fun s => [(74 + 4 * s, fullAt s), (76 + 4 * s, emptyAt s)]) 8 0 := rfl
  have up {a m : Nat} {xs : List (Nat × Nat × Nat)} (hp : (i, 8 * q) ∈ at_ xs) : ∃ n, (⟨0, 0, i, m, .init (8 * q) n, true⟩ : Entry) ∈ setUp a m xs := by
    obtain ⟨⟨a, b, n⟩, h1, h2⟩ := List.mem_map.1 hp
    obtain rfl : a = i := congrArg Prod.fst h2
    obtain rfl : b = 8 * q := congrArg Prod.snd h2
    exact ⟨n, .tail _ (List.mem_map.2 ⟨_, h1, rfl⟩)⟩
  obtain ⟨hw, hp⟩ := key q (List.getElem?_eq_some_iff.1 hs).1 _ hs
  rcases hw with hw | hw | hw | hw | hw <;> obtain rfl : w = _ := hw
  on_goal 1 => rcases List.mem_append.1 hp with hp | hp
  on_goal 4 => rcases List.mem_append.1 hp with hp | hp
  · rw [← h0] at hp; obtain ⟨n, hn⟩ := up (a := 63) (m := 6) hp; exact ⟨6, n, true, by simp only [opening, ↓reduceIte, List.mem_append, hn, true_or, or_true]⟩
  · obtain ⟨rfl, hq⟩ := Prod.mk.inj (List.mem_singleton.1 hp); rw [hq]; exact ⟨u6 0, 32, false, by simp only [opening, ↓reduceIte, and_self, List.mem_append]; exact .inl (.inr (.head _))⟩
  · obtain ⟨n, hn⟩ := up (a := 120) (m := u1 1) hp; exact ⟨u1 1, n, true, by simp only [opening, ↓reduceIte, List.mem_append, hn, true_or, or_true]⟩
  · obtain ⟨n, hn⟩ := up (a := 151) (m := u3 3) hp; exact ⟨u3 3, n, true, by simp only [opening, ↓reduceIte, List.mem_append, hn, true_or, or_true]⟩
  · obtain ⟨n, hn⟩ := up (a := 226) (m := u6 3) hp; exact ⟨u6 3, n, true, by simp only [opening, ↓reduceIte, List.mem_append, hn, true_or, or_true]⟩
  · obtain ⟨n, hn⟩ := up (a := 170) (m := u4 4) hp; exact ⟨u4 4, n, true, by simp only [opening, ↓reduceIte, List.mem_append, hn, true_or, or_true]⟩
  · obtain ⟨n, hn⟩ := up (a := 194) (m := u5 5) hp; exact ⟨u5 5, n, true, by simp only [opening, ↓reduceIte, List.mem_append, hn, true_or, or_true]⟩
end
end World
end Lachesis.GemmListener
