import Kernels.GemmListener.GoesFill

/-! # The seats of the other barriers -/

namespace Lachesis.GemmListener.World
open Front Exec

variable {k : KLaunch} {d : KDecoded} {E : Type} (W : World k d E) (t : Thread k) {v j p : Nat}

/-- An arrival at `t`'s block. -/
theorem puts_own {W : World k d E} {t u : Thread k} (h : ∀ r' < 4, bl k u.1 r' = bl k t.1 r') {o : Nat} {wr : Wr} {s : Scope} {q r : Nat} (hr : rk k t.1 = r) {c : Nat} (hq : q < c) :
    Puts k u.1 (.arrive r o 0 wr s) (mb t.1 o) ((Ring.Mode.ring c []).upd q) := by
  have := Puts.arrive (k := k) (c := u.1) (r := r) (o := o) (tx := 0) (wr := wr) (s := s)
  rw [h r (hr ▸ W.set.rk_lt t.1), ← hr, own_bl W t] at this
  rw [Ring.Mode.upd_ring hq, ← hr]; exact this

theorem half_eq (v : Nat) : v = 2 * (v / 2) + v % 2 := by omega
theorem quarter_eq (v : Nat) : v = 4 * (v / 4) + v % 4 := by omega

theorem asked_seat (hr : rk k t.1 = 0) (hv : v < W.sq (World.clu t)) (hp : p < 32) : ∃ u y, W.Fills t (.asked t.1 (v % 2)) (v / 2) p u y ∧ wp u = 1 ∧ y.v = v + 1 := by
  obtain ⟨u, h1, h2, h3, h5, h6, h7⟩ := W.thread_ t (r := 0) (by decide) (w := 1) (by decide) hp
  obtain ⟨m, hm⟩ := (mem_ask (k := k) (c := u.1) (w := wp u) (l := ln u) (W := el u) (a := W.ans (World.clu u)) (v := v) h3 h2).2.1
  refine ⟨u, _, ⟨h1, mem_prog h1 hv hm, nofun, ⟨?_, h3, Nat.succ_pos _, half_eq v, h5.symm, _, _, rfl⟩, puts_own (W := W) h7 hr hp⟩, h3, rfl⟩
  exact h6.trans (by have := own_bl W t; rwa [hr] at this)

theorem go_seat (hr : rk k t.1 = 0) (hv : v < W.sq (World.clu t)) (hp : p < 32) : ∃ u y, W.Fills t (.go t.1 (v % 2)) (v / 2) p u y ∧ wp u = 2 ∧ y.v = v + 1 ∧ y.j = 0 := by
  obtain ⟨u, h1, h2, h3, h5, h6, h7⟩ := W.thread_ t (r := 0) (by decide) (w := 2) (by decide) hp
  obtain ⟨m, hm⟩ := (mem_go (k := k) (c := u.1) (w := wp u) (l := ln u) (W := el u) (a := W.ans (World.clu u)) (v := v) h3 h2).2
  refine ⟨u, _, ⟨h1, mem_prog h1 hv hm, nofun, ⟨?_, h3, Nat.succ_pos _, half_eq v, h5.symm, _, _, rfl⟩, puts_own (W := W) h7 hr hp⟩, h3, rfl, rfl⟩
  exact h6.trans (by have := own_bl W t; rwa [hr] at this)

theorem ans_seat (hv : v < W.sq (World.clu t)) (hp : p < 2) : ∃ u y, W.Fills t (.ans t.1 (v % 2)) (v / 2) p u y ∧ wp u = 1 ∧ y.v = v + 1 ∧ y.i ≤ 757 := by
  have h4 := W.set.rk_lt t.1
  obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
  · obtain ⟨u, h1, h2, h3, h5, h6, h7⟩ := W.thread_ t (r := 0) (by decide) (w := 1) (by decide) (show rk k t.1 < 32 by omega)
    obtain ⟨m, hm⟩ := (mem_ask (k := k) (c := u.1) (w := wp u) (l := ln u) (W := el u) (a := W.ans (World.clu u)) (v := v) h3 h2).2.2.2.1 (by rw [h5]; exact h4)
    refine ⟨u, _, ⟨h1, mem_prog h1 hv hm, nofun, ⟨h1, h2, h3, Nat.succ_pos _, half_eq v, .inl ⟨rfl, h5, _, _, rfl⟩⟩, ?_⟩, h3, rfl, (by decide : 746 ≤ 757)⟩
    have := Puts.arrive (k := k) (c := u.1) (r := ln u) (o := ansAt (v % 2)) (tx := 16) (wr := .release) (s := .cta)
    rw [h5, h7 _ h4, own_bl W t] at this; rw [h5]; exact this
  · obtain ⟨u, h1, h2, h3, h5, h6, h7⟩ := W.thread_ t (r := 0) (by decide) (w := 1) (by decide) (chosen_lt (bl k t.1 0) 1)
    obtain ⟨m, hm⟩ := (mem_ask (k := k) (c := u.1) (w := wp u) (l := ln u) (W := el u) (a := W.ans (World.clu u)) (v := v) h3 h2).2.2.2.2
    refine ⟨u, _, ⟨h1, mem_prog h1 hv hm, fun _ => by rw [h5, el, h6, h3], ⟨h1, h2, h3, Nat.succ_pos _, half_eq v, .inr ⟨rfl, rfl⟩⟩, ?_⟩, h3, rfl, (by decide : 757 ≤ 757)⟩
    have := Puts.ask (k := k) (c := u.1) (s := v % 2) h4
    rw [h7 _ h4, own_bl W t] at this; exact this

/-- Each seat of the readers is somebody's: of a listener, the elected lane's. -/
theorem readAt_all (hp : p < 802) : ∃ r w, r < 4 ∧ w < 8 ∧ ∀ L < 32, ∃ l < 32, p = Wd.readAt r w l ∧ (w = 2 ∨ w = 1 ∧ r = 0 ∨ w = 0 ∨ 4 ≤ w ∨ w = 3 ∧ r % 2 = 1 ∧ l = L) := by
  by_cases h : p < 800
  · have key : ∀ q < 25, ∃ r < 4, ∃ w < 8, w ≠ 3 ∧ q = (if r = 0 then w - w / 4 else 7 + 6 * (r - 1) + (w - 1 - w / 4)) ∧ (w = 2 ∨ w = 1 ∧ r = 0 ∨ w = 0 ∨ 4 ≤ w) := by decide
    obtain ⟨r, hr, w, hw, h3, h1, h2⟩ := key (p / 32) (by omega)
    exact ⟨r, w, hr, hw, fun _ _ => ⟨p % 32, by omega, by unfold Wd.readAt; rw [ite_eq_right h3, ← h1]; omega, by omega⟩⟩
  · exact ⟨2 * (p - 800) + 1, 3, by omega, by decide, fun L hL => ⟨L, hL, by unfold Wd.readAt; rw [ite_eq_left rfl]; omega, by omega⟩⟩

theorem back_seat (hr : rk k t.1 = 0) (hv : v < W.sq (World.clu t)) (hp : p < 802) : ∃ u y, W.Fills t (.back t.1 (v % 2)) (v / 2) p u y ∧ y.v = v + 1 := by
  obtain ⟨r, w, hr4, hw, h⟩ := readAt_all hp
  obtain ⟨l, hl, rfl, h'⟩ := h _ (chosen_lt (k := k) (bl k t.1 r) w)
  obtain ⟨u, h1, h2, h3, h5, h6, h7⟩ := W.thread_ t hr4 hw hl
  obtain ⟨j, i, i', m, -, hm, -⟩ := mem_read (k := k) (c := u.1) (w := wp u) (l := ln u) (W := el u) (a := W.ans (World.clu u)) (v := v) (by rw [h2, h5, el, h6, h3]; exact h')
  exact ⟨u, _, ⟨h1, mem_prog h1 hv hm, nofun, ⟨h1, Nat.succ_pos _, half_eq v, by rw [h2, h3, h5], _, _, rfl⟩, puts_own (W := W) h7 hr hp⟩, rfl⟩

/-- A stage is given back by the commits of the cluster's two multiplying warps, and in the second blocks of the pairs also by their two listeners. -/
theorem empty_seat (hv : v < W.sq (World.clu t)) (hj : j < steps k) (hp : p < 2 + 2 * (rk k t.1 % 2)) :
    ∃ u y, W.Fills t (.empty t.1 ((v * steps k + j) % 8)) ((v * steps k + j) / 8) p u y ∧ (wp u = 0 ∨ wp u = 3) ∧ y.v = v + 1 ∧ y.j = j + 1 := by
  have hg : v * steps k + j = 8 * ((v * steps k + j) / 8) + (v * steps k + j) % 8 := by omega
  have h4 := W.set.rk_lt t.1
  have hbl := own_bl W t
  have e : ((Wd.empty t.1 ((v * steps k + j) % 8)).mode k).upd p = .mb 1 0 := Ring.Mode.upd_ring hp
  by_cases h2p : p < 2
  · obtain ⟨u, h1, h2, h3, h5, h6, h7⟩ := W.thread_ t (show 2 * p < 4 by omega) (w := 0) (by decide) (chosen_lt (bl k t.1 (2 * p)) 0)
    obtain ⟨m, hm⟩ := ((mem_mult (k := k) (c := u.1) (w := wp u) (l := ln u) (W := el u) (a := W.ans (World.clu u)) (v := v) h3 (by rw [h2]; omega)).2.2.2 j hj).2.2
    refine ⟨u, _, ⟨h1, mem_prog h1 hv hm, fun _ => by rw [h5, el, h6, h3], ⟨h1, Nat.succ_pos _, Nat.succ_pos _, hg, .inl ⟨h3, rfl, h2, h2p⟩⟩, ?_⟩, .inl h3, rfl, rfl⟩
    have := Puts.commit (k := k) (c := u.1) (o := emptyAt ((v * steps k + j) % 8)) (ds := [0, 1, 2, 3]) (r := rk k t.1) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
    rw [h7 _ h4, hbl] at this; rw [e]; exact this
  · obtain ⟨u, h1, h2, h3, h5, h6, h7⟩ := W.thread_ t (show rk k t.1 % 2 + 2 * (p - 2) < 4 by omega) (w := 3) (by decide) (chosen_lt (bl k t.1 (rk k t.1 % 2 + 2 * (p - 2))) 3)
    obtain ⟨i, m, -, hm⟩ := (mem_hear (k := k) (c := u.1) (w := wp u) (l := ln u) (W := el u) (a := W.ans (World.clu u)) (v := v) ⟨h3, by rw [h2]; omega, by rw [h5, el, h6, h3]⟩ hj).2.2 (rk k t.1) (by omega) h4
    refine ⟨u, _, ⟨h1, mem_prog h1 hv hm, nofun, ⟨h1, Nat.succ_pos _, Nat.succ_pos _, hg, .inr ⟨h3, ⟨_, _, rfl⟩, by rw [h2]; dsimp only [Wd.blk]; omega, by rw [h2]; omega⟩⟩, ?_⟩, .inr h3, rfl, rfl⟩
    dsimp only; rw [e]; have := Puts.arrive (k := k) (c := u.1) (r := rk k t.1) (o := emptyAt ((v * steps k + j) % 8)) (tx := 0) (wr := .relaxed) (s := .cluster)
    rw [h7 _ h4, hbl] at this; exact this

theorem tfull_seat (hv : v < W.sq (World.clu t)) (hp : p < 1) : ∃ u y, W.Fills t (.tfull t.1 (v % 4)) (v / 4) p u y ∧ wp u = 0 ∧ y.v = v + 1 ∧ y.j = steps k + 1 := by
  obtain rfl : p = 0 := by omega
  have h4 := W.set.rk_lt t.1
  have hl4 : lead (rk k t.1) < 4 := by unfold lead; omega
  obtain ⟨u, h1, h2, h3, h5, h6, h7⟩ := W.thread_ t hl4 (w := 0) (by decide) (chosen_lt (bl k t.1 (lead (rk k t.1))) 0)
  obtain ⟨m, hm⟩ := (mem_mult (k := k) (c := u.1) (w := wp u) (l := ln u) (W := el u) (a := W.ans (World.clu u)) (v := v) h3 (by rw [h2]; unfold lead; omega)).2.2.1
  refine ⟨u, _, ⟨h1, mem_prog h1 hv hm, fun _ => by rw [h5, el, h6, h3], ⟨h1, h3, Nat.succ_pos _, quarter_eq v, h2, rfl, _, rfl⟩, ?_⟩, h3, rfl, rfl⟩
  have := Puts.commit (k := k) (c := u.1) (o := tfullAt (v % 4)) (ds := [rk k u.1, rk k u.1 + 1]) (r := rk k t.1) (by rw [h2]; simp only [List.mem_cons, List.not_mem_nil, or_false]; unfold lead; omega)
  rw [h7 _ h4, own_bl W t] at this; exact this

theorem tempty_seat (hr : rk k t.1 % 2 = 0) (hv : v < W.sq (World.clu t)) (hp : p < 256) : ∃ u y, W.Fills t (.tempty t.1 (v % 4)) (v / 4) p u y ∧ 4 ≤ wp u ∧ y.v = v + 1 := by
  have h4 := W.set.rk_lt t.1
  obtain ⟨u, h1, h2, h3, h5, h6, h7⟩ := W.thread_ t (show rk k t.1 + p / 128 < 4 by omega) (w := 4 + p % 128 / 32) (by omega) (show p % 32 < 32 by omega)
  obtain ⟨m, hm⟩ := (mem_store (k := k) (c := u.1) (w := wp u) (l := ln u) (W := el u) (a := W.ans (World.clu u)) (v := v) (by omega)).2
  have hl : lead (rk k u.1) = rk k t.1 := by rw [h2]; unfold lead; omega
  refine ⟨u, _, ⟨h1, mem_prog h1 hv hm, nofun, ⟨h1, by omega, Nat.succ_pos _, quarter_eq v, hl, ?_, _, _, by dsimp only [Wd.blk]; rw [hl]⟩, ?_⟩, by omega, rfl⟩
  · dsimp only [Wd.blk]; rw [h2, h3, h5]; omega
  · dsimp only; rw [hl]; exact puts_own (W := W) h7 rfl hp

theorem gone_seat (hp : p < 32) : ∃ u y, W.Fills t (.gone t.1) 0 p u y ∧ rk k u.1 = mate (rk k t.1) ∧ wp u = 0 ∧ y.v = W.sq (World.clu t) + 1 ∧ y.j = 0 ∧ y.i = if rk k u.1 % 2 = 0 then 1086 else 1073 := by
  have h4 := W.set.rk_lt t.1
  obtain ⟨u, h1, h2, h3, h5, h6, h7⟩ := W.thread_ t (show mate (rk k t.1) < 4 by unfold mate; split <;> omega) (w := 0) (by decide) hp
  obtain ⟨i, m, wr, hm, hi⟩ := mem_gone (k := k) (c := u.1) (w := wp u) (V := W.sq (World.clu u)) h3
  have hl : mate (rk k u.1) = rk k t.1 := by rw [h2]; unfold mate; split <;> split <;> omega
  refine ⟨u, _, ⟨h1, mem_acts.2 (.inr (.inr (.inr hm))), nofun, ⟨h1, h3, rfl, h2, h5.symm, _, _, by dsimp only [Wd.blk]; rw [hl]⟩, ?_⟩, h2, h3, by rw [h1], rfl, hi⟩
  dsimp only; rw [hl]; exact puts_own (W := W) h7 rfl hp
end Lachesis.GemmListener.World
