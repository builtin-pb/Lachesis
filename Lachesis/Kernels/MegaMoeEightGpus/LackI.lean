import Kernels.MegaMoeEightGpus.LackH

/-! # Whom an accumulator's wait lacks -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring2

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u v : Thread k} {i j n g : Nat} {a : Access Loc Empty .thread}

namespace World
/-- An update that a record issues is there. -/
theorem hit_unit {c o : Nat} {rc : Rec} {m : Nat} {x : Ev Loc} {v : Val} {q : Upd} (hr : (W.runs u)[i]? = some rc) (hd : W.Done u i) (hx : (rc.own[0]?).bind (·[m]?) = some x) (hb : (rc.unit[m]?).bind (·[0]?) = some (Access.signal (mb k c o) q v)) : ∃ a i0, Hit W u i c o q a i0 := by
  obtain ⟨a, i0, h1, h2⟩ := signal_there hr hd hx hb
  exact ⟨a, i0, ⟨0, _, h1⟩, .inr ⟨v, h2⟩⟩
/-- An arrival that a record makes is there. -/
theorem hit_own {c o : Nat} {rc : Rec} {sm : Rd × Wr} {sc : Scope} {x : Nat} {z : Int} {v : Val} (hr : (W.runs u)[i]? = some rc) (hd : W.Done u i) (h : rc = ⟨[[.acc ⟨mb k c o, .rmw (.strong sm sc) (.mb x z) (some .ret) v⟩]], []⟩) (hs : ∃ y, sm = (.relaxed, y)) : ∃ a, Hit W u i c o (.mb x z) a a := by
  obtain ⟨a, ha⟩ := hd ((own_of hr).2 (by rw [h]; rfl) : ownAt W.X.all u i 0 0 = some _)
  obtain ⟨y, rfl⟩ := hs
  exact ⟨a, ⟨0, _, ha⟩, .inl ⟨rfl, _, _, _, ha, ⟨_, _, rfl⟩, .inr rfl⟩⟩

theorem _root_.Lachesis.MegaMoeEightGpus.role3458 : (∀ w < 16, ∀ r < 2, (roleAt 3458).testBit (2 * w + r) = true → 8 ≤ w) ∧ ∀ p, p = 2138 ∨ p = 2389 → ∀ w < 16, ∀ r < 2, (roleAt p).testBit (2 * w + r) = true → w = 6 ∧ r = 0 := by
  refine ⟨by decide +kernel, ?_⟩
  rintro p (rfl | rfl) <;> decide +kernel

/-- **The epilogue waits for a round's products**: the matrix unit or its block's tokens' loader is not through the round. -/
theorem lack_products (S : W.Stuck) (h : W.Rests t i) (hp : W.pc t i = 3458) (hn : rnd W t i = n + 1) :
    ∃ u iu, W.Real u iu ∧ W.InLoop u iu ∧ (wp u = 4 ∨ wp u = 6 ∧ rk u = 0) ∧ ld u.1 = ld t.1 ∧ stp W u iu < begins W u.1 (n + 1) := by
  have TN := S.tot.toSums
  obtain ⟨j, a, hh, hno⟩ := id h
  have hc148 := W.set.cta t
  have h8 : 8 ≤ wp t := by
    have h1 := role hh.lt hh.past (by omega)
    rw [hp] at h1
    exact role3458.1 _ (W.wp_lt t) _ (rk_lt t) h1
  have hc : Con t := ⟨by omega, by omega⟩
  obtain ⟨n', y, k1, k2, k3⟩ := heard_task hc hh.lt hh.past (by
    rw [hp]; exact (by decide : ∀ w < 16, ∀ r < 2, 8 ≤ w → within (byeOf w r).D 3458 = true) _ (W.wp_lt t) _ (rk_lt t) h8)
  obtain rfl : n' = n := by omega
  rcases (halt_acc S.toStopped TN hh hno).1 n' hp hn with h3 | h3
  · by_contra hcon
    push Not at hcon
    refine h3 fun p hp' => ?_
    have hp' : p < 2 := by simpa [accP, Mode.slots] using hp'
    rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
    · rcases signal_made S hc148 k3 k2 with ⟨u, iu, g1, g2, g3, g4, g5, g6⟩ | ⟨v, iv, g1, g2, g3, g4, g5⟩
      · have hd : W.Done u iu := g4 iu (Nat.lt_succ_self iu)
        have hr := List.getElem?_eq_getElem g3
        obtain ⟨-, m, u0, u1, e1, -, e2⟩ := last_rec g5 g3 (g4.mono (Nat.le_succ iu)) hr (done_step S.toStopped g3 hd)
        obtain rfl : m = n' := by omega
        have hld : ld u.1 = ld t.1 := by rw [g1]; unfold ld; omega
        obtain ⟨a1, i0, hh1⟩ : ∃ a i0, Hit W u iu t.1 (229568 + 8 * (m % 2)) (.mb 1 0) a i0 := by
          rcases (show t.1.val = ld u.1 + 0 ∨ t.1.val = ld u.1 + 1 by rw [hld]; unfold ld; omega) with h | h
          · rw [h]; exact hit_unit (m := 0) (x := .issue .commit) (v := u0) hr hd (by rw [e2]; rfl) (by rw [e2]; rfl)
          · rw [h]; exact hit_unit (m := 1) (x := .issue .commit) (v := u1) hr hd (by rw [e2]; rfl) (by rw [e2]; rfl)
        exact ⟨a1, acc_full.2 ⟨Nat.mod_lt _ (by decide), u, iu, i0, g4.mono (Nat.le_succ iu), g3, by omega, .inl ⟨g5, hld, rfl⟩, hh1⟩⟩
      · have := hcon v iv g3 g4 (.inr ⟨g2, by unfold rk; rw [g1]; unfold ld; omega⟩) (by rw [g1]; unfold ld; omega)
        omega
    · rcases round_made S hc148 rfl k3 k2 with ⟨u, iu, g1, g2, g3, g4, g5, g6⟩ | ⟨v, iv, g1, g2, g3, g4, g5⟩
      · have hd : W.Done u iu := g4 iu (Nat.lt_succ_self iu)
        have hr := List.getElem?_eq_getElem g3
        obtain ⟨-, m, u0, e1, e2⟩ := done_rec g5 g3 (g4.mono (Nat.le_succ iu)) hr (done_step S.toStopped g3 hd)
        obtain rfl : m = n' := by omega
        rw [g1] at e2
        obtain ⟨a1, hh1⟩ := hit_own hr hd e2 ⟨_, rfl⟩
        exact ⟨a1, acc_full.2 ⟨Nat.mod_lt _ (by decide), u, iu, a1, g4.mono (Nat.le_succ iu), g3, by omega, .inr ⟨g5, g1, rfl⟩, hh1⟩⟩
      · have := hcon v iv g3 g4 (.inl g2) (by rw [g1])
        omega
  · exfalso
    obtain ⟨a1, ha1⟩ := h3 0 (by simp [accP, Mode.slots])
    obtain ⟨-, u, iu, i0, b1, b2, b3, b4, b6⟩ := acc_full.1 ha1
    obtain ⟨b4, b5, -⟩ : W.pc u iu = 2364 ∧ ld u.1 = ld t.1 ∧ True := by
      rcases b4 with ⟨h1, h2, -⟩ | ⟨-, -, h⟩
      · exact ⟨h1, h2, trivial⟩
      · cases h
    obtain ⟨jr, yr, hroot⟩ := b6.root
    have hwu := last_wp b4 b2 b1
    obtain ⟨jq, q, v, d1, d2, d3, d4, -⟩ := mm_there TN hroot (n := n' + 2) (by rw [(mm_cnt b2 hwu).1 (by omega)]; omega)
    obtain ⟨iv, a2, e1, e2, e3, e4, e5⟩ := tempty_heard TN d4 (n := n' + 2) (n' := n') (.inl ⟨d2, d3⟩) (by omega) (by omega) h8 b5.symm
    obtain ⟨jr', yr', hroot'⟩ := e5.hit.root
    have f1 : iv ≤ i := by rcases hh.last hroot' with h | h <;> omega
    have f2 := (epi_cnt e1 e2).1 e3
    have f3 := (epi_cnt hh.lt hh.past).2 hp
    have f4 := (W.way t).cnt_mono (K := 3458) f1
    omega

/-- How often a lane of the epilogue has given an accumulator back. -/
theorem back_rnd (hw : 8 ≤ wp v) (hi : i ≤ (W.runs v).length) (hp : W.Past v i) {x : Int} (h : tab epBack (W.pc v i) = some x) (hl : W.pc v i < 6503) : (cntL backL (W.st v) i : Int) - rnd W v i = x := by
  have := vs_at epBack_ok.1 (by decide) (by decide) (mask_ep W hw) shuns_nil hi hp h hl
  rw [cntL_one] at this
  have hw16 := W.wp_lt v
  have e : (lp v).K = 3436 := (by decide : ∀ w < 16, ∀ r < 2, 8 ≤ w → (lpOf w r).K = 3436) _ hw16 _ (rk_lt v) hw
  unfold rnd; rw [e]; exact this
/-- **The matrix unit waits for an accumulator**: an epilogue has not given it back, two rounds before the next. -/
theorem lack_acc (S : W.Stuck) (h : W.Rests t i) (hp : W.pc t i = 2138 ∧ rnd W t i = n + 1 ∨ W.pc t i = 2389 ∧ rnd W t i = n) :
    ∃ u iu, W.Real u iu ∧ W.InLoop u iu ∧ 8 ≤ wp u ∧ ld u.1 = ld t.1 ∧ rnd W u iu + 1 ≤ n := by
  have TN := S.tot.toSums
  obtain ⟨j, a, hh, hno⟩ := id h
  have hc148 := W.set.cta t
  obtain ⟨hw, hrk⟩ : wp t = 6 ∧ rk t = 0 := role3458.2 _ (by omega) _ (W.wp_lt t) _ (rk_lt t) (role hh.lt hh.past (by omega))
  have hc : Con t := ⟨by omega, by omega⟩
  have hld : ld t.1 = t.1.val := by unfold rk at hrk; unfold ld; omega
  rcases (halt_acc S.toStopped TN hh hno).2 n hp with ⟨h2, h3⟩ | h3
  · -- the round before the last had a task
    obtain ⟨y, hy, hpost⟩ : ∃ y, y ≠ 0 ∧ W.Posted t.1 (n - 2) 0 y := by
      obtain ⟨y, hy⟩ := heard_round S.toStopped hc hh.lt.le hh.past (n := n - 1) (by omega)
      obtain ⟨kd, _, _, g1, g2⟩ := posted_down TN hy (show n - 2 < n - 1 by omega) (c' := t.1) rfl
      exact ⟨kd, g1, g2.1⟩
    by_contra hcon
    push Not at hcon
    refine h3 fun p hp' => ?_
    have hp' : p < 512 := by simpa [accP, Mode.slots] using hp'
    obtain ⟨u, g1, g2, g3⟩ := W.thread (t.1.val + p / 256) (8 + p % 256 / 32) (p % 32) (by have := W.set.cta t; unfold rk at hrk; omega) (by omega) (by omega)
    have hlu : ld u.1 = t.1.val := by rw [g1]; unfold rk at hrk; unfold ld; omega
    have hru : rk u = p / 256 := by unfold rk; rw [g1]; unfold rk at hrk; omega
    rcases lacks S.toStopped (Ls := backL) (Bs := [3436]) (d := 1) epBack_ok (by decide) (by decide) (by decide +kernel) (mask_ep W (show 8 ≤ wp u by omega)) shuns_nil (n - 2) with ⟨iu, h4, h5, h6, h7⟩ | ⟨v, iv, h4, h5, h6⟩
    · have hpi := h5.mono (Nat.le_succ iu)
      have hd : W.Done u iu := h5 iu (Nat.lt_succ_self iu)
      have hr := List.getElem?_eq_getElem h4
      have h8 := back_rnd (v := u) (by omega) h4.le hpi (x := -1) ((by decide : ∀ p ∈ backL, tab epBack p = some (-1)) _ h6) ((by decide : ∀ p ∈ backL, p < 6503) _ h6)
      obtain ⟨-, m, u0, e1, e2⟩ := back_rec h6 h4 hpi hr (done_step S.toStopped h4 hd)
      obtain rfl : m = n - 2 := by omega
      rw [hlu, show (n - 2) % 2 = n % 2 by omega] at e2
      obtain ⟨a1, hh1⟩ := hit_own hr hd e2 ⟨_, rfl⟩
      exact ⟨a1, acc_empty.2 ⟨Nat.mod_lt _ (by decide), u, iu, a1, hpi, h4, by omega, ⟨h6, hlu, by unfold seatE; rw [hru, g2, g3]; omega⟩, hh1⟩⟩
    · have f2 : 8 ≤ wp v := by rw [← h4.2]; omega
      have hcv : Con v := ⟨by omega, by omega⟩
      have hlv : ld v.1 = ld t.1 := by rw [← h4.1, hlu, hld]
      have hw16 := W.wp_lt v
      have eK : (lp v).K = 3436 := (by decide : ∀ w < 16, ∀ r < 2, 8 ≤ w → (lpOf w r).K = 3436) _ hw16 _ (rk_lt v) f2
      rw [cntL_one] at h6
      have h6 : rnd W v iv ≤ n - 2 + 1 := by unfold rnd; rw [eK]; exact h6
      rcases con_where S hcv h5 with ⟨h7, h8⟩ | h7 | ⟨h7, h8, h9⟩
      · have := hcon v iv ⟨by rw [h7, eK]; decide, h8⟩ (.inl h7) f2 hlv; omega
      · obtain ⟨j, m, j1, j2, j3, j4⟩ := gone_far S hcv h5 h7 hlv.symm hpost hy
        have : rnd W v j ≤ rnd W v iv := (W.way v).cnt_mono j1.le
        omega
      · have := hcon v iv ⟨h8, h9⟩ (.inr h7) f2 hlv; omega
  · -- the lap itself
    exfalso
    obtain ⟨a1, ha1⟩ := h3 0 (by simp [accP, Mode.slots])
    obtain ⟨-, u, iu, i0, b1, b2, b3, ⟨b4, b5, -⟩, b6⟩ := acc_empty.1 ha1
    obtain ⟨jr, yr, hroot⟩ := b6.root
    have h8 := back_wp b4 b2 b1
    obtain ⟨jq, q, v, d1, d2, d3, d4, -⟩ := epi_there TN hroot (n := n) (by rw [(epi_cnt b2 b1).1 b4]; omega)
    obtain ⟨⟨v, iv, a2, i1, e1, e2, e3, -, e5, e6, e7, e8, -⟩, -⟩ := tfull_heard TN d4 d2 d3 le_rfl rfl
    have hm : Mate v t := ⟨block_eq (by rw [e6, hrk]) (by rw [e7, b5, hld]), by rw [e8, hw]⟩
    obtain ⟨k1, k2, k3, k4, k5, -⟩ := elOf_ok (w := wp t) (r := rk t) (by omega) (rk_lt t)
    have h9 := h.ahead hm k3 k5 e1.le e2
    have c1 := vs_at (W := W) (t := t) k1 k3 k4 k2 shuns_nil hh.lt.le hh.past (x := 0) (by rw [hw, hrk]; rcases hp with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide) (by omega)
    have c2 := vs_at (W := W) (t := v) k1 k3 k4 (by have : rk v = rk t := by unfold rk; rw [hm.1]
                                                    rw [this, show wp v = wp t from hm.2]; exact k2) shuns_nil e1.le e2 (x := 0) (by rw [hw, hrk, e3]; decide) (by omega)
    have c3 : stp W v iv = cntL (stLs (wp t) (rk t)) (W.st v) iv := by unfold stp; rw [show rk v = rk t by unfold rk; rw [hm.1], show wp v = wp t from hm.2]
    have c4 : stp W t i = cntL (stLs (wp t) (rk t)) (W.st t) i := rfl
    obtain ⟨m, g1, g2⟩ := stands (t := t) (s := .at_ 0) (by omega) hh.lt.le hh.past (by rcases hp with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> decide) (by rw [hw, hrk]; rcases hp with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> rfl)
    have g2 : stp W t i = begins W t.1 m + 0 := g2
    have g3 := steps_mono (N := lenAt W t.1) (show m + 1 ≤ n + 1 by omega)
    have := len_pos W t.1 m
    rw [hm.1] at e5
    simp only [begins, stepsTo] at e5 g2 g3
    omega
end World
end Lachesis.MegaMoeEightGpus
