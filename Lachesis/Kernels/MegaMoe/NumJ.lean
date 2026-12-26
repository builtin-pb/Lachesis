import Kernels.MegaMoe.NumI
import Kernels.MegaMoe.ProdI
import Kernels.MegaMoe.SeedM

/-! # A lane's gates, values and weight are the layer's -/

namespace Lachesis.MegaMoe.Num
open Lachesis.MegaMoe Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t u : Thread k} {i i' j : Nat} {c w l T : Nat}

/-- Whoever is told a word of a round's work is told its other words too. -/
theorem told_all {c n x0 r x : Nat} (h5 : Posted W c n x0 r) (hr : r ≠ 0) (hx : x < 8) : ∃ y, Posted W c n x y := by
  obtain ⟨u, iu, g1, g2, g3, g4, g5, g6, ⟨g7, -⟩ | ⟨-, g7⟩⟩ := h5
  swap
  · exact (hr g7).elim
  obtain ⟨tm, h8⟩ : ∃ tm, taskV[x]? = some tm := ⟨_, List.getElem?_eq_getElem (show x < taskV.length from hx)⟩
  exact ⟨_, u, iu, g1, g2, g3, g4, g5, g6, .inl ⟨g7, tm, h8, rfl⟩⟩

/-- **A row's place in its block is below the block's rows.** -/
theorem at_fits {p x c n kd s r : Nat} (A : W.At p x) (J : W.Job c n kd (p / 240) s) (hk : kd ≠ 0) (h5 : Posted W c n 5 r) : p % 240 < r := by
  obtain ⟨R, f, e0, s0, hS, hR, he0, hs0, -⟩ := A.listed
  obtain ⟨e, hE⟩ := told_all J.1 hk (x := 1) (by decide)
  obtain ⟨q, h2⟩ := told_all J.1 hk (x := 2) (by decide)
  obtain ⟨w1, w2, w3, w4⟩ := post_words J.1 hk hE h2 J.2.1 h5
  have hN := (told_lanes W).each
  rw [blocks_sum k C w1.le] at w3
  have mono : ∀ {a b : Nat}, a ≤ b → sumTo (rowsOf C (rows k)) a ≤ sumTo (rowsOf C (rows k)) b := fun h => sumTo_mono _ h
  have cmono : ∀ {a b : Nat}, a ≤ b → cum (rowsOf C (rows k)) a ≤ cum (rowsOf C (rows k)) b := fun {a b} h => by
    induction b with
    | zero => rw [show a = 0 by omega]
    | succ b ih =>
      rcases Nat.lt_or_eq_of_le h with h | h
      · exact (ih (by omega)).trans (by rw [cum]; omega)
      · rw [h]
  have succ : ∀ {e : Nat}, e < 16 → sumTo (rowsOf C (rows k)) (e + 1) = sumTo (rowsOf C (rows k)) e + blk (rowsOf C (rows k) e) ∧ cum (rowsOf C (rows k)) (e + 1) = cum (rowsOf C (rows k)) e + rowsOf C (rows k) e := fun {e} he => by
    simp [sumTo, cum, nOf, he]
  obtain ⟨e1, h15, b1, b2, b3, -⟩ := hS
  obtain rfl : e1 = e0 := by
    have := succ he0
    rcases Nat.lt_trichotomy e1 e0 with h | h | h
    · have := cmono (show e1 + 1 ≤ e0 from h); omega
    · exact h
    · have := cmono (show e0 + 1 ≤ e1 from h); omega
  obtain ⟨s1, s2⟩ := succ he0
  have hpos : 0 < rowsOf C (rows k) e1 := by omega
  obtain ⟨c1, c2, c3⟩ := per_facts hpos (hN e1 he0)
  have hR' : R - cum (rowsOf C (rows k)) e1 = s0 := by omega
  rw [hR'] at b3
  have d1 : s0 / per (rowsOf C (rows k) e1) < blk (rowsOf C (rows k) e1) := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have d2 : s0 % per (rowsOf C (rows k) e1) < per (rowsOf C (rows k) e1) := Nat.mod_lt _ (by omega)
  have d0 := Nat.div_add_mod s0 (per (rowsOf C (rows k) e1))
  generalize hz : s0 / per (rowsOf C (rows k) e1) = z at b3 d1 d0
  have d3 : p / 240 = sumTo (rowsOf C (rows k)) e1 + z ∧ p % 240 = s0 % per (rowsOf C (rows k) e1) := by omega
  obtain ⟨t1, -⟩ := succ w1
  obtain rfl : e = e1 := by
    rcases Nat.lt_trichotomy e e1 with h | h | h
    · have := mono (show e + 1 ≤ e1 from h); omega
    · exact h
    · have := mono (show e1 + 1 ≤ e from h); omega
  obtain rfl : q = z := by omega
  rw [d3.2, w4, Nat.mul_comm q]
  exact lt_min (by omega) d2

/-- And its block is one of the experts'. -/
theorem at_block {p x : Nat} (A : W.At p x) : p / 240 < blocksTo k C 16 := by
  obtain ⟨R, f, e0, s0, hS, hR, he0, hs0, -⟩ := A.listed
  have hN := (told_lanes W).each
  have succ : ∀ {e : Nat}, e < 16 → sumTo (rowsOf C (rows k)) (e + 1) = sumTo (rowsOf C (rows k)) e + blk (rowsOf C (rows k) e) ∧ cum (rowsOf C (rows k)) (e + 1) = cum (rowsOf C (rows k)) e + rowsOf C (rows k) e := fun {e} he => by
    simp [sumTo, cum, nOf, he]
  obtain ⟨e1, h15, b1, b2, b3, -⟩ := hS
  obtain ⟨s1, s2⟩ := succ (show e1 < 16 by omega)
  have hpos : 0 < rowsOf C (rows k) e1 := by omega
  obtain ⟨c1, c2, c3⟩ := per_facts hpos (hN e1 (by omega))
  have d1 : (R - cum (rowsOf C (rows k)) e1) / per (rowsOf C (rows k) e1) < blk (rowsOf C (rows k) e1) := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have d2 : (R - cum (rowsOf C (rows k)) e1) % per (rowsOf C (rows k) e1) < per (rowsOf C (rows k) e1) := Nat.mod_lt _ (by omega)
  have hm : sumTo (rowsOf C (rows k)) (e1 + 1) ≤ sumTo (rowsOf C (rows k)) 32 := sumTo_mono _ (by omega)
  rw [blocks_all] at hm
  omega

theorem lds_text : (pieces.zipIdx.all fun (g, x) => inside g g.h0.ld && inside g g.h1.ld && ldIs g.h0.ld x false && ldIs g.h1.ld x true && Nat.blt g.h0.ld g.h0.byWeight && Nat.blt g.h1.ld g.h1.byWeight && Nat.blt g.w0 g.h0.byWeight && Nat.blt g.w1 g.h0.byWeight && Nat.blt g.w0 g.h1.byWeight && Nat.blt g.w1 g.h1.byWeight) = true := by decide +kernel

/-- A lane in a piece is in a task of the first matrix. -/
theorem Here.round {g : Piece} (hg : g ∈ pieces) (H : Here W c w l T u i) (h1 : g.lo ≤ W.pc u i) (h2 : W.pc u i < g.hi) : 8 ≤ wp u ∧ World.rnd W u i = T + 1 := by
  obtain ⟨a, b⟩ := (by decide : ∀ g ∈ pieces, 2985 ≤ g.lo ∧ g.hi ≤ 4852) g hg
  have hw : 8 ≤ wp u := epi_warp H.lt H.past (by omega)
  exact ⟨hw, by rw [rnd_is hw, task_no H.lt.le (.inl (by omega))]; exact congrArg (· + 1) H.task⟩

theorem Makes.act_mod {x0 x1 v0 v1 w0 w1 T : ℕ} (h : Makes x0 x1 v0 v1 w0 w1 T) {i : ℕ} (hi : i < 2) : Activated (sel i x0 x1) (sel i v0 v1) (sel i w0 w1 % 2 ^ 32) (bits T (32 * i) 32) := by
  have e : cat 32 w1 w0 = cat 32 (w1 % 2 ^ 32) (w0 % 2 ^ 32) := by unfold cat; rw [Nat.mod_mod, Nat.mod_mod]
  have h' : Makes x0 x1 v0 v1 (w0 % 2 ^ 32) (w1 % 2 ^ 32) T := by
    obtain ⟨G, U, n0, n1, S, p0, p1, A, r0, r1, B, Cc, hG, hU, hn0, hn1, hS, hp0, hp1, hA, hr0, hr1, hB, hC, hT⟩ := h
    exact ⟨G, U, n0, n1, S, p0, p1, A, r0, r1, B, Cc, hG, hU, hn0, hn1, hS, hp0, hp1, hA, hr0, hr1, hB, hC, e ▸ hT⟩
  have := h'.act (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hi
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> exact this

/-- **One number of the 32 is made of the layer's gate, value and weight**: of row `p` of the pool, in its task. -/
theorem num_active (TN : Totals W (rowsOf C (rows k))) (hx : (k.prog d).Executes W.runs W.H) {g : Piece} {x p s v e : Nat} (hgx : (g, x) ∈ pieces.zipIdx) (hw : w = 8 ∨ w = 10 ∨ w = 12 ∨ w = 14) (he : e < 2) {j : Nat} (hj32 : j < 32) (hv4 : v < 4)
    (H : Here W c (w + j / 16) (4 * (j % 8) + v) T t i) (h1 : (g.half (j / 8 % 2)).byWeight < W.pc t i) (h2 : W.pc t i < g.hi) {sum : Nat → Option Nat} (S : Shows W 1 p sum) (hj : Job W c T 1 (p / 240) s) {px : Nat} (A : W.At p px)
    (hrow : p % 240 = 120 * ((w - 8) / 4) + (8 * x + (2 * v + e))) {ω : Nat} (hω : ω < 2 ^ 32) (HW : ∀ β < 4, W.Wrote (buf (246381312 + 4 * p + β)) (bits ω (8 * β) 8)) {γ υ : Nat}
    (hγ : sum (128 * (2 * s + rk t) + (64 * (w % 4 / 2) + (16 * (j / 8) + j % 8))) = some γ) (hυ : sum (128 * (2 * s + rk t) + (64 * (w % 4 / 2) + (16 * (j / 8) + j % 8) + 8)) = some υ) : Activated γ υ ω (num W g c w v T e j) := by
  have hg : g ∈ pieces := List.fst_mem_of_mem_zipIdx hgx
  have tx := List.all_eq_true.1 lds_text _ hgx
  simp only [Bool.and_eq_true, blt_dec, decide_eq_true_eq] at tx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨x1, x2⟩, x3⟩, x4⟩, x5⟩, x6⟩, x7⟩, x8⟩, x9⟩, x10⟩ := tx
  obtain ⟨z, hz⟩ : ∃ z, z = j / 8 % 2 := ⟨_, rfl⟩
  have hz2 : z < 2 := by omega
  rw [← hz] at h1
  have hld : inside g (g.half z).ld = true ∧ ldIs (g.half z).ld x (z = 1) = true ∧ (g.half z).ld < (g.half z).byWeight ∧ g.w0 < (g.half z).byWeight ∧ g.w1 < (g.half z).byWeight := by
    unfold Piece.half
    rcases (by omega : z = 0 ∨ z = 1) with h | h <;> rw [h]
    · exact ⟨x1, x3, x5, x7, x8⟩
    · exact ⟨x2, x4, x6, x9, x10⟩
  obtain ⟨y1, y2, y3, y4, y5⟩ := hld
  have M := makes hg (h := g.half z) (by unfold Piece.half; split <;> simp) H.lt H.past h1 h2
  rw [num_own (W := W) (w := w) (e := e) hg (z := z) H (by omega) (by omega) hz2 h1 h2 (by omega)]
  have e8 : (w + j / 16 - 8) / 4 = (w - 8) / 4 := by omega
  -- the weights
  have we : ∀ f < 2, ∀ ω', ω' < 2 ^ 32 → (∀ β < 4, W.Wrote (buf (246381312 + 4 * (240 * (p / 240) + (120 * ((w + j / 16 - 8) / 4) + (8 * x + (2 * ((4 * (j % 8) + v) % 4) + f)))) + β)) (bits ω' (8 * β) 8)) → W.ρ t i (ans (g.ear f) 0) = ω' := fun f hf ω' h3 h4 =>
    heard_weight TN hgx hf H (by unfold Piece.ear; split <;> omega) h2 hj h3 h4
  have hme := we e he ω hω (by
    rw [e8, show (4 * (j % 8) + v) % 4 = v by omega, show 240 * (p / 240) + (120 * ((w - 8) / 4) + (8 * x + (2 * v + e))) = p by omega]; exact HW)
  -- the load
  obtain ⟨m, m1, Hm, m2, m3⟩ := H.back hg y1 (by omega) h2
  obtain ⟨hw8, hrn⟩ := Hm.round hg (by rw [m2]; exact (inside_iff y1).1) (by omega)
  obtain ⟨n', a1, a2, a3, -⟩ := load_rows TN Hm.lt Hm.past (by
    obtain ⟨a, b⟩ := (by decide : ∀ g ∈ pieces, 2985 ≤ g.lo ∧ g.hi ≤ 4852) g hg
    have := inside_iff y1; omega) hw8
  obtain rfl : n' = T := by omega
  rw [Hm.cta] at a2
  have hfit := at_fits A hj (by decide) a2
  have hwt := Hm.warp
  have hlt := Hm.lane
  have hB : (if decide (z = 1) = true then 16 else 0) = 16 * z := by rcases (by omega : z = 0 ∨ z = 1) with h | h <;> rw [h] <;> rfl
  have ld : ∀ q < 4, q % 2 = e → ∀ v', sum (128 * (2 * s + rk t) + (32 * (wp t % 4) + (if decide (z = 1) = true then 16 else 0) + (ln t / 4 + 8 * (q / 2)))) = some v' → W.ρ t i (ans (g.half z).ld q) = v' := fun q hq hqe v' hv' => by
    rw [m3 q (by omega)]
    exact loaded TN hx S y2 Hm.lt (H.past.mono m1) m2 hrn (by rw [Hm.cta]; exact hj) hq (by rw [hwt, hlt, hqe, e8]; omega) hfit hv'
  have g1 := ld e (by omega) (by omega) γ (by rw [hB, hwt, hlt, ← hγ]; congr 1; omega)
  have g2 := ld (2 + e) (by omega) (by omega) υ (by rw [hB, hwt, hlt, ← hυ]; congr 1; omega)
  have := M.act_mod he
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · rw [← g1, ← g2, ← hme, ← Nat.mod_eq_of_lt (show W.ρ t i (ans (g.ear 0) 0) < 2 ^ 32 by rw [hme]; exact hω)]; exact this
  · rw [← g1, ← g2, ← hme, ← Nat.mod_eq_of_lt (show W.ρ t i (ans (g.ear 1) 0) < 2 ^ 32 by rw [hme]; exact hω)]; exact this
end Lachesis.MegaMoe.Num
#print axioms Lachesis.MegaMoe.Num.at_fits
#print axioms Lachesis.MegaMoe.Num.num_active
