import Kernels.MegaMoeEightGpus.NumC
import Kernels.MegaMoeEightGpus.DataWt
import Kernels.MegaMoeEightGpus.DataInner
import Kernels.MegaMoeEightGpus.NumE

/-! # A lane's gates, values and weight are the layer's -/

namespace Lachesis.MegaMoeEightGpus.Num
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World
open Lachesis.MegaMoeEightGpus.Epi (segT tk tailL once path1 first_task)

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {own : Bool} {p q x c : Nat} {t : Thread k} {i : Nat}

/-- What a load brings and a shuffle tells is there when the half is made. -/
theorem half_text : ∀ x ∈ pieces.zipIdx, ∀ z < 2, inside x.1 (x.1.half z).ld = true ∧ (x.1.half z).ld < (x.1.half z).byWeight ∧ x.1.w0 < (x.1.half z).byWeight ∧ x.1.w1 < (x.1.half z).byWeight ∧ 3505 ≤ x.1.lo ∧ x.1.hi ≤ 5124 := by decide +kernel
theorem half_loads {g : Piece} {x0 z : Nat} (h : (g, x0) ∈ pieces.zipIdx) (hz : z < 2) : ldIs (g.half z).ld (x0 / 2 * 2) 8 (z = 1) = true ∧ (g.half z).off = 4 * (x0 % 2) := by
  have := List.all_eq_true.1 piece_loads _ h
  simp only [Bool.and_eq_true, Nat.beq_eq] at this
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := this
  rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> [exact ⟨a, c⟩; exact ⟨b, d⟩]

theorem Made.act_mod {x0 x1 v0 v1 w0 w1 T : ℕ} (h : Made x0 x1 v0 v1 w0 w1 T) {e : ℕ} (he : e < 2) : Activated (sel e x0 x1) (sel e v0 v1) (sel e w0 w1 % 2 ^ 32) (bits T (32 * e) 32) := by
  have h' : Made x0 x1 v0 v1 (w0 % 2 ^ 32) (w1 % 2 ^ 32) T := by
    obtain ⟨hG, hU, hH, hUa, hTa, hM, hX, hY, hV, l1, l2, hn0, hn1, hN, hS, hp0, hp1, hP, hA, hr0, hr1, hGs, hRs, hB, l3, l4, hUs, hC, hWs, hT⟩ := h
    refine ⟨hG, hU, hH, hUa, hTa, hM, hX, hY, hV, l1, l2, hn0, hn1, hN, hS, hp0, hp1, hP, hA, hr0, hr1, hGs, hRs, hB, l3, l4, hUs, hC, ?_, hT⟩
    have e1 := pack_is hWs
    subst e1
    refine beq_iff_eq.2 ?_
    show cat 32 w1 w0 = cat 32 (w1 % 2 ^ 32) (w0 % 2 ^ 32)
    unfold cat; rw [Nat.mod_mod, Nat.mod_mod]
  have := h'.activated (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) he
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;> exact this

/-- **The number that a lane has between the products is the layer's**, for what it has loaded of the first product and the row's weight. -/
theorem active (F : Finished W) (A : Sits W own p q x c) {sum : Nat → Option Nat} (S : Shows W (kindOf own false) p sum) {c' n s : Nat} (J : W.Tasked c' n (kindOf own false) (p / 192) s) {g : Piece} (hg : pieces[pieceOf (p % 192)]? = some g) {w j : Nat} (hj : j < 32)
    (hw : w = 8 + 4 * (p % 192 / 96) ∨ w = 10 + 4 * (p % 192 / 96)) {c1 : Nat} (hc1 : ld c1 = ld c') (H : Here W c1 (w + j / 16) (4 * (j % 8) + p % 8 / 2) n t i) (h1 : (g.half (j / 8 % 2)).byWeight < W.pc t i) (h2 : W.pc t i < g.hi) {γ υ : Nat}
    (hγ : sum (128 * (2 * s + rk t) + (64 * (w % 4 / 2) + (16 * (j / 8) + j % 8))) = some γ) (hυ : sum (128 * (2 * s + rk t) + (64 * (w % 4 / 2) + (16 * (j / 8) + j % 8) + 8)) = some υ) : Activated γ υ (workOf k C q x c).weight (num W g c1 w (p % 8 / 2) n (p % 2) j) := by
  have hgx : (g, pieceOf (p % 192)) ∈ pieces.zipIdx := List.mk_mem_zipIdx_iff_getElem?.2 hg
  have hgp : g ∈ pieces := List.fst_mem_of_mem_zipIdx hgx
  obtain ⟨x0, hx0⟩ : ∃ x0, x0 = pieceOf (p % 192) := ⟨_, rfl⟩
  rw [← hx0] at hgx
  unfold pieceOf at hx0
  obtain ⟨e, he⟩ : ∃ e, e = p % 2 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = j / 8 % 2 := ⟨_, rfl⟩
  rw [← hz] at h1
  rw [← he]
  have he2 : e < 2 := by omega
  have hz2 : z < 2 := by omega
  obtain ⟨y1, y3, y4, y5, y6, y7⟩ := half_text _ hgx z hz2
  dsimp only at y1 y3 y4 y5 y6 y7
  obtain ⟨y2, y8⟩ := half_loads hgx hz2
  have M := makes hgp (h := g.half z) (by unfold Piece.half; split <;> simp) H.lt H.past h1 h2
  rw [num_own (W := W) (w := w) (e := e) hgp (z := z) H (by omega) (by omega) hz2 h1 h2 (by omega)]
  -- the weight
  have hwt := weight_there F A
  have hme : W.ρ t i (ans (g.ear e) 0) = (workOf k C q x c).weight := heard_weight F hgx he2 H hc1 (by unfold Piece.ear; split <;> omega) h2 J (by
    cases own with
    | true => exact hwt
    | false =>
      refine ⟨hwt.1, ?_⟩
      rw [show 192 * (p / 192) + (96 * ((w + j / 16 - 8) / 4) + (8 * x0 + (2 * ((4 * (j % 8) + p % 8 / 2) % 4) + e))) = p by omega]; exact hwt.2)
  have hlt : (workOf k C q x c).weight < 2 ^ 32 := by cases own <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hwt <;> [exact hwt.1; (rw [hwt]; decide)]
  -- the load
  have T := F.totals.toSums
  obtain ⟨m, m1, Hm, m2, m3⟩ := H.back hgp y1 (by omega) h2
  obtain ⟨y9, y10, -⟩ := inside_iff y1
  have hw8 : 8 ≤ wp t := by rw [H.warp]; omega
  obtain ⟨n1, d1, d2, -⟩ := first_task F.told Hm.lt Hm.past ⟨hw8, W.wp_lt t⟩ (by simp only [path1, within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega)
  have hrn : W.rnd t m = n + 1 := by rw [Epi.turn_tk Hm.lt.le hw8 (.inl ⟨by omega, by omega⟩), Hm.task]
  obtain rfl : n1 = n := by omega
  have hcc : ld t.1 = ld c' := by rw [H.cta]; exact hc1
  have J' : W.Tasked t.1 n1 (kindOf own false) (p / 192) s := by
    rw [← post_pair T d2.1 J.1 hcc, ← post_pair T d2.2.1 J.2.1 hcc, ← post_pair T d2.2.2 J.2.2 hcc]; exact d2
  obtain ⟨h, b1, b2⟩ := row_fits F A J
  obtain ⟨n2, b3, b4, -⟩ := load_rows T hw8 Hm.lt Hm.past (.inl ⟨by omega, by omega⟩)
  obtain rfl : n2 = n1 := by omega
  have hfit : p % 192 < W.ρ t m 27820 := by rw [post_pair T b4 b1 hcc]; exact b2
  have hwm := Hm.warp
  have hlm := Hm.lane
  have ld : ∀ a < 2, ∀ v', sum (128 * (2 * s + rk t) + (64 * (w % 4 / 2) + (16 * (j / 8) + j % 8) + 8 * a)) = some v' → W.ρ t i (ans (g.half z).ld ((g.half z).off + (2 * a + e))) = v' := fun a ha v' hv' => by
    rw [m3 _ (by omega)]
    refine loaded F S y2 Hm.lt (H.past.mono m1) m2 hrn J' (by omega) (by rw [hwm, hlm]; omega) hfit ?_
    rw [← hv', hwm, hlm]; congr 1
    have hb : (if decide (z = 1) = true then 16 else 0) = 16 * z := by rcases (by omega : z = 0 ∨ z = 1) with h | h <;> rw [h] <;> rfl
    rw [hb, show ((g.half z).off + (2 * a + e)) % 4 / 2 = a by omega, show (w + j / 16) % 4 = 2 * (w % 4 / 2) + j / 16 by omega, show (4 * (j % 8) + p % 8 / 2) / 4 = j % 8 by omega, show j / 8 = 2 * (j / 16) + z by omega]
    ring
  have g1 := ld 0 (by decide) γ (by rw [← hγ]; rfl)
  have g2 := ld 1 (by decide) υ (by rw [← hυ])
  have := M.act_mod he2
  rw [← g1, ← g2, ← Nat.mod_eq_of_lt hlt, ← hme]
  rcases (by omega : e = 0 ∨ e = 1) with h | h <;> rw [h] at this ⊢ <;> exact this
end Lachesis.MegaMoeEightGpus.Num
