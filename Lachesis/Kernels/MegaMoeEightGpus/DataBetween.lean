import Kernels.MegaMoeEightGpus.NumS
import Kernels.MegaMoeEightGpus.DataActive
import Kernels.MegaMoeEightGpus.Num3

/-! # The numbers between the products, for one row -/

namespace Lachesis.MegaMoeEightGpus.Num
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World
open Lachesis.MegaMoeEightGpus.Epi (segT tk tailL once)

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {own : Bool} {p q x c : Nat}

theorem mapM_get {α β : Type} {f : α → Option β} : ∀ {l : List α} {ys : List β}, l.mapM f = some ys → ys.length = l.length ∧ ∀ (j : Nat) (y : β), ys[j]? = some y → ∃ x, l[j]? = some x ∧ f x = some y := by
  intro l
  induction l with
  | nil => intro ys h; simp at h; subst h; simp
  | cons a l ih =>
    intro ys h
    rw [List.mapM_cons] at h
    obtain ⟨y, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys', h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    obtain ⟨h3, h4⟩ := ih h2
    refine ⟨by simp [h3], fun j z hz => ?_⟩
    cases j with
    | zero => simp at hz; subst hz; exact ⟨a, rfl, h1⟩
    | succ j => simpa using h4 j z (by simpa using hz)
theorem gate_get {f : Nat → Option Nat} {g : List Nat} (h : (List.range 32).mapM f = some g) {j : Nat} (hj : j < 32) : f j = some (g.getD j 0) := by
  obtain ⟨hl, h2⟩ := mapM_get h
  rw [List.length_range] at hl
  obtain ⟨x, h3, h4⟩ := h2 j (g.getD j 0) (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl)
  rw [List.getElem?_range hj] at h3; cases h3; exact h4

theorem piece_at {y : Nat} (hy : y < 192) : ∃ g, pieces[pieceOf y]? = some g ∧ g ∈ pieces := by
  have h : pieceOf y < pieces.length := by change _ < 12; unfold pieceOf; omega
  exact ⟨_, List.getElem?_eq_getElem h, List.getElem_mem h⟩
theorem cvt_in {g : Piece} (hg : g ∈ pieces) (z : Nat) : inside g (g.cvt z) = true ∧ g.cvt z < g.stm := by
  have h : ∀ g ∈ pieces, (inside g g.cvt0 = true ∧ g.cvt0 < g.stm) ∧ inside g g.cvt1 = true ∧ g.cvt1 < g.stm := by decide +kernel
  unfold Piece.cvt; split <;> [exact (h g hg).1; exact (h g hg).2]
theorem places {p c0 s r z2 y : Nat} (own : Bool) (hy : y = p % 192) (hs : s = c0 / 4) (hr : r = c0 / 2 % 2) (hz : z2 = c0 % 2) : (∀ j < 32, (fieldOf own).inner + 3072 * p + (32 * c0 + j) = innerAt own (p / 192) s r y (32 * z2 + j)) ∧ (fieldOf own).scaleAt (fieldOf own).innerScale p c0 = scaleIn own (p / 192) s r y z2 := by
  constructor
  · intro j _; unfold innerAt; generalize (fieldOf own).inner = a; omega
  · unfold scaleIn; rw [show 192 * (p / 192) + y = p by omega, show 4 * s + 2 * r + z2 = c0 by omega]

/-- **The 32 numbers of one row that share a scale**: they stand there, and are what the layer makes of its gates, values and weight. -/
theorem chunk (F : Finished W) (A : Sits W own p q x c) {sum : Nat → Option Nat} (S : Shows W (kindOf own false) p sum) {c0 : Nat} (hc0 : c0 < 96) :
    ∃ (z : List Nat) (σ : Nat), (z.length = 32 ∧ (∀ j < 32, W.Wrote (buf k ((fieldOf own).inner + 3072 * p + (32 * c0 + j))) (z.getD j 0)) ∧ W.Wrote (buf k ((fieldOf own).scaleAt (fieldOf own).innerScale p c0)) σ) ∧
      ∀ g u : List Nat, (List.range 32).mapM (fun j => sum (Work.gate (32 * c0 + j))) = some g → (List.range 32).mapM (fun j => sum (Work.gate (32 * c0 + j) + 8)) = some u → Inner g u (workOf k C q x c).weight z σ := by
  have Q := tells F
  obtain ⟨y, hy⟩ : ∃ y, y = p % 192 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = c0 / 4 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = c0 / 2 % 2 := ⟨_, rfl⟩
  obtain ⟨z2, hz2⟩ : ∃ z2, z2 = c0 % 2 := ⟨_, rfl⟩
  obtain ⟨P1, P2⟩ := places own hy hs hr hz2
  have hy' : y < 192 := by omega
  have hs' : s < 24 := by omega
  have hr' : r < 2 := by omega
  have ey : p % 8 = y % 8 := by omega
  have ey2 : p % 2 = y % 2 := by omega
  obtain ⟨g, hgx, hg⟩ := piece_at hy'
  have L := last_at hg
  obtain ⟨c', n, J⟩ := (tasks_made F A).1 s hs'
  obtain ⟨h, h5, hh⟩ := row_fits F A J
  rw [← hy] at hh
  have lanes := fun {z : Nat} (hz : z < 64) => mid_lane F J h5 hr' hh hy' hz hgx
  obtain ⟨w0, hw0⟩ : ∃ w0, w0 = 8 + 4 * (y / 96) + 2 * z2 := ⟨_, rfl⟩
  have hw0' : w0 = 8 ∨ w0 = 10 ∨ w0 = 12 ∨ w0 = 14 := by omega
  have here : ∀ {j u i}, j < 32 → Here W (ld c' + r) (8 + 4 * (y / 96) + (32 * z2 + j) / 16) (4 * ((32 * z2 + j) % 8) + y % 8 / 2) n u i → Here W (ld c' + r) (w0 + j / 16) (4 * (j % 8) + y % 8 / 2) n u i := fun {j u i} hj H => by
    rw [show 8 + 4 * (y / 96) + (32 * z2 + j) / 16 = w0 + j / 16 by omega, show (32 * z2 + j) % 8 = j % 8 by omega] at H; exact H
  -- each number's lane, at its store
  have seat : ∀ j < 32, ∃ u i, Here W (ld c' + r) (w0 + j / 16) (4 * (j % 8) + y % 8 / 2) n u i ∧ W.pc u i = g.stm := fun j hj => by
    obtain ⟨⟨w, a1, a2, a3⟩, a4⟩ := lanes (z := 32 * z2 + j) (by omega)
    obtain ⟨u, i, H, h1, -⟩ := a4 w a1 a2 a3
    exact ⟨u, i, here hj H, h1⟩
  obtain ⟨val, hval⟩ : ∃ val : Nat → Nat, val = fun j => bits (word W (ld c' + r) (w0 + j / 16) (4 * (j % 8) + y % 8 / 2) n (g.cvt (j / 8 % 2)) 0) (8 * (y % 2)) 8 := ⟨_, rfl⟩
  have hsh : g.stm < g.hi := by obtain ⟨-, -, -, -, -, -, -, -, -, a, b, c, -⟩ := L.ord; omega
  have read : ∀ {j u i}, Here W (ld c' + r) (w0 + j / 16) (4 * (j % 8) + y % 8 / 2) n u i → W.pc u i = g.stm → bits (W.ρ u i (ans (g.cvt (j / 8 % 2)) 0)) (8 * (y % 2)) 8 = val j := fun {j u i} H h => by
    rw [hval]; dsimp only
    rw [word_of hg (cvt_in hg _).1 (H.got hg (cvt_in hg _).1 (by rw [h]; exact (cvt_in hg _).2) (by rw [h]; exact hsh) 0 (by decide))]
  -- the largest of the 32
  obtain ⟨M, hM⟩ : ∃ M, Tops (num W g (ld c' + r) w0 (y % 8 / 2) n (y % 2)) (· < 32) M := by
    obtain ⟨u, i, H, h1⟩ := seat 0 (by decide)
    obtain ⟨M, h2, -⟩ := made_bytes Q hg hw0' (b := 0) (v := y % 8 / 2) (by decide) H (by omega) h1.ge (by rw [h1]; exact hsh) (y % 2) (by omega)
    exact ⟨M, h2⟩
  refine ⟨(List.range 32).map val, scaleOf M, ⟨by simp, fun j hj => ?_, ?_⟩, fun G U hG hU => ?_⟩
  · have e0 : ((List.range 32).map val).getD j 0 = val j := by simp [List.getD_eq_getElem?_getD, hj]
    rw [e0, P1 j hj]
    obtain ⟨a, b⟩ := lanes (z := 32 * z2 + j) (by omega)
    refine ⟨a, fun w h1 h2 h3 => ?_⟩
    obtain ⟨u, i, H, h5, h6⟩ := b w h1 h2 h3
    rw [show (32 * z2 + j) / 8 % 2 = j / 8 % 2 by omega, read (here hj H) h5] at h6
    exact h6
  · rw [P2]
    obtain ⟨a, b⟩ := scale_lane F J h5 hr' hh hy' (by omega : z2 < 2) hgx
    refine ⟨a, fun w h1 h2 h3 => ?_⟩
    obtain ⟨u, i, H, h5, h6⟩ := b w h1 h2 h3
    rw [← hw0] at H
    obtain ⟨-, -, -, -, -, -, -, -, -, a5, a6, a7, -⟩ := L.ord
    have hpc : g.top (y % 2) < W.pc u i ∧ W.pc u i < g.hi := by
      have b1 : g.top (y % 2) < g.stm := by unfold Piece.top; split <;> [exact (by decide +kernel : ∀ g ∈ pieces, g.p0 < g.stm) g hg; exact (by decide +kernel : ∀ g ∈ pieces, g.p1 < g.stm) g hg]
      rw [h5]; split <;> omega
    have e := (biggest Q hg hw0' (v := y % 8 / 2) (b := 0) (by decide) (by omega : y % 2 < 2) H (by omega) hpc.1 hpc.2).one hM fun _ => Iff.rfl
    rw [e] at h6; exact h6
  · refine inner_of (a := num W g (ld c' + r) w0 (y % 8 / 2) n (y % 2)) (fun j hj => ?_) (fun j hj => num_lt ..) hM (by simp) fun j hj => ?_
    · obtain ⟨u, i, H, h1⟩ := seat j hj
      have e3 : rk u = r := by change u.1.val % 2 = r; rw [H.cta]; unfold ld; omega
      have hbw : (g.half (j / 8 % 2)).byWeight < W.pc u i := by
        have h : ∀ g ∈ pieces, g.h0.byWeight < g.stm ∧ g.h1.byWeight < g.stm := by decide +kernel
        rw [h1]; unfold Piece.half; split <;> [exact (h g hg).1; exact (h g hg).2]
      have := active F A S J (by rw [← hy]; exact hgx) hj (w := w0) (by rw [← hy]; omega) (c1 := ld c' + r) (by unfold ld; omega) (t := u) (i := i) (by rw [ey]; exact H) hbw (by rw [h1]; exact hsh)
        (γ := G.getD j 0) (υ := U.getD j 0) (by rw [← gate_get hG hj, e3]; congr 1; unfold Work.gate; omega) (by rw [← gate_get hU hj, e3]; congr 1; unfold Work.gate; omega)
      rw [ey, ey2] at this; exact this
    · have e0 : ((List.range 32).map val).getD j 0 = val j := by simp [List.getD_eq_getElem?_getD, hj]
      obtain ⟨u, i, H, h1⟩ := seat j hj
      obtain ⟨M', h2, -, h3⟩ := made_bytes Q hg hw0' (b := j / 16) (v := y % 8 / 2) (by omega) H (by omega) h1.ge (by rw [h1]; exact hsh) (y % 2) (by omega)
      obtain rfl := h2.one hM fun _ => Iff.rfl
      obtain ⟨q, h4, h5⟩ := h3 (j / 8 % 2) (by omega)
      rw [show 16 * (j / 16) + 8 * (j / 8 % 2) + (4 * (j % 8) + y % 8 / 2) / 4 = j by omega] at h4
      rw [read H h1] at h5
      exact ⟨q, h4, by rw [e0]; exact h5⟩

/-- **What stands between the products is what the layer asks**, for a run that ends. -/
theorem mid_numbers (F : Finished W) (A : Sits W own p q x c) (S : Shows W (kindOf own false) p (workOf k C q x c).firstSum) : ∃ mid, Middle W own p mid ∧ Allowed (workOf k C q x c) mid := by
  have h := fun c0 (hc : c0 < 96) => chunk F A S hc
  choose z σ h using h
  refine ⟨fun c0 => if h : c0 < 96 then (z c0 h, σ c0 h) else ([], 0), fun c0 hc => ?_, fun c0 hc => ?_⟩
  · dsimp only; rw [dite_eq_left hc]; exact (h c0 hc).1
  · dsimp only; rw [dite_eq_left hc]; exact (h c0 hc).2

/-- **The second product's numbers stand among the results, rounded once.** -/
theorem sum_numbers (F : Finished W) (A : Sits W own p q x c) {sum : Nat → Option Nat} (S : Shows W (kindOf own true) p sum) :
    ∀ h < 7168, ∀ v, sum h = some v → ∃ a < 2 ^ 16, Narrow v a ∧ ∀ b < 2, W.Wrote (bufOf q (resultAt c x (2 * h + b))) (a / 256 ^ b % 256) := fun h hh v hv => by
  obtain ⟨c', n, J⟩ := (tasks_made F A).2 (h / 256) (by omega)
  have e : 128 * (2 * (h / 256) + h / 128 % 2) + h % 128 = h := by omega
  have := out_lane F A S J (Nat.mod_lt (h / 128) (by decide : 0 < 2)) (Nat.mod_lt h (by decide : 0 < 128)) (v := v) (by rw [e]; exact hv)
  rw [e] at this; exact this
end Lachesis.MegaMoeEightGpus.Num
