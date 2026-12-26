import Kernels.MegaMoe.NumK
import Kernels.MegaMoe.NumO

/-! # The numbers between the products, for one row -/

namespace Lachesis.MegaMoe.Num
open Lachesis.MegaMoe Front Flow Warp Exec World Epi

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat} {t u v : Thread k} {i j : Nat}

theorem rank_block {c c' r : Nat} (h : ld c = ld c') (h1 : c % 2 = r) : c = ld c' + r := by unfold ld at *; omega
theorem turn_low {p : Nat} (h : p ∈ rowCp) : turnOf p < 3 ∧ cpRow p = 40 * turnOf p := by
  have : ∀ p ∈ rowCp, turnOf p < 3 ∧ cpRow p = 40 * turnOf p := by decide
  exact this p h
/-- A lane's task by its number, from the task that its round has. -/
theorem task_is (TN : Totals W N) {c n s : Nat} {b : Nat} (hj : Job W c n 1 b s) (hi : i < (W.runs t).length) (hp : W.Past t i) (hl : W.pc t i ∈ devL) (h1 : within path1 (W.pc t i) = true) (hb : W.ρ t i 23468 = b) (hs : W.ρ t i 23532 = s) : tk W t i = n ∧ ld t.1.val = ld c ∧ Job W t.1.val n 1 b s := by
  obtain ⟨n', a1, a2, -⟩ := epi_job TN hi hp (.inl h1)
  rw [ite_eq_left h1, hb, hs] at a2
  obtain ⟨e1, rfl⟩ := job_once a2 hj (by decide)
  have := (rnd_line hi hp hl).1
  exact ⟨by omega, e1, a2⟩

/-- **Whoever writes a byte between the products** has it from the lane that the byte's place names, in the task that is its slice's. -/
theorem mid_lane (TN : Totals W N) (late : OldFirst W) {c n b s r y z m : Nat} (hj : Job W c n 1 b s) (hs : s < 16) (hr : r < 2) (hy : y < 240) (hz : z < 64) {l : Loc} (ho : k.allocLoc 1 (bufA k + midB b s r y z) = some l) {w : W.E} (hw : W.H.Writes w) (hi : ¬W.H.IsInit w) (hn : (W.H.fp w)[m]? = some l) {g : Piece} (hg : (g, 5 * (y % 120 / 40) + y % 40 / 8) ∈ pieces.zipIdx) :
    ∃ x, W.H.wv w = .num x ∧ Job W (ld c + r) n 1 b s ∧ ∃ u i, Here W (ld c + r) (8 + 4 * (y / 120) + z / 16) (4 * (z % 8) + y % 8 / 2) n u i ∧ W.pc u i = g.stm ∧ bits x (8 * m) 8 = bits (W.ρ u i (ans (g.cvt (z / 8 % 2)) 0)) (8 * (y % 2)) 8 := by
  have hb := job_low hj (by decide)
  have hl : W.H.In w l := List.mem_of_getElem? hn
  have hin : 246465792 ≤ midB b s r y z ∧ midB b s r y z < 289719552 := by unfold midB; omega
  obtain ⟨t, i, hof, h1⟩ := mid_writer TN ho hin.1 (by omega) hw hi hl
  obtain ⟨hcp, -⟩ : W.pc t i ∈ rowCp ∧ midB b s r y z < 289719552 := h1.resolve_right fun h => by omega
  obtain ⟨x, h2, j', hj', z', hz', h3, g', hg', u, i', H, h4, h5⟩ := copied_byte TN late hw hof hcp hn
  obtain ⟨i0, j0, y0, e1, -⟩ := id hof
  have hil := own_lt e1
  have hp := past_of e1
  have hpath : within path1 (W.pc t i) = true := by have : ∀ p ∈ rowCp, within path1 p = true := by decide
                                                    exact this _ hcp
  obtain ⟨n', a1, a2, a3, a4, -, a5, a6⟩ := epi_job TN hil hp (.inl hpath)
  obtain ⟨t1, -⟩ := turn_low hcp
  have h6 := KLaunch.allocLoc_inj h3 ho
  obtain ⟨b1, b2, b3, b4⟩ := midB_inj (Nat.add_left_cancel h6) a4 (rk_lt t) (by omega) hz' (by omega) hr hy hz
  have b5 : z' = z := by unfold midB at h6; rw [b1, b2, b3, b4] at h6; omega
  obtain ⟨c1, c2, c3⟩ := task_is TN hj hil hp (List.mem_append_left _ (List.mem_append_right _ hcp)) hpath b1 b2
  have c4 : t.1.val = ld c + r := rank_block c2 b3
  have d1 : (wp t - 8) / 4 = y / 120 := by omega
  have d2 : turnOf (W.pc t i) = y % 120 / 40 := by omega
  have d3 : j' = y % 40 := by omega
  rw [c4] at c3
  have d4 : g' = g := by
    rw [d2, d3] at hg'
    have h1 := List.mem_zipIdx_iff_getElem?.1 hg
    have h2 := List.mem_zipIdx_iff_getElem?.1 hg'
    exact Option.some.inj (h2.symm.trans h1)
  rw [c1, c4, d1, d3, b5, show y % 40 % 8 = y % 8 by omega] at H
  rw [d4] at h4 h5
  rw [b5, d3, show y % 40 % 2 = y % 2 by omega] at h5
  exact ⟨x, h2, c3, u, i', H, h4, h5⟩

theorem sca_same : ∀ {q h v}, (q, h, v) ∈ scaG → ∃ p H rr, (q, p, H, v, rr) ∈ scaleL ∧ rr < 3 ∧ within path1 q = true ∧ q ∈ devL := by
  have : ∀ x ∈ scaG, ∃ y ∈ scaleL, y.1 = x.1 ∧ y.2.2.2.1 = x.2.2 ∧ y.2.2.2.2 < 3 ∧ within path1 x.1 = true ∧ x.1 ∈ devL := by decide
  intro q h v hx
  obtain ⟨⟨q', p, H, v', rr⟩, h1, h2, h3, h4⟩ := this _ hx
  dsimp only at h2 h3 h4; subst h2; subst h3
  exact ⟨p, H, rr, h1, h4⟩

/-- **And whoever writes a scale there** has it from a lane that has the largest of the 32. -/
theorem sca_lane (TN : Totals W N) (late : OldFirst W) {c n b s r y z m : Nat} (hj : Job W c n 1 b s) (hs : s < 16) (hr : r < 2) (hy : y < 240) (hz : z < 2) {l : Loc} (ho : k.allocLoc 1 (bufA k + scaB b s r y z) = some l) {w : W.E} (hw : W.H.Writes w) (hi : ¬W.H.IsInit w) (hn : (W.H.fp w)[m]? = some l) {g : Piece} (hg : (g, 5 * (y % 120 / 40) + y % 40 / 8) ∈ pieces.zipIdx) :
    ∃ x, W.H.wv w = .num x ∧ ∃ u i, Here W (ld c + r) (8 + 4 * (y / 120) + 2 * z) (y % 8 / 2) n u i ∧ W.pc u i = (if y % 2 = 0 then g.s0 else g.s1) ∧ bits x (8 * m) 8 = scaleOf (W.ρ u i (ans (g.top (y % 2)) 0)) := by
  have hb := job_low hj (by decide)
  have hl : W.H.In w l := List.mem_of_getElem? hn
  have hin := scaB_room (b := b) (s := s) (r := r) (y := y) (z := z) (by omega) (by omega) hr hy hz
  obtain ⟨t, i, hof, h1⟩ := mid_writer TN ho (by omega) hin.2 hw hi hl
  obtain ⟨⟨h, v, hx⟩, -⟩ := h1.resolve_left fun h => by omega
  obtain ⟨p, H0, rr, hx', hrr, hpath, hdev⟩ := sca_same hx
  obtain ⟨x, h2, j', hj', z', hz', h3, g', hg', u, i', H, h4, h5⟩ := copied_scale TN late hw hof hx' rfl hn
  obtain ⟨i0, j0, y0, e1, -⟩ := id hof
  have hil := own_lt e1
  have hp := past_of e1
  obtain ⟨n', a1, a2, a3, a4, -, a5, a6⟩ := epi_job TN hil hp (.inl hpath)
  have h6 := KLaunch.allocLoc_inj h3 ho
  obtain ⟨b1, b2, b3, b4⟩ := scaB_inj (Nat.add_left_cancel h6) a3 (rk_lt t) (by omega) hz' (by omega) hr hy hz
  have b5 : z' = z := by unfold scaB at h6; rw [b1, b2, b3, b4] at h6; omega
  obtain ⟨c1, c2, c3⟩ := task_is TN hj hil hp hdev hpath b1 b2
  have c4 : t.1.val = ld c + r := rank_block c2 b3
  have d1 : (wp t - 8) / 4 = y / 120 := by omega
  have d2 : rr = y % 120 / 40 := by omega
  have d3 : j' = y % 40 := by omega
  have d4 : g' = g := by
    rw [d2, d3] at hg'
    have h1 := List.mem_zipIdx_iff_getElem?.1 hg
    have h2 := List.mem_zipIdx_iff_getElem?.1 hg'
    exact Option.some.inj (h2.symm.trans h1)
  rw [c1, c4, d1, d3, b5, show y % 40 % 8 = y % 8 by omega] at H
  rw [d3, show y % 40 % 2 = y % 2 by omega] at h4 h5
  rw [d4] at h4 h5
  exact ⟨x, h2, u, i', H, h4, h5⟩
end Lachesis.MegaMoe.Num
#print axioms Lachesis.MegaMoe.Num.mid_lane
#print axioms Lachesis.MegaMoe.Num.sca_lane
