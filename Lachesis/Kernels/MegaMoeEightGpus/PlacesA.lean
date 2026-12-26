import Kernels.MegaMoeEightGpus.StageA2
import Kernels.MegaMoeEightGpus.Jobs
import Kernels.MegaMoeEightGpus.UsesAll
import Kernels.MegaMoeEightGpus.Farewell
import Kernels.MegaMoeEightGpus.OwnTurn
import Kernels.MegaMoeEightGpus.OwnAhead
import Kernels.MegaMoeEightGpus.PutA

/-! # What the places rest on: the words of a task as a lane has them -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem cntL_sole {K : Nat} {st : Nat → State} (i : Nat) : cntL [K] st i = cnt st K i := by rw [Epi.cntL_cons (by simp), Epi.cntL_nil, Nat.add_zero]
theorem told_doms : domOk 3438 [(3439, 5767), (6492, 6502)] = true ∧ domOk 3439 [(3440, 5767), (6492, 6502)] = true ∧ domOk 1224 [(1225, 1227), (1288, 1450)] = true ∧ domOk 1288 [(1289, 1450)] = true := by decide +kernel
theorem told_role : ∀ p ∈ List.range' 1289 161 ++ List.range' 3448 2319 ++ List.range' 6492 10, ∀ w < 16, ∀ r < 2, (roleAt p).testBit (2 * w + r) = true → (lpOf w r).K = if p < 1450 then 1221 else 3436 := by
  have h : ((List.range' 1289 161 ++ List.range' 3448 2319 ++ List.range' 6492 10).all fun p => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || Nat.beq (lpOf w r).K (bif Nat.blt p 1450 then 1221 else 3436)) = true := by decide +kernel
  intro p hp w hw r hr hb
  have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h p hp) w (List.mem_range.2 hw)) r (List.mem_range.2 hr)
  rw [hb, Bool.not_true, Bool.false_or, Nat.beq_eq] at this
  rw [this, blt_dec, Bool.cond_eq_ite]; simp only [decide_eq_true_eq]

/-- What every kernel does with memory (`World.uses`), of each launch of the run. -/
theorem uses_all (W : World k C) : W.X.Each Uses := fun _ _ _ => World.uses

/-- Among the loads of the task and the lines behind them. -/
theorem in_lines {a b c d q : Nat} : within [(a, b), (c, d)] q = true ↔ a ≤ q ∧ q < b ∨ c ≤ q ∧ q < d := by
  simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]

namespace World
theorem told_loop {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hr : W.pc t i ∈ List.range' 1289 161 ++ List.range' 3448 2319 ++ List.range' 6492 10) (hl : 24 ≤ W.pc t i ∧ W.pc t i < 6503) : (lp t).K = if W.pc t i < 1450 then 1221 else 3436 :=
  told_role _ hr _ (W.wp_lt t) _ (rk_lt t) (role hi hp hl)

/-- The task of a lane of the tokens' loader: its kind, tile and rows. -/
theorem la_told {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hr : 1289 ≤ W.pc t i ∧ W.pc t i < 1450) :
    ∃ n, W.rnd t i = n + 1 ∧ W.Posted t.1 n 0 (W.ρ t i 9884) ∧ W.Posted t.1 n 4 (W.ρ t i 9892) ∧ W.Posted t.1 n 5 (W.ρ t i 10404) := by
  have hK := told_loop hi hp (by simp only [List.mem_append, List.mem_range'_1]; omega) (by omega)
  rw [ite_eq_left hr.2] at hK
  have hw : wp t = 4 := by
    by_contra h
    unfold lp lpOf at hK
    rw [show Nat.beq (wp t) 4 = false by rw [beq_dec, decide_eq_false h]] at hK
    simp only [Bool.cond_eq_ite, Bool.false_eq_true, ite_false] at hK
    split_ifs at hK <;> exact absurd hK (by decide)
  obtain ⟨n, a1, a2, -⟩ := la_task hw hi.le hp (by omega)
  obtain ⟨n1, b1, b2⟩ := word_seen (W := W) (p := 1224) (x := 4) (m := 4) (a := 117152) (j := 0) (D := [(1225, 1227), (1288, 1450)]) (by decide) told_doms.2.2.1 (fun q h => by have := in_lines.1 h; unfold tlen; omega) (by decide) (by decide) (by decide) (by decide) (by rw [hK]; decide) hi.le hp (in_lines.2 (by omega)) (by decide)
  obtain ⟨n2, c1, c2⟩ := word_seen (W := W) (p := 1288) (x := 5) (m := 1) (a := 117152) (j := 0) (D := [(1289, 1450)]) (by decide) told_doms.2.2.2 (fun q h => by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h; unfold tlen; omega) (by decide) (by decide) (by decide) (by decide) (by rw [hK]; decide) hi.le hp
    (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (by decide)
  obtain rfl : n = n1 := by omega
  obtain rfl : n = n2 := by omega
  exact ⟨n, a1, a2, b2, c2⟩
/-- The task of a lane of the epilogue: its kind and tile. -/
theorem epi_told {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hr : 3448 ≤ W.pc t i ∧ W.pc t i < 5767 ∨ 6492 ≤ W.pc t i ∧ W.pc t i < 6502) :
    ∃ n, W.rnd t i = n + 1 ∧ W.Posted t.1 n 0 (W.ρ t i 27604) ∧ W.Posted t.1 n 4 (W.ρ t i 27612) := by
  have hK := told_loop hi hp (by simp only [List.mem_append, List.mem_range'_1]; omega) (by omega)
  rw [ite_eq_right (by omega)] at hK
  obtain ⟨n, a1, a2⟩ := word_seen (W := W) (p := 3438) (x := 0) (m := 1) (a := 144544) (j := 0) (by decide) told_doms.1 (fun q h => by have := in_lines.1 h; unfold tlen; omega) (by decide) (by decide) (by decide) (by decide) (by rw [hK]; decide) hi.le hp (in_lines.2 (by omega)) (by decide)
  obtain ⟨n1, b1, b2⟩ := word_seen (W := W) (p := 3439) (x := 4) (m := 1) (a := 144544) (j := 0) (by decide) told_doms.2.1 (fun q h => by have := in_lines.1 h; unfold tlen; omega) (by decide) (by decide) (by decide) (by decide) (by rw [hK]; decide) hi.le hp (in_lines.2 (by omega)) (by decide)
  obtain rfl : n = n1 := by omega
  exact ⟨n, a1, a2, b2⟩
end World
end Lachesis.MegaMoeEightGpus
