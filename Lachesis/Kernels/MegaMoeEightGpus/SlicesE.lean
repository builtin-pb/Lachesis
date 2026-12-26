import Kernels.MegaMoeEightGpus.StageA2
import Kernels.MegaMoeEightGpus.Site
import Kernels.MegaMoeEightGpus.SlicesT

/-! # The tasks of the epilogue's lanes and of the tokens' loader's: their warps, and what they have read -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem epi_doms : domOk 3438 [(3439, 5767), (6492, 6502)] = true ∧ domOk 3439 [(3440, 5767), (6492, 6502)] = true ∧ domOk 3446 [(3447, 5767), (6492, 6502)] = true ∧ domOk 3447 [(3448, 5767), (6492, 6502)] = true ∧ domOk 1224 [(1225, 1227), (1288, 1450)] = true := by decide +kernel

namespace World
theorem role_in {l : List Nat} {f : Nat → Bool} (ok : (l.all fun p => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || f w) = true) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : W.pc t i ∈ l) (hr : 24 ≤ W.pc t i ∧ W.pc t i < 6503) : f (wp t) = true := by
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 ok _ h) (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  rw [role hi hp hr] at h2; simpa using h2
/-- A lane in the lines of the epilogue's tasks is of its warps. -/
theorem epi_warp {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 3257 ≤ W.pc t i ∧ W.pc t i < 5777 ∨ 6492 ≤ W.pc t i ∧ W.pc t i < 6502) : 8 ≤ wp t := by
  simpa [ble_dec] using role_in role_ok.1 hi hp (by rw [List.mem_append, List.mem_range'_1, List.mem_range'_1]; omega) (by omega)
/-- A line of the tokens' loader's is warp 4's. -/
theorem la_warp {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 1211 ≤ W.pc t i ∧ W.pc t i < 1450) : wp t = 4 := by
  simpa using role_in role_ok.2.1 hi hp (by rw [List.mem_range'_1]; omega) (by omega)
theorem epi_lp {t : Thread k} (h : 8 ≤ wp t) : (lp t).K = 3436 := by
  unfold lp lpOf
  rw [show Nat.beq (wp t) 4 = false by rw [beq_dec]; simp; omega, show Nat.beq (wp t) 5 = false by rw [beq_dec]; simp; omega, show Nat.beq (wp t) 6 = false by rw [beq_dec]; simp; omega]; rfl
theorem la_lp {t : Thread k} (h : wp t = 4) : (lp t).K = 1221 := by unfold lp lpOf; rw [h]; rfl
/-- **The task of a lane of the epilogue**, behind its loads: its kind, tile, rows and slice. -/
theorem epi_task {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hr : 3448 ≤ W.pc t i ∧ W.pc t i < 5767 ∨ 6492 ≤ W.pc t i ∧ W.pc t i < 6502) :
    ∃ n, W.rnd t i = n + 1 ∧ W.Posted t.1 n 0 (W.ρ t i 27604) ∧ W.Posted t.1 n 4 (W.ρ t i 27612) ∧ W.Posted t.1 n 5 (W.ρ t i 27668) ∧ W.Posted t.1 n 3 (W.ρ t i 27676) := by
  have hK := epi_lp (epi_warp hi hp (by omega))
  have win : ∀ {a q : Nat}, within [(a, 5767), (6492, 6502)] q = true ↔ a ≤ q ∧ q < 5767 ∨ 6492 ≤ q ∧ q < 6502 := fun {a q} => by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]
  have key : ∀ {p x : Nat}, (p, x, 1, 144544) ∈ infos → domOk p [(p + 1, 5767), (6492, 6502)] = true → ((Instr.dsts (line p).2)[0]?).isSome → 3437 < p ∧ p < 3448 → x < 8 → ∃ n, W.rnd t i = n + 1 ∧ W.Posted t.1 n x (W.ρ t i (ans p 0)) := fun {p x} hx hd hj h1 h8 =>
    word_seen (j := 0) hx hd (fun q hq => by have := win.1 hq; unfold tlen; omega) (by decide) (by omega) (by decide) hj (by rw [hK]; exact ⟨by rw [Bool.eq_false_iff]; intro h; have := win.1 h; omega, by omega⟩) hi.le hp (win.2 (by omega)) (by omega)
  obtain ⟨d1, d2, d3, d4, -⟩ := epi_doms
  obtain ⟨n, a1, a2⟩ := key (p := 3438) (x := 0) (by decide) d1 (by decide) (by omega) (by decide)
  obtain ⟨n1, b1, b2⟩ := key (p := 3439) (x := 4) (by decide) d2 (by decide) (by omega) (by decide)
  obtain ⟨n2, c1, c2⟩ := key (p := 3446) (x := 5) (by decide) d3 (by decide) (by omega) (by decide)
  obtain ⟨n3, e1, e2⟩ := key (p := 3447) (x := 3) (by decide) d4 (by decide) (by omega) (by decide)
  obtain rfl : n = n1 := by omega
  obtain rfl : n = n2 := by omega
  obtain rfl : n = n3 := by omega
  exact ⟨n, a1, a2, b2, c2, e2⟩
/-- **The task of a lane of the tokens' loader**: its kind, tile, rows, and how wide its matrix is. -/
theorem la_words {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hr : 1289 ≤ W.pc t i ∧ W.pc t i < 1450) :
    ∃ n, W.rnd t i = n + 1 ∧ W.Posted t.1 n 0 (W.ρ t i 9884) ∧ W.ρ t i 9884 ∈ sorts ∧ W.Posted t.1 n 4 (W.ρ t i 9892) ∧ W.Posted t.1 n 5 (W.ρ t i 10404) ∧ W.Posted t.1 n 7 (W.ρ t i 9895) := by
  have hw := la_warp hi hp (by omega)
  have hK := la_lp hw
  obtain ⟨n, a1, a2, a3, -⟩ := World.la_task hw hi.le hp (by omega)
  obtain ⟨n1, b1, b2⟩ := word_seen (W := W) (p := 1224) (x := 4) (m := 4) (a := 117152) (j := 0) (D := [(1225, 1227), (1288, 1450)]) (by decide) epi_doms.2.2.2.2 (fun q h => by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h; unfold tlen; omega) (by decide) (by decide) (by decide) (by decide) (by rw [hK]; decide) hi.le hp (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (by decide)
  obtain ⟨n3, e1, e2⟩ := word_seen (W := W) (p := 1224) (x := 4) (m := 4) (a := 117152) (j := 3) (D := [(1225, 1227), (1288, 1450)]) (by decide) epi_doms.2.2.2.2 (fun q h => by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h; unfold tlen; omega) (by decide) (by decide) (by decide) (by decide) (by rw [hK]; decide) hi.le hp (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (by decide)
  obtain ⟨n2, c1, c2⟩ := word_seen (W := W) (p := 1288) (x := 5) (m := 1) (a := 117152) (j := 0) (D := [(1289, 1450)]) (by decide) (by decide +kernel) (fun q h => by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h; unfold tlen; omega) (by decide) (by decide) (by decide) (by decide) (by rw [hK]; decide) hi.le hp (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (by decide)
  obtain rfl : n = n1 := by omega
  obtain rfl : n = n2 := by omega
  obtain rfl : n = n3 := by omega
  exact ⟨n, a1, a2, a3, b2, c2, e2⟩
end World
end Lachesis.MegaMoeEightGpus
