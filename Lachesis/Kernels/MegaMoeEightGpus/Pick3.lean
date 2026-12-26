import Kernels.MegaMoeEightGpus.Pick2
import Kernels.MegaMoeEightGpus.TaskLow

/-!
# What the experts' claims go by, and what a look-up tells

The two sums over the warp (2735, 2757) are the number of the experts' blocks, so the claims go by it. A ticket's block is the same for all lanes of the warp, one lane alone has it, and its expert, block among the expert's and rows are told to all. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith Look

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem redux_lines : (∃ m, line 2735 = (none, .redux (.add 32) 0 2104 (.reg 2094) m)) ∧ rd (bankAt 2735) (.reg 2094) = some (blkT 136608) ∧ (∃ m, line 2757 = (none, .redux (.add 32) 0 2126 (.reg 2116) m)) ∧ rd (bankAt 2757) (.reg 2116) = some (blkT 136864) :=
  ⟨⟨_, by rfl⟩, by decide +kernel, ⟨_, by rfl⟩, by decide +kernel⟩
theorem fold_is : ∀ (l : List Nat) (a : Nat), a + l.sum < 2 ^ 32 → l.foldl (fun a y => AluOp.apply (.add 32) [a, y]) a = a + l.sum
  | [], a, _ => by simp
  | x :: l, a, h => by
    simp only [List.foldl_cons, List.sum_cons] at h ⊢
    rw [op_add, Nat.mod_eq_of_lt (by omega), fold_is l _ (by omega)]; omega
theorem sum_lanes (N : Nat → Nat) (d : Nat) : ∀ m, ((List.range m).map fun q => blk (N (d + q))).sum = off N (d + m) - off N d
  | 0 => by simp
  | m + 1 => by
    have h1 := off_mono (N := N) (show d ≤ d + m by omega)
    rw [List.range_succ, List.map_append, List.sum_append, sum_lanes N d m, ← Nat.add_assoc, off_succ]; simp; omega

namespace World
/-- A sum over the warp of the lanes' blocks. -/
theorem warp_sum {t : Thread k} {i K x v d : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = K) (hl : ∃ a m, line K = (none, .redux (.add 32) 0 x a m) ∧ rd (bankAt K) a = some (blkT v))
    (hv : ∀ (u : Thread k) (j : Nat), j < (W.runs u).length → W.Past u j → W.pc u j = K → W.ρ u j v = rowsX k C (d + ln u)) : W.ρ t (i + 1) (ans K 0) = off (rowsX k C) (d + 32) - off (rowsX k C) d := by
  obtain ⟨a, m, l1, l2⟩ := hl
  obtain ⟨ins, g1, g2⟩ := sum_all hi (hp.mono (Nat.le_succ i)) (hp i (Nat.lt_succ_self i)) (by rw [hpc]; exact l1) (by rw [hpc]; exact l2)
  have h1 := (W.way t).gave hi (k := 0) (r := x) (by rw [show (W.st t i).pc = K from hpc, l1]; rfl) (by decide)
  rw [show (W.st t i).pc = K from hpc, g1, Option.getD_some] at h1
  rw [h1]
  have hB := off_top (C := C) W.set (d + 32)
  have g3 : ∀ q : Fin 32, (ins q).map (·.arg) = some (blk (rowsX k C (d + q.val))) := fun q => by
    obtain ⟨n, ⟨u, i', -, -, d3, d4, d5, -, d7, d8⟩, d9⟩ := g2 q
    have h2 := off_top (C := C) W.set (d + q.val + 1)
    rw [off_succ] at h2
    rw [d9, d8, blkT_eval (hv u i' d4 d5 (by rw [d7, hpc])) (rowsX_le W.set _), d3, Nat.mod_eq_of_lt (by omega)]
  have g4 : ((List.finRange 32).filterMap fun k => (ins k).map (·.arg)).sum = off (rowsX k C) (d + 32) - off (rowsX k C) d := by
    rw [show (fun k => (ins k).map (·.arg)) = fun q : Fin 32 => some (blk (rowsX k C (d + q.val))) from funext g3, show (fun q : Fin 32 => some (blk (rowsX k C (d + q.val)))) = some ∘ fun q : Fin 32 => blk (rowsX k C (d + q.val)) from rfl, List.filterMap_eq_map,
      show (fun q : Fin 32 => blk (rowsX k C (d + q.val))) = (fun q => blk (rowsX k C (d + q))) ∘ Fin.val from rfl, ← List.map_map, show (List.finRange 32).map Fin.val = List.range 32 by decide, sum_lanes]
  unfold reduxOf
  rw [fold_is _ _ (by rw [g4]; omega), g4, Nat.zero_add]

/-- **The number of blocks that the experts' loop goes by is right.** -/
theorem blocks_is (S : Sums W) {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hin : within [(2758, 3245)] (W.pc t i) = true) : sumT8.eval (W.ρ t i) = expertBlks k C := by
  have h : 2758 ≤ W.pc t i ∧ W.pc t i < 3245 := by simpa only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] using hin
  have hl : W.pc t i < tlen := by unfold tlen; omega
  obtain ⟨⟨m1, l1⟩, l2, ⟨m2, l3⟩, l4⟩ := redux_lines
  have e1 := since_val dom2735 (by decide) (by decide) hi hp hl (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) fun j hj hpj hpc =>
    warp_sum (d := 0) hj hpj hpc ⟨_, m1, l1, l2⟩ fun u j hj hp h => by rw [Nat.zero_add]; exact knows1 S hj.le hp (by rw [h]; decide)
  have e2 := since_val dom2757 (by decide) (by decide) hi hp hl hin fun j hj hpj hpc =>
    warp_sum (d := 32) hj hpj hpc ⟨_, m2, l3, l4⟩ fun u j hj hp h => knows2 S hj.le hp (by rw [h]; decide)
  have h1 := off_mono (N := rowsX k C) (show 32 ≤ 32 + 32 by omega)
  have h2 := offX_all k C 16
  have h3 := expert_few (C := C) W.set
  simp only [sumT8, Term.eval, op_add]
  rw [e1, e2, show off (rowsX k C) 0 = 0 from rfl, Nat.sub_zero, Nat.zero_add]
  rw [show 32 + 32 = 48 + 16 from rfl] at h1 ⊢
  rw [h2] at h1 ⊢
  omega

theorem goesE {two : Bool} (S : Sums W) {t : Thread k} {j : Nat} (hj : j < (W.runs t).length) (hp : W.Past t j) (h : 2758 ≤ W.pc t j ∧ W.pc t j < 3245) : (limE two).eval (W.ρ t j) = Arith.lim (expertBlks k C) two ∧ ((fewE two).eval (W.ρ t j) ≠ 0 ↔ 2 * Arith.lim (expertBlks k C) two < 148) := by
  have h1 := limE_num (two := two) (blocks_is S hj.le hp (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h))
  have h3 := expert_few (C := C) W.set
  rw [h1.1, h1.2, lim_wide]
  have h4 : expertBlks k C * wide_ two ≤ 559 * 14 := Nat.mul_le_mul h3 (by rcases wide_is two with h | h <;> omega)
  have h5 : expertBlks k C * (2 * wide_ two) = 2 * (wide_ two * expertBlks k C) := by ring
  have h6 := Nat.mul_comm (expertBlks k C) (wide_ two)
  rw [h5, h6]; rw [h6] at h4
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, Iff.rfl⟩
theorem fitB (S : Sums W) {t : Thread k} : clB.Fit W t (Arith.lim (expertBlks k C) false) (2 * Arith.lim (expertBlks k C) false < 148) :=
  ⟨textB, saysB, fun j hj hp h1 h2 => goesE (two := false) S hj hp ⟨Nat.le_trans (show 2758 ≤ 2784 by decide) h1, Nat.lt_of_lt_of_le h2 (show 2848 ≤ 3245 by decide)⟩, lim_low (expert_few W.set), fun _ => bit_lt _⟩
theorem fitC (S : Sums W) {t : Thread k} : clC.Fit W t (Arith.lim (expertBlks k C) true) (2 * Arith.lim (expertBlks k C) true < 148) :=
  ⟨textC, saysC, fun j hj hp h1 h2 => goesE (two := true) S hj hp ⟨Nat.le_trans (show 2758 ≤ 2942 by decide) h1, Nat.lt_of_lt_of_le h2 (show 2995 ≤ 3245 by decide)⟩, lim_low (expert_few W.set), fun _ => bit_lt _⟩
end World
end Lachesis.MegaMoeEightGpus
