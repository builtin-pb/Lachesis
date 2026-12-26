import Kernels.Gemm.LifeFar

/-! # In the end each barrier has been waited for once more than it was used -/

namespace Lachesis.Gemm
open Front Exec Ring

variable {k : KLaunch} {d : KDecoded} {E : Type} {W : World k d E}

theorem read0_mem {v j m : Nat} {i : Fin 5 → Nat} : (⟨v + 1, j, i 0, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ : Entry) ∈ reading v j m i := .head _

namespace World

variable (hd : W.Done) {u : Thread k} (hl : W.Live u) {v g : Nat}
include hd hl

/-- A wait on the list has come back. -/
theorem waited {o : Nat} {odd : Bool} {rd : Rd} {s : Scope} {x : Entry} (hx : x ∈ W.prog u) (ha : x.act = .wait o odd rd s) (h0 : x.lead = false) : ∃ i v q, W.Do u i x 1 (.acc ⟨mb u.1 o, .read (.strong rd s) (.wait (.parity odd)) v⟩) q := by
  obtain ⟨i, r, V⟩ := hd.all u hl x hx fun h => by rw [h0] at h; cases h
  exact ⟨i, V.wait ha⟩

theorem wait_ans (hw : wp u = 0) (hv : v < W.sq (clu u)) : ∃ q, W.bars.wait (.ans u.1 (v % 2)) (v / 2 + 1) q := by
  have hm : ∃ m j, (⟨v + 1, j, 868, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ : Entry) ∈ W.prog u := by
    have : ∃ m j, (⟨v + 1, j, 868, m, .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩ : Entry) ∈ multiplying k u.1 0 v := by
      unfold multiplying; dsimp only; split
      · exact ⟨_, _, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (read0_mem (i := ![868, 871, 880, 881, 885]))))⟩
      · exact ⟨_, _, read0_mem (i := ![868, 871, 880, 881, 885])⟩
    obtain ⟨m, j, h⟩ := this
    exact ⟨m, j, of_visit hv (by unfold visit; rw [hw]; exact h)⟩
  obtain ⟨m, j, hm⟩ := hm
  obtain ⟨i, w, q, D⟩ := waited hd hl hm rfl rfl
  exact ⟨q, ⟨u.1.isLt, Nat.mod_lt _ (by decide)⟩, u, i, _, _, _, _, _, D, rfl, Nat.succ_ne_zero _, by simp only; omega⟩

theorem wait_tfull (hw : 4 ≤ wp u) (hv : v < W.sq (clu u)) : ∃ q, W.bars.wait (.tfull u.1 (v % 4)) (v / 4 + 1) q := by
  have hm : ∃ m, (⟨v + 1, 0, 1422, m, .wait (tfullAt (v % 4)) (odd (v / 4 + 1)) .acquire .cta, false⟩ : Entry) ∈ W.prog u := by
    refine Exists.imp (fun _ => of_visit hv) ?_
    unfold visit
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hw]
    unfold storing scaled
    simp only [List.mem_append, ↓reduceIte]
    exact ⟨_, .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr (.inl (.inl (.inl (.inl (.head _)))))))))))))))⟩
  obtain ⟨m, hm⟩ := hm
  obtain ⟨i, w, q, D⟩ := waited hd hl hm rfl rfl
  exact ⟨q, ⟨u.1.isLt, Nat.mod_lt _ (by decide)⟩, u, i, _, _, _, _, _, D, rfl, hw, Nat.succ_ne_zero _, by simp only; omega⟩

theorem wait_full (hw : wp u = 0) (hr : rk k u.1 % 2 = 0) (hv : v < W.sq (clu u)) {j : Nat} (hj : j < steps k) : ∃ i x w q, x.v = v + 1 ∧ x.j = j + 1 ∧
    W.Do u i x 1 (.acc ⟨mb u.1 (fullAt ((v * steps k + j) % 8)), .read (.strong .acquire .cta) (.wait (.parity (odd ((v * steps k + j) / 8 + 1)))) w⟩) q ∧ W.bars.wait (.full u.1 ((v * steps k + j) % 8)) ((v * steps k + j) / 8 + 1) q := by
  have hm : ∃ m, (⟨v + 1, j + 1, 909, m, .wait (fullAt ((v * steps k + j) % 8)) (odd ((v * steps k + j) / 8 + 1)) .acquire .cta, false⟩ : Entry) ∈ W.prog u := by
    refine Exists.imp (fun _ => of_visit hv) ?_
    unfold visit
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hw]
    unfold multiplying
    simp only [hr, ↓reduceIte, List.mem_append]
    exact ⟨_, .inl (.inr (mem_loop.2 ⟨j, Nat.zero_le _, by omega, .head _⟩))⟩
  obtain ⟨m, hm⟩ := hm
  obtain ⟨i, w, q, D⟩ := waited hd hl hm rfl rfl
  exact ⟨i, _, w, q, rfl, rfl, D, ⟨u.1.isLt, hr, Nat.mod_lt _ (by decide)⟩, u, i, _, _, _, _, _, D, rfl, Nat.succ_ne_zero _, by simp only [Nat.add_sub_cancel]; omega, hw⟩

/-! The last waits stand behind all squares, one for each stage, accumulator and slot. -/

theorem wait_empty (hw : wp u = 2) (hg : g < W.sq (clu u) * steps k) : ∃ m q, W.bars.wait (.empty u.1 (g % 8)) m q ∧ g / 8 < m := by
  generalize hV : W.sq (clu u) = V at *
  obtain ⟨i, hi, hs, hm⟩ : ∃ i < 8, (V * steps k + i) % 8 = g % 8 ∧ g / 8 < (V * steps k + i) / 8 := ⟨(g % 8 + 8 - V * steps k % 8) % 8, by omega, by omega, by omega⟩
  obtain ⟨i1, w, q, D⟩ := waited hd hl (x := ⟨V + 1, 0, 661 + 9 * i, m0 2 + V * (steps k + 1), .wait (emptyAt ((V * steps k + i) % 8)) (odd ((V * steps k + i) / 8)) .acquire .cta, false⟩) (in_closing (by
    unfold closing; rw [hV, hw]; exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)) rfl rfl
  rw [hs] at D
  refine ⟨_, q, ⟨⟨u.1.isLt, Nat.mod_lt _ (by decide)⟩, u, i1, _, _, _, _, _, D, rfl, hw, Nat.succ_ne_zero _, ?_⟩, hm⟩
  rw [ite_eq_right (by simp)]
  exact ⟨i, hi, rfl, by simp only [Nat.add_sub_cancel]; omega⟩

theorem wait_tempty (hw : wp u = 0) (hr : rk k u.1 % 2 = 0) (hv : v < W.sq (clu u)) : ∃ m q, W.bars.wait (.tempty u.1 (v % 4)) m q ∧ v / 4 < m := by
  generalize hV : W.sq (clu u) = V at *
  obtain ⟨i, hi, hs, hm⟩ : ∃ i < 4, (V + i) % 4 = v % 4 ∧ v / 4 < (V + i) / 4 := ⟨(v % 4 + 4 - V % 4) % 4, by omega, by omega, by omega⟩
  have hx : ∃ m, (⟨V + 1, 0, 1042 + 9 * i, m, .wait (temptyAt ((V + i) % 4)) (odd ((V + i) / 4)) .relaxed .cluster, false⟩ : Entry) ∈ W.prog u := by
    refine Exists.imp (fun _ => in_closing) ?_
    unfold closing
    rw [hV, hw]
    simp only [hr, ↓reduceIte, OfNat.zero_ne_ofNat, Nat.zero_ne_one, false_and, List.mem_append]
    exact ⟨_, .inl (.inl (.inl (.inr (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))))⟩
  obtain ⟨m, hx⟩ := hx
  obtain ⟨i1, w, q, D⟩ := waited hd hl hx rfl rfl
  rw [hs] at D
  refine ⟨_, q, ⟨⟨u.1.isLt, hr, Nat.mod_lt _ (by decide)⟩, u, i1, _, _, _, _, _, D, rfl, hw, Nat.succ_ne_zero _, ?_⟩, hm⟩
  rw [ite_eq_right (by simp only; omega)]
  exact ⟨i, hi, rfl, by simp only [Nat.add_sub_cancel]; omega⟩

theorem wait_back (hw : wp u = 1) (hr : rk k u.1 = 0) (hv : v < W.sq (clu u)) : ∃ m q, W.bars.wait (.back u.1 (v % 2)) m q ∧ v / 2 < m := by
  generalize hV : W.sq (clu u) = V at *
  have hc : ∀ {x}, x ∈ closing k u.1 1 V → x ∈ W.prog u := fun h => in_closing (by rw [hV, hw]; exact h)
  unfold closing at hc
  simp only [hr, and_self, ↓reduceIte, OfNat.one_ne_ofNat] at hc
  rcases Nat.mod_two_eq_zero_or_one (V + v) with h | h
  · obtain ⟨i1, w, q, D⟩ := waited hd hl (hc (.head _)) rfl rfl
    rw [show V % 2 = v % 2 by omega] at D
    exact ⟨V / 2, q, ⟨⟨u.1.isLt, hr, Nat.mod_lt _ (by decide)⟩, u, i1, _, _, _, _, _, D, rfl, hw, Nat.succ_ne_zero _, by simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.add_sub_cancel]; omega⟩, by omega⟩
  · obtain ⟨i1, w, q, D⟩ := waited hd hl (hc (.tail _ (.head _))) rfl rfl
    rw [show (V + 1) % 2 = v % 2 by omega] at D
    exact ⟨(V + 1) / 2, q, ⟨⟨u.1.isLt, hr, Nat.mod_lt _ (by decide)⟩, u, i1, _, _, _, _, _, D, rfl, hw, Nat.succ_ne_zero _, by simp only [↓reduceIte]; omega⟩, by omega⟩

/-- The other block of the pair is done; behind this wait stand the fences of Tensor Memory. -/
theorem wait_gone (hw : wp u = 0) : ∃ i x w q, x.v = W.sq (clu u) + 1 ∧ x.j = 0 ∧ x.i = 1080 ∧ W.Do u i x 1 (.acc ⟨mb u.1 doneAt, .read (.strong .acquire .cluster) (.wait (.parity (odd 1))) w⟩) q ∧ W.bars.wait (.gone u.1) 1 q := by
  have hx : ∃ m, (⟨W.sq (clu u) + 1, 0, 1080, m, .wait doneAt (odd 1) .acquire .cluster, false⟩ : Entry) ∈ W.prog u := by
    refine Exists.imp (fun _ => in_closing) ?_
    unfold closing
    rw [hw]
    simp only [↓reduceIte, OfNat.zero_ne_ofNat, Nat.zero_ne_one, false_and, List.mem_append]
    exact ⟨_, .inl (.inl (.inr (.head _)))⟩
  obtain ⟨m, hx⟩ := hx
  obtain ⟨i, w, q, D⟩ := waited hd hl hx rfl rfl
  exact ⟨i, _, w, q, rfl, rfl, rfl, D, u.1.isLt, u, i, _, _, _, _, _, D, rfl, hw, rfl⟩

end World
end Lachesis.Gemm
