import Kernels.MegaMoe.TailP

/-! # What a store of the last part has in its registers -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- What an edge gives, read off a table. -/
theorem edge_any {l : List (Nat × Option Term)} {v : Nat} {u : Term} (h : l.any (fun x => Nat.beq x.1 v && match x.2 with | some t => sameT t u | none => false) = true) : (v, some u) ∈ l := by
  obtain ⟨⟨a, b⟩, h1, h2⟩ := List.any_eq_true.1 h
  rw [Bool.and_eq_true, Nat.beq_eq] at h2
  obtain ⟨h2, h3⟩ := h2
  simp only at h2 h3
  split at h3
  · rename_i t; rw [← h2, ← sameT_eq h3]; exact h1
  · cases h3

namespace World
/-- Half `z` of the lane's numbers, before it is narrowed: the block's number `63 - z`. -/
theorem half_narrow {t : Thread k} {i m n q g : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hn : outLs[n]? = some (W.pc t i)) (hq : q < 4) (hg : g < 2) (hm : m + (W.pc t i - 5806) = i) :
    Narrow (W.ρ t m (163039 - (8 * n + 2 * q + g))) (bits (W.ρ t i (ans (wordL n q) 0)) (16 * g) 16) := by
  have hn8 : n < 8 := (List.getElem?_eq_some_iff.1 hn).1
  have hc := List.mem_of_getElem? hn
  have hr := (by decide : ∀ p ∈ outLs, 5806 < p ∧ p < len) _ hc
  have h1 := List.all_eq_true.1 tail_heads.2.2.2.2.2.1 _ hc
  rw [Nat.beq_eq] at h1
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 tail_words n (List.mem_range.2 hn8)) q (List.mem_range.2 hq)
  rw [show outLs.getD n 0 = W.pc t i by rw [List.getD_eq_getElem?_getD, hn]; rfl] at h2
  have h3 := narrow_two (op_gave h2 hi hp rfl)
  have h4 := (at_head W hi.le rfl hr.2 h1 hr.1).2
  rw [show i - (W.pc t i - 5806) = m by omega] at h4
  simp only [Term.eval] at h3
  rw [h4 (163038 - 8 * n - 2 * q) (.inl (by omega)), h4 (163039 - 8 * n - 2 * q) (.inl (by omega))] at h3
  obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
  · rw [show 163039 - (8 * n + 2 * q + 0) = 163039 - 8 * n - 2 * q by omega]; exact h3.1
  · rw [show 163039 - (8 * n + 2 * q + 1) = 163038 - 8 * n - 2 * q by omega]; exact h3.2

/-- **Without a row the lane stores nought.** -/
theorem half_none {t : Thread k} {i i0 n q g : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h0 : i0 + 66 + (W.pc t i - 5806) = i) (R : NoWay W t i0 i) (hn : outLs[n]? = some (W.pc t i)) (hq : q < 4) (hg : g < 2) : bits (W.ρ t i (ans (wordL n q) 0)) (16 * g) 16 = 0 := by
  have hn8 : n < 8 := (List.getElem?_eq_some_iff.1 hn).1
  have h1 := R.third 0 (by omega) (by omega)
  have h2 := R.first 64 le_rfl (by omega)
  have h3 := half_narrow (m := i0 + 66) hi hp hn hq hg h0
  have h4 := List.all_eq_true.1 half_next (8 * n + 2 * q + g) (List.mem_range.2 (by omega))
  simp only [Bool.and_eq_true] at h4
  have h5 := edge_far W (show i0 + 1 + 64 < _ by omega) h2 h1 rfl (edge_any h4.1.2) rfl
  rw [show i0 + 1 + 64 + 1 = i0 + 66 by omega] at h5
  rw [h5] at h3
  exact narrow_zero h3

/-- **With a row it stores what it loaded**, made wide, nought added and made narrow again. -/
theorem half_row {t : Thread k} {i i0 n q g : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h0 : i0 + 263 + (W.pc t i - 5806) = i) (R : RowWay W t i0 i) (hn : outLs[n]? = some (W.pc t i)) (hq : q < 4) (hg : g < 2) :
    ∃ b c, Widen (bits (W.ρ t (i0 + 262) (halfW (8 * n + 2 * q + g))) (16 * g) 16) b ∧ Plus 0 b c ∧ Narrow c (bits (W.ρ t i (ans (wordL n q) 0)) (16 * g) 16) := by
  have T := W.way t
  have hn8 : n < 8 := (List.getElem?_eq_some_iff.1 hn).1
  have h3 := half_narrow (m := i0 + 263) hi hp hn hq hg h0
  obtain ⟨z, hz⟩ : ∃ z, 8 * n + 2 * q + g = z := ⟨_, rfl⟩
  have hz64 : z < 64 := by omega
  have hzg : z % 2 = g := by omega
  rw [hz] at h3 ⊢
  have h1 : W.pc t (i0 + 262 + 1) = 5806 := R.third 0 (by omega) (by omega)
  have h2 : W.pc t (i0 + 262) = 5804 := by have := R.second 184 le_rfl (by omega); rwa [show i0 + 78 + 184 = i0 + 262 by omega] at this
  have hm : i0 + 262 < (W.runs t).length := by omega
  have h4 := List.all_eq_true.1 half_next z (List.mem_range.2 hz64)
  simp only [Bool.and_eq_true] at h4
  have hA : halfA z ≤ 5799 := by unfold halfA; omega
  have h5 := edge_far W hm h2 h1 rfl (edge_any h4.1.1) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; left; unfold ans; omega)
  rw [show i0 + 262 + 1 = i0 + 263 by omega] at h5
  -- nought where the pass began
  have p1 := R.first 72 (by omega) (by omega)
  have p2 := R.first 73 (by omega) (by omega)
  have h6 := edge_far W (show i0 + 72 < _ by omega) p1 p2 rfl (edge_any h4.2) rfl
  have h7 : W.ρ t (i0 + 262) (162015 - z) = W.ρ t (i0 + 73) (162015 - z) := T.hold (H := 5582) (fun p hp hv => only5582 hp (by omega) hv) (by omega) (by omega) hm.le fun j j1 j2 => by
    rcases Nat.lt_or_ge j (i0 + 78) with j3 | j3
    · have := R.first (j - i0) (by omega) (by omega); rw [show i0 + (j - i0) = j by omega] at this; change W.pc t j ≠ _; omega
    · have := R.second (j - i0 - 78) (by omega) (by omega); rw [show i0 + 78 + (j - i0 - 78) = j by omega] at this; change W.pc t j ≠ _; omega
  have h8 := List.all_eq_true.1 half_adds z (List.mem_range.2 hz64)
  rw [Bool.and_eq_true] at h8
  have hpm := hp.mono (show i0 + 262 ≤ i by omega)
  have g1 := op_gave h8.1 hm hpm h2
  have g2 := op_gave h8.2 hm hpm h2
  simp only [Term.eval, List.map_cons, List.map_nil, hzg] at g1 g2
  rw [h7, show W.ρ t (i0 + 73) (162015 - z) = 0 from h6] at g2
  rw [h5] at h3
  exact ⟨_, _, g1, plus_comm g2, h3⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.half_none
#print axioms Lachesis.MegaMoe.World.half_row
