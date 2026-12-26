import Kernels.MegaMoe.FillV

/-! # The numbers that the matrix unit takes from the stages -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}
namespace World
section
variable {r : W.E} {c n q kd b s e : Nat} (S : W.Step r c n q kd b s e)
include S

/-- **The matrix**: row `R` of the block's 128. -/
theorem weight_byte {R z : Nat} (hR : R < 128) (hz : z < 128) : W.Finds r (sm c (114688 + 16384 * ((16 * n + q) % 5) + swung R z))
    (entry k d C (if kd = 1 then Arr.first.addr k else Arr.second.addr k) (if kd = 1 then 4096 else 2048) e (128 * (2 * s + c % 2) + R) (128 * q + z)) := by
  intro p hp
  have TN := told_all_right W
  have hq := S.step
  have hT := swung_lt (R := R) hz
  obtain ⟨w, u, t, i, i0, a, c', h1, h2, F, h3, h4, h5, h6, h7, h8, -⟩ := step_fill TN S (j := 5) (by decide) (by change 114688 + 16384 * _ ≤ _; omega) (by change _ < 114688 + 16384 * _ + 16384; omega) hp
  obtain ⟨e1, e2⟩ : (16 * n + q) / 16 = n ∧ (16 * n + q) % 16 = q := by omega
  obtain ⟨ad, g1, g2, y, g3, x, g4, rfl⟩ := weight_from TN F h5 (by rw [e1]; exact h6) S.kind (by rw [e1]; exact h7) (by rw [e1]; exact h8) hR hz h2
  rw [e2] at g2
  rw [g2]
  exact brought TN g1 h1 h3 hp h2 (fun _ _ g5 g6 => host_source TN g3 g4 g5 g6) h4
/-- **And its scales.** -/
theorem weight_scale {R z : Nat} (hR : R < 128) (hz : z < 4) : W.Finds r (sm c (201728 + 512 * ((16 * n + q) % 5) + 4 * MegaMoe.turn R + z))
    (entryScale k d (if kd = 1 then Arr.firstScale.addr k else Arr.secondScale.addr k) (if kd = 1 then 4096 else 2048) e (128 * (2 * s + c % 2) + R) (4 * q + z)) := by
  intro p hp
  have TN := told_all_right W
  have hq := S.step
  have hT := turn_low hR
  obtain ⟨w, u, t, i, i0, a, c', h1, h2, F, h3, h4, h5, h6, h7, h8, -⟩ := step_fill TN S (j := 6) (by decide) (by change 201728 + 512 * _ ≤ _; omega) (by change _ < 201728 + 512 * _ + 512; omega) hp
  obtain ⟨e1, e2⟩ : (16 * n + q) / 16 = n ∧ (16 * n + q) % 16 = q := by omega
  obtain ⟨ad, g1, g2, y, g3, x, g4, rfl⟩ := wscale_from TN F h5 (by rw [e1]; exact h6) S.kind (by rw [e1]; exact h7) (by rw [e1]; exact h8) hR hz h2
  rw [e2] at g2
  rw [g2]
  exact brought TN g1 h1 h3 hp h2 (fun _ _ g5 g6 => host_source TN g3 g4 g5 g6) h4
/-- **The tokens**: row `m` of the block's half. -/
theorem token_byte {m z v : Nat} (hm : m < (rowsAt W c n + 15) / 16 * 8) (hz : z < 128)
    (h : W.Wrote (MegaMoe.buf ((if kd = 1 then 192314112 else 246465792) + 2048 * (240 * b + c % 2 * ((rowsAt W c n + 15) / 16 * 8) + m) + (128 * q + z))) v) : W.Finds r (sm c (37888 + 15360 * ((16 * n + q) % 5) + swung m z)) v := by
  intro p hp
  have TN := told_all_right W
  have hq := S.step
  have hT := swung_lt (R := m) hz
  have h240 := (rowsAt_in W c n).2
  obtain ⟨w, u, t, i, i0, a, c', h1, h2, F, h3, h4, h5, h6, -, -, h9⟩ := step_fill TN S (j := 3) (by decide) (by change 37888 + 15360 * _ ≤ _; omega) (by change _ < 37888 + 15360 * _ + 15360; omega) hp
  obtain ⟨e1, e2⟩ : (16 * n + q) / 16 = n ∧ (16 * n + q) % 16 = q := by omega
  have g1 := token_from TN F h5 (by rw [e1]; exact h6) S.kind (by rw [e1]; exact h9) (m := m) (by rw [e1]; exact hm) hz h2
  rw [e1] at g1
  rw [e2] at g1
  have hkd := kinds TN h6 S.kind
  have hb : b < 88 := by obtain ⟨_, _, _, _, _, _, -, -, -, -, -, hJ, -⟩ := S.read; exact job_low hJ S.kind
  exact from_buffer TN F (.inl rfl) g1 (by have : c % 2 < 2 := Nat.mod_lt _ (by decide); have hcr : c % 2 * ((rowsAt W c n + 15) / 16 * 8) ≤ 120 := (Nat.mul_le_mul_right _ (show c % 2 ≤ 1 by omega)).trans (by omega); rcases hkd with rfl | rfl <;> simp only [ite_true, show ¬(2 = 1) by decide, ite_false] <;> omega) h h1 h3 hp h2 h4
/-- **And their scales**, of all 240 rows in either block. -/
theorem token_scale {m z v : Nat} (hm : m < 240) (hz : z < 4)
    (h : W.Wrote (MegaMoe.buf (scaleAt (if kd = 1 then 235567872 else 289719552) (240 * b + m) (4 * q + z))) v) : W.Finds r (sm c (196608 + 1024 * ((16 * n + q) % 5) + 4 * MegaMoe.turn m + z)) v := by
  intro p hp
  have TN := told_all_right W
  have hq := S.step
  have hT := turn_low' hm
  obtain ⟨w, u, t, i, i0, a, c', h1, h2, F, h3, h4, h5, h6, -, -, h9⟩ := step_fill TN S (j := 4) (by decide) (by change 196608 + 1024 * _ ≤ _; omega) (by change _ < 196608 + 1024 * _ + 1024; omega) hp
  obtain ⟨e1, e2⟩ : (16 * n + q) / 16 = n ∧ (16 * n + q) % 16 = q := by omega
  have g1 := tscale_from TN F h5 (by rw [e1]; exact h6) S.kind (by rw [e1]; exact h9) (turn_low' hm) hz h2
  rw [e2] at g1
  have e3 : scaleAt (if kd = 1 then 235567872 else 289719552) (240 * b + m) (4 * q + z) = (if kd = 1 then 235567872 else 289719552) + 4 * (168960 * q + (256 * b + MegaMoe.turn m)) + z := by
    unfold scaleAt
    rw [show (240 * b + m) / 240 = b by omega, show (240 * b + m) % 240 = m by omega, show (4 * q + z) / 4 = q by omega, show (4 * q + z) % 4 = z by omega]; omega
  rw [e3] at h
  have hkd := kinds TN h6 S.kind
  have hb : b < 88 := by obtain ⟨_, _, _, _, _, _, -, -, -, -, -, hJ, -⟩ := S.read; exact job_low hJ S.kind
  exact from_buffer TN F (.inr rfl) g1 (by rcases hkd with rfl | rfl <;> simp only [ite_true, show ¬(2 = 1) by decide, ite_false] <;> omega) h h1 h3 hp h2 h4
end
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.weight_byte
#print axioms Lachesis.MegaMoe.World.weight_scale
#print axioms Lachesis.MegaMoe.World.token_byte
#print axioms Lachesis.MegaMoe.World.token_scale
