import Kernels.SpeculativeTree.DrawPiece
import Kernels.SpeculativeTree.Coarse

/-! # From positive variation to an event in a fixed chunk -/

namespace Lachesis.SpeculativeTree.Draw
open MeasureTheory Finset
open scoped Classical

variable {n v m c K b : Nat} {r : Nat → Nat} {C : ℝ}

/-- Coefficient of the exact chunk mass, in units of 2⁻²⁴. -/
noncomputable def shared (K : Nat) : ℝ :=
    ((min K 4096 + min K 1024 + 75 : Nat) : ℝ) * 1.000002 + 41

theorem chunk_charge (A : Set Nat) (E : Set (Fin (n+1) → ℝ))
    (hu : ∀ i, r i < 0x7f800000) (pad : ∀ i, v ≤ i → r i = 0)
    (hd : Coarse r v m) (hc : c < m) (hscan : ScanBound r K c)
    (hlen : (active r v c).length ≤ K)
    (ht : 0 < value (sequential (chunkSum r) m))
    (hb : b < 0x7f800000) (hC₀ : 0 ≤ C)
    (hC : value b/2^24 ≤ C ∨ (value b ≤ 1 ∧ min (value b) (1/2)/2^24 ≤ C))
    (hE : ∀ u ∈ E, let y := (ideal u).scale (sequential (chunkSum r) m)
      active r v c ≠ [] ∧ ¬below y (sequential (chunkSum r) c) ∧
      below y (sequential (chunkSum r) (c+1)) ∧ below y b ∧
      pick (proposal r (sequential (chunkSum r) c)) y (active r v c) ∈ A) :
    value (sequential (chunkSum r) m) * (uniforms n).real E ≤
      (∑ i ∈ Ico (4096*c) (4096*(c+1)), if i ∈ A then value (r i) else 0) +
      (active r v c).length * C +
      shared K / 2^24 * (∑ i ∈ Ico (4096*c) (4096*(c+1)), value (r i)) +
      value (sequential (chunkSum r) m) / 2^24 := by
  rcases E.eq_empty_or_nonempty with h|⟨u,h⟩
  · rw [h,measureReal_empty,mul_zero]
    have hq : ∀ i, 0 ≤ value (r i) := fun i => (unsigned_fin (hu i)).2
    refine add_nonneg (add_nonneg (add_nonneg ?_ (by positivity)) ?_) (by positivity)
    · apply sum_nonneg
      intro i _
      split
      · exact hq i
      · exact le_rfl
    · exact mul_nonneg (by unfold shared; positivity) (sum_nonneg fun i _ => hq _)
  obtain ⟨zs,l,he⟩ : ∃ zs l, active r v c = zs ++ [l] :=
    ⟨_,_,(List.dropLast_append_getLast (hE u h).1).symm⟩
  have h₁ := active_sorted (r := r) (v := v) (c := c)
  rw [he] at h₁
  have hl : zs.length ≤ (active r v c).length := by rw [he,List.length_append];omega
  have h₂ := hscan.2 zs (List.pairwise_append.mp h₁).1 (hl.trans hlen)
    (fun j hj => (active_mem hu pad).mp (by rw [he]; exact List.mem_append_left _ hj))
  have hi : ∀ z ∈ active r v c, inclusive r z < 0x7f800000 ∧ value (inclusive r z) ≤ 2 := by
    intro z hz
    obtain ⟨h,h',_⟩ := (active_mem hu pad).mp hz
    exact hscan.1 _ h h'
  have h₃ := piece A hu pad ht (hd.upper _ le_rfl) (hd.unsigned _ hc.le) (hd.upper _ hc.le)
    hb (hd.unsigned _ hc) hC hi (xs := []) (zs := zs) (last := l) he (hd.unsigned _ hc.le)
    (e := 0) (f := 0) (by simp)
    (E := E) (fun u hu => by rw [← he]; exact (hE u hu).2)
  rw [← he,active_sum hu pad (fun i => if i ∈ A then value (r i) else 0) (fun z hz => by simp [hz])] at h₃
  rw [neg_zero,max_self,add_zero] at h₃
  have h₄ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hl) hC₀
  unfold shared
  linarith only [h₂,h₃,h₄,hd.step c hc]

end Lachesis.SpeculativeTree.Draw
