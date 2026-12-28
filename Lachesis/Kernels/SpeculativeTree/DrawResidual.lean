import Kernels.SpeculativeTree.FPUnsigned
import Kernels.SpeculativeTree.ZeroSum

/-! # The residual is pointwise bounded by the stopped row -/

namespace Lachesis.SpeculativeTree.Draw

open Lachesis.Float
open Finset

variable {r : Nat → Nat} {v : Nat}

theorem scan_at {c m : Nat} (r : Nat → Nat) (hc : c ≤ m) :
    ((List.range m).scanl (fun a j => fp .add a (chunkSum r j)) 0)[c]?.getD 0 =
      sequential (chunkSum r) c := by
  rw [List.getElem?_scanl,ite_eq_left (by simpa using hc),List.take_range,min_eq_left hc]
  rfl

private theorem unsigned_pos {w : Nat} (hw : w < 2^32) (hf : (f32.ex false w).fin)
    (hp : 0 < value w) : w < 0x7f800000 := by
  obtain ⟨s,n,e,he⟩ := ex_num hf
  cases s
  · have h := f32_round_ex .rn hw hf
    rw [he] at h
    exact lt_of_le_of_ne (unsigned_round h) (by intro h; rw [h] at hf; contradiction)
  · rw [value,he,num_value] at hp
    norm_num at hp
    exact (not_lt.mpr (by positivity) hp).elim

theorem residual_bounds {x : Batch} {b K : Nat} {δ : ℝ} (sampled : Sampling x b K δ)
    {w : Walk} (hw : w.stop < x.nodes) :
    let r := residual (x.tree b) w x.vocab
    (∀ i, r i < 0x7f800000) ∧ (∀ i, x.vocab ≤ i → r i = 0) ∧
    (∑ i ∈ range x.vocab, value (r i)) ≤ mass (x.tree b) x.vocab w.stop ∧
    ((range x.vocab).filter (fun i => 0 < value (r i))).card ≤ K := by
  intro r
  have hq := sampled.probabilities _ hw
  have hle (i : Nat) (hi : i < x.vocab) :
      value (r i) ≤ value ((x.tree b).prob w.stop i) := by
    unfold r
    rw [residual,ite_eq_left hi]
    dsimp only
    split
    · rw [pick_sub_self (hq i hi),show value 0 = 0 from f32_zero]
      exact (hq i hi).2
    · exact (pick_sub_zero (hq i hi)).2.1.le
  refine ⟨?_,?_,sum_le_sum (fun i hi => hle _ (mem_range.mp hi)),?_⟩
  · intro i
    rcases Zero.residual_nonneg (w := w) hq i with he|⟨hf,hp⟩
    · unfold r; rw [he];decide
    refine unsigned_pos ?_ hf hp
    unfold r residual
    split
    · exact AluOp.gives_f32_lt (AluOp.gives_f32_apply _ .rn false false _)
    · decide
  · intro i hi
    simp [r,residual,hi.not_gt]
  · refine le_trans (card_le_card ?_) (sampled.support _ hw)
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,h.trans_le (hle _ (mem_range.mp hi))⟩

end Lachesis.SpeculativeTree.Draw
