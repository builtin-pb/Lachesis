import Kernels.SpeculativeTree.DrawSelection
import Kernels.SpeculativeTree.DrawChunk

/-! # Sum the crossing intervals and the remaining tail

One event is allowed for each chunk and one for thresholds reaching
the cap. Their union covers the chosen tokens on the unit interval.
No conditional distribution at an empty residual is needed. -/

namespace Lachesis.SpeculativeTree.Draw
open MeasureTheory Finset
open scoped Classical
open Lachesis.Float (f32_zero)

set_option maxRecDepth 4096

variable {n v m K b : Nat} {r : Nat → Nat} {C : ℝ}

theorem total_charge (A : Set Nat)
    (hu : ∀ i, r i < 0x7f800000) (pad : ∀ i, v ≤ i → r i = 0)
    (hd : Coarse r v m) (hm : m = (v+4095)/4096) (hpos : 0 < m)
    (hscan : ∀ c < m, ScanBound r K c)
    (hk : ((range v).filter (fun z => 0 < value (r z))).card ≤ K)
    (ht : 0 < value (sequential (chunkSum r) m))
    (hb : b < 0x7f800000) (hle : value b ≤ value (sequential (chunkSum r) m))
    (hC₀ : 0 ≤ C)
    (hC : value b/2^24 ≤ C ∨ (value b ≤ 1 ∧ min (value b) (1/2)/2^24 ≤ C)) :
    let T := value (sequential (chunkSum r) m)
    T * (uniforms n).real {u | draw r v (ideal u) ∈ A} ≤
      (∑ i ∈ range v, if i ∈ A then value (r i) else 0) + (min K v:Nat) * C +
      shared K / 2^24 * (∑ i ∈ range v, value (r i)) +
      ((m:ℝ)+1) * T / 2^24 + (T - value b) + 1/2^150 := by
  intro T
  let t := sequential (chunkSum r) m
  let E (c : Nat) := {u : Fin (n+1) → ℝ | let y := (ideal u).scale t
    active r v c ≠ [] ∧ ¬below y (sequential (chunkSum r) c) ∧
      below y (sequential (chunkSum r) (c+1)) ∧ below y b ∧
      pick (proposal r (sequential (chunkSum r) c)) y (active r v c) ∈ A}
  have hv : v ≤ 4096*m := by omega
  have hk' : ((range v).filter (fun z => 0 < value (r z))).card ≤ min K v :=
    le_min hk ((card_filter_le _ _).trans_eq (card_range _))
  have hlen : (∑ c ∈ range m, ((active r v c).length:ℝ)) ≤ (min K v:Nat) :=
    (active_count hu pad hv).trans_le (by exact_mod_cast hk')
  have h₁ := sum_le_sum (s := range m) (fun c hc =>
    chunk_charge A (E c) hu pad hd (mem_range.mp hc) (hscan _ (mem_range.mp hc))
      (by
        have h' := (single_le_sum (f := fun j => ((active r v j).length:ℝ))
          (fun _ _ => Nat.cast_nonneg _) hc).trans hlen
        exact_mod_cast h'.trans (Nat.cast_le.mpr (min_le_left _ _))) ht hb hC₀ hC (fun _ h => h))
  simp only [sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,sum_const,card_range,nsmul_eq_mul] at h₁
  have hp (i : Nat) (hi : v ≤ i) : value (r i) = 0 := by
    rw [pad i hi]; exact f32_zero
  rw [padded_sum (fun i => if i ∈ A then value (r i) else 0)
    (fun i hi => by simp [hp i hi]) hv, padded_sum _ hp hv] at h₁
  let bad := {u : Fin (n+1) → ℝ | u (Fin.last n) ∉ Set.Ico (0:ℝ) 1}
  have hn : (uniforms n).real bad = 0 := by
    have h := coin_real (Fin.last n) (S := (Set.Ico (0:ℝ) 1)ᶜ) measurableSet_Ico.compl
    rw [Set.compl_inter_self,measureReal_empty] at h
    exact h
  let rest := {u : Fin (n+1) → ℝ | ¬below ((ideal u).scale t) b}
  have hsub : {u | draw r v (ideal u) ∈ A} ⊆ bad ∪ (rest ∪ ⋃ c ∈ range m, E c) := by
    intro u h
    by_cases hx : u (Fin.last n) ∈ Set.Ico (0:ℝ) 1
    · by_cases hz : below ((ideal u).scale t) b
      · obtain ⟨c,hc,hh,hlo,hhi,hpick⟩ := selection hu pad hd hm hpos hb hle u hx hz
        change draw r v (ideal u) ∈ A at h
        rw [hpick] at h
        exact .inr (.inr (Set.mem_biUnion (mem_range.mpr hc) ⟨hh,hlo,hhi,hz,h⟩))
      · exact .inr (.inl hz)
    · exact .inl hx
  have hs := split hsub
  rw [hn,zero_add] at hs
  have hs' := hs.trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl (measureReal_biUnion_finset_le (range m) E)))
  have h₂ := tail (n := n) ht (hd.upper _ le_rfl) hb hle
  have h₃ := mul_le_mul_of_nonneg_left hs' ht.le
  unfold rest t at h₃
  unfold T
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right hlen hC₀]

end Lachesis.SpeculativeTree.Draw
