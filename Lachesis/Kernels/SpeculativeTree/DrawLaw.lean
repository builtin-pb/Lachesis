import Kernels.SpeculativeTree.DrawBound
import Kernels.SpeculativeTree.DrawResidual
import Kernels.SpeculativeTree.DrawNormalize
import Kernels.SpeculativeTree.DrawTotal
import Kernels.SpeculativeTree.CoarseBound
import Kernels.SpeculativeTree.Sizes

/-! # Total variation of the residual draw

For positive mass, apply each cap to the event and its complement.
For zero mass both the exact stopping probability and every exact
token mass vanish. -/

namespace Lachesis.SpeculativeTree
open Front MeasureTheory Finset
open Lachesis.Float (f32_one)
open scoped Classical

set_option maxRecDepth 4096

namespace Draw

variable {n v m K : Nat} {r : Nat → Nat} {S δ : ℝ}

private theorem one_sided (A : Set Nat)
    (hu : ∀ i, r i < 0x7f800000) (pad : ∀ i, v ≤ i → r i = 0)
    (hd : Coarse r v m) (hm : m = (v+4095)/4096) (hpos : 0 < m)
    (hm' : m ≤ 512) (hv : v ≤ 2097152)
    (hscan : ∀ c < m, ScanBound r K c)
    (hk : ((range v).filter (fun z => 0 < value (r z))).card ≤ K)
    (hrs : (∑ i ∈ range v, value (r i)) ≤ S) (hS : |S-1| ≤ δ) (hδ : δ ≤ 1/2) :
    let ρ := (∑ i ∈ range v, value (r i)) / S
    let h := ((min K 4096 + min K 1024 + 3*m + 165:Nat):ℝ)/2^24
    let e := ρ * (uniforms n).real {u | draw r v (ideal u) ∈ A} -
      ∑ i ∈ range v, if i ∈ A then value (r i)/S else 0
    e ≤ ρ * (h + (K:ℝ)/2^24) + 1/2^140 ∧
    e ≤ ρ * (h + δ) + min ρ (1/2) * ((K:ℝ)/2^24) + 1/2^140 := by
  let t := sequential (chunkSum r) m
  have hR : 0 ≤ ∑ i ∈ range v, value (r i) := sum_nonneg fun i _ => (unsigned_fin (hu i)).2
  have he : (∑ i ∈ range v, if i ∈ A then value (r i)/S else 0) =
      (∑ i ∈ range v, if i ∈ A then value (r i) else 0)/S := by
    rw [Finset.sum_div]
    exact sum_congr rfl fun i _ => by split <;> simp
  dsimp only
  rw [he]
  rcases hR.eq_or_lt with hR|hR
  · have hq : 0 ≤ ∑ i ∈ range v, if i ∈ A then value (r i) else 0 := by
      apply sum_nonneg
      intro i _
      split
      · exact (unsigned_fin (hu i)).2
      · exact le_rfl
    have hs : 0 ≤ S := by linarith
    rw [← hR,zero_div,zero_mul,zero_mul,zero_mul,min_eq_left (by norm_num : (0:ℝ) ≤ 1/2),
      zero_mul]
    constructor <;> linarith [div_nonneg hq hs]
  have ht := (hd.ratio hm' hR).1
  have ht' := hd.unsigned _ le_rfl
  have h₁ := total_charge (n := n) A hu pad hd hm hpos hscan hk ht ht' le_rfl
    (C := value t/2^24) (by exact div_nonneg ht.le (by positivity)) (.inl le_rfl)
  have hone : 0x3f800000 < 0x7f800000 := by decide
  have hb : min t 0x3f800000 < 0x7f800000 := (min_le_right ..).trans_lt hone
  have hmval : value (min t 0x3f800000) = min (value t) 1 := by
    rw [value_min ht' hone,show value 0x3f800000 = 1 from f32_one]
  have h₂ := total_charge (n := n) A hu pad hd hm hpos hscan hk ht hb
    (hmval.le.trans (min_le_left ..))
    (C := min (value (min t 0x3f800000)) (1/2)/2^24)
    (by have := (unsigned_fin hb).2; positivity)
    (.inr ⟨hmval.le.trans (min_le_right ..),le_rfl⟩)
  rw [hmval] at h₂
  exact normalize hR.le hrs hS hδ measureReal_nonneg measureReal_le_one hm' hv hd.total h₁ h₂

theorem estimate (A : Set Nat)
    (hu : ∀ i, r i < 0x7f800000) (pad : ∀ i, v ≤ i → r i = 0)
    (hd : Coarse r v m) (hm : m = (v+4095)/4096) (hpos : 0 < m)
    (hm' : m ≤ 512) (hv : v ≤ 2097152)
    (hscan : ∀ c < m, ScanBound r K c)
    (hk : ((range v).filter (fun z => 0 < value (r z))).card ≤ K)
    (hrs : (∑ i ∈ range v, value (r i)) ≤ S) (hS : |S-1| ≤ δ) (hδ : δ ≤ 1/2) :
    let ρ := (∑ i ∈ range v, value (r i)) / S
    let h := ((min K 4096 + min K 1024 + 3*m + 165:Nat):ℝ)/2^24
    let e := |ρ * (uniforms n).real {u | draw r v (ideal u) ∈ A} -
      ∑ i ∈ range v, if i ∈ A then value (r i)/S else 0|
    e ≤ ρ * (h + (K:ℝ)/2^24) + 1/2^140 ∧
    e ≤ ρ * (h + δ) + min ρ (1/2) * ((K:ℝ)/2^24) + 1/2^140 := by
  have h := one_sided (n := n) A hu pad hd hm hpos hm' hv hscan hk hrs hS hδ
  have hc := one_sided (n := n) Aᶜ hu pad hd hm hpos hm' hv hscan hk hrs hS hδ
  have he : (uniforms n).real {u | draw r v (ideal u) ∈ Aᶜ} =
      1 - (uniforms n).real {u | draw r v (ideal u) ∈ A} := by
    change (uniforms n).real ({u | draw r v (ideal u) ∈ A}ᶜ) = _
    rw [measureReal_compl (seen.le _ (measurable_draw r v (fun j => j ∈ A))),probReal_univ]
  have hs (B : Set Nat) (hB : B = Aᶜ) : (∑ i ∈ range v, if i ∈ B then value (r i)/S else 0) =
      (∑ i ∈ range v, value (r i))/S - ∑ i ∈ range v, if i ∈ A then value (r i)/S else 0 := by
    rw [Finset.sum_div,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by by_cases hi : i ∈ A <;> simp [hi,hB]
  dsimp only at h hc ⊢
  rw [he,hs _ rfl] at hc
  exact ⟨abs_le.mpr ⟨by linarith only [hc.1],h.1⟩,
    abs_le.mpr ⟨by linarith only [hc.2],h.2⟩⟩

end Draw

theorem drawBound_of_scan {x : Batch} {k : KLaunch} (input : x.Inputs k) {b K : Nat}
    {δ : ℝ} (sampled : Sampling x b K δ)
    (scan : ∀ {r : Nat → Nat} {c : Nat}, (∀ z, r z < 0x7f800000) →
      (∑ z ∈ Ico (4096*c) (4096*(c+1)), value (r z)) ≤ 3/2 → ScanBound r K c) :
    DrawBound x b K δ := by
  intro w hw A
  let r := residual (x.tree b) w x.vocab
  obtain ⟨hu,pad,hrs,hk⟩ := Draw.residual_bounds sampled hw
  have hS := sampled.normalized _ hw
  have hR : (∑ i ∈ range x.vocab, value (r i)) ≤ 3/2 := by
    exact hrs.trans (by linarith [(abs_le.mp hS).2,sampled.small])
  obtain ⟨hpos,hm,hvm,hv⟩ := input.chunks
  have hd := coarse hu pad hR hvm hm
  have hscan (c : Nat) (hc : c < x.chunks) : ScanBound r K c := by
    apply scan hu
    refine le_trans ?_ ((chunks_mass pad hvm).trans_le hR)
    exact single_le_sum (fun i _ => sum_nonneg fun j _ => (unsigned_fin (hu j)).2)
      (mem_range.mpr hc)
  exact Draw.estimate A hu pad hd rfl (by omega) hm hv hscan hk hrs hS sampled.small

#print axioms drawBound_of_scan

end Lachesis.SpeculativeTree
