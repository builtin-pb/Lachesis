import Kernels.FA4Causal.CloseSum

/-! # The eight strands and final tree of F3535–3599 and F3900–3968

The seeds for the low pair differ between the first and all subsequent
tiles. There are eight terms per strand here, so the path from an
incoming sum through the last scalar addition costs twelve roundings.
-/

namespace Lachesis.FA4SplitContext.Partial
set_option maxRecDepth 4096
open Finset
open FA4Causal (G Adds SumEstimate value value_zero)
open Lachesis.Float (f32)
local notation "v[" x "]" => value f32 x

def Summed (z : Option Nat) (p : Nat → Nat) (w : Nat) : Prop :=
  ∃ (L : Nat → Nat) (u02 u46 u13 u57 v0 v1 : Nat),
    (∀ i < 8, match z, i with
      | some a, 0 => Adds a ((List.range 8).map fun k => p (8*k)) (L 0)
      | some _, 1 => Adds 0 ((List.range 8).map fun k => p (8*k+1)) (L 1)
      | _, i => Adds (p i) ((List.range 7).map fun k => p (8*(k+1)+i)) (L i)) ∧
    G .add [L 0,L 2] u02 ∧ G .add [L 4,L 6] u46 ∧
    G .add [L 1,L 3] u13 ∧ G .add [L 5,L 7] u57 ∧
    G .add [u02,u46] v0 ∧ G .add [u13,u57] v1 ∧ G .add [v0,v1] w

private theorem strands (x : Nat → ℝ) (j : Nat) :
    ((∑ k ∈ range j, x (8*k)) + ∑ k ∈ range j, x (8*k+2)) +
      ((∑ k ∈ range j, x (8*k+4)) + ∑ k ∈ range j, x (8*k+6)) +
      (((∑ k ∈ range j, x (8*k+1)) + ∑ k ∈ range j, x (8*k+3)) +
        ((∑ k ∈ range j, x (8*k+5)) + ∑ k ∈ range j, x (8*k+7))) =
      ∑ k ∈ range (8*j), x k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,sum_range_add x (8*j) 8,←ih]
    simp only [sum_range_succ,sum_range_zero]
    ring_nf

theorem Summed.error {z : Option Nat} {p : Nat → Nat} {w : Nat} {x : ℝ}
    (h : Summed z p w)
    (hz : (z = none → x = 0) ∧ ∀ a, z = some a → SumEstimate False 1 1 x a)
    (hp : ∀ i < 64, (f32.ex false (p i)).fin ∧ 0 ≤ v[p i] ∧ v[p i] ≤ 2^64) :
    let W := x + ∑ i ∈ range 64, v[p i]
    (f32.ex false w).fin ∧ |v[w]-W| ≤ 13/2^24*W + 1/2^80 := by
  obtain ⟨L,u02,u46,u13,u57,v0,v1,chain,h1,h2,h3,h4,h5,h6,h7⟩ := h
  have sums (n : Nat) (f : Nat → Nat) : (((List.range n).map f).map (value f32)).sum =
      ∑ k ∈ range n, v[f k] := by
    rw [List.map_map,←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
    rfl
  have strand (i : Nat) (hi : i < 8) : SumEstimate False 9 17
      ((if i=0 then x else 0) + ∑ k ∈ range 8, v[p (8*k+i)]) (L i) := by
    have whole {a : Nat} {y : ℝ} (ha : SumEstimate False 1 1 y a)
        (adds : Adds a ((List.range 8).map fun k => p (8*k+i)) (L i)) :
        SumEstimate False 9 17 (y+∑ k ∈ range 8, v[p (8*k+i)]) (L i) := by
      have est := adds.estimate ha (by
        simp only [List.mem_map,List.mem_range]
        rintro _ ⟨k,hk,rfl⟩
        exact hp _ (by omega)) (by simp) (by simp)
      rw [sums] at est
      simpa using est
    have rest (adds : Adds (p i) ((List.range 7).map fun k => p (8*(k+1)+i)) (L i)) :
        SumEstimate False 9 17 (0+∑ k ∈ range 8, v[p (8*k+i)]) (L i) := by
      obtain ⟨f,a,b⟩ := hp i (by omega)
      have est := adds.estimate (Z:=False) (d:=2) (n:=3) (.input f a b (by decide)) (by
        simp only [List.mem_map,List.mem_range]
        rintro _ ⟨k,hk,rfl⟩
        exact hp _ (by omega)) (by simp) (by simp)
      rw [sums] at est
      rw [sum_range_succ',zero_add,add_comm]
      simp only [List.length_map,List.length_range,Nat.mul_zero,zero_add] at est ⊢
      exact est
    have add := chain i hi
    cases z with
    | none =>
      rw [show (if i=0 then x else 0) = 0 by rw [hz.1 rfl]; simp]
      exact rest add
    | some a =>
      rcases (by omega : i=0 ∨ i=1 ∨ 2 ≤ i) with rfl|rfl|later
      · exact whole (hz.2 _ rfl) add
      · have initial := SumEstimate.input (Z:=False) (a:=0) (d:=1) rfl
          value_zero.ge (value_zero.le.trans (by norm_num)) (le_refl 1)
        rw [value_zero] at initial
        exact whole initial add
      rw [if_neg (by omega)]
      obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
      exact rest add
  have tree := (((strand 0 (by decide)).add (strand 2 (by decide)) h1 (by decide) (by decide)).add
    ((strand 4 (by decide)).add (strand 6 (by decide)) h2 (by decide) (by decide))
    h5 (by decide) (by decide)).add
    (((strand 1 (by decide)).add (strand 3 (by decide)) h3 (by decide) (by decide)).add
      ((strand 5 (by decide)).add (strand 7 (by decide)) h4 (by decide) (by decide))
      h6 (by decide) (by decide)) h7 (by decide) (by decide)
  simp only [OfNat.ofNat_ne_zero,one_ne_zero,↓reduceIte,zero_add] at tree
  have split := strands (fun i => v[p i]) 8
  rw [show 8*8 = 64 from rfl] at split
  intro W
  have proof : SumEstimate False 12 143 W w := by
    convert tree using 1
    unfold W
    rw [← split]
    simp only [add_zero]
    ring
  refine ⟨proof.finite,proof.error.trans ?_⟩
  push_cast
  linarith only [proof.positive]

end Lachesis.FA4SplitContext.Partial
