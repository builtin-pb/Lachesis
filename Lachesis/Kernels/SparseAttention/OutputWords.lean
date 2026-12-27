import Kernels.SparseAttention.Spec
import Kernels.FA4Causal.Lanes
import Proofs.Kit.AluTotal

/-! # Normalization of eight accumulator entries into one shared store

Packed f32 products and their BF16 conversions keep the low and high
results in the order of the accumulator columns. The conversion takes
the high argument first. On a skipped warp load each unpack therefore
leaves zeros for the next strip, which also skips its load.
-/

namespace Lachesis.SparseAttention.Output
open Front
open Lachesis.Float (f32 bf16)

abbrev times := AluOp.flt .mul f32 2 .rn false false
abbrev roundPair := AluOp.fcvt (.flt f32) bf16 2 1 .rn false false false

theorem times_total (xs : List Nat) : ∃ v, times.gives xs v :=
  AluOp.exists_result _ (by decide +kernel) xs

theorem round_total (xs : List Nat) : ∃ v, roundPair.gives xs v :=
  AluOp.exists_result _ (by decide +kernel) xs

structure Pair (x y a p w : Nat) : Prop where
  lo : G .mul [x,a] (bits p 0 32)
  hi : G .mul [y,a] (bits p 32 32)
  first : Half (bits p 0 32) (bits w 0 16)
  second : Half (bits p 32 32) (bits w 16 16)
  width : w < 2^32

variable {x y a p w : Nat}

private theorem parts
    (hx : x < 2^32) (hy : y < 2^32) :
    bits (cat 32 y x) 0 32 = x ∧ bits (cat 32 y x) 32 32 = y := by
  exact ⟨bits_cat (i := 0) (by decide) hx hy,bits_cat (i := 1) (by decide) hx hy⟩

theorem pair (hx : x < 2^32) (hy : y < 2^32) (ha : a < 2^32)
    (hm : times.gives [cat 32 y x,cat 32 a a] p)
    (hc : roundPair.gives [bits p 32 32,bits p 0 32] w) : Pair x y a p w := by
  obtain ⟨h0,h1,hw⟩ := FA4Causal.V.halves hc
  refine ⟨?_,?_,h0,h1,hw⟩
  · have h := Float.packed_lane hm (i := 0) (by decide)
    rw [show 32*0 = 0 from rfl,List.map_cons,List.map_cons,List.map_nil,
      (parts hx hy).1,(parts ha ha).1] at h
    exact h
  · have h := Float.packed_lane hm (i := 1) (by decide)
    rw [show 32*1 = 32 from rfl,List.map_cons,List.map_cons,List.map_nil,
      (parts hx hy).2,(parts ha ha).2] at h
    exact h

private theorem zero (h : G .mul [0,one] x) : x = 0 := by
  change (x == 0) = true at h
  exact beq_iff_eq.mp h

theorem Pair.zeros (h : Pair 0 0 one p w) :
    bits p 0 32 = 0 ∧ bits p 32 32 = 0 := ⟨zero h.lo,zero h.hi⟩

def Words (xs : Nat → Nat) (a v : Nat) : Prop :=
  v < 2^128 ∧ ∀ i < 8, ∃ z, G .mul [xs i,a] z ∧ Half z (bits v (16*i) 16)

theorem words {xs : Nat → Nat} {p₀ p₁ p₂ p₃ w₀ w₁ w₂ w₃ : Nat}
    (h₀ : Pair (xs 0) (xs 1) a p₀ w₀) (h₁ : Pair (xs 2) (xs 3) a p₁ w₁)
    (h₂ : Pair (xs 4) (xs 5) a p₂ w₂) (h₃ : Pair (xs 6) (xs 7) a p₃ w₃) :
    Words xs a (cat 64 (cat 32 w₃ w₂) (cat 32 w₁ w₀)) := by
  have := h₀.width
  have := h₁.width
  have := h₂.width
  have := h₃.width
  refine ⟨by unfold cat; omega,?_⟩
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨_,h₀.lo,?_⟩; convert h₀.first using 1; unfold bits cat; omega
  · refine ⟨_,h₀.hi,?_⟩; convert h₀.second using 1; unfold bits cat; omega
  · refine ⟨_,h₁.lo,?_⟩; convert h₁.first using 1; unfold bits cat; omega
  · refine ⟨_,h₁.hi,?_⟩; convert h₁.second using 1; unfold bits cat; omega
  · refine ⟨_,h₂.lo,?_⟩; convert h₂.first using 1; unfold bits cat; omega
  · refine ⟨_,h₂.hi,?_⟩; convert h₂.second using 1; unfold bits cat; omega
  · refine ⟨_,h₃.lo,?_⟩; convert h₃.first using 1; unfold bits cat; omega
  · refine ⟨_,h₃.hi,?_⟩; convert h₃.second using 1; unfold bits cat; omega

end Lachesis.SparseAttention.Output
#print axioms Lachesis.SparseAttention.Output.words
