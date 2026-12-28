import Kernels.FA4SplitContext.PartialSpine

/-! # Decoding the seed into the low two strands -/

namespace Lachesis.FA4SplitContext.Partial.Read
open Front Flow
open FA4Causal (G)
open FA4Causal.V (two pack_parts G_lt)

variable {p v y u w i j : Nat} {f P : Nat → Nat}

theorem component (fit : ∀ j < 64, f (P j) < 2^32) (hj : j+1 < 64) (hi : i < 2)
    (packed : (AluOp.pack 32).gives [f (P j),f (P (j+1))] w) :
    bits w (32*i) 32 = f (P (j+i)) := by
  obtain ⟨lo,up⟩ := pack_parts packed
  rw [Nat.mod_eq_of_lt (fit j (by omega))] at lo
  rw [Nat.mod_eq_of_lt (fit (j+1) hj)] at up
  rcases (by omega : i=0 ∨ i=1) with rfl|rfl
  · exact lo
  exact up

theorem seeded (fit : ∀ j < 64, f (P j) < 2^32) (small : u < 2^32)
    (first : (AluOp.pack 32).gives [u,0] v)
    (second : (AluOp.pack 32).gives [f (P 0),f (P 1)] y)
    (add : FA4Causal.V.add2.gives [v,y] w) (hi : i < 2) :
    Seed (some u) (fun j => f (P j)) i (bits w (32*i) 32) := by
  have x := two add hi
  have p := component fit (by decide : 0+1 < 64) hi second
  obtain ⟨lo,up⟩ := pack_parts first
  rw [Nat.mod_eq_of_lt small] at lo
  simp only [List.map_cons,List.map_nil,p] at x
  rcases (by omega : i=0 ∨ i=1) with rfl|rfl
  · rw [Nat.mul_zero,lo] at x
    exact x
  rw [Nat.mul_one,up] at x
  exact x

noncomputable def starters (p : Nat) (P : Nat → Nat) :=
  (List.range 4).all fun k => pairAt (p+k) (P (2*k)) (P (2*k+1))

noncomputable def rest (p : Nat) (P : Nat → Nat) :=
  (List.range' 1 3).all fun k => pairAt (p+k) (P (2*k)) (P (2*k+1))

theorem init_first (facts : Facts f p 64) (init : starters p P)
    (fit : ∀ j < 64, f (P j) < 2^32) :
    ∀ k < 4, ∀ i < 2, Seed none (fun j => f (P j)) (2*k+i) (bits (f (dst (p+k))) (32*i) 32) := by
  intro k hk i hi
  have pair := List.all_eq_true.mp init k (List.mem_range.mpr hk)
  exact component fit (j:=2*k) (by omega) hi
    (facts.atPC _ (by omega) (by omega) pair)

theorem init_later (facts : Facts f p 64) (init : rest p P)
    (fit : ∀ j < 64, f (P j) < 2^32)
    (low : ∀ i < 2, Seed (some u) (fun j => f (P j)) i (bits (f (dst p)) (32*i) 32)) :
    ∀ k < 4, ∀ i < 2, Seed (some u) (fun j => f (P j)) (2*k+i)
      (bits (f (dst (p+k))) (32*i) 32) := by
  intro k hk i hi
  by_cases zero : k=0
  · subst k
    rw [Nat.mul_zero,zero_add]
    exact low i hi
  have pair := List.all_eq_true.mp init k (by change k ∈ [1,2,3]; simp; omega)
  have g := component fit (j:=2*k) (w:=f (dst (p+k))) (by omega) hi
    (facts.atPC _ (by omega) (by omega) pair)
  obtain ⟨m,eq⟩ : ∃ m, 2*k+i=m+2 := ⟨2*k+i-2,by omega⟩
  rw [eq] at g ⊢
  exact g

end Lachesis.FA4SplitContext.Partial.Read
