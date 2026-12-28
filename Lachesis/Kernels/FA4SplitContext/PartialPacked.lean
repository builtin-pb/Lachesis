import Kernels.FA4SplitContext.PartialSeed

/-! # Both copies of the softmax reduction, up to the last scalar add

The later copy overwrites the previous sum in that last instruction.
Its result is therefore taken separately from the preceding segment.
-/

namespace Lachesis.FA4SplitContext.Partial.Read
open Front Flow
open FA4Causal (G)
open FA4Causal.V (G_lt)
open Lachesis.Float (f32)

noncomputable def initial (pc : Nat) (P : Nat → Nat) (x y : Nat) :=
  starters pc P && spine pc P x y

noncomputable def following (pc : Nat) (P : Nat → Nat) (a b x y : Nat) :=
  atPC pc (.alu (.flt .mul f32 1 .rn false false) (dst pc) [.reg a,.reg b]) &&
  atPC (pc+1) (.alu .mov (dst (pc+1)) [.imm 0]) &&
  pairAt (pc+2) (dst pc) (dst (pc+1)) &&
  pairAt (pc+3) (P 0) (P 1) &&
  addAt (pc+4) (dst (pc+2)) (dst (pc+3)) &&
  rest (pc+4) P && spine (pc+4) P x y

variable {P f : Nat → Nat} {pc a b x y w : Nat}

theorem initial_sum (facts : Facts f pc 64) (sites : initial pc P x y)
    (bound : ∀ j < 64, f (P j) < 2^32) (scalar : G .add [f x,f y] w) :
    Summed none (fun j => f (P j)) w := by
  obtain ⟨start,sums⟩ := (Bool.and_eq_true _ _).mp sites
  exact spine_sums facts sums bound (init_first facts start bound) scalar

theorem following_sum (facts : Facts f pc 68) (sites : following pc P a b x y)
    (bound : ∀ j < 64, f (P j) < 2^32) (scalar : G .add [f x,f y] w) :
    ∃ u, G .mul [f a,f b] u ∧ Summed (some u) (fun j => f (P j)) w := by
  simp only [following,Bool.and_eq_true] at sites
  obtain ⟨⟨⟨⟨⟨⟨mul,mov⟩,lo⟩,p⟩,add⟩,more⟩,sums⟩ := sites
  have prod : G .mul [f a,f b] (f (dst pc)) := facts.atPC pc le_rfl (by omega) mul
  have zero : f (dst (pc+1)) = 0 := (gives_apply (o:=.mov) (ns:=[0]) rfl).mp
    (facts.atPC (pc+1) (by omega) (by omega) mov)
  have low : (AluOp.pack 32).gives [f (dst pc),0] (f (dst (pc+2))) := by
    rw [←zero]
    exact facts.atPC (pc+2) (by omega) (by omega) lo
  have smaller : Facts f (pc+4) 64 := by
    intro m hm
    exact facts m (by simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at hm ⊢; omega)
  refine ⟨_,prod,spine_sums smaller sums bound (init_later smaller more bound ?_) scalar⟩
  intro i hi
  exact seeded (y:=f (dst (pc+3))) bound (G_lt prod) low
    (facts.atPC (pc+3) (by omega) (by omega) p)
    (facts.atPC (pc+4) (by omega) (by omega) add) hi

end Lachesis.FA4SplitContext.Partial.Read
