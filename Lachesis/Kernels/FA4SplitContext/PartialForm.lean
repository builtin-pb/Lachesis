import Kernels.FA4SplitContext.PartialSchedule

/-! # Packing a row for FMA, and unpacking its shifted exponential weights -/

namespace Lachesis.FA4SplitContext.Partial.Read
set_option maxRecDepth 16384
open Front Flow
open FA4Causal (Shifted G Weighs)
open FA4Causal.V (G_lt shift_ Twice pack_parts halfOf cellOf)
variable {f x : Nat → Nat}

theorem dup {v w : Nat} (fit : v < 2^32) (pack : (AluOp.pack 32).gives [v,v] w) : Twice w v := by
  have h := pack_parts pack
  rwa [Nat.mod_eq_of_lt fit] at h

theorem first_form (h : Facts f 2649 212)
    (sc : Twice (f 1846) (f 1834)) (fit : ∀ i < 64, f (masked 2418 i) < 2^32) :
    Shifted (f 1834) (f 2187) (f 2190) ∧
    ∀ i < 64, Weighs (f 1834) (f 2190) (f (masked 2418 i)) (f (P 2749 i))
      (halfOf (cellOf fun j => f (quad 2749 j)) i) := by
  have mul : G .mul [f 1834,f 2187] (f 2188) := h 2649 rfl
  have mov : AluOp.mov.gives [0] (f 2189) := h 2650 rfl
  have sub : G .sub [f 2189,f 2188] (f 2190) := h 2651 rfl
  have pk : (AluOp.pack 32).gives [f 2190,f 2190] (f 2191) := h 2652 rfl
  refine ⟨shift_ mul ((gives_apply rfl).mp mov) sub,
    weights (h.part 2653 2861 (by decide) (by decide)) (by decide) rfl first_fmas first_quads
      sc (dup (G_lt sub) pk) ?_⟩
  intro i hi
  have pair := List.all_eq_true.mp first_pairs (i/2) (List.mem_range.mpr (by omega))
  have bit := component (f:=f) (P:=masked 2418) (w:=f (pairFirst (i/2))) fit
    (j:=2*(i/2)) (i:=i%2) (by omega) (by omega)
    (h.atPC (2653+3*(i/2)) (by omega) (by omega) pair)
  rwa [show 2*(i/2)+i%2 = i by omega] at bit

theorem next_form (h : Facts f 3018 180)
    (sc : Twice (f 1846) (f 1834))
    (paired : ∀ i < 64, bits (f (pairNext (i/2))) (32*(i%2)) 32 = x i) :
    Shifted (f 1834) (f 2651) (f 2655) ∧
    ∀ i < 64, Weighs (f 1834) (f 2655) (x i) (f (P 3086 i))
      (halfOf (cellOf fun j => f (quad 3086 j)) i) := by
  have mul : G .mul [f 1834,f 2651] (f 2653) := h 3018 rfl
  have mov : AluOp.mov.gives [0] (f 2654) := h 3019 rfl
  have sub : G .sub [f 2654,f 2653] (f 2655) := h 3020 rfl
  have pk : (AluOp.pack 32).gives [f 2655,f 2655] (f 2656) := h 3021 rfl
  exact ⟨shift_ mul ((gives_apply rfl).mp mov) sub,
    weights (h.part 3022 3198 (by decide) (by decide)) (by decide) rfl next_fmas next_quads
      sc (dup (G_lt sub) pk) paired⟩

end Lachesis.FA4SplitContext.Partial.Read
