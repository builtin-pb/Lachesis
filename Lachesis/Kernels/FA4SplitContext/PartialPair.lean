import Kernels.FA4SplitContext.PartialSchedule
import Kernels.FA4SplitContext.PartialRed

/-! # The two simultaneous reductions and saved packed scores

For the later iterations the tensor-load maximum and the score pair
needed by the FMA are both taken before the next tensor load.
-/

namespace Lachesis.FA4SplitContext.Partial.Read
set_option maxRecDepth 16384
open Flow
open FA4Causal (G)
variable {f x : Nat → Nat}

theorem lower_red (h : Facts f 2968 17)
    (picked : ∀ i < 32, f (nextX i) = x i) : Red x 0 (f 2576) := by
  have raw : Red (fun i => f (nextX i)) 0 (f 2576) := h 2968 rfl
  unfold Red at *
  rwa [List.map_congr_left (g:=fun i => x (32*0+i)) (fun i hi =>
    picked _ (by have := List.mem_range.mp hi; omega))] at raw

theorem upper_red (h : Facts f 2986 29)
    (picked : ∀ i < 32, f (nextX (32+i)) = x (32+i)) : Red x 1 (f 2625) := by
  have raw : Red (fun i => f (nextX i)) 1 (f 2625) := h 2986 rfl
  unfold Red at *
  rwa [List.map_congr_left (g:=fun i => x (32*1+i)) (fun i hi =>
    picked i (List.mem_range.mp hi))] at raw

theorem half_pair {j pc len : Nat} (h : Facts f pc len) (hj : j < 2)
    (lo : pc ≤ 2969+18*j) (hi : 2985+18*j ≤ pc+len)
    (picked : ∀ i < 32, f (nextX (32*j+i)) = x (32*j+i))
    (fit : ∀ i < 64, x i < 2^32) :
    ∀ i, i < 64 → i/32 = j → bits (f (pairNext (i/2))) (32*(i%2)) 32 = x i := by
  intro i hi' at'
  have pair := List.all_eq_true.mp next_pairs (i/2) (List.mem_range.mpr (by omega))
  have e (k : Nat) (l : 32*j ≤ k) (u : k < 32*j+32) :
      f (nextX k) = x k := by
    rw [←Nat.add_sub_of_le l]
    exact picked _ (by omega)
  have op : (AluOp.pack 32).gives [f (nextX (2*(i/2))),f (nextX (2*(i/2)+1))]
      (f (pairNext (i/2))) :=
    h.atPC (2984+18*(i/2/16)-i/2%16) (by omega) (by omega) pair
  rw [e _ (by omega) (by omega),e _ (by omega) (by omega)] at op
  have eq := component (f:=x) (P:=id) (w:=f (pairNext (i/2))) fit
    (j:=2*(i/2)) (i:=i%2) (by omega) (by omega) op
  rwa [show 2*(i/2)+i%2=i by omega] at eq

end Lachesis.FA4SplitContext.Partial.Read
