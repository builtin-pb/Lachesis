import Kernels.FA4SplitContext.MatrixByte
import Kernels.FA4SplitContext.FProtectedGraph

/-! # The shared operands of the tensor core carry numbers -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Exec
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x m : Nat} {d w : H.E} {v : Val}
  {offset : Nat → Nat → Nat → Nat}

theorem operand_number (F : Frame H)
    (ev : H.X.ev w=.unit d ⟨operand x m offset,.read .weak (.feed .src) v⟩)
    (lo : ∀ r k y, 3072 ≤ offset r k y) : ∃ N, H.X.rv w=.num N := by
  have rd : H.X.Reads w := by rw [Reads,acc?,ev]; rfl
  obtain ⟨N,_,num⟩ := Numeric.bounded rd (n:=_) (by
    intro e l rf
    obtain ⟨wr,_,hit,read⟩ := H.ok.wf.rf_wf _ _ _ rf
    apply Numeric.source (Numeric.links F) wr hit
    rw [In,fp_unit ev] at read
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp read
    obtain ⟨r,_,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨k,_,hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
        (some 1,.byte "__dynamic_shmem__0" (some (x,none)) (offset r k y)) := inferInstance
    rw [lone.byte]
    have := lo r k y
    exact .shared _ _ (by omega) (.inr (by omega))) rfl
  exact ⟨_,num⟩

end Lachesis.FA4SplitContext.Tile.Matrix
