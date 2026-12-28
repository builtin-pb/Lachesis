import Kernels.FA4SplitContext.CopyAcquire
import Kernels.FA4SplitContext.CopyQuery

/-! # A single acquire on a change of request -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Lachesis.Flow Prepare
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {m n tid b pair h s prev i j lo hi : Nat}
  {tail : List (Entry (Option Nat × Loc))}

def acquireAt {L} (c : FA4SplitContext.Call) (x b prev : Nat) : List (Entry L) :=
  if b = prev then [] else [fenceAt 1177 (.tmapAcquire (c.base .maps + 128*x))]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 24000 in
theorem changed_map (H : History c S p f a) (ht : t.1.val = 1)
    (next : Walk (S.prog.env t) n 1179 m
      (firstQuery c tid t.2.1.val b pair h s prev i j 0 lo hi) tail) :
    Walk (S.prog.env t) (n+6) 1173 m
      (firstQuery c tid t.2.1.val b pair h s prev i j (ind (b ≠ prev)) lo hi)
      (acquireAt c t.2.1.val b prev ++ tail) := by
  have text := Tile.text H ht
  unfold acquireAt
  by_cases same : b = prev
  · rw [if_pos same,ind_zero (not_not.mpr same),List.nil_append]
    iterate 3 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine Go.taken (w:=1) text rfl rfl rfl (by decide) ?_
    refine Go.mono (Go.sel ?_ next) (by omega)
    repeat' first | exact True.intro | refine And.intro rfl ?_
  · rw [if_neg same,show ind (b ≠ prev) = 1 by simp [ind,same]]
    iterate 3 refine Go.alu text rfl rfl rfl rfl rfl rfl ?_
    refine Go.past (w:=0) text rfl rfl rfl rfl ?_
    refine Go.sel ?_ (acquire H ht (r:=firstQuery c tid t.2.1.val b pair h s prev i j 0 lo hi) rfl next)
    repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.changed_map
