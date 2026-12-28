import Kernels.FA4SplitContext.MapGroup

/-! # A single rewrite on a change of request, no barrier on reuse -/

namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare
variable {L : Type} {e : Env Nat L} {n m : Nat} {tail : List (Entry L)}
  {c : FA4SplitContext.Call} {p f a : Launched} {tid x b pair h s prev i j : Nat}
  {winner : Fin 32} {ls : List L}

def changed (e : Env Reg L) (winner : Fin 32) (ls : List L) (c : FA4SplitContext.Call)
    (k : KLaunch) (b prev : Nat) :=
  if b = prev then [] else group e winner ls c k b

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 32768 in
theorem change (text : OfText e forward.line 5309 0) (H : Host c p f a)
    (pick : e.elected full = some winner) (hb : b < c.batch) (hp : prev < 2^32)
    (mem : e.bytes (.sp .global) 128 128 (c.base .maps + 128*x) = some ls)
    (len : ls.length = 128) (maps : e.mapOf = f.ℓ.mapOf) (room : c.base .maps + 128*x < 2^64)
    (next : Walk e n 1014 (if b = prev then m else m+4)
      (lengths c tid x b pair h s prev i j (ind (b ≠ prev))) tail) :
    Walk e (n+27) 987 m (lengths c tid x b pair h s prev i j)
      (changed e winner ls c f.ℓ b prev ++ tail) := by
  have small : b < 2^32 := by have := H.batch_le; omega
  refine Go.alu (pc:=987) (w:=ind (b = prev)) text rfl rfl rfl rfl rfl
    (by rw [a_eq,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt hp]) ?_
  unfold changed
  by_cases same : b = prev
  · rw [if_pos same] at next ⊢
    rw [ind_zero (not_not.mpr same)] at next
    refine Go.alu (pc:=988) (w:=0) text rfl rfl rfl rfl rfl
      (by rw [a_sel,if_neg (ind_ne.mpr same)]) ?_
    refine Go.taken (pc:=989) (w:=ind (b = prev)) text rfl rfl rfl (ind_ne.mpr same) ?_
    refine Go.mono (Go.sel ?_ next) (by omega)
    repeat' first | exact True.intro | refine And.intro rfl ?_
  · rw [if_neg same] at next ⊢
    have ne : ind (b ≠ prev) = 1 := by simp [ind,same]
    rw [ne] at next
    refine Go.alu (pc:=988) (w:=1) text rfl rfl rfl rfl rfl
      (by rw [a_sel,if_pos (ind_zero same)]) ?_
    refine Go.past (pc:=989) (w:=ind (b = prev)) text rfl rfl rfl (ind_zero same) ?_
    refine Go.sel ?_ (group_walk text H pick hb mem len maps room next)
    repeat' first | exact True.intro | refine And.intro rfl ?_

end Lachesis.FA4SplitContext.Tile.Loader
