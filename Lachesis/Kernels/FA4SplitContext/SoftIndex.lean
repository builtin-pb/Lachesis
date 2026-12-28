import Kernels.FA4SplitContext.SoftSites

/-! # Inverting an arbitrary script index

The quotient uses the lane's own loop width. Lanes elected to signal
the second half have one more instruction record per key block.
-/

namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare
open Dispatch (Location)
open Corr.Fix (Block)

variable {c : FA4SplitContext.Call} {S : Launches} {p f : Launched}
  {t : S.Thread} {B : Block c} {D : Transcript} {x : Entry Location}
  {j i k d : Nat}

theorem trace_part (pos : 0 < size B) (hx : (trace p f t B D)[k]? = some x) :
    x ∈ priorBlock p f t B ∨
    (∃ j < size B, ∃ d, k = atBlock p f t B j+d ∧ (turn f t D j)[d]? = some x) ∨
    (∃ d, k = atBlock p f t B (size B)+d ∧ (report t B D)[d]? = some x) ∨
    (∃ d, k = atBlock p f t B (size B)+3+d ∧
      (pickup t c.batch 0 (0+size B))[d]? = some x) := by
  let w := width f t
  have pw : 0 < w := (by decide : 0<18).trans_le width_le
  let b := (priorBlock p f t B).length
  rcases lt_or_ge k b with first|later
  · left
    rw [trace,List.append_assoc,List.getElem?_append_left first] at hx
    exact List.mem_of_getElem? hx
  right
  have end_ : atBlock p f t B (size B) = b+size B*w := rfl
  rcases lt_or_ge (k-b) (size B*w) with body|after
  · left
    let j := (k-b)/w
    let d := (k-b)%w
    have hj : j < size B := (Nat.div_lt_iff_lt_mul pw).mpr body
    have hd : d < (turn f t D j).length := by rw [turn_size]; exact Nat.mod_lt _ pw
    have eq : k = atBlock p f t B j+d := by
      have h := Nat.div_add_mod (k-b) w
      rw [Nat.mul_comm] at h
      change k = b + (k-b)/w*w + (k-b)%w
      omega
    have h := List.getElem?_eq_getElem hd
    have actual := in_turn (p:=p) hj h
    rw [eq,actual] at hx
    exact ⟨j,hj,d,eq,h.trans hx⟩
  right
  let d := k-atBlock p f t B (size B)
  have eq : k = atBlock p f t B (size B)+d := by dsimp [d]; omega
  rcases lt_or_ge d (report t B D).length with lt|ge
  · have h := List.getElem?_eq_getElem lt
    have actual := in_report (p:=p) (f:=f) pos h
    rw [eq,actual] at hx
    exact .inl ⟨d,eq,h.trans hx⟩
  right
  have small : (priorBlock p f t B ++ blocks f t B D 0 0).length ≤ k := by
    rw [List.length_append,blocks_size pos]
    change b+(size B*w+3) ≤ k
    change 3 ≤ d at ge
    omega
  rw [trace,List.getElem?_append_right small] at hx
  refine ⟨_,?_,hx⟩
  rw [List.length_append,blocks_size pos] at small ⊢
  change b+(size B*w+3) ≤ k at small
  change k = atBlock p f t B (size B)+3+(k-(b+(size B*w+3)))
  omega

theorem earlier_block (lt : i < j) (hd : d < width f t) :
    atBlock p f t B i + d < atBlock p f t B j := by
  have le := Nat.mul_le_mul_right (width f t) (show i+1 ≤ j from lt)
  rw [Nat.succ_mul] at le
  unfold atBlock
  omega

end Lachesis.FA4SplitContext.Soft
