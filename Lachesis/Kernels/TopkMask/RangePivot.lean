import Kernels.TopkMask.RangeMaskAllowed

/-! # The first read of the mask suffix

The suffix can vary in length by one action, the optional warp
increment. Its second action is either the count initialization
or the block meeting. Thus two decompositions of one turn cannot
give different positions for the pivot load. -/

namespace Lachesis.TopkMask.Lane.Mask
open Front VectorPass

variable {S : Launches} {t : S.Thread} {r m : Nat} {pre pre' xs ys : Actions}

private theorem length (mask : Mask t r m xs) :
    ∃ b ≤ 1, xs.length =
      8 + (if t.2.2.val = 0 then 1 else 0) + countVisits t + 2 * count t + b := by
  obtain ⟨y,p,u,q,steps,extra,w,o,hlen,_,ex,rfl⟩ := mask
  refine ⟨extra.length,?_,?_⟩
  · rcases ex with rfl|⟨_,_,_,_,_,rfl⟩ <;> simp
  · rw [List.length_append,(outputs t r _ (m+7) o).size]
    by_cases h : t.2.2.val = 0 <;> simp [opening,Bar.item,loads,h] <;> omega

private theorem second (mask : Mask t r m xs) (z : Record) :
    xs[1]? ≠ some (585,z) := by
  obtain ⟨y,p,u,q,steps,extra,w,o,_,_,_,rfl⟩ := mask
  unfold opening
  split <;> intro bad <;> cases bad

private theorem before (mask : Mask t r m xs) (mask' : Mask t r m ys)
    (eq : pre ++ xs = pre' ++ ys) {z : Record} (hit : xs[0]? = some (585,z)) :
    pre.length ≤ pre'.length := by
  obtain ⟨_,_,hx⟩ := length mask
  obtain ⟨_,_,hy⟩ := length mask'
  have len := congrArg List.length eq
  rw [List.length_append,List.length_append] at len
  by_contra bad
  apply second mask' z
  have head : (pre ++ xs)[pre.length]? = some (585,z) := by
    rw [List.getElem?_append_right (by omega),Nat.sub_self,hit]
  rw [eq,List.getElem?_append_right (by omega),show pre.length - pre'.length = 1 by omega] at head
  exact head

theorem pivot_reply (mask : Mask t r m xs) (mask' : Mask t r m ys)
    (eq : pre ++ xs = pre' ++ ys) {y y' : Told}
    (hit : xs[0]? = some (585,Action.reads [sharedWord t 2048] y))
    (hit' : ys[0]? = some (585,Action.reads [sharedWord t 2048] y')) :
    y.own 0 = y'.own 0 := by
  have len := le_antisymm (before mask mask' eq hit) (before mask' mask eq.symm hit')
  have atHead := congrArg (fun l : Actions => l[pre.length]?) eq
  change (pre ++ xs)[pre.length]? = (pre' ++ ys)[pre.length]? at atHead
  rw [List.getElem?_append_right le_rfl,Nat.sub_self,hit,len,
    List.getElem?_append_right le_rfl,Nat.sub_self,hit'] at atHead
  have e := (Prod.mk.inj (Option.some.inj atHead)).2
  simpa [Action.reads] using e

end Lachesis.TopkMask.Lane.Mask
#print axioms Lachesis.TopkMask.Lane.Mask.pivot_reply
