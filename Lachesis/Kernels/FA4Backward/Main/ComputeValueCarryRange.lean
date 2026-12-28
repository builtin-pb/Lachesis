import Kernels.FA4Backward.Main.ComputeValueSource
import Kernels.FA4Backward.Main.ComputeValueRanges
import Kernels.FA4Backward.Main.ComputeValueForeign

/-! # Excluding non-accumulator traffic in each carry interval

The insertion of P and dS falls strictly between series of eight.
The overlap of dQ with S is safe because all sixteen products for
one dQ fall in the gap between two consecutive score series. -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Script Exec Issuer

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {b : Nat → Nat} {log : List Record}
  {i j x d r c k n g z : Nat} {a e w f : H.E} {op : AsyncOp} {l : Place}
  {p : Product t} {slot : Option Nat}

theorem within_turn (x : Matrix D H pos t c r d e z k) (rd : H.X.Reads e)
    (pair : Adjacent D t z i k) :
    (z = 0 → ∃ s, scoreAt s 0 ≤ i ∧ k ≤ scoreAt s 7) ∧
    (z = 256 → ∃ s, gvAt s 0 ≤ i ∧ k ≤ gvAt s 7) ∧
    (z = 64 → ∃ s, dqAt D t s 0 0 ≤ i ∧ k ≤ dqAt D t s 1 7) := by
  obtain ⟨p,_,_,_,kind,rfl,_,acc⟩ := x.source
  obtain ⟨j,step,lt,s,v,q⟩ := earlier kind (acc rd)
  have le : j ≤ i := le_of_not_gt (fun gt => pair.gap j gt lt step)
  refine ⟨fun eq => ?_,fun eq => ?_,fun eq => ?_⟩
  · obtain ⟨m,rfl,up⟩ := s eq
    exact ⟨m,le,up⟩
  · obtain ⟨m,rfl,up⟩ := v eq
    exact ⟨m,le,up⟩
  obtain ⟨m,rfl,up⟩ := q eq
  exact ⟨m,le,up⟩

theorem same_destination {y : Nat} (x : Matrix D H pos t c r d e z k)
    (rd : H.X.Reads e) (pair : Adjacent D t z i k)
    (v : Matrix D H pos t c r d f y n) (lo : i < n) (hi : n ≤ k) : z = y := by
  by_contra ne
  obtain ⟨s,_,q⟩ := within_turn x rd pair
  rcases x.separate v ne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨m,left,right⟩ := s rfl
    cases v.step with
    | @query j a z hj ha hz =>
      unfold scoreAt at left right
      unfold dqAt at lo hi
      by_cases rank : m ≤ j+1 <;> split_ifs at * <;> omega
  obtain ⟨m,left,right⟩ := q rfl
  cases v.step with
  | score =>
    unfold dqAt at left right
    unfold scoreAt at lo hi
    split_ifs at * <;> omega

theorem outside_put {y : Nat} (x : Matrix D H pos t c r d e z k)
    (rd : H.X.Reads e) (pair : Adjacent D t z i k)
    (v : Put D H pos u c r d f j y g)
    (lo : 2*i < 2*lastStat j y+1) (hi : 2*lastStat j y+1 ≤ 2*k) : False := by
  obtain ⟨s,p,_⟩ := within_turn x rd pair
  obtain ⟨start,stop⟩ := put_bounds v
  have half := v.half
  have axis := v.axis
  have left := x.lo
  have right := x.hi
  have targets : z=0 ∧ y=0 ∨ z=256 ∧ y=1 := by
    have kinds : z=0 ∨ z=64 ∨ z=128 ∨ z=256 ∨ z=384 := by cases x.step <;> omega
    split_ifs at right <;> omega
  rcases targets with ⟨eq,rfl⟩|⟨eq,rfl⟩
  · obtain ⟨m,a,b⟩ := s eq
    change 2*i < 2*scoreAt j 7+1 at lo
    change 2*scoreAt j 7+1 ≤ 2*k at hi
    unfold scoreAt at a b lo hi
    split_ifs at * <;> omega
  obtain ⟨m,a,b⟩ := p eq
  change 2*i < 2*gvAt j 7+1 at lo
  change 2*gvAt j 7+1 ≤ 2*k at hi
  unfold gvAt at a b lo hi
  split_ifs at * <;> omega

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.same_destination
#print axioms Lachesis.Backward.Main.Tensor.outside_put
