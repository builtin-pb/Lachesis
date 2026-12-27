import Kernels.SparseAttention.BankPacket
import Kernels.SparseAttention.RequiredVisit
import Kernels.MegaMoe.Ring2.Last
import Kernels.MegaMoe.Ring2.Window

/-! # The credit list can change from one phase to the next

A skip replaces sixteen transfers on each half by one completion.
Only the seat numbers used by Ring2 are compacted. The instruction
retains its original seat, so e.g. the next issuer still starts at 17. -/

namespace Lachesis.SparseAttention.Bank
open Front Exec.Ring2

variable {o n s u v p : Nat} {f : Nat → Bool} {k : KLaunch}
    {runs : Thread k → List Rec} {c : Fin k.nctas}

def gather (o : Nat) := 229488 ≤ o ∧ o < 229536

instance (o : Nat) : Decidable (gather o) := by unfold gather; infer_instance

def count (o : Nat) : Nat :=
  if o = 229400 ∨ o = 229408 then 1 else baseSeats o

def strip (f : Nat → Bool) (u : Nat) : List (Nat × Nat) :=
  (List.range (if f u then 1 else 16)).map fun v =>
    (1+16*u+v, if f u then 8192 else 512)

def credits (f : Nat → Bool) (o : Nat) : List (Nat × Nat) :=
  if gather o then (List.range 4).flatMap (strip f)
  else (List.range (baseSeats o - count o)).map fun j => (1+j,payment o)

def mode (f : Nat → Bool) (o : Nat) : Mode :=
  .ring (List.replicate (count o) (pledge o)) ((credits f o).map Prod.snd)

theorem count_pos (o : Nat) : 0 < count o := by
  unfold count baseSeats
  split_ifs <;> decide

theorem count_gather (h : gather o) : count o = 1 ∧ baseSeats o = 1 := by
  unfold gather at h
  unfold count baseSeats
  split_ifs <;> omega

theorem strip_sum : ((strip f u).map Prod.snd).sum = 8192 := by
  simp only [strip,List.map_map,Function.comp_def,List.map_const',List.sum_replicate_nat,List.length_range]
  cases f u <;> rfl

theorem strip_pos {x : Nat × Nat} (h : x ∈ strip f u) :
    1+16*u ≤ x.1 ∧ x.1 < 1+16*(u+1) ∧ 0 < x.2 := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp hj
  dsimp
  split_ifs at * <;> omega

theorem credit_sum (cell : Cell o) : ((credits f o).map Prod.snd).sum = pledge o := by
  unfold credits
  split
  · rename_i h
    unfold gather at h
    rw [show List.range 4 = [0,1,2,3] by rfl,pledge,ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_left h]
    simp only [List.flatMap_cons,List.flatMap_nil,List.map_append,List.sum_append,
      strip_sum,List.map_nil,List.sum_nil]
    rfl
  · rename_i h
    unfold gather at h
    by_cases a : o = 229400
    · subst o; decide +kernel
    by_cases b : o = 229408
    · subst o; decide +kernel
    rw [count,ite_eq_right (not_or.mpr ⟨a,b⟩),Nat.sub_self,pledge,ite_eq_right a,
      ite_eq_right b,ite_eq_right h,ite_eq_right (by unfold Cell at cell; omega)]
    rfl

theorem credit_pos {x : Nat × Nat} (h : x ∈ credits f o) : count o ≤ x.1 ∧ 0 < x.2 := by
  unfold credits at h
  split at h
  · rename_i hg
    obtain ⟨_,_,hj⟩ := List.mem_flatMap.mp h
    obtain ⟨l,_,p⟩ := strip_pos hj
    rw [(count_gather hg).1]
    exact ⟨by omega,p⟩
  · obtain ⟨_,hi,rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hi
    unfold count at *
    dsimp
    unfold payment
    split_ifs at * <;> omega

theorem valid (cell : Cell o) : (mode f o).Valid := by
  simp only [mode,Mode.Valid,List.length_replicate,credit_sum cell]
  refine ⟨count_pos _,?_,?_,?_⟩
  · intro p hp
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp hp
    exact (credit_pos h).2
  · unfold pledge; split_ifs <;> decide
  · rw [List.sum_replicate_nat]
    unfold Cell at cell
    unfold pledge count baseSeats
    split_ifs <;> omega

theorem empty (f : Nat → Bool) (o n : Nat) :
    (mode f o).state n ∅ = .mbar ⟨count o,n,count o,0⟩ := by
  simp [mode,Mode.state,Mode.came,Mode.debt,Mode.told,Mode.brought]

end Lachesis.SparseAttention.Bank
