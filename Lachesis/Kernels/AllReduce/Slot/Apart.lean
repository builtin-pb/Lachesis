import Kernels.AllReduce.Slot.Norm

/-! # The tensor and control accesses cannot name a buffer -/

namespace Lachesis.AllReduce
open Front
variable {κ a o k n : Nat} {ls : List (List Location)} {u : Told}

theorem offSlots.heapBytes (ha : 8 ≤ a) (hi : a < 14) :
    offSlots κ (heapBytes κ a o k) := by
  intro u i b h
  obtain ⟨j,_,eq⟩ := List.mem_map.mp h
  cases eq
  exact ⟨rfl,ha,hi⟩

theorem offSlots.heapVec (ha : 8 ≤ a) (hi : a < 14) :
    ∀ l ∈ heapVec κ a o k n, offSlots κ l := by
  intro l h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact offSlots.heapBytes ha hi

theorem apartSlots.empty : apartSlots κ ⟨[],[]⟩ := by simp [apartSlots]
theorem apartSlots.fail : apartSlots κ (.fail ⟨[],[]⟩) := by simp [apartSlots,StepOut.fail]

theorem apartSlots.param {S : Launches} {p : Fin S.launches.length} {v : Val} :
    apartSlots κ (argumentRead (S := S) p o n v) := by
  simp [apartSlots,argumentRead,offSlots,paramBytes]

theorem apartSlots.write {sm : Strength Wr} {xs : List Nat}
    (h : ∀ l ∈ ls, offSlots κ l) : apartSlots κ (writeVec ls sm k xs) := by
  refine ⟨?_,by simp [writeVec]⟩
  intro stage hs a ha
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨l,x⟩,hl,eq⟩ := List.mem_map.mp ha
  cases eq
  exact h l (List.of_mem_zip hl).1

theorem apartSlots.read {sm : Strength Rd}
    (h : ∀ l ∈ ls, offSlots κ l) : apartSlots κ (readVec ls sm u) := by
  refine ⟨?_,by simp [readVec]⟩
  intro stage hs a ha
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨l,x⟩,hl,eq⟩ := List.mem_map.mp ha
  cases eq
  exact h l (List.fst_mem_of_mem_zipIdx hl)

end Lachesis.AllReduce
