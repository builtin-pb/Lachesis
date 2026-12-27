import Kernels.AllReduce.CountControl
import Kernels.AllReduce.Poll.Result

/-! # Records reaching only other allocations

On the first pass a polling loop is harmless even with arbitrary addresses. On the second pass use the actual allocation of each poll. -/

namespace Lachesis.AllReduce
open Front
variable {κ a o k n : Nat} {all : Bool} {ls : List (List Location)} {u : Told}

theorem offWords.heapBytes (ne : a ≠ 8) (hi : a < 22) :
    offWords κ (heapBytes κ a o k) := by
  intro u i b h
  obtain ⟨j,_,eq⟩ := List.mem_map.mp h
  cases eq
  exact ⟨rfl,ne,hi⟩

theorem offWords.heapVec (ne : a ≠ 8) (hi : a < 22) :
    ∀ l ∈ heapVec κ a o k n, offWords κ l := by
  intro l h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact offWords.heapBytes ne hi

theorem apartWords.empty : apartWords κ all ⟨[],[]⟩ := by simp [apartWords]
theorem apartWords.fail : apartWords κ all (.fail ⟨[],[]⟩) := by simp [apartWords,StepOut.fail]

theorem apartWords.param {S : Launches} {p : Fin S.launches.length} {v : Val} :
    apartWords κ all (argumentRead (S := S) p o n v) := by
  simp [apartWords,argumentRead,offWords,paramBytes]

theorem apartWords.write {sm : Strength Wr} {xs : List Nat}
    (h : ∀ l ∈ ls, offWords κ l) : apartWords κ all (writeVec ls sm k xs) := by
  refine ⟨?_,by simp [writeVec]⟩
  intro stage hs a ha _
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨l,x⟩,hl,eq⟩ := List.mem_map.mp ha
  cases eq
  exact h l (List.of_mem_zip hl).1

theorem apartWords.read {sm : Strength Rd}
    (h : ∀ l ∈ ls, offWords κ l) : apartWords κ all (readVec ls sm u) := by
  refine ⟨?_,by simp [readVec]⟩
  intro stage hs a ha _
  obtain rfl := List.mem_singleton.mp hs
  obtain ⟨⟨l,x⟩,hl,eq⟩ := List.mem_map.mp ha
  cases eq
  exact h l (List.fst_mem_of_mem_zipIdx hl)

theorem apartWords.poll {l : List Location} (h : offWords κ l) :
    apartWords κ all (Poll.spinRead l u) := by
  simp [apartWords,Poll.spinRead,h]

theorem apartWords.quiet {r : Record} (h : Poll.Quiet r) : apartWords κ false r := by
  refine ⟨?_,by simp [h.1]⟩
  intro stage hs a ha hw
  rcases h.2 _ hs _ ha with eq | ⟨l,use,v,eq⟩
  · cases eq
  · cases eq
    simp [Op.writes] at hw

theorem apartWords.action {r : Record} {mem : Poll.Bytes}
    (h : Poll.Action n mem r) (off : ∀ i < n, ∀ j < 4, offWords κ (mem i j)) :
    apartWords κ all r := by
  rcases h with ⟨i,hi,u,rfl⟩|⟨i,hi,j,hj,u,rfl⟩
  · apply apartWords.read
    intro l hl
    simp [Poll.vec] at hl
    rcases hl with rfl|rfl|rfl|rfl <;> apply off i hi <;> decide
  · exact apartWords.poll (off i hi j hj)

end Lachesis.AllReduce
