import Kernels.TopkMask.RadixRecords

/-! # Positions in a digit and in the staged-key pass

Each block ends with one barrier, including the empty interval before
K578. An entry in interval 1 has a load followed by at most one add.
Both position maps count all earlier actions, including optional ones. -/

namespace Lachesis.TopkMask.Radix
open Front

variable {S : Launches} {t : S.Thread} {i phase d m b j k pc : Nat} {z : Record}

namespace PassData
variable (x : PassData)

theorem segment_get (hb : b < 25) (hj : j < (x.segment t i phase d b).length) :
    (x.actions t i phase d m)[blockStart (x.block t i phase d m) b + j]? =
      (x.segment t i phase d b)[j]? := by
  have hl : j < (x.block t i phase d m b).length := by
    rw [block,List.length_append]
    omega
  rw [actions,block_get _ hb hl,block,List.getElem?_append_left hj]

theorem position (h : (x.actions t i phase d m)[k]? = some (pc,z)) :
    ∃ b < 25, ∃ j, k = blockStart (x.block t i phase d m) b + j ∧
      ((j < (x.segment t i phase d b).length ∧ (x.segment t i phase d b)[j]? = some (pc,z)) ∨
        (j = (x.segment t i phase d b).length ∧ (pc,z) ∈ Bar.item t (barPC b) (m+b) (x.bar b))) := by
  obtain ⟨b,hb,j,hk,hj⟩ := block_position (x.block t i phase d m) (n := 25) h
  refine ⟨b,hb,j,hk,?_⟩
  rw [block] at hj
  rcases Nat.lt_or_ge j (x.segment t i phase d b).length with lt|ge
  · exact .inl ⟨lt, (List.getElem?_append_left lt).symm.trans hj⟩
  · rw [List.getElem?_append_right ge] at hj
    have bound := (List.getElem?_eq_some_iff.mp hj).1
    rw [Bar.item,List.length_singleton] at bound
    exact .inr ⟨by omega, List.mem_of_getElem? hj⟩

end PassData

namespace Local
variable {p : Nat} {keys : Nat → Data}

def readAt (t : S.Thread) (d p : Nat) (keys : Nat → Data) (j : Nat) :=
  blockStart (fun b => entry t d p b (keys b)) j

theorem read_get (d p : Nat) (keys : Nat → Data) (hj : j < Lane.countVisits t) :
    (entries t d p keys)[readAt t d p keys j]? =
      some (VectorPass.tag 396 412 421 (Lane.countVisits t) j,
        Action.reads [Lane.keyWord t j] (keys j).read.1) := by
  have hl : 0 < (entry t d p j (keys j)).length := by simp [entry]
  exact (block_get (fun b => entry t d p b (keys b)) hj hl).trans rfl

theorem increment_get (hj : j < Lane.countVisits t) (hit : test d p (loaded (keys j).read 0) = 0) :
    (entries t d p keys)[readAt t d p keys j + 1]? =
      some (VectorPass.tag 405 420 429 (Lane.countVisits t) j,
        Action.add (Lane.sharedWord t (4 * digit d (loaded (keys j).read 0))) 1 (keys j).old true) := by
  have hl : 1 < (entry t d p j (keys j)).length := by simp [entry,hit]
  refine (block_get (fun b => entry t d p b (keys b)) hj hl).trans ?_
  simp [entry,hit]

theorem position (h : (entries t d p keys)[k]? = some (pc,z)) :
    ∃ j < Lane.countVisits t,
      (k = readAt t d p keys j ∧ pc = VectorPass.tag 396 412 421 (Lane.countVisits t) j ∧
        z = Action.reads [Lane.keyWord t j] (keys j).read.1) ∨
      (k = readAt t d p keys j + 1 ∧ pc = VectorPass.tag 405 420 429 (Lane.countVisits t) j ∧
        test d p (loaded (keys j).read 0) = 0 ∧
        z = Action.add (Lane.sharedWord t (4 * digit d (loaded (keys j).read 0))) 1 (keys j).old true) := by
  obtain ⟨j,hj,u,hk,hu⟩ := block_position (fun b => entry t d p b (keys b)) (n := Lane.countVisits t) h
  refine ⟨j,hj,?_⟩
  cases u with
  | zero =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hu.symm)
    exact .inl ⟨hk,rfl,rfl⟩
  | succ u =>
    dsimp only [entry] at hu
    split at hu
    · rename_i hit
      cases u with
      | zero =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hu.symm)
        exact .inr ⟨hk,rfl,hit,rfl⟩
      | succ u => simp at hu
    · simp at hu

end Local
end Lachesis.TopkMask.Radix
#print axioms Lachesis.TopkMask.Radix.PassData.position
#print axioms Lachesis.TopkMask.Radix.Local.position
