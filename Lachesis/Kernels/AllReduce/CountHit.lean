import Kernels.AllReduce.CountSource
import Kernels.AllReduce.CountMarks

/-! # The component of a control vector containing a particular byte -/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread} {x : H.E}
    {i p o n r b : Nat}

private theorem words_index {κ : Fin S.launches.length}
    (fp : H.X.fp x = globalBytes (8+κ.val%8) (4*i) 4)
    (hl : H.X.In x (none,.heap (8+r) b)) : κ.val % 8 = r ∧ i = b / 4 := by
  rw [In,fp,globalBytes.mem] at hl
  obtain ⟨j,hj,eq⟩ := hl
  obtain ⟨e,f⟩ := Loc.heap.inj (Prod.mk.inj eq).2
  omega

theorem index_own {k op}
    (ev : H.X.ev x = .own t (t,p) k (.acc ⟨heapBytes t.1.val 8 (4*i) 4,op⟩))
    (hl : H.X.In x (none,.heap (8+r) b)) : t.1.val % 8 = r ∧ i = b / 4 :=
  words_index (κ := t.1) (H.heap_own ev ((H.contract.call t.1).words_at (H.admits t.1)).memory) hl

theorem index_unit {κ : Fin S.launches.length} {y op}
    (ev : H.X.ev x = .unit y ⟨heapBytes κ.val 8 (4*i) 4,op⟩)
    (hl : H.X.In x (none,.heap (8+r) b)) : κ.val % 8 = r ∧ i = b / 4 :=
  words_index (κ := κ) (H.heap_unit ev ((H.contract.call κ).words_at (H.admits κ)).memory) hl

namespace Source

theorem load {u : Told} (src : H.Source x t p (readVec (heapVec t.1.val 8 (4*o) 4 n) .weak u)) :
    ∃ i < n, H.X.ev x = .own t (t,p) 0 (.acc ⟨heapBytes t.1.val 8 (4*(o+i)) 4,
      .read .weak .ret (u.own i)⟩) := by
  rcases src with ⟨k,stage,a,hk,ha,hx⟩ | ⟨_,_,_,_,_,hu,_⟩
  · cases k <;> simp [readVec] at hk
    subst stage
    obtain ⟨⟨l,i⟩,hl,eq⟩ := List.mem_map.mp ha
    cases eq
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hl
    rw [List.getElem_zipIdx] at eq
    simp only [heapVec, List.length_zipIdx,List.length_map,List.length_range] at hj
    simp only [heapVec, List.getElem_map,List.getElem_range,Nat.zero_add,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    refine ⟨_,hj,?_⟩
    rwa [Nat.mul_add,Nat.mul_comm 4 j]
  · simp [readVec] at hu

theorem store {xs : List Nat}
    (src : H.Source x t p (writeVec (heapVec t.1.val 8 (4*o) 4 n) .weak 4 xs)) :
    ∃ i < n, H.X.ev x = .own t (t,p) 0 (.acc ⟨heapBytes t.1.val 8 (4*(o+i)) 4,
      .write .weak (xs.getD i 0 % 2^32)⟩) := by
  rcases src with ⟨k,stage,a,hk,ha,hx⟩ | ⟨_,_,_,_,_,hu,_⟩
  · cases k <;> simp [writeVec] at hk
    subst stage
    obtain ⟨⟨l,v⟩,hl,eq⟩ := List.mem_map.mp ha
    cases eq
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hl
    rw [List.getElem_zip] at eq
    simp only [heapVec,List.length_zip,List.length_map,List.length_range] at hj
    simp only [heapVec,List.getElem_map,List.getElem_range,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    refine ⟨j,by omega,?_⟩
    rw [Nat.mul_add,Nat.mul_comm 4 j, List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega)]
    exact hx
  · simp [writeVec] at hu

theorem add {v : Val} (src : H.Source x t p (countAdd t.1.val v)) :
    ∃ y, H.X.ev y = .own t (t,p) 0 (.issue .elem) ∧
      H.X.ev x = .unit y ⟨heapBytes t.1.val 8 32 4,
        .rmw (.strong (.relaxed,.release) .gpu) (.atom (.alu (.add 32)) [1] 4) none v⟩ := by
  rcases src with ⟨k,stage,a,hk,ha,hx⟩ | ⟨us,a,y,⟨ls,op⟩,u,hu,ha,hx,hy,fp,f,remap⟩
  · cases k <;> simp [countAdd] at hk
    subst stage
    simp at ha
  · cases u <;> simp [countAdd] at hu
    subst us
    obtain rfl := List.mem_singleton.mp ha
    refine ⟨y,hy _ rfl,?_⟩
    change ls = _ at fp
    subst ls
    cases op <;> simp [Op.mapR] at remap
    obtain ⟨rfl,rfl,rfl,rfl⟩ := remap
    exact hx

theorem spin {u : Told} (src : H.Source x t p (Norm.countRead t.1.val n u)) :
    ∃ k use v, H.X.ev x = .own t (t,p) k (.acc ⟨heapBytes t.1.val 8 32 4,
      .read (.strong .relaxed .sys) use v⟩) := by
  rcases src with ⟨k,stage,a,hk,ha,hx⟩ | ⟨_,_,_,_,_,hu,_⟩
  · rcases k with _|_|k <;> simp [Norm.countRead] at hk
    all_goals
      subst stage
      obtain rfl := Ev.acc.inj (List.mem_singleton.mp ha)
      exact ⟨_,_,_,hx⟩
  · simp [Norm.countRead] at hu

end Source
end Lachesis.AllReduce.History
