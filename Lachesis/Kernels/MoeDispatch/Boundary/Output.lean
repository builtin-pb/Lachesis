import Kernels.MoeDispatch.Boundary.Allocation
import Kernels.MoeDispatch.Area.All

/-! # The complete writable footprint

The allocation lookup bounds all accesses. The writer classification
further excludes the four input tensors and the expert inputs.
-/

namespace Lachesis.Dispatch.History
open Front Exec

variable {S : Launches} {C : Calls} (H : History S C)

private theorem extent {g : Launched} {a m off n : Nat} {A : Alloc}
    (region : Region g a m off n) (at_ : g.ℓ.allocs[a]? = some A) : A.size = n := by
  have shape := region.address
  rw [at_,Option.map_some,Option.some.injEq] at shape
  exact (Prod.mk.inj shape).2

include H in
private theorem tensor {κ : Fin S.launches.length} {a : Nat} {A : Alloc}
    (ha : S.launches[κ].ℓ.allocs[8+a]? = some A) :
    ∃ p < 7, (C.tensors (κ.val/48) (κ.val%8) (κ.val/8%6))[a]? = some p := by
  have bound := (List.getElem?_eq_some_iff.mp ha).1
  rw [H.contract.call] at bound
  simp only [Calls.run,Calls.allocations,List.length_map,List.length_zipIdx,
    List.length_append,List.length_range,Nat.add_lt_add_iff_left] at bound
  have small {j r s} : ∀ p ∈ C.tensors j r s, p < 7 := by
    unfold Calls.tensors
    split
    all_goals try split
    all_goals simp
  have at_ := List.getElem?_eq_getElem bound
  exact ⟨_,small _ (List.mem_of_getElem? at_),at_⟩

theorem output_bounds (R : H.Ready) (D : H.Sends) :
    ∀ e l, H.X.Writes e → ¬H.X.IsInit e → H.X.In e l → H.X.space l = .global →
      (∃ q < 8, ∃ b < At.size C.capacity, l = byte q b) ∨
      ∃ j < C.count, ∃ r < 8, ∃ p ∈ [5,6], ∃ b < C.tensorSize j r p, l = byte (localMem j r p) b := by
  intro e l wr ni hit sp
  obtain ⟨m,b,rfl⟩ := H.global_byte ni (.inr wr) hit sp
  obtain ⟨κ,a,A,ha,eq,lt⟩ := H.allocated ni (.inr wr) hit
  by_cases low : a < 8
  · have region := H.buffers_at κ low
    rw [extent region ha] at lt
    exact .inl ⟨a,low,b,lt,by rw [eq,region.memory]⟩
  obtain ⟨x,rfl⟩ : ∃ x, a=8+x := ⟨a-8,by omega⟩
  obtain ⟨p,hp,tp⟩ := H.tensor ha
  have region := H.tensor_at κ tp
  rw [extent region ha] at lt
  rw [eq,region.memory] at hit ⊢
  have used := D.by_area R (Area.private_at _ _ _ hp) wr ni hit
  have writable : p ∈ [5,6] := by cases used <;> simp
  exact .inr ⟨_,H.contract.bound κ,_,by omega,p,writable,b,lt,rfl⟩

end Lachesis.Dispatch.History
#print axioms Lachesis.Dispatch.History.output_bounds
