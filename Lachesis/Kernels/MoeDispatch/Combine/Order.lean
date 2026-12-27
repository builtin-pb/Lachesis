import Kernels.MoeDispatch.Combine.Routes
import Kernels.MoeDispatch.Ballot

/-! # The population count ranks the live lanes

A lane publishes to the number of live bits strictly below it. The
number published by lane zero and the pointer indices are therefore
the length and the positions of one list, including the empty list. -/

namespace Lachesis.Dispatch.Combine
open Front

def Votes (a : Routes) (v : Told) : Prop :=
  ∀ i : Fin 32, (v.ins i).any (·.arg != 0) = a.active i.val

variable {a : Routes} {v : Told} {u k : Nat}

def indexOf (a : Routes) (u : Nat) := ((List.range u).filter a.active).length

theorem Votes.restrict (h : Votes a v) (hu : u ≤ 32) :
    (List.range u).filter (mask v).testBit = (List.range u).filter a.active := by
  apply List.filter_congr
  intro j hj
  let i : Fin 32 := ⟨j,(List.mem_range.mp hj).trans_le hu⟩
  exact ((ballot_bits v.ins).2 i).trans (h i)

theorem Votes.number (h : Votes a v) : Combine.number v = a.compact.count := by
  change ((List.range 32).filter (mask v).testBit).length = a.order.length
  rw [h.restrict le_rfl]
  have tail : ((List.range 24).map (8+·)).filter a.active = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hj
    simp [Routes.active]
  change ((List.range (8+24)).filter a.active).length = _
  rw [List.range_add,List.filter_append,tail,List.append_nil]
  rfl

theorem Votes.place (h : Votes a v) (live : a.active u) :
    Combine.place v u = indexOf a u := by
  have hu : u ≤ 32 := by have := Routes.live_lane live; omega
  rw [place_eq _ hu,h.restrict hu]
  rfl

theorem at_index (live : a.active u) : a.order[indexOf a u]? = some u := by
  have hu := Routes.live_lane live
  unfold Routes.order
  rw [show 8 = u+1+(8-(u+1)) by omega,List.range_add,List.range_succ,List.filter_append,
    List.filter_append,List.filter_cons_of_pos live]
  simp [indexOf]

theorem picked (hk : k < a.compact.count) :
    a.active (a.order.getD k 0) ∧ indexOf a (a.order.getD k 0) = k := by
  change k < a.order.length at hk
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]
  have active : a.active a.order[k] := (List.mem_filter.mp (List.getElem_mem _)).2
  have nd : a.order.Nodup := List.nodup_range.filter _
  have hi := List.getElem?_eq_some_iff.mp (at_index active)
  exact ⟨active,(List.Nodup.getElem_inj_iff nd).mp hi.2⟩

theorem placement (live : a.active u) (C : Calls) (j r : Nat) :
    indexOf a u < a.compact.count ∧
      a.ptr C j r u = pointer C j r a.compact (indexOf a u) := by
  have h := at_index live
  refine ⟨(List.getElem?_eq_some_iff.mp h).1,?_⟩
  simp [pointer,row,Routes.compact,Routes.ptr,List.getD_eq_getElem?_getD,h]

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.placement
