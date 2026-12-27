import Kernels.AllReduce.Slot.Apart
import Kernels.AllReduce.CountSource

/-! # Looking up an access to a slot in a path -/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} (H : History S C) {κ : Fin S.launches.length}
    {r b a : Nat} {ls : List Location}

include H in
private theorem not_buffer (hr : r < 8) (ha : 8 ≤ a) (lt : a < 14) :
    S.launches[κ].memory a ≠ r := by
  have h := H.contract.call κ
  have g := H.admits κ
  by_cases eq : a = 8
  · rw [eq,(h.words_at g).memory]; omega
  obtain ⟨x,eq⟩ : ∃ x : Arr, 9+x.nth = a := by
    obtain rfl|rfl|rfl|rfl|rfl : a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 := by omega
    · exact ⟨.shard,rfl⟩
    · exact ⟨.residual,rfl⟩
    · exact ⟨.gamma,rfl⟩
    · exact ⟨.output,rfl⟩
    · exact ⟨.prenormed,rfl⟩
  have hj := (List.getElem?_eq_some_iff.mp (H.contract.row_at κ)).1
  have bound := ((H.contract.tensors (κ.val/16) hj (κ.val%8) (by omega)).1 x).1
  rw [← eq,(h.tensor_at g x).memory]
  omega

include H in
theorem off_slots (hr : r < 8) (off : offSlots κ.val ls) :
    (none,Loc.heap r b) ∉ ls.map (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).byte := by
  intro h
  obtain ⟨⟨o,l⟩,hl,eq⟩ := List.mem_map.mp h
  by_cases other : ∀ a b, l ≠ Loc.heap a b
  · rw [Launches.byte_own other] at eq
    exact other _ _ (Prod.mk.inj eq).2
  push Not at other
  obtain ⟨a,z,rfl⟩ := other
  obtain ⟨rfl,ha,lt⟩ := off _ _ _ hl
  rw [Launches.byte_heap (List.getElem?_eq_getElem κ.isLt)] at eq
  exact H.not_buffer hr ha lt (Loc.heap.inj (Prod.mk.inj eq).2).1

namespace Source
variable {H : History S C} {x : H.E} {t : S.Thread} {i : Nat} {rc : Record}

theorem exclude (src : H.Source x t i rc) (off : apartSlots t.1.val rc)
    (hr : r < 8) (hl : H.X.In x (none,.heap r b)) : False := by
  unfold In at hl
  rcases src with ⟨_,_,_,hk,hx,ev⟩ | ⟨_,_,_,_,_,hu,ha,ev,_,fp,-⟩
  · rw [fp_own ev] at hl
    exact H.off_slots (κ := t.1) hr (off.1 _ (List.mem_of_getElem? hk) _ hx) hl
  · rw [fp_unit ev,fp] at hl
    exact H.off_slots (κ := t.1) hr (off.2 _ (List.mem_of_getElem? hu) _ ha) hl

theorem own_component (src : H.Source x t i rc) (hu : rc.unit = []) :
    ∃ k d : Nat, ∃ a, (rc.own[k]?).bind (·[d]?) = some (Ev.acc a) ∧
      H.X.ev x = .own t (t,i) k (.acc a) := by
  rcases src with ⟨k,stage,a,hk,ha,ev⟩ | ⟨_,_,_,_,_,hit,_⟩
  · obtain ⟨d,hd⟩ := List.mem_iff_getElem?.mp ha
    exact ⟨k,d,a,by rw [hk]; exact hd,ev⟩
  · simp [hu] at hit

end Source
end Lachesis.AllReduce.History
