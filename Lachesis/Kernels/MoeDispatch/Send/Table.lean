import Kernels.MoeDispatch.Send.Fields

/-! # The fields populated by the dispatch host -/

namespace Lachesis.Dispatch.Send
open Front

variable {S : Launches} {C : Calls} (H : History S C) (κ : Fin S.launches.length)
private theorem second (x y : Nat) (xs : List Nat) : (x::y::xs).getD 1 0 = y := rfl
include H

private theorem param_one (hk : κ.val/8%6 = 1) :
    S.launches[κ].ℓ.arg 1 = C.dispatchArgs (κ.val/48) (κ.val%8) := by
  let j := κ.val/48
  let r := κ.val%8
  have eq : S.launches[κ].ℓ.args =
      [C.tensor j r 2,C.dispatchArgs j r,4,C.slots j,C.rows j r,r,8,256,0] := by
    rw [H.contract.call,hk]
    rfl
  rw [KLaunch.arg,eq,second]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 700000 in
private theorem populated (hk : κ.val/8%6 = 1) :
    ∃ f, C.dispatchArgs (κ.val/48) (κ.val%8) = Calls.pack f ∧
      Fields C (κ.val/48) (κ.val%8) f := by
  let j := κ.val/48
  let r := κ.val%8
  have hr : r < 8 := Nat.mod_lt _ (by decide)
  have hw (q : Nat) (hq : q < 8) :
      C.buffer r q + At.size C.capacity < 2^64 := (H.buffers_at κ hq).bound
  have hi := At.ranks_size C.capacity
  have hm := At.control_le C.capacity
  have step := (H.contract.valid.step j (H.contract.bound κ)).2.1
  rw [Calls.dispatchArgs]
  refine ⟨_,rfl,?_,?_,?_,?_,?_,?_⟩
  · exact offsets_distinct
  · have hl := hw r hr
    intro a ha
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_flatMap,
      List.mem_range,List.mem_map] at ha
    rcases ha with ((h | ⟨p,hp,h⟩) | ⟨q,hq,h⟩)
    · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · change C.buffer r r < 2^64; omega
      · change C.buffer r r + 8 < 2^64; omega
      · change C.buffer r r + 4 < 2^64; omega
      · change C.buffer r r + 256 < 2^64; omega
      · change C.buffer r r + At.indices C.capacity < 2^64; omega
      · decide
      · decide
    · rcases h with rfl|rfl
      · have h := (input H κ hk hp).bound
        change C.tensor j r p + _ < 2^64 at h
        dsimp only [widthAt]
        rw [ite_eq_right (by omega),ite_eq_right (by omega)]
        change C.tensor j r p < 2^64
        omega
      · dsimp only [widthAt]
        rw [ite_eq_right (by omega),ite_eq_left (by omega)]
        rcases width_cases hp with h|h|h <;> rw [h] <;> decide
    · have hl := hw q hq
      rcases h with (rfl|rfl|rfl) | ⟨p,hp,rfl⟩
      · dsimp only [widthAt]
        rw [ite_eq_right (by omega),ite_eq_right (by omega)]
        change C.buffer r q + 128 < 2^64
        omega
      · dsimp only [widthAt]
        rw [ite_eq_right (by omega),ite_eq_right (by omega)]
        change C.buffer r q < 2^64
        omega
      · dsimp only [widthAt]
        rw [ite_eq_right (by omega),ite_eq_right (by omega)]
        change C.buffer r q + 40 < 2^64
        omega
      · dsimp only [widthAt]
        rw [ite_eq_right (by omega),ite_eq_right (by omega)]
        have := At.array_size step hp
        change C.buffer r q + At.array C.capacity (C.slots j) p < 2^64
        omega
  · exact offsets_separated
  · refine ⟨?_,?_,?_,?_,?_⟩ <;> apply List.mem_append_left <;>
      apply List.mem_append_left <;> simp
  · intro p hp
    constructor <;> apply List.mem_append_left <;> apply List.mem_append_right <;>
      exact List.mem_flatMap.mpr ⟨p,List.mem_range.mpr hp,by simp⟩
  · intro q hq
    refine ⟨?_,?_,fun p hp => ?_⟩ <;> apply List.mem_append_right <;>
      apply List.mem_flatMap.mpr <;> refine ⟨q,List.mem_range.mpr hq,?_⟩
    · simp
    · simp
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨p,List.mem_range.mpr hp,rfl⟩)

theorem table (hk : κ.val/8%6 = 1) :
    Table C (κ.val/48) (κ.val%8) (S.launches[κ].ℓ.arg 1) := by
  obtain ⟨f,eq,p⟩ := populated H κ hk
  rw [param_one H κ hk,eq]
  exact extracted p

end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.table
