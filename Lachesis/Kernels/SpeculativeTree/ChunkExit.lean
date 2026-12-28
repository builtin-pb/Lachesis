import Kernels.SpeculativeTree.ChunkReady
import Kernels.SpeculativeTree.Observed

/-! # The chunk path ends at its exit without reporting failure -/

namespace Lachesis.SpeculativeTree.Chunk
open Front
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
    {H : History S programs n calls} {t : S.Thread} {e : H.E}
    {x : Batch} {r : Record} {i : Nat} {d : Trace}

theorem Trace.clean (h : (i,r) ∈ d.events x t) : r.fails = false := by
  rcases Trace.mem_events.mp h with h|⟨_,rfl⟩|h|⟨_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩|
    ⟨_,_,_,_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · rcases List.mem_append.mp h with h|h
    · split at h
      · cases h
      cases List.mem_singleton.mp h
      rfl
    obtain ⟨_,_,eq⟩ := List.mem_map.mp h
    cases eq
    rfl
  · rfl
  · simp only [vectorEvents] at h
    split at h
    · rcases List.mem_append.mp h with h|h
      · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
        rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl
      split at h
      · cases h
      cases List.mem_singleton.mp h
      rfl
    · cases h
  · unfold Trace.meetRecord
    split <;> rfl
  · rfl
  · exact Bool.eq_false_iff.mpr (by simp [StepOut.fails_iff,fetched,readVec])
  · rfl
  · rfl
  · rfl

theorem Plan.complete (P : Plan H t) (G : Transfers H) (h : H.Ready)
    (present : H.Present t) : P.lane.Aligned := by
  have eq := P.full G h present
  refine ⟨fun _ => eq,?_⟩
  intro e i k y he
  obtain ⟨i',_,tag,hx⟩ := H.own he
  obtain rfl : i = i' := (Prod.mk.inj tag).2
  obtain ⟨_,hi,_⟩ := Option.bind_eq_some_iff.mp hx
  rw [eq]
  exact (List.getElem?_eq_some_iff.mp hi).1

theorem exits (G : Transfers H) (h : H.Ready) (ht : t.1.val%3 = 1)
    (present : H.Present t) : H.Exits t := by
  refine ⟨Permit calls t,?_⟩
  intro P
  obtain ⟨Q,rfl⟩ := plan H ht P
  refine ⟨Q.complete G h present,Q.lane.finishes Q.walk ?_ (fun _ => Trace.clean)⟩
  exact ⟨_,Trace.mem_events.mpr
    (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))))))⟩

theorem length (G : Transfers H) (h : H.Ready) (ht : t.1.val%3 = 1)
    (present : H.Present t) : (H.runs t).length ≤ 2^23 := by
  let Q := view H t ht
  rw [← Q.full G h present]
  exact (Q.lane.upper Q.walk).trans ((Trace.end_bound _ _).trans (by decide))

theorem no_fail (G : Transfers H) (h : H.Ready) (ht : t.1.val%3 = 1)
    (present : H.Present t) {q k} (he : H.X.ev e = .own t q k .fail) : False := by
  let Q := view H t ht
  obtain ⟨i,_,rfl,_⟩ := H.own he
  obtain ⟨_,_,hr,hx⟩ := Q.actions (Q.complete G h present) he
  obtain ⟨_,hs,hy⟩ := Option.bind_eq_some_iff.mp hx
  exact Bool.false_ne_true ((Trace.clean hr).symm.trans (StepOut.fails_iff.mpr
    ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hy⟩))

end Lachesis.SpeculativeTree.Chunk
#print axioms Lachesis.SpeculativeTree.Chunk.no_fail
#print axioms Lachesis.SpeculativeTree.Chunk.exits
#print axioms Lachesis.SpeculativeTree.Chunk.length
