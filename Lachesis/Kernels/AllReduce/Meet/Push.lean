import Kernels.AllReduce.Meet.Local
import Kernels.AllReduce.Clear.Use
import Kernels.AllReduce.Push.Plan

/-! # No warp operation in a push

Only the polling loads can have unknown footprints. Both clears, and both sends, have already checked their offsets against the sizes. -/

namespace Lachesis.AllReduce.Meet
open Front

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
  {P : H.Prefix t} {i j r n x y u : Nat} {rc : Record}

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

private theorem before {κ : Fin S.launches.length} {w : Push.Turn} {v : VectorRead} {z : Nat} {f : Bool}
    (mem : (i,rc) ∈ Push.before (S := S) κ C j r x y u w v z f) :
    other rc ∨ Poll.Quiet rc := by
  simp only [Push.before,List.mem_append] at mem
  rcases mem with (((((h|h)|h)|h)|h)|h)|h
  · exact .inl (entry_other h)
  · simp only [Push.grid,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h <;> cases h <;> exact .inl rfl
  · unfold Push.release at h
    split at h
    · cases List.mem_singleton.mp h
      exact .inl rfl
    · contradiction
  · simp only [Push.turnReads,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h|h|h|h <;> cases h <;> exact .inl rfl
  · simp only [Push.shardReads,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h <;> cases h <;> exact .inl rfl
  · unfold Push.send at h
    split at h
    · cases List.mem_singleton.mp h
      split
      · exact .inl rfl
      · exact .inr Poll.Quiet.fail
    · contradiction
  · cases List.mem_singleton.mp h
    exact .inl rfl

private theorem sums {lane mid : Nat} {w : Push.Turn} {rs : Actions}
    (h : Push.Summing P r x lane w mid rs) (mem : (i,rc) ∈ rs) :
    other rc ∨ Poll.Quiet rc := by
  by_cases eq : x%8 = r
  · obtain ⟨k,tests,V,R,rfl,_,res,_⟩ := h.owner eq
    rcases List.mem_append.mp mem with hit|hit
    · exact .inr (res.quiet _ _ hit)
    unfold Push.publishSum at hit
    split at hit
    · cases List.mem_singleton.mp hit
      unfold Push.groupStore
      split
      · exact .inl rfl
      · exact .inr Poll.Quiet.fail
    · contradiction
  · rw [h.skip eq] at mem
    contradiction

private theorem cleared {L : Clear.Lane} {κ p rs}
    (h : L.Swept κ p rs) (mem : (i,rc) ∈ rs) : other rc ∨ Poll.Quiet rc := by
  rcases h.action mem with rfl|⟨_,_,rfl⟩
  · exact .inr Poll.Quiet.fail
  · exact .inl rfl

theorem push (K : Push.Plan P j r n x y u) (hi : i < K.last + 1) :
    other (P.recd i) ∨ Poll.Quiet (P.recd i) := by
  rcases (K.walk.path.at_step (Nat.zero_le _) hi).2 with eq|mem
  · rw [eq]; exact .inl rfl
  simp only [List.mem_append] at mem
  rcases mem with (((h|h)|h)|h)|h
  · exact before h
  · exact cleared K.cleared h
  · exact sums K.sum h
  · exact cleared K.cleared' h
  · have := (Prod.mk.inj (List.mem_singleton.mp h)).2
    rw [this]; exact .inl rfl

end Lachesis.AllReduce.Meet
