import Kernels.DeepSeekRouter.Cluster.HeadWrites
import Kernels.DeepSeekRouter.Cluster.Positions

/-! # The two reductions perform just one kind of plain store -/

namespace Lachesis.Router.Cluster
open Front

variable {S : Launches} {t : S.Thread} {k : KLaunch} {s : Sheet} {d : Contribution}
    {r : Record} {i stage l val : Nat} {sem : Strength Wr} {ls : List Location}

theorem no_arrive (t : S.Thread) (m pc q : Nat) (u : Told) :
    NoStore (arrive (S := S) t m pc q u) := by
  simp [NoStore,arrive,Dispatch.rendezvous]

theorem no_wait (t : S.Thread) (m pc q : Nat) (u : Told) :
    NoStore (wait (S := S) t m pc q u) := by
  simp [NoStore,wait,Dispatch.rendezvous]

theorem no_read (ls : List Location) (x : Val) : NoStore (Dispatch.oneRead ls x) := by
  simp [NoStore,Dispatch.oneRead]

theorem no_vector (ls : List (List Location)) (u : Told) : NoStore (readVec ls .weak u) := by
  intro row h bytes sem val hit
  obtain rfl := List.mem_singleton.mp h
  obtain ⟨⟨_,_⟩,_,eq⟩ := List.mem_map.mp hit
  cases eq

theorem no_shot (a : Shot) (t : S.Thread) (n x : Nat) : NoStore (a.record t n x) := by
  unfold Shot.record exchange
  split
  · exact no_ballot _ _ _ _ _
  · simp [NoStore,StepOut.fail,Dispatch.ballot,Dispatch.rendezvous]

theorem sheet_write (h : (i,r) ∈ s.events t k d)
    (hit : (r.own[stage]?).bind (·[l]?) = some (.acc ⟨ls,.write sem val⟩)) :
    stage = 0 ∧ l = 0 ∧ sem = .weak ∧ lastLane t ∧ i = totalAt t k d + 6 ∧
      ls = Region.scan.word (rank t) (warp t) ∧ val = s.scanned k % 2^32 := by
  simp only [Sheet.events,List.mem_append,published,vectorEvents,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq,mem_peers,mem_sweep] at h
  rcases h with ((((h|h)|h)|h)|h)|h
  · rcases h with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact ((no_arrive _ _ _ _ _).contra hit).elim
    · exact ((no_wait _ _ _ _ _).contra hit).elim
  · obtain ⟨m,_,_,_,rfl⟩ := h
    exact ((no_read _ _).contra hit).elim
  · obtain ⟨_,rfl⟩ := h
    exact ((no_arrive _ _ _ _ _).contra hit).elim
  · obtain ⟨n,_,_,rfl⟩ := h
    exact ((no_shot _ _ _ _).contra hit).elim
  · unfold publishedTotal at h
    split at h
    · rename_i last
      obtain ⟨hi,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      unfold storeTotal at hit
      obtain ⟨a,b,c,e,f⟩ := one_written hit
      exact ⟨a,b,c,last,hi,e,f⟩
    · contradiction
  · rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
    · exact ((no_barrier _ _ _ _).contra hit).elim
    · exact ((no_vector _ _).contra hit).elim
    · exact ((no_vector _ _).contra hit).elim

end Lachesis.Router.Cluster
