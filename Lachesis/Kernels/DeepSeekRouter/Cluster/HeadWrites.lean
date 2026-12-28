import Kernels.DeepSeekRouter.Cluster.Head

/-! # The only stores before the first cluster arrival

The histogram increment and the barriers are read-modify-write
operations. Neither is a plain store. -/

namespace Lachesis.Router.Cluster
open Front

variable {S : Launches} {t : S.Thread} {k : KLaunch} {u v : Told} {d : Contribution}
    {r : Record} {i stage l val : Nat} {sem : Strength Wr} {ls : List Location}

def NoStore (r : Record) : Prop :=
  ∀ row ∈ r.own, ∀ ls sem val, Ev.acc ⟨ls,.write sem val⟩ ∉ row

theorem NoStore.contra (none : NoStore r)
    (hit : (r.own[stage]?).bind (·[l]?) = some (.acc ⟨ls,.write sem val⟩)) : False := by
  obtain ⟨row,hrow,h⟩ := Option.bind_eq_some_iff.mp hit
  exact none _ (List.mem_of_getElem? hrow) _ _ _ (List.mem_of_getElem? h)

theorem one_written {bytes : List Location} {n x : Nat}
    (hit : ((writeVec [bytes] .weak n [x]).own[stage]?).bind (·[l]?) =
      some (.acc ⟨ls,.write sem val⟩)) :
    stage = 0 ∧ l = 0 ∧ sem = .weak ∧ ls = bytes ∧ val = x % 2^(8*n) := by
  change (([[.acc ⟨bytes,.write .weak (x%2^(8*n))⟩]] : List (List (Ev Location)))[stage]?).bind
    (·[l]?) = some (.acc ⟨ls,.write sem val⟩) at hit
  cases stage <;> cases l <;> simp at hit
  obtain ⟨rfl,rfl,rfl⟩ := hit
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem arguments {r : Record} (h : (i,r) ∈ args t) : NoStore r := by
  have one (o n : Nat) : NoStore (scalar t o n) := by
    simp [NoStore,scalar,Dispatch.argumentRead]
  have two (o n : Nat) : NoStore (vector t o n) := by
    simp [NoStore,vector,pairRead]
  simp only [args,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  all_goals first | exact one _ _ | exact two _ _

theorem no_barrier (t : S.Thread) (m pc : Nat) (u : Told) :
    NoStore (Dispatch.barrier (S := S) t m pc u) := by
  simp [NoStore,Dispatch.barrier,Dispatch.rendezvous,barEvs]

theorem no_ballot (t : S.Thread) (m pc x : Nat) (u : Told) :
    NoStore (Dispatch.ballot (S := S) t m pc x u) := by
  simp [NoStore,Dispatch.ballot,Dispatch.rendezvous]

private theorem early_no (h : (i,r) ∈ early t u) : NoStore r := by
  simp only [early,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · simp [NoStore,startWait]
  · exact no_ballot _ _ _ _ _
  · simp [NoStore,scalar,Dispatch.argumentRead]
  · simp [NoStore,gridWait]

private theorem adds_no (h : (i,r) ∈ d.adds t k) : NoStore r := by
  rw [Contribution.adds,List.mem_append] at h
  rcases h with h|h
  · simp only [reads,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [NoStore,packedRead]
  · split at h
    · obtain ⟨_,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      simp [NoStore,increment]
    · contradiction

theorem head_write (h : (i,r) ∈ headEvents t k u v d)
    (hit : (r.own[stage]?).bind (·[l]?) = some (.acc ⟨ls,.write sem val⟩)) :
    stage = 0 ∧ l = 0 ∧ sem = .weak ∧
      ((i = 42 ∧ ls = Region.hist.word (rank t) (tid t) ∧ val = 0) ∨
       (slot t < 8*rows k ∧ i = d.afterAtom+2 ∧
        ls = arrayBytes (S := S) k t .weight (2*slot t) 2 ∧ val = d.low.bits)) := by
  simp only [headEvents,List.mem_append] at h
  rcases h with ((h|h)|h)|h
  · exact ((early_no h).contra hit).elim
  · exact ((arguments h).contra hit).elim
  · simp only [cleared,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|⟨_,rfl⟩
    · unfold zero at hit
      obtain ⟨a,b,c,e,f⟩ := one_written hit
      exact ⟨a,b,c,.inl ⟨rfl,e,f⟩⟩
    · exact ((no_barrier _ _ _ _).contra hit).elim
  · unfold Contribution.actions at h
    split at h
    · rename_i live
      rcases List.mem_append.mp h with h|h
      · exact ((adds_no h).contra hit).elim
      obtain ⟨hi,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      unfold weightStore at hit
      obtain ⟨a,b,c,e,f⟩ := one_written hit
      exact ⟨a,b,c,.inr ⟨live,hi,e,f⟩⟩
    · contradiction

end Lachesis.Router.Cluster
