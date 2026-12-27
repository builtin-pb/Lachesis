import Kernels.DeepSeekRouter.Producer.Actual

/-! # Mandatory producer records used in the memory proof -/

namespace Lachesis.Router.Producer.Trace
open Front Flow

variable {g : Gate} {k : KLaunch} {S : Launches} {t : S.Thread}
  {i : Nat} {r : Record}

private theorem early (d : Trace g k t) (e : (i,r) ∈ d.phase.events k) : (i,r) ∈ d.events :=
  List.mem_append_left _ (List.mem_append_left _ e)

private theorem main (d : Trace g k t) (h : group t = 0)
    (e : (i,r) ∈ (d.detail h).events k (start g k t)) : (i,r) ∈ d.events := by
  unfold events
  rw [dite_eq_left h]
  exact List.mem_append_left _ (List.mem_append_right _ e)

private theorem beginPhase (d : Trace g k t) (e : (i,r) ∈ d.phase.scores.events (S:=S) k t) :
    (i,r) ∈ d.events :=
  d.early <| List.mem_append_left _ <| List.mem_append_left _ <| List.mem_append_left _ e

theorem has_bias (d : Trace g k t) :
    (35,read (arrayBytes (S:=S) k t .bias (4*tid t) 4) d.phase.scores.correctionReply) ∈ d.events := by
  apply d.beginPhase
  simp [Scores.events,head]

theorem has_clear (d : Trace g k t) {i r} (he : (i,r) ∈ stores (S:=S) k t) :
    (i,r) ∈ d.events := by
  apply d.beginPhase
  simp [Scores.events,he]

theorem has_wait (d : Trace g k t) : (afterClear k t+3,gridWait) ∈ d.events := by
  apply d.beginPhase
  simp [Scores.events,preGate]

theorem has_logit (d : Trace g k t) :
    (afterClear k t+14,read (logitBytes (S:=S) g k t) d.phase.scores.logitReply) ∈ d.events := by
  apply d.beginPhase
  simp [Scores.events]

theorem has_raw (d : Trace g k t) :
    (tanhAt g k t+6,write (sharedWord (S:=S) t (tid t)) d.phase.scores.v) ∈ d.events := by
  apply d.beginPhase
  simp [Scores.events,scoreStores]

theorem has_score (d : Trace g k t) :
    (tanhAt g k t+13,write (sharedWord (S:=S) t (256+tid t)) d.phase.scores.score) ∈ d.events := by
  apply d.beginPhase
  simp [Scores.events,scoreStores]

theorem has_sum (d : Trace g k t) (e : isLeader t) :
    (electionAt g k t+17,write (sharedWord (S:=S) t (512+group t)) d.phase.sum) ∈ d.events := by
  apply d.early
  simp [Phase.events,sumEvents,sumStore,e]

theorem has_group (d : Trace g k t) (h : group t = 0) (e : lane t < 8) :
    (start g k t+7,read (sharedWord (S:=S) t (512+lane t)) (d.detail h).groups.reply) ∈ d.events := by
  apply d.main h
  simp [Decision.events,Groups.events,groupRead,e]

theorem has_member (d : Trace g k t) (h : group t = 0) :
    let r := d.detail h
    let j := gatherAt t (start g k t)
    ∀ ⦃i w⦄, (i,w) ∈ r.members.events g j → (i,w) ∈ d.events := by
  intro _ _ i w e
  apply d.main h
  simp only [Decision.events,List.mem_append]
  exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr e))))))))))

set_option maxHeartbeats 1000000 in
theorem has_save (d : Trace g k t) (h : group t = 0) (n : Nat) (hn : n < 8) :
    (savedAt (d.detail h).groups (start g k t) n,
      write (localWord (S:=S) t n) (stored (d.detail h) n)) ∈ d.events := by
  apply d.main h
  simp only [Decision.events,List.mem_append]
  refine .inl (.inl (.inl (.inl (.inl (.inl (.inl ?_))))))
  by_cases hl : n < 4
  · refine .inl (.inr ?_)
    interval_cases n <;> simp [Pass.events,saved,savedAt,stored]
  · refine .inr ?_
    have hb : 4 ≤ n := by omega
    interval_cases n <;> simp [Pass.events,saved,savedAt,stored]

theorem has_restore (d : Trace g k t) (h : group t = 0) (e : lane t < 8) :
    (probeReadAt (d.detail h).groups (start g k t),
      read (localWord (S:=S) t (lane t)) (.num (d.detail h).expert)) ∈ d.events := by
  apply d.main h
  simp [Decision.events,probeEvents,probeReadAt,e]

theorem has_sigmoid (d : Trace g k t) (h : group t = 0) (e : lane t < 8) :
    (sigAt (d.detail h).groups (start g k t)+6,
      read (sharedWord (S:=S) t (d.detail h).expert) (d.detail h).reply) ∈ d.events := by
  apply d.main h
  simp [Decision.events,sigEvents,e]

theorem has_packed_lo (d : Trace g k t) (h : group t = 0) (e : lane t < 8) :
    (packAt (d.detail h).groups (start g k t)+12,
      write (arrayBytes (S:=S) k t .packed (4*out t) 2) ((d.detail h).weight%65536)) ∈ d.events := by
  apply d.main h
  simp [Decision.events,packEvents,packedStore,half,e]

theorem has_packed_hi (d : Trace g k t) (h : group t = 0) (e : lane t < 8) :
    (packAt (d.detail h).groups (start g k t)+13,
      write (arrayBytes (S:=S) k t .packed (4*out t+2) 2) ((d.detail h).expert%65536)) ∈ d.events := by
  apply d.main h
  simp [Decision.events,packEvents,packedStore,half,e]

theorem has_weight (d : Trace g k t) (h : group t = 0) (e : lane t < 8) :
    (weightsAt (d.detail h).groups (start g k t)+16,
      write (arrayBytes (S:=S) k t .weight (2*out t) 2) ((d.detail h).weight%65536)) ∈ d.events := by
  apply d.main h
  simp [Decision.events,weightEvents,weightStore,half,e]

theorem has_signal (d : Trace g k t) :
    (d.endAt + 3,launchDependents d.first) ∈ d.events := by simp [events,tailEvents]

theorem has_exit (d : Trace g k t) : (d.endAt + 4,returned) ∈ d.events := by simp [events,tailEvents]

end Lachesis.Router.Producer.Trace
