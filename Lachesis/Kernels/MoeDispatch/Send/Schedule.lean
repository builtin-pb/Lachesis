import Kernels.MoeDispatch.Send.Records
import Kernels.MoeDispatch.Meet.Local
import Kernels.MoeDispatch.Finish.Index

/-! # Sites in order, within a dispatch warp

The first warp ballots four times before the two block barriers.
After the copy only the first warp can meet again. Empty ranks go
straight to this last pair of sites. -/

namespace Lachesis.Dispatch.Send
open Front Lachesis.Flow

def voteSite (m : Nat) := if m = 0 then aliveVote else digitVote

def voteArg (x m : Nat) := if m = 0 then ind (active x) else bitOffer (rank x) (2^(m-1))

def voteStep (i m : Nat) := if m = 0 then i+1 else i+5+11*(m-1)+4

def Ballots.atVote (b : Ballots) (m : Nat) :=
  if m = 0 then b.alive else if m = 1 then b.low else if m = 2 then b.mid else b.high

def sites (n : Nat) : Meet.Sites := fun _ w m =>
  let b := if w = 0 then 4 else 0
  if n ≠ 0 ∧ m < b then voteSite m
  else if n ≠ 0 ∧ m = b then Site.destinations
  else if n ≠ 0 ∧ m = b+1 then Site.copied
  else if m = (if n = 0 then 0 else b+2) then Site.lastWarp
  else Site.passCount

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {P : H.Prefix t (Router.PairSupplied (S:=S) t.1)} {j r n z u m : Nat}

namespace Plan
variable (p : Plan P j r n z u)

def offerAt (m : Nat) := voteStep (p.a.lane.voteAt (rowAt t.1.val n) u) m

theorem offer_mem (hn : n ≠ 0) (hu : u < 32) (hm : m < 4) :
    (p.offerAt m,ballot (S := S) t m (voteSite m) (voteArg (p.a.lane.expert u) m)
      (p.a.lane.votes.atVote m)) ∈ p.records := by
  apply p.votes_mem hn hu
  interval_cases m
  · exact .head _
  · exact .tail _ (.head _)
  · exact .tail _ (.tail _ (.head _))
  · exact .tail _ (.tail _ (.tail _ (.head _)))

theorem scheduled (p : Plan P j r n z t.2.2.val) (hk : t.1.val/8%6 = 1) :
    Meet.Scheduled (sites n) (fun _ => True) P := by
  apply Meet.complete p.walk
  intro m hm
  have warp : (if t.2.2.val/32 = 0 then 4 else 0) = firstMeet t.2.2.val := by
    unfold firstMeet
    split_ifs <;> omega
  by_cases low : m < beforeDone n t.2.2.val
  · have hn : n ≠ 0 := by rintro rfl; simp [beforeDone] at low
    rw [beforeDone,ite_eq_right hn] at low
    rcases lt_trichotomy m (firstMeet t.2.2.val) with lt|eq|gt
    · have lane : t.2.2.val < 32 := by unfold firstMeet at lt; split at lt <;> omega
      have small : m < 4 := by unfold firstMeet at lt; split at lt <;> omega
      obtain ⟨_,hi,eq⟩ := p.walk.path.record (p.offer_mem hn lane small)
      refine ⟨_,hi,Meet.ballot_slot eq ?_ ?_⟩
      · simp only [sites,warp,hn,lt,ne_eq,not_false_eq_true,and_self,↓reduceIte]
      · intro bad
        unfold voteSite at bad
        split at bad <;> rw [Meet.IsBar,(H.kernel_text t hk).code rfl] at bad <;> cases bad
    · subst m
      obtain ⟨_,hi,eq⟩ := p.walk.path.record (p.gate_mem hn)
      exact ⟨_,hi,Meet.barrier_slot eq (by simp only [sites,warp]; simp [hn])⟩
    · obtain rfl : m = firstMeet t.2.2.val+1 := by omega
      obtain ⟨_,hi,eq⟩ := p.walk.path.record (p.sent_mem hn)
      exact ⟨_,hi,Meet.barrier_slot eq (by simp only [sites,warp]; simp [hn])⟩
  refine Finish.found hk p.walk.path p.post_mem ?_ ?_ _ (by omega) hm
  all_goals
    intro hu
    simp only [sites,warp]
    by_cases hn : n = 0 <;> simp [beforeDone,firstMeet,hu,hn]

end Plan
end Lachesis.Dispatch.Send

namespace Lachesis.Dispatch.History
open Front
variable {S : Launches} {C : Calls} {H : History S C}

theorem Ready.send_aligned (R : H.Ready) {t : S.Thread} (hk : t.1.val/8%6=1)
    (P : H.Prefix t (Router.PairSupplied (S:=S) t.1)) : P.Aligned := by
  apply R.align (allow:=fun u => Router.PairSupplied (S:=S) u.1)
    (fun _ => checks_pair) (fun _ Q => Q.agrees_pair) P
    (sites := Send.sites (C.rows (t.1.val/48) (t.1.val%8)))
  intro u eq Q
  have hu : u.1.val/8%6 = 1 := by rw [eq]; exact hk
  obtain ⟨p⟩ := Send.trace Q hu
  have hs := p.scheduled hu
  rw [eq] at hs
  exact hs

theorem Ready.sends (R : H.Ready) : Nonempty H.Sends := by
  let path := fun t => Classical.choice (H.of_issued t (Router.PairSupplied (S:=S) t.1))
  exact ⟨path,fun t hk => R.send_aligned hk (path t),
    fun t hk => Classical.choice (Send.trace (path t) hk)⟩

end Lachesis.Dispatch.History
#print axioms Lachesis.Dispatch.History.Ready.sends
