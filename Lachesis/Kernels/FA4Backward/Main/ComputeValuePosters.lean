import Kernels.FA4Backward.Main.ComputeValueSeats
import Kernels.FA4Backward.Main.ComputeValueEvents
import Kernels.FA4Backward.Main.ComputeValueRelay
import Kernels.FA4Backward.Main.PulseReceipt
import Kernels.FA4Backward.Main.PulseRank
import Kernels.FA4Backward.Main.Cluster

/-! # Observation of an elected lane by the paired issuer

The post at 72 or 88 is relaxed. Its purpose here is observation
between the two tensor fences, including across ranks. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Exec Pulse

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {P : Ring.Plan Word H.E}
  {i j k d p : Nat} {f a q : H.E} {z v : Val} {odd : Bool}

theorem post_pair (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t)
    (el : lane t = leader D t) (d : Nat) :
    (Main.actions D t)[sendAt D t (announcement d) i (rankSeat t)]? =
      some (.signal (sharedBytes (Pulse.base (block t)) (announcement d) 8) .cluster .relaxed 0) := by
  rw [transmit_at,crossAt,Nat.add_assoc]
  apply at_flush hw hi
  simp only [publicationActs,returned,signalPair,picked,gate,el,↓reduceIte,announcement]
  split <;> rfl

theorem post_strength {wr : Wr} {rd : Rd} (h : Active D t) (hu : Active D u)
    (same : Pulse.base (block t) = Pulse.base (block u))
    (ha : H.X.ev a = .own t (t,i) 0 (.acc ⟨sharedBytes (block u) p 8,
      .rmw (.strong (.relaxed,wr) .cluster) (.mb 1 0) (some .ret) v⟩))
    (hq : H.X.ev q = .own u (u,j) 1 (.acc ⟨sharedBytes (block u) p 8,
      .read (.strong rd .cluster) (.wait (.parity odd)) z⟩)) :
    H.X.MorallyStrong a q := by
  have pair : H.X.cluOf a = H.X.cluOf q := by
    rw [Cluster.home h ha,Cluster.home hu hq]
    exact Prod.ext (h.launch.trans hu.launch.symm) same
  have sa : H.X.scope? a = some .cluster := by simp [scope?,acc?,ha,Op.mapR,Op.scope?]
  have sb : H.X.scope? q = some .cluster := by simp [scope?,acc?,hq,Op.mapR,Op.scope?]
  refine ⟨.inr ⟨?_,?_⟩,?_,fun _ _ => ⟨?_,.inl ?_⟩⟩
  · simpa only [ScopeIncludes,sa] using pair
  · simpa only [ScopeIncludes,sb] using pair.symm
  · rw [proxy_own ha,proxy_own hq]
  · intro l
    rw [In,In,fp_own ha,fp_own hq]
    rfl
  rw [Exec.address_own ha,Exec.address_own hq]
  rfl

theorem post_signal (path : Evidence D H pos P) (all : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (h : Active D t)
    (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t)
    (el : lane t = leader D t) (dest : Pulse.base (block t) = block u) (d : Nat) :
    ∃ a v, H.X.ev a = .own t (t,pos t (crossAt D t i d+4)) 0
      (.acc ⟨sharedBytes (block u) (announcement d) 8,
        .rmw (.strong (.relaxed,.relaxed) .cluster) (.mb 1 0) (some .ret) v⟩) ∧
      P.arr (.mb (block u) (announcement d)) i (rankSeat t) a := by
  rw [← dest]
  have ticket : Ticket D t (announcement d) (Pulse.base (block t)) i (rankSeat t) := by
    unfold announcement
    split
    · exact readyP h hw hi el
    exact readyDS h hw hi el
  obtain ⟨_,hr,⟨⟨v,rfl⟩,_⟩,_⟩ := path.stamp all hc h (post_pair hw hi el d)
  have ev : ownAt H.runs t (pos t (sendAt D t (announcement d) i (rankSeat t))) 0 0 =
      some (.acc ⟨sharedBytes (Pulse.base (block t)) (announcement d) 8,
        .rmw (.strong (.relaxed,.relaxed) .cluster) (.mb 1 0) (some .ret) (v.own 0)⟩) := by
    rw [ownAt,hr]; rfl
  obtain ⟨a,ha⟩ := all.own_event ev
  refine ⟨a,v.own 0,by rwa [transmit_at] at ha,?_⟩
  exact path.sent (posted ticket
    (by unfold announcement; split <;> rfl)
    (by unfold announcement; split <;> exact credit (rank_lt hw))
    (path.emb h) hr ha)

theorem post_to_test (path : Evidence D H pos P) (all : S.prog.Executes H.runs H.X)
    (hc : S.prog.Complete H.runs) (h : Active D t) (hu : Active D u)
    (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t)
    (el : lane t = leader D t) (dest : Pulse.base (block t) = block u)
    (even : block u%2 = 0) {read : Nat → Nat}
    (before : H.X.ev f = .own t (t,pos t (crossAt D t i d+2)) 0 (.fence .tcBefore))
    (test : Series D u (announcement d) read (i+1))
    (after : (Main.actions D u)[j]? = some Issuer.after) (lt : read (i+1) < j) :
    ∃ g, H.X.ev g = .own u (u,pos u j) 0 (.fence .tcAfter) ∧ RelayAt H f g := by
  obtain ⟨a,v,ha,pay⟩ := post_signal path all hc h hw hi el dest d
  obtain ⟨q,z,g,hq,ask,hg⟩ := path.acquire all hc hu
    (by unfold announcement; split <;> decide) test after
  obtain ⟨b,hb,_,heard⟩ := ((path.proto.good H.ok q).wait ask).reached i
    (Nat.lt_succ_self i) _ (path.proto.bounds pay)
  have eq := path.proto.unique hb pay
  subst b
  have same : Pulse.base (block t) = Pulse.base (block u) := by
    rw [dest,Pulse.base,even,Nat.sub_zero]
  have obs := (heard (post_strength h hu same ha hq)).1
  exact ⟨g,hg,a,q,H.po before ha (.inl ((path.emb h).mono (by omega))),
    obs,by rw [blocks,acc?,hq]; rfl,H.po hq hg (.inl ((path.emb hu).mono lt))⟩

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.post_to_test
