import Kernels.FA4Backward.Main.ComputeValueCross
import Kernels.FA4Backward.Main.ComputeValuePrefix
import Kernels.FA4Backward.Main.Plan

/-! # From a compute lane to its elected lane

For P, both lanes arrive at the same positive test at barrier 3.
For dS, the full-warp rendezvous is ordered and the waiter must
have heard all 32 posting lanes. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Exec Pulse

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j k d : Nat} {f g : H.E}

theorem at_three (path : Evidence D H pos (Main.plan D H pos))
    (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (h : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12)
    {pc : Nat} (atGate : (Main.actions D t)[i]? = some (.barrier t pc 3 256 true)) :
    Named.Seat t 3 ∧ Named.Visit D H pos t 3 i true := by
  obtain ⟨r,hr,sh,pass⟩ := path.stamp all hc h atGate
  unfold warp at hw
  exact ⟨⟨by decide,show 128 ≤ tid t by omega,show tid t < 384 by omega⟩,
    ⟨nofun,pc,atGate⟩,pc,_,r,hr,sh,pass _ rfl⟩

theorem three_relay (path : Evidence D H pos (Main.plan D H pos))
    (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (h : Active D t) (hu : Active D u) (same : block t = block u)
    (left : Named.Seat t 3 ∧ Named.Visit D H pos t 3 i true)
    (right : Named.Seat u 3 ∧ Named.Visit D H pos u 3 j true)
    (phase : Named.phase D t 3 i ≤ Named.phase D u 3 j)
    (first : H.X.ev f = .own t (t,k) 0 (.fence .tcBefore))
    (last : H.X.ev g = .own u (u,d) 0 (.fence .tcAfter))
    (ki : k < pos t i) (jd : pos u j < d) : RelayAt H f g := by
  obtain ⟨v,_,av,_⟩ := left.2.stages h
  obtain ⟨x,y,ax,ay⟩ := right.2.stages hu
  obtain ⟨a,ha⟩ := all.own_event av
  obtain ⟨q,hq⟩ := all.own_event ay
  rw [← same] at ax hq
  have pay : Named.Arr D H pos (.bar (block t) 3) (Named.phase D t 3 i) (tid t-Named.lo 3) a :=
    ⟨t,i,true,v,h,rfl,left.1,rfl,left.2,rfl,ha⟩
  have ask : Named.Wait D H pos (.bar (block t) 3) (Named.phase D u 3 j + 1) q :=
    ⟨u,j,x,y,hu,same.symm,right.1,right.2,rfl,ax,hq⟩
  have obs := (pay.to_wait ask (Nat.lt_succ_of_le phase) path.proto
    (.inr (.inr pay)) (.inr (.inr ask))).2.1
  exact ⟨a,q,H.po first ha (.inl ki),obs,by rw [blocks,acc?,hq]; rfl,H.po hq last (.inl jd)⟩

theorem warp_relay (path : Evidence D H pos (Main.plan D H pos))
    (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (h : Active D t) (same : SameWarp t u)
    (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t)
    (first : H.X.ev f = .own t (t,k) 0 (.fence .tcBefore))
    (last : H.X.ev g = .own u (u,d) 0 (.fence .tcAfter))
    (ki : k < pos t (crossAt D t i 1)) (jd : pos u (crossAt D u i 1) < d) :
    RelayAt H f g := by
  let m := Named.slot D t (crossAt D t i 1)
  have atAny (v : S.Thread) (peer : SameWarp t v) :
      ∃ x, Meeting.Joined H v (pos v (crossAt D v i 1)) m 2676 x := by
    have hv : Active D v := ⟨peer.1.symm.trans h.launch⟩
    have hwv : 4 ≤ warp v ∧ warp v < 12 := peer.2.2 ▸ hw
    have hvi : i < work D v := hi.trans_eq (work_eq D peer.2.1)
    unfold Meeting.Joined m
    rw [same_slot peer hw hi]
    exact path.joined all hc hv (cross_warp hwv hvi)
  have everyone : Meeting.Aligned H (block t) (warp t) m 2676 :=
    fun v hv bv wv => ⟨_,atAny v ⟨h.launch.trans hv.symm,bv.symm,wv.symm⟩⟩
  obtain ⟨_,ht⟩ := atAny t ⟨rfl,rfl,rfl⟩
  obtain ⟨_,hu⟩ := atAny u same
  exact everyone.relay h ⟨same.1.symm.trans h.launch⟩ all (.inl all) same ht hu first last ki jd

theorem elected_edge (path : Evidence D H pos (Main.plan D H pos))
    (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (h : Active D t) (same : SameWarp t u)
    (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i < work D t) (hd : d < 2)
    (first : H.X.ev f = .own t (t,pos t (flushAt D t i d+1)) 0 (.fence .tcBefore))
    (last : H.X.ev g = .own u (u,pos u (crossAt D u i d+1)) 0 (.fence .tcAfter)) :
    RelayAt H f g := by
  have hu : Active D u := ⟨same.1.symm.trans h.launch⟩
  have hwu : 4 ≤ warp u ∧ warp u < 12 := same.2.2 ▸ hw
  have hiu : i < work D u := hi.trans_eq (work_eq D same.2.1)
  have ki := (path.emb h).mono
    (show flushAt D t i d+1 < crossAt D t i d by unfold crossAt; omega)
  have jd := (path.emb hu).mono (show crossAt D u i d < crossAt D u i d+1 by omega)
  rcases (show d=0 ∨ d=1 by omega) with rfl | rfl
  · exact three_relay path all hc h hu same.2.1 (at_three path all hc h hw (cross_gate hw hi))
      (at_three path all hc hu hwu (cross_gate hwu hiu))
      (by rw [gate_phase hw hi,gate_phase hwu hiu]) first last ki jd
  exact warp_relay path all hc h same hw hi first last ki jd

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.elected_edge
