import Kernels.FA4Backward.Main.LifePulse
import Kernels.FA4Backward.Main.ForwardPeer
import Kernels.FA4Backward.Main.AllocProtectHand
import Kernels.FA4Backward.Main.ForwardSites

/-! # The final peer exchange

A thread in issuer warp twelve posts to the opposite rank before
the partner observes parity one. Its path to the partner's exit
serves the allocator handover and tensor grant. -/

namespace Lachesis.Backward.Main.Life
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e y o v w a q z : H.E} {i j k n m c d p r : Nat}
  {x : Ev Place} {l : Place}

open Forward
variable
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (rounds : ∀ t, Active D t → ∀ k, Cluster.Events H (Cluster.sites D pos) t k)
    (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (prot : (plan D H pos).Protocol Word.mode H.X)

include emb all hc prot in
theorem cross (h : Active D t) (hw : warp t = 12) :
    ∃ a x y, H.X.ev a = .own t (t,pos t (atStop D t+5)) 0 x ∧
      H.X.tcgen05 a = false ∧ H.X.BasePath a y ∧ H.X.IsExit y ∧
      H.X.ctaOf y = (1,Issuer.other t) := by
  have same : Issuer.other t - Issuer.other t%2 = block t - block t%2 := by
    unfold Issuer.other Issuer.rank; omega
  obtain ⟨u,hu,cu,id⟩ := peer h same (by decide : 384 < 512)
  have wu : warp u = 12 := by rw [warp,id]
  obtain ⟨_,_,st⟩ := (emb t h).finish (Main.complete all hc h)
  obtain ⟨_,_,su⟩ := (emb u hu).finish (Main.complete all hc hu)
  have signal : (actions D t)[atStop D t+5]? = some
      (.signal (sharedBytes (Issuer.other t) 296 8) .cluster .release 0) :=
    close_at D hw 5
  obtain ⟨_,_,sent,⟨⟨⟨v,rfl⟩,_⟩,_⟩,_⟩ := st.lookup_action signal
  obtain ⟨_,_,recv,⟨⟨⟨z,rfl⟩,_⟩,_⟩,_⟩ := su.lookup_action (handshake D wu).hit
  obtain ⟨a,ha⟩ := all.own_event (t:=t) (i:=pos t (atStop D t+5)) (k:=0) (j:=0)
    (x:=.acc ⟨sharedBytes (Issuer.other t) 296 8,.rmw (.strong (.relaxed,.release) .cluster)
      (.mb 1 0) (some .ret) (v.own 0)⟩) (by rw [ownAt,sent]; rfl)
  obtain ⟨q,hq⟩ := all.own_event (t:=u) (i:=pos u (atStop D u+6)) (k:=1) (j:=0)
    (x:=.acc ⟨sharedBytes (block u) 296 8,.read (.strong .acquire .cluster)
      (.wait (.parity false)) (z.own 1)⟩) (by rw [ownAt,recv]; rfl)
  have arr := Forward.posted h hw (emb t h) sent ha
  rw [← cu] at arr
  have ask : Pulse.Wait D H pos (.mb (block u) 296) 1 q :=
    ⟨u,_,_,_,hu,by decide,handshake D wu,rfl,hq⟩
  obtain ⟨b,pay,_,heard⟩ :=
    ((prot.good H.ok q).wait (.inr (.inl ask))).reached 0 (by decide) _ (prot.bounds arr)
  have eq := prot.unique arr pay
  subst b
  have pair : H.X.cluOf a = H.X.cluOf q := by
    rw [Cluster.home h ha,Cluster.home hu hq,h.launch,hu.launch,cu,same]
  have ms : H.X.MorallyStrong a q := by
    rw [← cu] at ha
    refine MorallyStrong.of_acc ha hq (.inr ⟨?_,?_⟩)
    · simp [ScopeIncludes,scope?,acc?,ha,Op.scope?,pair]
    simp [ScopeIncludes,scope?,acc?,hq,Op.scope?,pair]
  have sync := (heard ms).2 (by simp [rel,acc?,ha,Op.rel]) (by simp [acq,acc?,hq,Op.acq])
  have via := sync.base (not_restrictedFence_acc ha) (not_restrictedFence_acc hq)
  obtain ⟨y,n,hy,later⟩ := leaves emb all hc hu
  have last := CausalPo.ordinary (H.po hq hy (.inl (later hq nofun)))
    (by simp [tcgen05,hq]) (by simp [tcgen05,hy])
  exact ⟨_,_,_,ha,by simp [tcgen05,ha],via.trans last.base,
    ⟨_,_,_,hy⟩,(cta hu hy).trans (by rw [cu])⟩

include emb all hc prot in
theorem handover (c : Nat) : Alloc.HandEvents.ThroughExit H c := by
  intro t i ht _ odd g here
  have h : Active D t := ⟨ht⟩
  obtain ⟨hw,rfl⟩ := Forward.grant_position (emb t h) here g
  obtain ⟨a,x,y,ha,tc,path,hy,ct⟩ := cross emb all hc prot h hw
  rw [show Issuer.other t = c-c%2 by unfold Issuer.other Issuer.rank; omega] at ct
  exact ⟨_,_,_,_,_,(emb t h).mono (by unfold atStop; omega),ha,tc,path,hy,ct⟩

end Lachesis.Backward.Main.Life
#print axioms Lachesis.Backward.Main.Life.cross
#print axioms Lachesis.Backward.Main.Life.handover
