import Kernels.FA4Backward.Main.LifeEnd
import Kernels.FA4Backward.Main.TensorDoor

/-! # The allocation and each paired multiplication live within both CTAs -/

namespace Lachesis.Backward.Main.Life
open Front Setup Exec Script
open FA4Causal (sm sm_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {t u : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e y o v w a q z : H.E} {i j k n m c d p r : Nat}
  {x : Ev Place} {l : Place}


variable
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (rounds : ∀ t, Active D t → ∀ k, Cluster.Events H (Cluster.sites D pos) t k)
    (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (prot : (plan D H pos).Protocol Word.mode H.X)

include emb prot in
theorem pulse : Pulse.Evidence D H pos (plan D H pos) :=
  ⟨fun {t} => emb t,fun {_ _ _ _} a => .inr (.inl a),
    fun {_ _ _} w => .inr (.inl w),prot⟩

open Issuer
variable {op : AsyncOp}

include emb rounds all hc prot in
theorem matrix (h : Active D t) (hw : warp t = 12)
    (even : block t%2 = 0) (elect : lane t = leader D t) (rank : j < 2)
    (issue : H.X.ev o = .own t (t,pos t (site D t k)) 0 (.issue op))
    (tracked : op.committed = true) (unit : H.X.IssueEdge o e) :
    H.X.InLifetime (1,block t+j) e := by
  have pair : block t+j-(block t+j)%2 = block t-block t%2 := by omega
  obtain ⟨_,_,index⟩ := (emb t h).finish (Main.complete all hc h)
  have sender : Elected D H t (pos t) := ⟨h,even,hw,elect,_,index⟩
  obtain ⟨u,hu,cu,tidU⟩ := peer h pair (by decide : 448 < 512)
  have wu : warp u = 14 := by rw [warp,tidU]
  refine ⟨?_,?_⟩
  · obtain ⟨a,own,ct,prior⟩ := opened emb rounds h pair ⟨_,_,_,issue,.inr unit.2⟩
      (Receipt.later (emb t h) (by unfold site; omega))
    exact ⟨a,own,ct,.inr prior⟩
  let last := work D t-1
  have hi : last < work D t := by have := h.tiles.1; unfold last; omega
  have up : last < work D u := by
    have eq := (Load.peer_indices D even cu rank).2.2.2
    rw [work,firstTile,eq]
    exact hi
  have send := Pulse.ticket336 h ⟨hw,even⟩ elect hi rank
  rw [← cu] at send
  have tested := Pulse.seen336 wu (show last+1 ≤ work D u from up) (by omega)
  have commit : (actions D t)[Pulse.sendAt D t 336 last 0]? = some (.commitBoth t 336) :=
    last_three sender 0 (by decide)
  obtain ⟨_,_,hr,form,_⟩ := index.lookup_action commit
  obtain ⟨v,rfl⟩ := form.1.1
  obtain ⟨b,a,own,sig⟩ := Pulse.multicast_events all hr rank
  rw [← cu] at sig
  let path := pulse emb prot
  have pay := path.sent (send.committed (by decide) even (emb t h) hr own sig)
  obtain ⟨_,_,run⟩ := (emb u hu).finish (Main.complete all hc hu)
  obtain ⟨_,_,test,shape,_⟩ := run.lookup_action tested.hit
  obtain ⟨w,rfl⟩ := shape.1.1
  obtain ⟨q,wait⟩ := all.own_event (t:=u) (i:=pos u (Pulse.at336 D u (last+1))) (k:=1) (j:=0)
    (x:=.acc ⟨sharedBytes (block u) 336 8,.read (.strong .acquire .cluster)
      (.wait (.parity ((last+1)%2 == 0))) (w.own 1)⟩) (by rw [ownAt,test]; rfl)
  have ask : (plan D H pos).wait (.mb (block u) 336) (last+1) q :=
    path.checked ⟨u,336,_,_,hu,by decide,tested,rfl,wait⟩
  obtain ⟨s,finish,via⟩ := Main.committed hu issue tracked unit own ((emb t h).mono
    (ahead sender issue tracked)) sig wait prot pay ask (Nat.lt_succ_self _)
  obtain ⟨endpt,n,exit,after⟩ := leaves emb all hc hu
  have out := CausalPo.ordinary (H.po wait exit (.inl (after wait nofun)))
    (by simp [tcgen05,wait]) (by simp [tcgen05,exit])
  exact ⟨endpt,⟨_,_,_,exit⟩,(cta hu exit).trans (by rw [cu]),
    .inl (finish.reach.path (via.trans out.base))⟩

include emb rounds all hc prot in
theorem operand {rows : Nat} {g : Nat → Nat → Nat → Nat} {v : Val}
    (h : Active D t) (hw : warp t = 12) (even : block t%2 = 0)
    (elect : lane t = leader D t) (rank : j < 2)
    (issue : H.X.ev o = .own t (t,pos t (site D t k)) 0 (.issue op))
    (tracked : op.committed = true)
    (unit : H.X.ev e = .unit o ⟨sharedFp t j rows g,.read .weak (.feed .src) v⟩)
    (remote : H.X.Remote e (some 1,sm c p)) :
    H.X.InLifetime (H.X.home (some 1,sm c p)) e := by
  have one : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (some 1,sm c p) :=
    Launches.lone (by simp [sm_eq])
  have hit := remote.2.1
  rw [In,fp_unit unit] at hit
  obtain ⟨_,_,_,_,_,_,eq⟩ := mem_sharedFp.mp (one.mem.mp hit)
  have ct : block t+j = c := by simp [sm_eq] at eq; exact eq.2.1
  rw [home_shared,← ct]
  exact matrix emb rounds all hc prot h hw even elect rank issue tracked
    ⟨(obj_unit unit).trans rfl,by rw [issueOf,unit]⟩

include emb rounds in
theorem grant_opened (gnt : Tensor.GrantCells D H pos c e) :
    ∃ a, H.X.IsThread a ∧ H.X.ctaOf a = (1,c) ∧ H.X.Before a e := by
  obtain ⟨t,h,_,_,ct,_,_,ev⟩ := gnt
  exact opened emb rounds h (by omega) ⟨_,_,_,ev,.inl rfl⟩
    (Receipt.later (emb t h) (by unfold Forward.atTake; omega))

include emb all hc in
theorem free_exit (fr : Tensor.FreeCells D H pos c e) :
    ∃ a, H.X.IsExit a ∧ H.X.ctaOf a = (1,c) ∧ H.X.BaseCause e a := by
  obtain ⟨t,h,_,_,rfl,_,ev⟩ := fr
  obtain ⟨a,n,exit,after⟩ := leaves emb all hc h
  exact ⟨a,⟨_,_,_,exit⟩,cta h exit,BaseCause.of_allocator
    (H.po ev exit (.inl (after ev nofun))) (by simp [allocator,tcgen05,acc?,ev])⟩

end Lachesis.Backward.Main.Life
#print axioms Lachesis.Backward.Main.Life.matrix
#print axioms Lachesis.Backward.Main.Life.operand
#print axioms Lachesis.Backward.Main.Life.grant_opened
#print axioms Lachesis.Backward.Main.Life.free_exit
