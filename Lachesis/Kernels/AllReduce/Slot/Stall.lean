import Kernels.AllReduce.Slot.Posted
import Kernels.AllReduce.Poll.Progress
import Kernels.AllReduce.Norm.Plan

/-! # Neither poll can be blocked in the first unfinished round -/

namespace Lachesis.AllReduce.Stall.Round
open Front Exec History.Buffers

variable {S : Launches} {C : Calls} {σ : Stall S C} {A : σ.H.Control} {n : Nat}
  (ρ : σ.Round n) (B : σ.H.Buffers A) {t : S.Thread} {b : σ.E}
  {i k : Nat} {y : Ev Location}

include ρ B

private theorem no_poll (owner : t.1.val/8 = n) (pending : σ.X.WaitsAt σ.D b)
    (ev : σ.X.ev b = .own t (t,i) k y) {m : Nat} (off : Nat → Nat → Nat)
    (action : Poll.Action m (fun q w => heapBytes t.1.val (t.1.val%8) (off q w) 4)
      ((A.path t).recd i))
    (route : ∀ q < m, ∀ w < 4, ∃ s a,
      Route C (t.1.val/16) (t.1.val%8) (off q w) s a t.1.val) : False := by
  obtain ⟨d,hit⟩ := σ.wait_own (A.path t) pending ev
  obtain ⟨q,hq,w,hw,u,v,eq,kind⟩ := action.component hit
  obtain ⟨_,_,path⟩ := route q hq w hw
  rw [eq] at ev
  have block := pending.2.1
  rcases kind with rfl|rfl|rfl
  · simp [blocks,acc?,ev,Op.blocks] at block
  · simp [blocks,acc?,ev,Op.blocks] at block
  · exact ρ.slot B.slots (posted B n) owner (by omega) path pending ev

theorem no_push (owner : t.1.val/8 = n) (hp : t.1.val%16 < 8) (hw : σ.Waiting t b) : False := by
  obtain ⟨given,rank,i,k,y,tests,V,ev,_,mem,res⟩ := push_wait B hp hw
  have act := res.actions (B.locations given) _ _ mem
  refine ρ.no_poll B owner hw.1 ev
    (fun q w => C.shardSlot (t.1.val/16) (row (S:=S) C t) q (lane (S:=S) C t) + 4*w) act ?_
  intro q hq w hd
  obtain ⟨hx,_,_,_,hl⟩ := dims σ.H hp
  have eq : AllReduce.push (t.1.val/16) (t.1.val%8) = t.1.val := by unfold AllReduce.push; omega
  exact ⟨q,t.1.val%8,Eq.mp (congrArg (Route C (t.1.val/16) (t.1.val%8)
    (C.shardSlot (t.1.val/16) (row (S:=S) C t) q (lane (S:=S) C t) + 4*w)
    q (t.1.val%8)) eq) (Route.shard hx hq hl hd rank rfl)⟩

theorem no_norm_poll (owner : t.1.val/8 = n) (hn : 8 ≤ t.1.val%16) {m : Nat}
    (N : Norm.Plan (A.path t) (t.1.val/16) (t.1.val%8) m t.2.1.val t.2.2.val)
    (first : N.first = A.first t) (pending : σ.X.WaitsAt σ.D b)
    (ev : σ.X.ev b = .own t (t,i) k y) (mem : (i,(A.path t).recd i) ∈ N.tests) : False := by
  have lo := (N.poll.record mem).1
  have lt : entry t.1.val + 23 < i := by unfold Norm.afterArrival at lo; split_ifs at lo <;> omega
  have param : (A.path t).recd (entry t.1.val + 23) =
      argumentRead (S:=S) t.1 560 8 (.num (C.buffer (t.1.val%8) (t.1.val%8))) := by
    refine (N.front.path.record ?_).2.2
    simp only [List.mem_append]
    left; left; left; left; left; left; right
    simp [Norm.loadActs]
  obtain ⟨_,at_⟩ := (A.path t).event (lt.trans (σ.wait_seen (A.path t) pending ev))
    param (k:=0) ⟨0,rfl⟩
  obtain ⟨e,he⟩ := σ.before_wait pending ev (.inl lt) at_
  have loc := norm_locations hn (A.norm_values hn he (by omega))
  rw [←first] at loc
  have act := N.result.actions loc _ _ mem
  refine ρ.no_poll B owner pending ev
    (fun _ w => C.sumSlot (t.1.val/16) t.2.1.val t.2.2.val + 4*w) act ?_
  intro _ _ w hw
  obtain ⟨hx,hu⟩ := σ.H.norm_dims t hn
  have eq : AllReduce.norm (t.1.val/16) (t.1.val%8) = t.1.val := by unfold AllReduce.norm; omega
  exact ⟨t.2.1.val%8,14+t.1.val%8,Eq.mp (congrArg (Route C (t.1.val/16) (t.1.val%8)
    (C.sumSlot (t.1.val/16) t.2.1.val t.2.2.val + 4*w) (t.2.1.val%8) (14+t.1.val%8)) eq)
    (Route.sum hx hu hw rfl)⟩

end Lachesis.AllReduce.Stall.Round
#print axioms Lachesis.AllReduce.Stall.Round.no_norm_poll
#print axioms Lachesis.AllReduce.Stall.Round.no_push
