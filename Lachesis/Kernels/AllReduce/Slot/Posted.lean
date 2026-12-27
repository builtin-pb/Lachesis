import Kernels.AllReduce.Slot.Wait

/-! # A peer that has exited or is polling has already posted the words we need -/

namespace Lachesis.AllReduce.Stall
open Front History.Buffers

variable {S : Launches} {C : Calls} {σ : Stall S C} {A : σ.H.Control} (B : σ.H.Buffers A)
  {t : S.Thread} {b : σ.E}

include B in
theorem shard_wait (hp : t.1.val%16 < 8) (hw : σ.Waiting t b) {d} (hd : d < 4) :
    ∃ a, σ.H.slotSend (t.1.val/16) (row (S:=S) C t % 8)
      (C.shardSlot (t.1.val/16) (row (S:=S) C t) (t.1.val%8) (lane (S:=S) C t) + 4*d) a := by
  obtain ⟨given,_,i,k,y,_,_,ev,lt,_⟩ := push_wait B hp hw
  have first : ((B.plan t hp).z+15,Push.unicast t.1.val (row (S:=S) C t%8)
      (C.shardSlot (t.1.val/16) (row (S:=S) C t) (t.1.val%8) (lane (S:=S) C t)) (B.plan t hp).v) ∈
      (B.plan t hp).payload := by
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    exact (congrArg (fun rs : Actions => (_,_) ∈ rs) (B.shard given)).mpr (List.mem_singleton_self _)
  have step := (B.plan t hp).walk.path.record (List.mem_append_left _ ((B.plan t hp).rest first))
  obtain ⟨_,at_⟩ := (A.path t).event (lt.trans (σ.wait_seen (A.path t) hw.1 ev))
    step.2.2 ⟨d,Push.unicast_at _ hd⟩
  obtain ⟨a,ha⟩ := σ.before_wait hw.1 ev (.inl lt) at_
  exact ⟨a,by omega,t,_,_,_,_,rfl,.inl rfl,ha⟩

theorem posted (n : Nat) : σ.Posted B.slots n where
  shard := by
    intro j m x l s w t hm _ _ hs hw launch block thread ready
    obtain ⟨hp,call,rank,_,bx,ln⟩ := push_index hm hs launch block thread
    change ∃ e, σ.H.slotSend j (x%8) (C.shardSlot j x s l + 4*w) e
    rw [←call,←rank,←bx,←ln]
    rcases ready with ⟨q,k,e,exit⟩|⟨_,b,wait⟩
    · obtain ⟨a,send,_⟩ := B.shard_exit hp exit hw
      exact ⟨a,send⟩
    · exact shard_wait B hp wait hw
  sum := by
    rintro j m r x l w t hm hr _ _ hw launch block thread ⟨q,k,e,exit⟩
    obtain ⟨hp,call,rank,_,bx,ln⟩ := push_index hm (by omega) launch block thread
    obtain ⟨_,_,_,_,_,_,_,_,_,sent⟩ := B.sum_exit hp exit (by rw [bx,rank])
    obtain ⟨a,send,_⟩ := sent r hr w hw
    rw [call,bx,ln] at send
    exact ⟨a,send⟩

end Lachesis.AllReduce.Stall
