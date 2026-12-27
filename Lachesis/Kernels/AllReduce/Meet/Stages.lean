import Kernels.AllReduce.Meet.Cases
import Kernels.AllReduce.Meet.Aligned

/-! # Offers at the twelve norm meetings

The first stage offers a value and increments a counter. The second waits for the warp. A block barrier continues in further stages on a different word. -/

namespace Lachesis.AllReduce.Meet
open Front Warp

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread} {rc : Record}
  {i m b x : Nat} {y : Told} {P : H.Prefix t}

def Stages (t : S.Thread) (m x : Nat) (y : Told) (r : Record) : Prop :=
  ∃ z, r = ⟨Norm.rendezvous (S:=S) t m x y ++ z,[]⟩ ∧
    ∀ s ∈ z, ∀ a ∈ s, a = .fail ∨ ∃ v d, a = .acc v ∧ v.fp = [(S.prog.env t).bar d]

theorem barrier :
    Stages (S:=S) t m (if m=0 then (1 : Fin 16) else 0).val y (Norm.barrier (S:=S) t m y) := by
  unfold Norm.barrier
  dsimp only
  refine ⟨_,rfl,?_⟩
  intro s hs a ha
  unfold barEvs at hs
  rcases List.mem_append.mp hs with h|h
  · cases List.mem_singleton.mp h; cases List.mem_singleton.mp ha; exact .inr ⟨_,_,rfl,rfl⟩
  split at h
  · cases List.mem_singleton.mp h; cases List.mem_singleton.mp ha; exact .inr ⟨_,_,rfl,rfl⟩
  · contradiction

theorem exchange :
    Stages (S:=S) t m (x%2^32) y (Norm.exchange (S:=S) t m b x y) := by
  unfold Norm.exchange
  split
  · exact ⟨[],rfl,by simp⟩
  · exact ⟨[[.fail]],rfl,by simp⟩

namespace Stages

theorem at_offer (h : Stages (S:=S) t m x y rc) :
    MeetR rc ((S.prog.env t).meet full m) ⟨site (t.2.2.val/32) m,x⟩ y.ins := by
  obtain ⟨z,rfl,_⟩ := h
  exact ⟨0,0,rfl⟩

theorem arrival (h : Stages (S:=S) t m x y rc) :
    rc.Has 0 (.acc ⟨[(S.prog.env t).meet full m],.rmw .weak .rendezvousArrive none (y.own 0)⟩) := by
  obtain ⟨z,rfl,_⟩ := h
  exact ⟨1,rfl⟩

theorem wait (h : Stages (S:=S) t m x y rc) :
    rc.Has 1 (.acc ⟨[(S.prog.env t).meet full m],.read .weak (.wait (.reached 32)) (y.own 1)⟩) := by
  obtain ⟨z,rfl,_⟩ := h
  exact ⟨0,rfl⟩

theorem safe (h : Stages (S:=S) t m x y rc) (hn : 8 ≤ t.1.val%16)
    (exp : Expected (t.2.2.val/32) m ⟨site (t.2.2.val/32) m,x⟩) : Regular (S:=S) t rc := by
  intro l o ins hm
  obtain ⟨z,rfl,hz⟩ := h
  refine ⟨(by intro bad; cases bad), hn, m, ?_⟩
  obtain ⟨s,hs,hx⟩ := hm.mem
  rcases List.mem_append.mp hs with first|later
  · simp [Norm.rendezvous] at first
    rcases first with rfl|rfl <;> simp at hx
    obtain ⟨rfl,rfl,rfl⟩ := hx
    exact ⟨rfl,exp⟩
  · rcases hz s later _ hx with h|⟨_,_,h,_⟩ <;> contradiction

end Stages

private theorem live_lt {n k rs} (w : P.toTrack.Walk 0 n (S.prog.env t).code.length k [] rs)
    (live : ¬Exited (S.prog.env t) (P.state i)) (hi : i ≤ P.cut) : i < n := by
  rcases (hi.trans (P.upper w)).lt_or_eq with h|rfl
  · exact h
  exact (live (by rw [Exited,w.here.pc,List.getElem?_eq_none (by omega)])).elim

theorem plans {paths : ∀ t, H.Prefix t} (K : History.PushPlans paths)
    (N : History.NormPlans paths) (t : S.Thread) : Ordered (paths t) := by
  intro i live hi
  rcases lt_or_ge (t.1.val%16) 8 with hp|hn
  · exact (push (K t hp) (live_lt (K t hp).walk live hi)).elim other_ok quiet_ok
  let n := N t hn
  cases classify n rfl (live_lt (n.front.join n.back) live hi) with
  | plain h => exact other_ok h
  | poll h => exact quiet_ok (n.result.quiet _ _ h)
  | count _ eq | sync _ eq =>
    rw [eq]
    exact barrier.safe hn (by simp [Expected])
  | store _ _ eq | fetch _ _ eq =>
    rw [eq]
    apply quiet
    simp [Norm.subtotal,Norm.fetched,writeVec,readVec]
  | slide h =>
    obtain ⟨m,b,x,y,lo,hi,ne,eq⟩ := h
    rw [eq]
    exact exchange.safe hn ⟨hi,rfl,by omega,by omega⟩

#print axioms plans

end Lachesis.AllReduce.Meet
