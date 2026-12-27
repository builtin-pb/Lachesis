import Kernels.GatedDelta.ProtocolSupply
import Kernels.GatedDelta.ProtocolState

/-! # Recovering the contributor of a requested phase

Decode its stage and phase into an absolute chunk (plus an initial
position per task for state). The previous phase of every query lies
inside the block's work, even on the final drain. -/

namespace Lachesis.GatedDelta.Protocol

open Front

def index (x : MbWord) (m : Nat) := m / turns x.channel * x.channel.depth + x.stage

variable {k : KLaunch} {c m p j i n u : Nat} {x : MbWord} {s : Place k c}

private theorem before_end {t : Tick} (h : t.Timed n)
    (sub : t.channel ≠ .state → t.u < turns t.channel)
    (eq : t.channel.turn i (j + t.j) t.u + (if t.back then 0 else 1) = m+1) :
    index (t.channel.word t.back (j+t.j)) m <
      j + i*extra t.channel + (n + extra t.channel) := by
  obtain ⟨r,l,y,b,v,seat⟩ := t
  obtain ⟨hj,hu,_⟩ := h
  cases y <;> cases b <;> simp [Channel.turn,Channel.depth,turns,extra,
    index,Channel.word] at sub eq hj hu ⊢ <;> omega

private theorem drain_end {t : Tick} {w : Nat} (h : t ∈ drain w)
    (eq : t.channel.turn i (j + t.j) t.u + (if t.back then 0 else 1) = m+1) :
    index (t.channel.word t.back (j+t.j)) m < j + i*extra t.channel := by
  obtain ⟨_,hb,hj,hu,_⟩ := drain_wait h
  rw [hu,hb] at eq
  cases y : t.channel <;> simp [y,Channel.turn,Channel.depth,turns,extra,
    index,Channel.word] at eq hj ⊢ <;> omega

theorem Place.required (hs : s.op = .wait x (m+1)) :
    index x m < offset k c x.channel (tasks k c) := by
  obtain ⟨none,_,_,phase⟩ := s.waiting hs
  have word : s.tick.channel.word s.tick.back (prior k c s.i + s.tick.j) = x := by
    simp only [Place.op,Tick.op,none,Channel.take,MbOp.wait.injEq] at hs
    exact hs.1
  subst x
  rcases s.mem with ⟨hi,ht⟩ | ⟨hi,ht⟩
  · have sub := body_recognized _ _ _ _ _ ht none
    have timed := ((body_span (w := s.w) s.lt _ (chunkPairs _ _ _)).every _ ht).2.2.1
    refine lt_of_lt_of_le ?_ (offset_order k c s.tick.channel (show s.i+1 ≤ tasks k c from hi))
    rw [offset_succ]
    exact before_end timed (fun ne => (sub (.inl ne)).2) phase
  · rw [← hi]
    exact drain_end ht phase

theorem Place.within {lead : Nat → Nat} (sel : s.Selected lead)
    (hs : s.op = .arrive x m p) :
    index x m < offset k c x.channel (tasks k c) := by
  obtain ⟨lt,_,_,eq,phase⟩ := s.arrived hs
  have sub := s.assigned hs sel
  have bound := s.turn hs
  subst x m
  refine lt_of_lt_of_le ?_ (offset_order k c s.tick.channel (show s.i+1 ≤ tasks k c from lt))
  rw [offset_succ]
  cases hy : s.tick.channel <;>
    simp [hy,index,turns,Channel.word,Channel.turn,Channel.depth,offset,extra]
      at sub bound ⊢ <;> omega

private theorem at_index (live : x.live)
    (hj : j < chunks k c i + extra x.channel)
    (eq : offset k c x.channel i + j = index x m) :
    ∃ d u, Uses (chunks k c i) x.channel x.back d u ∧
      x.channel.word x.back (prior k c i + d) = x ∧
      x.channel.turn i (prior k c i + d) u = m := by
  obtain ⟨y,b,r⟩ := x
  have hr : r < y.depth := live.1
  by_cases state : y = .state
  · subst y
    simp [offset,extra,index,turns,Channel.depth] at eq hj hr
    cases b
    · cases j with
      | zero => exact ⟨0,0,by simp [Uses],by simp [Channel.word,Channel.depth,Nat.mod_one]; omega,
          by simp [Channel.turn]; omega⟩
      | succ j => exact ⟨j,1,by simp [Uses]; omega,
          by simp [Channel.word,Channel.depth,Nat.mod_one]; omega,
          by simp [Channel.turn]; omega⟩
    · exact ⟨j,0,by simp [Uses]; omega,by simp [Channel.word,Channel.depth,Nat.mod_one]; omega,
        by simp [Channel.turn]; omega⟩
  · refine ⟨j,m % turns y,?_,?_,?_⟩ <;> cases y <;>
      simp [Uses,offset,extra,index,turns,Channel.turn,Channel.depth,Channel.word] at state eq hr hj ⊢ <;> omega

theorem provider {lead : Nat → Nat} (leadOK : ∀ w < 12, lead w < 32)
    (live : x.live) (hp : p < x.mode.slots)
    (lt : index x m < offset k c x.channel (tasks k c)) :
    ∃ s : Place k c, s.Selected lead ∧ s.op = .arrive x m p := by
  obtain ⟨i,hi,j,hj,eq⟩ := locate lt
  obtain ⟨d,u,use,word,phase⟩ := at_index live hj eq
  obtain ⟨w,hw,l,hl,r,mem⟩ := supplies leadOK (chunkPairs k c i) use live.2 hp
  exact ⟨⟨w,l,decide (l=lead w),i,post r d x.channel x.back p u,hl,.inl ⟨hi,mem⟩⟩,
    ⟨hw,rfl⟩,congrArg₂ (fun w m => MbOp.arrive w m p) word phase⟩

end Lachesis.GatedDelta.Protocol
