import Kernels.GatedDelta.ProtocolLog

/-! # The state and the four one-way deliveries

The four deliveries share a return path. S has heard the updated
state before reusing any of the four stages. The issuer B waited for
all four before issuing that update. Conversely, before B's update it
has received the rounded state from S, after S's wait for the preceding
state. These steps use execution precedence alone. They do not pass a
release through an MMA commit. -/

namespace Lachesis.GatedDelta.Protocol
open Front Exec.Ring

variable {k : KLaunch} {c i j l r : Nat} {x : Channel}

theorem offset_order (k : KLaunch) (c : Nat) (x : Channel) : Monotone (offset k c x) :=
  monotone_nat_of_le_succ fun i => by rw [offset_succ]; omega

theorem locate_unique (hj : j < chunks k c i + extra x) (hr : r < chunks k c l + extra x)
    (eq : offset k c x i + j = offset k c x l + r) : i = l ∧ j = r := by
  rcases lt_trichotomy i l with lt | rfl | gt
  · have h := offset_order k c x (show i + 1 ≤ l from lt)
    rw [offset_succ] at h
    omega
  · exact ⟨rfl,by omega⟩
  · have h := offset_order k c x (show l + 1 ≤ i from gt)
    rw [offset_succ] at h
    omega

theorem one_depth (h : x.paired = false) : x.depth = 1 ∧ extra x = 0 ∧
    ∀ i n u, x.turn i n u = n := by
  cases x <;> simp [Channel.paired, Channel.depth, extra, Channel.turn] at h ⊢

theorem one_link (h : x.paired = false) (t : Tick) (xs : List Tick)
    (a : BeforeTick xs t .rounded false 0 ∧ BeforeTick xs t .residual false 0 ∧
      BeforeTick xs t .correction false 0 ∧ BeforeTick xs t .decayed false 0) :
    BeforeTick xs t x false 0 := by
  cases x <;> simp [Channel.paired] at h <;> tauto

variable {I : Ids} {E : Type} {G : Exec I E} {P : Plan MbWord E} {s : Place k c}
    {m p : Nat} {a : E}

theorem Place.turn {y : MbWord} (hs : s.op = .arrive y m p) :
    s.tick.j < chunks k c s.i ∧ s.tick.u < 2 ∨
    y.channel = .state ∧ s.tick.j = chunks k c s.i ∧ s.tick.u = 0 := by
  obtain ⟨_,_,_,rfl,_⟩ := s.arrived hs
  have h := (s.mem.update s.lt hs).2.1
  exact h.1.imp_left (fun hj => ⟨hj,h.2.1⟩)

namespace Log
variable (L : Log k c G P)

/-- S's previous wait at a task boundary. -/
theorem earlierState (he : L.atEvent s a) (lo : 4 ≤ s.w) (hi : s.w < 8)
    (here : s.i < tasks k c) (prev : i < s.i) (hj : j ≤ chunks k c i) :
    Passed P G ⟨.state,false,0⟩ (prior k c i + j + i + 1) a := by
  have watch : (Channel.state,false) ∈ observers s.w := by
    simp [observers, not_lt.mpr lo,hi]
  obtain ⟨t,ht,eq,x,b,sub,none,_⟩ := coverage (elect := s.elect) (lane := s.lane)
    (chunkPairs k c i) watch (show j < chunks k c i + extra .state from Nat.lt_succ_of_le hj)
    (show 0 < turns .state by decide)
  have shape : t.op i (prior k c i) =
      .wait ⟨.state,false,0⟩ (prior k c i + j + i + 1) := by
    simp [Nat.mod_one,Tick.op,none,eq,x,b,sub,Channel.take,Channel.word,Channel.depth,Channel.turn]
  obtain ⟨r,hr,rb,_⟩ := L.priorWait he (.inl ⟨prev.trans here,ht⟩) (.inl prev)
    shape (.inr rfl)
  exact ⟨r,hr,rb⟩

include L in
/-- Any one-way delivery has the input state's acquisition behind it. -/
theorem inputState (hy : x.paired = false) (hj : j < chunks k c i)
    (h : P.arr ⟨x,false,0⟩ (prior k c i+j) p a) :
    Passed P G ⟨.state,false,0⟩ (prior k c i + j + i + 1) a := by
  obtain ⟨s,he,hs⟩ := L.arrival h
  obtain ⟨hi,ht,seat,eq,phase⟩ := s.arrived hs
  have g := (body_linked _ _ _ _ _ ht (by simp [seat])).2.2.2
  have live := s.turn hs
  have name : s.tick.channel = x := congrArg MbWord.channel eq
  obtain ⟨_,_,_,priorWait⟩ := g (name ▸ hy)
  have hstate := L.before he hi priorWait (.inr rfl)
  have ne : x ≠ .state := by intro e; rw [e] at hy; contradiction
  obtain ⟨lt,_⟩ := live.resolve_right fun a => ne a.1
  rw [name,(one_depth hy).2.2] at phase
  have index := locate_unique (x := x) (k := k) (c := c) (i := s.i) (l := i)
    (j := s.tick.j) (r := j) (by omega) (by omega)
    (by simp [offset,(one_depth hy).2.1,phase])
  simpa [Nat.mod_one,Channel.word,Channel.depth,Channel.turn,index.1,index.2] using hstate

include L in
/-- The update of a state has all four acquisitions behind it. Only B
can publish at the noninitial index of a task. -/
theorem updateState (hy : x.paired = false) (hj : j < chunks k c i)
    (h : P.arr ⟨.state,false,0⟩ (prior k c i + j + i + 1) p a) :
    Passed P G ⟨x,false,0⟩ (prior k c i+j+1) a := by
  obtain ⟨s,he,hs⟩ := L.arrival h
  obtain ⟨hi,ht,seat,eq,phase⟩ := s.arrived hs
  have g := body_linked _ _ _ _ _ ht (by simp [seat])
  have live := s.turn hs
  have name : s.tick.channel = .state := congrArg MbWord.channel eq
  have fwd : s.tick.back = false := congrArg MbWord.back eq
  rw [name] at phase
  change prior k c s.i + s.tick.j + s.i + s.tick.u = _ at phase
  have index := locate_unique (x := .state) (k := k) (c := c) (i := s.i) (l := i)
    (j := s.tick.j+s.tick.u) (r := j+1) (by simp [extra];omega)
    (by simp [extra]; omega) (by simp [offset,extra]; omega)
  have one : s.tick.u = 1 := by
    by_cases zero : s.tick.u = 0
    · have := (g.2.1 name fwd zero).2.2
      omega
    · omega
  have eql : s.tick.j = j := by omega
  have old : x ≠ .state := by intro e; rw [e] at hy; contradiction
  have path := L.before he hi (one_link hy _ _ (g.2.2.1 name fwd one)) (.inl old)
  simpa [Nat.mod_one,Channel.word,(one_depth hy).1,(one_depth hy).2.2,index.1,eql] using path

include L in
/-- Consecutive updates, including changes of task. -/
theorem state_reuse (h : P.arr ⟨.state,false,0⟩ (m+1) p a) (ih : P.Earlier G a) :
    Passed P G ⟨.state,false,0⟩ (m+1) a := by
  obtain ⟨s,he,hs⟩ := L.arrival h
  obtain ⟨hi,ht,seat,eq,phase⟩ := s.arrived hs
  have g := body_linked _ _ _ _ _ ht (by simp [seat])
  have live := s.turn hs
  have name : s.tick.channel = .state := congrArg MbWord.channel eq
  have fwd : s.tick.back = false := congrArg MbWord.back eq
  rw [name] at phase
  change prior k c s.i + s.tick.j + s.i + s.tick.u = _ at phase
  by_cases zero : s.tick.u = 0
  · obtain ⟨w,_,j⟩ := g.2.1 name fwd zero
    have pos : 0 < s.i := by
      by_contra! hz
      rw [show s.i = 0 by omega,prior] at phase
      omega
    let i := s.i-1
    have prev : i < s.i := by unfold i; omega
    have q := L.earlierState he (by omega) (by omega) hi prev (le_refl _)
    have e : s.i = i+1 := by unfold i; omega
    rw [e,prior] at phase
    convert q using 1
    omega
  · have one : s.tick.u = 1 := by omega
    have hj : s.tick.j < chunks k c s.i := by omega
    have seen := L.before he hi (g.2.2.1 name fwd one).1 (.inl (by decide))
    simp [Nat.mod_one,Channel.word,Channel.depth,Channel.turn] at seen
    refine L.through ih seen ?_
    intro b hb
    have h' := L.inputState (x := .rounded) rfl hj hb
    convert h' using 1
    omega

include L in
/-- Each of the four next deliveries follows the updated state for
the preceding chunk, even across a boundary between tasks. -/
theorem one_reuse {b : Bool} (why : x.paired = false)
    (h : P.arr ⟨x,b,r⟩ (m+1) p a) (ih : P.Earlier G a) :
    Passed P G ⟨x,b,r⟩ (m+1) a := by
  obtain ⟨s,he,hs⟩ := L.arrival h
  obtain ⟨hi,ht,seat,eq,phase⟩ := s.arrived hs
  have name : s.tick.channel = x := congrArg MbWord.channel eq
  have side : s.tick.back = b := congrArg MbWord.back eq
  have front : b = false := by
    have pair := (s.mem.typed s.lt).1
    rw [name,side,why] at pair
    cases b <;> simp_all
  rw [front]
  have small : r = 0 := by
    have st := congrArg MbWord.stage eq
    simpa [Nat.mod_one,Channel.word,name,(one_depth why).1] using st.symm
  subst r
  have ne : x ≠ .state := by intro e; rw [e] at why; contradiction
  have current := ((s.turn hs).resolve_right fun a => ne a.1).1
  have g := (body_linked _ _ _ _ _ ht (by simp [seat])).2.2.2 (name ▸ why)
  obtain ⟨lo,up,_,before⟩ := g
  rw [name,(one_depth why).2.2] at phase
  have prev : m < offset k c x (s.i+1) := by
    simp [offset,prior,(one_depth why).2.1]
    omega
  obtain ⟨i,le,j,hj,n⟩ := locate prev
  simp [offset,(one_depth why).2.1] at n hj
  have ready : Passed P G ⟨.state,false,0⟩ (prior k c i + j + i + 1 + 1) a := by
    rcases (Nat.le_of_lt_succ le).eq_or_lt with same | less
    · have q := L.before he hi before (.inr rfl)
      simp [Nat.mod_one,Channel.word,Channel.depth,Channel.turn] at q
      subst i
      convert q using 1
      omega
    · have q := L.earlierState he lo up hi less (show j+1 ≤ chunks k c i from hj)
      convert q using 1
      omega
  refine L.through ih ready ?_
  intro v hv
  rw [← n]
  exact L.updateState why hj hv

include L in
theorem reuse {y : MbWord} (h : P.arr y (m+1) p a) (ih : P.Earlier G a) :
    ∃ q, P.wait y (m+1) q ∧ G.Before q a := by
  obtain ⟨x,b,r⟩ := y
  by_cases state : x = .state
  · subst x
    have old := L.skip _ ⟨_,.inl ⟨_,_,h⟩⟩
    simp [ordinary] at old
    subst b
    obtain ⟨s,_,hs⟩ := L.arrival h
    have eq := (s.arrived hs).2.2.2.1
    have name : s.tick.channel = .state := congrArg MbWord.channel eq
    have st := congrArg MbWord.stage eq
    simp [Nat.mod_one,Channel.word,name,Channel.depth] at st
    subst r
    exact L.state_reuse h ih
  cases paired : x.paired with
  | true => exact L.paired_reuse h ih paired state
  | false => exact L.one_reuse paired h ih

end Log
end Lachesis.GatedDelta.Protocol
#print axioms Lachesis.GatedDelta.Protocol.Log.reuse
#print axioms Lachesis.GatedDelta.Protocol.Log.floor
