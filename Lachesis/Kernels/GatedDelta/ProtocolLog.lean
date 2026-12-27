import Kernels.GatedDelta.ProtocolPrevious
import Kernels.GatedDelta.ProtocolLinks
import Kernels.FA4Causal.Ring.Plan

/-! # Reading a thread prefix against the mbarrier projection

The ordinary plan omits word 328. The walk supplies the positions of
arrivals and returned waits. Every projected earlier wait in a thread
that has reached a position must be present. A wait precedes the next
issue even where that issue's completion has no program-order edge. -/

namespace Lachesis.GatedDelta.Protocol

open Front Exec.Ring

def ordinary (x : MbWord) : Prop := x.channel ≠ .state ∨ x.back = false

structure Place (k : KLaunch) (c : Nat) where
  w : Nat
  lane : Nat
  elect : Bool
  i : Nat
  tick : Tick
  lt : lane < 32
  mem : listed k c w lane elect i tick

def Place.op {k : KLaunch} {c : Nat} (s : Place k c) := s.tick.op s.i (prior k c s.i)

structure Log (k : KLaunch) (c : Nat) {I : Ids} {E : Type}
    (G : Exec I E) (P : Plan MbWord E) where
  modes : P.mode = MbWord.mode
  skip : ∀ x, P.Active x → ordinary x
  atEvent : Place k c → E → Prop
  arrival : ∀ {x m p a}, P.arr x m p a →
    ∃ s, atEvent s a ∧ s.op = .arrive x m p
  query : ∀ {x m q}, P.wait x m q → ∃ s, atEvent s q ∧ s.op = .wait x m
  priorWait : ∀ {s a}, atEvent s a → ∀ {j t x m},
    listed k c s.w s.lane s.elect j t → Earlier j t s.i s.tick →
    t.op j (prior k c j) = .wait x m → ordinary x →
    ∃ r, P.wait x m r ∧ G.Before r a ∧ (s.tick.seat = none → G.po r a)

variable {k : KLaunch} {c : Nat} {I : Ids} {E : Type} {G : Exec I E} {P : Plan MbWord E}
    {s : Place k c} {x : MbWord} {m p : Nat} {a q : E}

def Passed (P : Plan MbWord E) (G : Exec I E) (x : MbWord) (m : Nat) (e : E) : Prop :=
  ∃ r, P.wait x m r ∧ G.Before r e

theorem Place.arrived (hs : s.op = .arrive x m p) :
    s.i < tasks k c ∧ s.tick ∈ body s.w s.lane s.elect (chunks k c s.i) ∧
    s.tick.seat = some p ∧ s.tick.channel.word s.tick.back (prior k c s.i + s.tick.j) = x ∧
    s.tick.channel.turn s.i (prior k c s.i + s.tick.j) s.tick.u = m := by
  have lt := (s.mem.update s.lt hs).1
  have hb := (s.mem.resolve_right (by rintro ⟨e,-⟩; omega)).2
  cases e : s.tick.seat <;> simp [op,Tick.op,e,Channel.take,Channel.give] at hs
  obtain ⟨rfl,rfl,rfl⟩ := hs
  exact ⟨lt,hb,rfl,rfl,rfl⟩

namespace Log

variable (L : Log k c G P)

include L in
theorem valid (x : MbWord) : (P.mode x).Valid := by rw [L.modes]; exact x.valid

include L in
theorem bounds (h : P.arr x m p a) : p < (P.mode x).slots := by
  obtain ⟨s,_,hs⟩ := L.arrival h
  rw [L.modes]
  exact (s.mem.update s.lt hs).2.2

include L in
theorem floor (h : P.wait x (m+2) q) (_ : (P.mode x).named = false) :
    ∃ r, P.wait x (m+1) r ∧ G.po r q := by
  obtain ⟨s,here,hs⟩ := L.query h
  have old := L.skip x ⟨q,.inr ⟨_,h⟩⟩
  obtain ⟨_,_,mem,lt,prev⟩ := previous s.mem s.lt hs old
  obtain ⟨r,hr,_,po⟩ := L.priorWait here mem lt prev old
  refine ⟨r,hr,po ?_⟩
  cases e : s.tick.seat with
  | none => rfl
  | some p => simp [Place.op,Tick.op,Channel.give,e] at hs

theorem before {y : Channel} {b : Bool} {u : Nat} (he : L.atEvent s a)
    (hi : s.i < tasks k c)
    (earlier : BeforeTick (body s.w s.lane s.elect (chunks k c s.i)) s.tick y b u)
    (old : y ≠ .state ∨ b = false) :
    Passed P G (y.word b (prior k c s.i+s.tick.j))
      (y.turn s.i (prior k c s.i+s.tick.j) u + if b then 0 else 1) a := by
  obtain ⟨t,ht,lt,hj,hx,hb,hu,none⟩ := earlier
  obtain ⟨r,hr,hb',_⟩ := L.priorWait he
    (x := y.word b (prior k c s.i+s.tick.j))
    (m := y.turn s.i (prior k c s.i+s.tick.j) u + if b then 0 else 1) (.inl ⟨hi,ht⟩) (.inr ⟨rfl,lt⟩)
    (by rw [Tick.op,none]; simp only [hj,hx,hb,hu,Channel.take]) old
  exact ⟨r,hr,hb'⟩

include L in
/-- A reached query for phase n+1 has a contributor in phase n.
If every such contributor has already passed the required query, that
query is in the past of the current event. -/
theorem through {y : MbWord} {n : Nat} (ih : P.Earlier G a)
    (hp : Passed P G y (n+1) a)
    (path : ∀ b, P.arr y n 0 b → Passed P G x m b) : Passed P G x m a := by
  obtain ⟨q,hq,lt⟩ := hp
  obtain ⟨b,hb,bq,_⟩ := ih _ _ _ hq lt n (by omega) 0 (Mode.valid_slots (L.valid y))
  obtain ⟨r,hr,rb⟩ := path b hb
  exact ⟨r,hr,rb.trans (bq.trans lt)⟩

include L in
theorem paired {y : Channel} {b : Bool} {j : Nat}
    (h : P.arr ⟨y,b,j⟩ m p a) (pair : y.paired) (ne : y ≠ .state) :
    Passed P G ⟨y,!b,j⟩ (m + if b then 1 else 0) a := by
  obtain ⟨s,he,hs⟩ := L.arrival h
  obtain ⟨hi,ht,seat,eq,rfl⟩ := s.arrived hs
  have before := (body_linked _ _ _ _ _ ht (by simp [seat])).1
  simp only [Channel.word,MbWord.mk.injEq] at eq
  obtain ⟨rfl,rfl,stage⟩ := eq
  have q := L.before he hi (before pair) (.inl ne)
  unfold Channel.word at q
  rw [stage] at q
  cases h : s.tick.back <;> simpa [h] using q

include L in
theorem paired_reuse (h : P.arr x (m+1) p a) (ih : P.Earlier G a)
    (pair : x.channel.paired) (ne : x.channel ≠ .state) : Passed P G x (m+1) a := by
  obtain ⟨y,b,j⟩ := x
  cases b
  · have r := L.paired h pair ne
    change Passed P G ⟨y,true,j⟩ (m+1) a at r
    exact L.through ih r fun _ hb => L.paired hb pair ne
  · have r := L.paired h pair ne
    change Passed P G ⟨y,false,j⟩ (m+1+1) a at r
    exact L.through ih r fun _ hb => L.paired hb pair ne

end Log
end Lachesis.GatedDelta.Protocol
