import Kernels.GatedDelta.ProtocolRanks

/-! # A common order for all six roles -/

namespace Lachesis.GatedDelta.Protocol
open Front

variable {k : KLaunch} {c w lane i j : Nat} {elect : Bool} {s t : Tick}

def listed (k : KLaunch) (c w lane : Nat) (elect : Bool) (i : Nat) (t : Tick) : Prop :=
  (i < tasks k c ∧ t ∈ body w lane elect (chunks k c i)) ∨
    (i = tasks k c ∧ t ∈ drain w)

def Earlier (i : Nat) (s : Tick) (j : Nat) (t : Tick) : Prop :=
  i < j ∨ i = j ∧ s.rank < t.rank

theorem Earlier.trans {l : Nat} {u : Tick} (h : Earlier i s j t) (g : Earlier j t l u) :
    Earlier i s l u := by unfold Earlier at *; omega

theorem Earlier.irrefl (i : Nat) (s : Tick) : ¬Earlier i s i s := by simp [Earlier]

theorem drain_ordered (w : Nat) : Increasing (drain w) := by
  unfold drain
  split_ifs <;> simp [sweep, wait, Channel.depth, List.range_succ, Increasing]

theorem drain_wait (ht : t ∈ drain w) :
    t.seat = none ∧ t.back = true ∧ t.j < t.channel.depth ∧
      t.u = 0 ∧ t.Typed := by
  unfold drain at ht
  split_ifs at ht <;>
    simp [sweep, Channel.depth, List.range_succ] at ht
  all_goals repeat' rcases ht with rfl | ht
  all_goals simp [wait, Tick.Typed, Channel.depth, Channel.paired]

theorem chunkPairs (k : KLaunch) (c i : Nat) : chunks k c i % 2 = 0 := by
  unfold chunks; omega

theorem listed.typed (h : listed k c w lane elect i t) (hl : lane < 32) : t.Typed := by
  rcases h with ⟨_,h⟩ | ⟨_,h⟩
  · exact ((body_span (w := w) hl elect (chunkPairs _ _ _)).every _ h).2.2.2
  · exact (drain_wait h).2.2.2.2

theorem listed.update (h : listed k c w lane elect i t) (hl : lane < 32)
    {x m p} (ha : t.op i (prior k c i) = .arrive x m p) :
    i < tasks k c ∧ t.Timed (chunks k c i) ∧ p < x.mode.slots := by
  have g := (h.typed hl).2
  have shape : ∃ p', t.seat = some p' := by
    cases he : t.seat with
    | none => simp [Tick.op, he, Channel.take] at ha
    | some p' => exact ⟨_, rfl⟩
  obtain ⟨p',e⟩ := shape
  obtain ⟨hi,ht⟩ := h.resolve_right (by
    rintro ⟨_,ht⟩
    rw [(drain_wait ht).1] at e
    contradiction)
  simp only [Tick.op, e, Channel.give, MbOp.arrive.injEq] at ha
  obtain ⟨rfl,_,rfl⟩ := ha
  exact ⟨hi,((body_span (w := w) hl elect (chunkPairs _ _ _)).every _ ht).2.2.1,g p' e⟩

theorem orderedPrior (k : KLaunch) (c : Nat) : Monotone (prior k c) :=
  monotone_nat_of_le_succ fun i => by rw [prior]; omega

/-- An update of any required phase, not just the immediately preceding
one, is earlier than the query that needs it. Together with `body_span`
and `drain_ordered` this ranks blocking dependencies independently of the
relative progress of the warps. -/
theorem dependency {w' lane' : Nat} {elect' : Bool} {x m p n}
    (hs : listed k c w lane elect i s) (hl : lane < 32)
    (ht : listed k c w' lane' elect' j t) (hl' : lane' < 32)
    (ha : s.op i (prior k c i) = .arrive x m p)
    (hq : t.op j (prior k c j) = .wait x n)
    (needed : m < n) : Earlier i s j t := by
  obtain ⟨hi,si,_⟩ := hs.update hl ha
  rcases ht with ⟨hj,hb⟩ | ⟨rfl,-⟩
  · have tj := ((body_span (w := w') hl' elect' (chunkPairs _ _ _)).every _ hb).2.2.1
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact .inl lt
    · exact .inr ⟨rfl,near si tj ha hq needed⟩
    have sep := orderedPrior k c (show j+1 ≤ i from gt)
    rw [prior] at sep
    cases h : s.seat <;> simp [Tick.op, h, Channel.give, Channel.take] at ha
    cases g : t.seat <;> simp [Tick.op, g, Channel.give, Channel.take] at hq
    obtain ⟨rfl,rfl,rfl⟩ := ha
    obtain ⟨hw,rfl⟩ := hq
    have := far tj si gt sep hw
    split_ifs at needed <;> omega
  · exact .inl hi

end Lachesis.GatedDelta.Protocol
#print axioms Lachesis.GatedDelta.Protocol.dependency
