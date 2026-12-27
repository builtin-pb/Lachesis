import Kernels.GatedDelta.ProtocolCoverage
import Kernels.GatedDelta.ProtocolSchedule

/-! # The preceding parity query

For a query in a task or drain find the immediately preceding turn
through the same word. Locate its chunk by the block's chunk prefix.
The two products of one turn use the same stage. State has one more
delivery than there are chunks in a task. Only its return changes
observers and is treated separately. -/

namespace Lachesis.GatedDelta.Protocol
open Front

variable {k : KLaunch} {c w lane i j u n : Nat} {elect b : Bool} {x : Channel}
  {t : Tick} {m : Nat} {word : MbWord}

/-- Absolute index for a query on this channel. Only the state
includes task boundaries when counting chunks. -/
def offset (k : KLaunch) (c : Nat) (x : Channel) (i : Nat) : Nat :=
  prior k c i + i * extra x

theorem offset_succ (k : KLaunch) (c : Nat) (x : Channel) (i : Nat) :
    offset k c x (i+1) = offset k c x i + (chunks k c i + extra x) := by
  unfold offset; rw [prior, Nat.add_mul, Nat.one_mul]; omega

theorem locate {l : Nat} (h : n < offset k c x l) :
    ∃ i < l, ∃ j < chunks k c i + extra x, offset k c x i + j = n := by
  induction l with
  | zero => simp [offset,prior] at h
  | succ l ih =>
    by_cases lt : n < offset k c x l
    · obtain ⟨i,hi,r⟩ := ih lt
      exact ⟨i,by omega,r⟩
    · rw [offset_succ] at h
      exact ⟨l,by omega,n - offset k c x l,by omega,by omega⟩

def atIndex (x : Channel) (b : Bool) (n u : Nat) : MbOp :=
  .wait (x.word b n) (turns x * (n/x.depth) + u + if b then 0 else 1)

theorem Tick.atIndex {laneTask : Nat} (hs : t.seat = none) (hu : t.u < turns t.channel) :
    t.op laneTask (prior k c laneTask) =
      Protocol.atIndex t.channel t.back (offset k c t.channel laneTask + t.j) t.u := by
  obtain ⟨r,j,x,b,u,seat⟩ := t
  change seat = none at hs
  subst seat
  cases x <;> simp [Tick.op, Protocol.atIndex, Channel.take, Channel.word, Channel.depth,
    offset, extra, turns, Channel.turn] at hu ⊢
  all_goals omega

def Prev (x : Channel) (j' u' j u : Nat) : Prop :=
  (j' + x.depth = j ∧ u' + 1 = turns x ∧ u = 0) ∨ (j' = j ∧ u' + 1 = u)

theorem rewind (hu : u < turns x) (hq : atIndex x b n u = .wait word (m+2)) :
    ∃ n' u', Prev x n' u' n u ∧ u' < turns x ∧ atIndex x b n' u' = .wait word (m+1) := by
  by_cases first : u = 0
  · refine ⟨n-x.depth,turns x-1,?_,?_,?_⟩
    · cases x <;> cases b <;>
        simp [atIndex, Prev, Channel.word, Channel.depth, turns] at hu hq ⊢ <;> omega
    · cases x <;> decide
    · cases x <;> cases b <;>
        simp [atIndex, Channel.word, Channel.depth, turns] at hu hq ⊢ <;>
        obtain ⟨rfl,he⟩ := hq <;> simp <;> omega
  · refine ⟨n,u-1,.inr ⟨rfl,by omega⟩,by omega,?_⟩
    simp only [atIndex, MbOp.wait.injEq] at hq ⊢
    exact ⟨hq.1,by omega⟩

theorem Prev.cancel {j' u' : Nat} (h : Prev x (i+j') u' (i+j) u) :
    Prev x j' u' j u := by unfold Prev at *; omega

theorem Prev.cut {j' u' : Nat} (h : Prev x j' u' j u) (hu : u < turns x)
    (old : x ≠ .state ∨ b = false) :
    following x b j' u' = if b then backCut j u x else fullCut j u x := by
  rcases h with ⟨rfl,hu',rfl⟩ | ⟨rfl,rfl⟩
  · cases x <;> cases b <;> simp [following, nextCut, turns] at old hu' ⊢ <;>
      omega
  · cases x <;> cases b <;> simp [following, nextCut, turns] at old hu ⊢ <;>
      first | omega | (rw [show u' = 0 by omega]; rfl)

theorem previous (ht : listed k c w lane elect i t) (hl : lane < 32)
    (hq : t.op i (prior k c i) = .wait word (m+2))
    (ordinary : word.channel ≠ .state ∨ word.back = false) :
    ∃ l s, listed k c w lane elect l s ∧ Earlier l s i t ∧
      s.op l (prior k c l) = .wait word (m+1) := by
  have hs : t.seat = none := by
    cases he : t.seat with
    | none => rfl
    | some p => simp [Tick.op,he,Channel.give] at hq
  have old : t.channel ≠ .state ∨ t.back = false := by
    simp only [Tick.op, hs, Channel.take, Channel.word, MbOp.wait.injEq] at hq
    obtain ⟨rfl,_⟩ := hq
    exact ordinary
  have recognized : t.Recognized (observers w) := by
    rcases ht with ⟨_,ht⟩ | ⟨_,ht⟩
    · exact body_recognized _ _ _ _ _ ht
    · exact drain_recognized _ _ ht
  obtain ⟨watch,hu⟩ := recognized hs old
  rw [Tick.atIndex hs hu] at hq
  obtain ⟨n',u',pr,hu',next⟩ := rewind hu hq
  have preceding : ∃ l ≤ i, l < tasks k c ∧ ∃ j' < chunks k c l + extra t.channel,
      offset k c t.channel l + j' = n' := by
    rcases ht with ⟨hi,ht⟩ | ⟨rfl,ht⟩
    · have hj := ((body_span (w := w) hl elect (chunkPairs _ _ _)).every _ ht).2.2.1.1
      have bound : n' < offset k c t.channel (i+1) := by
        rw [offset_succ]
        have h := t.channel.depth_pos
        unfold Prev at pr
        rcases hj with lt | ⟨e,eq,_⟩
        · omega
        · have : extra t.channel = 1 := by rw [e]; rfl
          omega
      obtain ⟨l,h,r⟩ := locate bound
      exact ⟨l,by omega,by omega,r⟩
    · have d := drain_wait ht
      have bound : n' < offset k c t.channel (tasks k c) := by
        have dj := d.2.2.1
        have du := d.2.2.2.1
        unfold Prev at pr
        omega
      obtain ⟨l,h,r⟩ := locate bound
      exact ⟨l,h.le,h,r⟩
  obtain ⟨l,le,lt,j',hj',rfl⟩ := preceding
  obtain ⟨s,mem,hj,hx,hb,sub,none,rank⟩ :=
    coverage (elect := elect) (lane := lane) (chunkPairs _ _ _) watch hj' hu'
  refine ⟨l,s,.inl ⟨lt,mem⟩,?_,?_⟩
  · rcases le.eq_or_lt with rfl | less
    · have ht' := ht.resolve_right (by rintro ⟨e,-⟩; omega)
      have cut := ((body_span (w := w) hl elect (chunkPairs _ _ _)).every _ ht'.2).2.2.1.2.2.2
      simp only [hs,↓reduceIte] at cut
      rw [pr.cancel.cut hu old] at rank
      exact .inr ⟨rfl,rank.trans_le cut⟩
    · exact .inl less
  · rw [Tick.atIndex none (by rw [sub,hx]; exact hu'), hj,hx,hb,sub]
    exact next

end Lachesis.GatedDelta.Protocol
#print axioms Lachesis.GatedDelta.Protocol.previous
