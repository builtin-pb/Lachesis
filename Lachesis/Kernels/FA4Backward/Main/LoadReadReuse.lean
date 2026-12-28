import Kernels.FA4Backward.Main.LoadReadArr
import Kernels.FA4Backward.Main.LoadReadFloor
import Kernels.FA4Backward.Ring.Exchange

/-! # Return path on the eleven loader words

Follow a local arm back to its empty test, an empty commit to
the issuer's full test, and the extra vote to rank one's full test.
These three edges also cover mixed-rank reuse. Kᵗ fills only once. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {H : History S} {pos : S.Thread → Nat → Nat}
  {w : Word} {a e : H.E} {i j k r c : Nat} {z : Feed} {b : Bool}
  {P : Ring.Plan Word H.E}

theorem Arr.prior (ha : Arr D H pos (.mb c (z.offset b)) i k a)
    (emb : ∀ ⦃t⦄, Active D t →
      (schedule (Main.actions D) (finish D) t).Embedding H t (Main.actions D t) (pos t))
    (ne : z ≠ .kt) :
    ∃ q, Wait D H pos (.mb (z.fromBlock b c k) (z.offset (!z.side b c k))) (Feed.phase (z.side b c k) i) q ∧
      H.X.Before q a := by
  obtain ⟨t,y,d,l,ticket,eq,_,eff⟩ := ha
  obtain ⟨rfl,peq⟩ := Word.mb.inj eq
  obtain ⟨rfl,rfl⟩ := Feed.index_eq peq
  obtain ⟨o,x,own,whereAt⟩ := eff.root
  have lt : z.pollAt (z.side b c k) D t i < z.postAt b D t c i k := by
    by_cases vote : (b && z.extra c k) = true
    · obtain ⟨rfl,ck⟩ := Bool.and_eq_true_iff.mp vote
      simp only [Feed.postAt,Feed.side,ck,Bool.true_and,Bool.not_true,
        ↓reduceIte,Feed.voteAt]
      split <;> omega
    have side : z.side b c k = b := by
      cases b <;> cases e : z.extra c k <;> simp [Feed.side,e] at vote ⊢
    rw [side,Feed.postAt,ite_eq_right vote]
    exact Nat.add_lt_add_left ticket.bounds.1 _
  have valid : z.Valid (z.side b c k) (work D t) i := by
    refine ⟨?_,fun eq => (ne eq).elim⟩
    split
    · exact ticket.turn.le
    exact ticket.turn
  obtain ⟨q,hq,before⟩ := poll_prior ticket.active ticket.role valid
    (emb ticket.active) own ((emb ticket.active).mono lt)
  rw [← ticket.blockEq]
  exact ⟨q,hq,hq.acquire.before H.ok before whereAt⟩

theorem Arr.reuse (ha : Arr D H pos w (i+1) k a)
    (emb : ∀ ⦃t⦄, Active D t →
      (schedule (Main.actions D) (finish D) t).Embedding H t (Main.actions D t) (pos t))
    (onWord : ∀ ⦃c p j r e⦄, p ∈ [0,8,16,24,32,40,48,56,304,312,320] →
      P.arr (.mb c p) j r e → Arr D H pos (.mb c p) j r e)
    (includeWait : ∀ ⦃w j r⦄, Wait D H pos w j r → P.wait w j r)
    (prev : P.Previous Word.mode H.X a) :
    ∃ q, P.wait w (i+1) q ∧ H.X.Before q a := by
  obtain ⟨z,b,c,rfl,ne⟩ : ∃ z : Feed, ∃ b c, w = .mb c (z.offset b) ∧ z ≠ .kt := by
    obtain ⟨t,z,b,c,ticket,eq,_⟩ := ha
    exact ⟨z,b,c,eq,fun kt => Nat.succ_ne_zero i (ticket.kt kt).2⟩
  let seen (d : Nat) (y : Bool) (m : Nat) :=
    ∃ q, P.wait (.mb d (z.offset y)) m q ∧ H.X.Before q a
  have step (d : Nat) (y : Bool) (j r : Nat) (s : seen d y (j+1))
      (bound : r < z.count y d j) :
      seen (z.fromBlock y d r) (!z.side y d r) (Feed.phase (z.side y d r) j) := by
    have lim : r < (Word.mode (.mb d (z.offset y)) j).slots := by
      rwa [z.slots y d j fun e => (ne e).elim]
    refine prev.hop s (Nat.lt_succ_self j) lim ?_
    intro x paid
    obtain ⟨q,hq,hx⟩ := (onWord (z.full_or_empty y fun e => (ne e).elim) paid).prior emb ne
    exact ⟨q,includeWait hq,hx⟩
  have arm (d j : Nat) (s : seen d true (j+1)) : seen d false j := by
    have r := step d true j 0 s (full_arm d z.ready j).1
    simpa only [Feed.fromBlock,Feed.side,Feed.extra_zero,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,↓reduceIte,Feed.phase] using r
  have back (d j : Nat) (s : seen d false (j+1)) :
      seen (if z.localWord then d else d-d%2) true (j+1) :=
    step d false j 0 s (by cases z <;> exact of_decide_eq_true rfl)
  have hear (d j : Nat) (s : seen (if z.localWord then d else d-d%2) true (j+1)) :
      seen d true (j+1) := by
    cases kind : z.localWord
    case true => simpa only [kind,↓reduceIte] using s
    simp only [kind,Bool.false_eq_true,↓reduceIte] at s
    rcases Nat.mod_two_eq_zero_or_one d with even|odd
    · rwa [even,Nat.sub_zero] at s
    have lo : (d-d%2)%2 = 0 := by omega
    have vote : z.extra (d-d%2) 1 := by simp [Feed.extra,lo,kind]
    have slot : 1 < z.count true (d-d%2) j := by
      simp only [Feed.count,Feed.nFull_eq,lo,kind,Bool.false_eq_true,↓reduceIte]
      omega
    have r := step (d-d%2) true j 1 s slot
    simpa only [Feed.fromBlock,Feed.side,vote,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,↓reduceIte,Feed.phase,show d-d%2+1 = d by omega] using r
  obtain ⟨q,test,before⟩ := ha.prior emb ne
  have heard : seen (z.fromBlock b c k) (!z.side b c k) (Feed.phase (z.side b c k) (i+1)) :=
    ⟨q,includeWait test,before⟩
  cases b
  · exact arm c (i+1) (hear c (i+1) heard)
  by_cases vote : z.extra c k = true
  · have r : seen (c+1) true (i+1+1) := by
      simpa only [Feed.fromBlock,Feed.side,vote,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,↓reduceIte,Feed.phase] using heard
    obtain ⟨kind,even,_⟩ := of_decide_eq_true (show decide (z.localWord = false ∧
      c%2 = 0 ∧ k = 1) = true from vote)
    have h := back (c+1) i (arm (c+1) (i+1) r)
    rw [ite_eq_right (show ¬ z.localWord = true by simp [kind]),
      show c+1-(c+1)%2 = c by omega] at h
    exact h
  have early : seen c false (i+1) := by
    simpa only [Feed.fromBlock,Feed.side,Bool.eq_false_iff.mpr vote,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,↓reduceIte,Feed.phase] using heard
  exact hear c i (back c i early)

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Arr.reuse
