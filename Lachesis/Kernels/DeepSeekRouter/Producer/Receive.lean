import Kernels.DeepSeekRouter.Producer.Token
import Kernels.DeepSeekRouter.Producer.Contains
import Kernels.DeepSeekRouter.Producer.Length

/-! # Recover the data used by each lane from its own read events -/

namespace Lachesis.Router.Producer.Token
open Front Flow

variable {g : Gate} {k : KLaunch} {r : Nat} {S : Launches}

def published (W : Token g k S r) (sums : Nat → Nat) (n : Nat) :=
  if n < 256 then W.value n else if n < 512 then W.score (n-256) else sums (n-512)

set_option maxHeartbeats 700000 in
theorem received (W : Token g k S r) (sums : Nat → Nat)
    (bias : ∀ i < 256, (W.d i).phase.scores.correctionReply = .num (Router.bias k i))
    (gate : ∀ i < 256, (W.d i).phase.scores.logitReply = .num (gateWord g k r i))
    (joined : ∀ i < 256, ∀ m < rounds (W.lane i), ∀ q : Fin 32,
      ((W.d i).told m).ins q = some ⟨site g m,(W.d (i/32*32+q.val)).offer m⟩)
    (elected : ∀ j < 8, ∃ i < 256,
      i/32 = j ∧ isLeader (W.lane i) ∧ (W.d i).phase.sum = sums j)
    (saved : ∀ i, ∀ hi : i < 8, (W.choice i (by omega)).expert = stored (W.choice i (by omega)) i)
    (shared : ∀ i < 32, ∀ j n v, (W.d i).meetAt 6 < j → n < 520 →
      (j,read (sharedWord (S:=S) (W.lane i) n) v) ∈ (W.d i).events →
        v = .num (W.published sums n)) : W.Received sums := by
  have hl (i : Nat) (hi : i < 32) : Producer.lane (W.lane i) = i := by
    unfold Producer.lane
    rw [W.thread _ (by omega),Nat.mod_eq_of_lt hi]
  refine ⟨bias,gate,joined,elected,?_,?_,saved,?_⟩
  · intro i hi
    have h : i < 32 := by omega
    have ev := (W.d i).has_group (W.zero i h) (by rw [hl i h]; exact hi)
    rw [hl i h] at ev
    have reply := shared i h _ _ _ (by rw [Trace.meetAt_bar]; unfold Trace.start; omega)
      (by omega) ev
    simpa [choice,published,show ¬512+i<256 by omega] using reply
  · intro i hi
    let t := W.lane i
    let d := W.d i
    let z := W.choice i hi
    let j := Trace.start g k t
    let a := gatherAt t j
    have early : d.meetAt 6 < getA a := by
      rw [d.meetAt_bar]
      unfold getA a gatherAt groupsAt j Trace.start t
      split <;> omega
    have b : d.meetAt 6 < getB z.groups a := by unfold getB nextMember; split <;> omega
    have c : d.meetAt 6 < getC z.groups a := by unfold getC nextMember; split <;> omega
    have e : d.meetAt 6 < getD z.groups a := by unfold getD nextMember; split <;> omega
    have one (p : Pair) (y : Member p) (u : Nat) (h : d.meetAt 6 < u)
        (mem : ∀ x ∈ y.events (S:=S) t u, x ∈ z.members.events g a) :
        W.member i p y := by
      intro hp
      have hm : (u+11,read (sharedWord (S:=S) t (256+memberId t p)) y.reply) ∈ y.events (S:=S) t u :=
        by rw [Member.events,ite_eq_left hp]; exact List.mem_singleton_self _
      have ev := d.has_member (W.zero i hi) (mem _ hm)
      have he : memberId t p = 32*p.value+i := by unfold memberId t; rw [hl i hi]
      have reply := shared i hi _ _ _ (Nat.lt_of_lt_of_le h (Nat.le_add_right _ 11))
        (by omega) ev
      rw [published,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left,he] at reply
      exact reply
    exact ⟨one _ z.members.u _ early (by intro x hx; unfold t at hx; simp [Gather.events,hx]),
      one _ z.members.v _ b (by intro x hx; unfold t at hx; simp [Gather.events,hx]),
      one _ z.members.w _ c (by intro x hx; unfold t at hx; simp [Gather.events,hx]),
      one _ z.members.x _ e (by intro x hx; unfold t at hx; simp [Gather.events,hx])⟩
  · intro i hi hx
    have h : i < 32 := by omega
    have hb : Producer.lane (W.lane i) < 8 := by rw [hl i h]; exact hi
    have ev := (W.d i).has_sigmoid (W.zero i h) hb
    have ord := (W.d i).after_barrier (W.zero i h) hb
    have reply := shared i h _ _ _ (ord.1.trans ord.2.1) (hx.trans (by decide)) ev
    rw [published,ite_eq_left hx] at reply
    exact reply

#print axioms received
end Lachesis.Router.Producer.Token
