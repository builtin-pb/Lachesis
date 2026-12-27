import Kernels.DeepSeekRouter.Producer.Offers
import Mathlib.Tactic.IntervalCases

/-! # Event classification

This type lists the exact store sites. The only reads after barrier zero
other than arguments are group scores, members of selected groups, the
lane's own private word and its selected sigmoid. -/

namespace Lachesis.Router.Producer
open Front Flow

variable {g : Gate} {k : KLaunch} {S : Launches} {t : S.Thread}

def savedAt (r : Groups t) (j i : Nat) :=
  (if i < 4 then lowAt r j else highAt r j) + 12 + 18*(i%4)

def probeReadAt (r : Groups t) (j : Nat) := probeStart r j + 3*lane t + 2

def stored (r : Decision g t) (i : Nat) :=
  ([r.low.a,r.low.b,r.low.c,r.low.d,r.high.a,r.high.b,r.high.c,r.high.d].getD i r.low.a).value

namespace Trace

inductive Actual (d : Trace g k t) : Nat → Record → Prop where
  | field (i o n v : Nat) (hn : n = 1 ∨ n = 4 ∨ n = 8)
      (hal : o % n = 0) (he : o+n ≤ 224) (hv : Router.field k o n = v) :
      Actual d i (param (S:=S) g t o n v)
  | pair (i o x y : Nat) (hal : o%8 = 0) (he : o+8 ≤ 224)
      (hx : Router.field k o 4 = x) (hy : Router.field k (o+4) 4 = y) :
      Actual d i (pairParam (S:=S) g t o 4 x y)
  | bias : Actual d 35 (read (arrayBytes (S:=S) k t .bias (4*tid t) 4) d.phase.scores.correctionReply)
  | clear1 (h : slot t < 512) : Actual d 70 (clear (S:=S) k t (slot t))
  | clear2 (h : slot t < 512) (hn : rows k = 1) (hi : slot t < 256) :
      Actual d 78 (clear (S:=S) k t (slot t + 256))
  | wait : Actual d (afterClear k t+3) gridWait
  | logits : Actual d (afterClear k t+14)
      (read (logitBytes (S:=S) g k t) d.phase.scores.logitReply)
  | raw : Actual d (tanhAt g k t+6) (write (sharedWord (S:=S) t (tid t)) d.phase.scores.v)
  | score : Actual d (tanhAt g k t+13) (write (sharedWord (S:=S) t (256+tid t)) d.phase.scores.score)
  | sum (e : isLeader t) : Actual d (electionAt g k t+17)
      (write (sharedWord (S:=S) t (512+group t)) d.phase.sum)
  | meet (m : Nat) (hm : m < rounds t) : Actual d (d.meetAt m) (d.meetRecord m)
  | groupRead (h : group t = 0) (hl : lane t < 8) : Actual d (start g k t+7)
      (read (sharedWord (S:=S) t (512+lane t)) (d.detail h).groups.reply)
  | member (h : group t = 0) (i e : Nat) (v : Val) (hi : d.meetAt 14 < i) (he : e < 256) :
      Actual d i (read (sharedWord (S:=S) t (256+e)) v)
  | save (h : group t = 0) (n : Nat) (hn : n < 8) :
      Actual d (savedAt (d.detail h).groups (start g k t) n)
        (write (localWord (S:=S) t n) (stored (d.detail h) n))
  | restore (h : group t = 0) (hl : lane t < 8) :
      Actual d (probeReadAt (d.detail h).groups (start g k t))
        (read (localWord (S:=S) t (lane t)) (.num (d.detail h).expert))
  | sigmoid (h : group t = 0) (hl : lane t < 8) :
      Actual d (sigAt (d.detail h).groups (start g k t)+6)
        (read (sharedWord (S:=S) t (d.detail h).expert) (d.detail h).reply)
  | packedLo (h : group t = 0) (hl : lane t < 8) :
      Actual d (packAt (d.detail h).groups (start g k t)+12)
        (write (arrayBytes (S:=S) k t .packed (4*out t) 2) ((d.detail h).weight%65536))
  | packedHi (h : group t = 0) (hl : lane t < 8) :
      Actual d (packAt (d.detail h).groups (start g k t)+13)
        (write (arrayBytes (S:=S) k t .packed (4*out t+2) 2) ((d.detail h).expert%65536))
  | weight (h : group t = 0) (hl : lane t < 8) :
      Actual d (weightsAt (d.detail h).groups (start g k t)+16)
        (write (arrayBytes (S:=S) k t .weight (2*out t) 2) ((d.detail h).weight%65536))
  | signal : Actual d (d.endAt+3) (launchDependents d.first)
  | exit : Actual d (d.endAt+4) returned

theorem before_barrier (d : Trace g k t) :
    35 < d.meetAt 6 ∧ afterClear k t + 14 < d.meetAt 6 ∧
    tanhAt g k t + 13 < d.meetAt 6 ∧ (isLeader t → electionAt g k t + 17 < d.meetAt 6) := by
  rw [d.meetAt_bar]
  unfold barrierAt barAt electionAt firstAt tanhAt afterClear
  split_ifs <;> refine ⟨by omega,by omega,by omega,fun l => ?_⟩ <;> first | contradiction | omega

theorem last_group (d : Trace g k t) (h : group t = 0) :
    d.meetAt 14 = groupsAt t (start g k t) + 52 := by
  unfold meetAt rendezvous
  rw [ite_eq_right (by decide : ¬14 < 7),dite_eq_left h]
  rfl

theorem last_winner (d : Trace g k t) (h : group t = 0) :
    d.meetAt 30 = highAt (d.detail h).groups (start g k t) + 59 := by
  unfold meetAt rendezvous
  rw [ite_eq_right (by decide : ¬30 < 7),dite_eq_left h]
  rfl

theorem before_read (d : Trace g k t) (h : group t = 0) {n : Nat} (hn : n < 8) :
    d.meetAt (16+2*n) + 7 = savedAt (d.detail h).groups (start g k t) n ∧
    savedAt (d.detail h).groups (start g k t) n < probeReadAt (d.detail h).groups (start g k t) := by
  constructor
  · unfold meetAt rendezvous
    rw [ite_eq_right (by omega : ¬16+2*n < 7),dite_eq_left h]
    interval_cases n <;> rfl
  · unfold savedAt probeReadAt probeStart highAt
    split <;> omega

end Trace
end Lachesis.Router.Producer
