import Kernels.DeepSeekRouter.Producer.Data
import Mathlib.Tactic.FinCases

/-! # The producer's table of meeting numbers

A high/low pair has a common source key. Keep the two actual offer
words, including the comparison against the high reply. -/

namespace Lachesis.Router.Producer
open Front Flow

variable {g : Gate} {k : KLaunch} {S : Launches} {t : S.Thread}

structure Rendezvous where
  step : Nat
  x : Nat
  told : Told

def Pair.high (r : Pair) (j z : Nat) : Rendezvous := ⟨j,z/2^32,r.hi⟩
def Pair.low (r : Pair) (j z : Nat) : Rendezvous := ⟨j+3,r.lowOffer z,r.lo⟩

def Phase.firsts (d : Phase g t) (k : KLaunch) : List Rendezvous :=
  let j := firstAt g k t
  let z := Key.encode d.scores.score (tid t)
  let y := secondKey t d.scores.score d.fst
  [⟨7,group t,d.scores.groupReply⟩,d.fst.high (j+11) z,d.fst.low (j+11) z,
    d.snd.high (j+23) y,d.snd.low (j+23) y,⟨electionAt g k t,0,d.election⟩,
    ⟨barrierAt g k t,0,d.barrier⟩]

def Groups.nexts (r : Groups t) (j : Nat) : List Rendezvous :=
  let i := groupsAt t j
  let z := groupKey t r.sum
  let pad := Key.reset (groupTag t)
  let x := replace r.a pad z
  let y := replace r.b pad x
  let w := replace r.c pad y
  [r.a.high (i+9) z,r.a.low (i+9) z,r.b.high (i+23) x,r.b.low (i+23) x,
   r.c.high (i+36) y,r.c.low (i+36) y,r.d.high (i+49) w,r.d.low (i+49) w]

def Pass.nexts (p : Pass) (j : Nat) (q : Quad) (pad : Nat) (hp : pad < 2^64) : List Rendezvous :=
  let x := q.next p.a.winner pad hp
  let y := x.next p.b.winner pad hp
  let z := y.next p.c.winner pad hp
  [p.a.high (j+2) q.a,p.a.low (j+2) q.a,p.b.high (j+20) x.a,p.b.low (j+20) x.a,
   p.c.high (j+38) y.a,p.c.low (j+38) y.a,p.d.high (j+56) z.a,p.d.low (j+56) z.a]

def Decision.entries (d : Decision g t) (j : Nat) : List Rendezvous :=
  d.groups.nexts j ++ d.low.nexts (lowAt d.groups j) d.members.sorted d.members.pad d.members.fits ++
  d.high.nexts (highAt d.groups j) d.rest d.members.pad d.members.fits ++
  (List.range 5).map fun i => ⟨butterflyAt d.groups j + 1 + 4*i,d.sum.stage i % 2^32,d.sum.told i⟩

namespace Trace

def rendezvous (d : Trace g k t) (m : Nat) : Rendezvous :=
  if m < 7 then (d.phase.firsts k).getD m ⟨0,0,.all⟩
  else if h : group t = 0 then ((d.detail h).entries (start g k t)).getD (m-7) ⟨0,0,.all⟩
  else ⟨0,0,.all⟩

def meetAt (d : Trace g k t) (m : Nat) := (d.rendezvous m).step
def offer (d : Trace g k t) (m : Nat) := (d.rendezvous m).x
def told (d : Trace g k t) (m : Nat) := (d.rendezvous m).told

def meetRecord (d : Trace g k t) (m : Nat) : Record :=
  if m = 6 then Dispatch.barrier (S:=S) t m (site g m) (d.told m)
  else Dispatch.ballot (S:=S) t m (site g m) (d.offer m) (d.told m)

theorem offer_zero (d : Trace g k t) : d.offer 0 = group t := rfl
theorem offer_bar (d : Trace g k t) : d.offer 6 = 0 := rfl
theorem meetAt_bar (d : Trace g k t) : d.meetAt 6 = barrierAt g k t := rfl
theorem told_bar (d : Trace g k t) : d.told 6 = d.phase.barrier := rfl

theorem offer_stage (d : Trace g k t) (h : group t = 0) (i : Nat) (hi : i < 5) :
    d.offer (31+i) = (d.detail h).sum.stage i % 2^32 := by
  unfold offer rendezvous
  rw [ite_eq_right (by omega : ¬ 31+i < 7),dite_eq_left h]
  revert i
  suffices ∀ r : Fin 5,
      (((d.detail h).entries (start g k t)).getD (31+r.val-7) ⟨0,0,.all⟩).x =
        (d.detail h).sum.stage r.val % 2^32 from fun i hi => this ⟨i,hi⟩
  intro i
  fin_cases i <;> rfl

theorem told_stage (d : Trace g k t) (h : group t = 0) (i : Nat) (hi : i < 5) :
    d.told (31+i) = (d.detail h).sum.told i := by
  unfold told rendezvous
  rw [ite_eq_right (by omega : ¬ 31+i < 7),dite_eq_left h]
  revert i
  suffices ∀ r : Fin 5,
      (((d.detail h).entries (start g k t)).getD (31+r.val-7) ⟨0,0,.all⟩).told =
        (d.detail h).sum.told r.val from fun i hi => this ⟨i,hi⟩
  intro i
  fin_cases i <;> rfl

end Trace
end Lachesis.Router.Producer
