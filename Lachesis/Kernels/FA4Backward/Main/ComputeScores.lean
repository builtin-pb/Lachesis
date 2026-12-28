import Kernels.FA4Backward.Main.ComputeDelay
import Kernels.FA4Backward.Main.ComputeNotify

/-! # One row tile through the release of LSE

The delayed empty-buffer announcement disappears on the first tile.
The record log is in reverse order. Store the lengths of the control
intervals as well as the exact arithmetic and memory responses. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {i n m k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}
set_option maxRecDepth 24576
set_option maxHeartbeats 2400000


open Final (Piece)
open Reduce (Fragment)

def notify (D : Setup S) (t : S.Thread) :=
  a2358 t ++ signalPair D t 2343 72 ++ releaseRow t 40

theorem publication (h : Active D t) {y z : State} :
    Piece t 2338 2354 (r2358 D t i y z) (r2358 D t i y z) 3 (notify D t) :=
  Piece.control (Piece.control (s2358 h) (s2362 h) (by decide) (by decide))
    (s2370 h) (by decide) (by decide)

def probabilities (D : Setup S) (t : S.Thread) (i : Nat) :=
  a1723 t i ++ a1735 t ++ a1769 D t i ++ probActs t ++ notify D t

structure Scores where
  ready : List Record
  fragment : Fragment
  release : List Record
  x : Nat → Nat
  p : Prob
  handoff : List Record

def Scores.Valid (r : Scores) (D : Setup S) (t : S.Thread) (i : Nat) : Prop :=
  r.ready.length = (a1723 t i).length ∧ r.release.length = (a1769 D t i).length ∧
  masked D t i (xPair r.fragment) r.x ∧ r.p.Valid D t i r.x ∧
  r.handoff.length = (notify D t).length

def Scores.records (r : Scores) (t : S.Thread) (i m : Nat) (l : List Record) :=
  r.handoff.reverse ++ r.p.records t (m+2+delayed i)
    (r.release.reverse ++ readLog t m r.fragment (r.ready.reverse ++ l))

theorem scoreStep (h : Active D t) (hi : i < work D t)
    (cont : ∀ r : Scores, r.Valid D t i →
      (script t done).Walk t (round 2) n 2354 (m+2+delayed i+7) (r2358 D t i r.p.y r.p.z)
        f (r.records t i m log)) :
    (script t done).Walk t (round 2) (n+653) 1701 m (frame D t i)
      (probabilities D t i ++ f) log := by
  simp only [probabilities,List.append_assoc]
  refine Piece.run (n:=n+641) (s1723 h) ?_
  intro ready rlen _
  refine s1735 (n:=n+607) h ?_
  intro p
  refine Piece.run (n:=n+593) (s1769 h hi) ?_
  intro prev plen _
  refine s1781 (n:=n+305) h hi ?_
  intro x mask
  refine probability (n:=n+16) h ?_
  intro q ok
  refine Piece.run (n:=n) (publication h) ?_
  intro late llen _
  exact cont ⟨ready,p,prev,x,q,late⟩ ⟨rlen,plen,mask,ok,llen⟩

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.scoreStep
