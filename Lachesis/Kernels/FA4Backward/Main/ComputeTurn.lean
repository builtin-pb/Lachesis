import Kernels.FA4Backward.Main.ComputeScores
import Kernels.FA4Backward.Main.ComputeHalves
import Kernels.FA4Backward.Main.ComputeAfter

/-! # One turn of a compute warp

The triple contains the full input, score and derivative valuations.
Lengths locate them in a completed script even when the same bit
pattern occurs at many store sites. Both the elected and non-elected
paths have the same meeting count. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {i n m k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}
set_option maxRecDepth 24576
set_option maxHeartbeats 2400000


open Final (Piece)

def returned (D : Setup S) (t : S.Thread) := a2697 t ++ signalPair D t 2679 88
def send (t : S.Thread) := a2735 t ++ a2740 t

def iteration (D : Setup S) (t : S.Thread) (i : Nat) :=
  probabilities D t i ++ lowActs t i ++ highActs t i ++ returned D t ++
    writes t 132096 ++ send t

theorem returning (h : Active D t) {s w : State} :
    Piece t 2674 2685 (r2697 D t i s w) (r2697 D t i s w) 3 (returned D t) :=
  Piece.control (s2697 h) (s2700 h) (by decide) (by decide)

theorem sending (h : Active D t) :
    Piece t 2712 2733 (r2735 D t i) (rest D t i) 1 (send t) :=
  Piece.control (s2735 h) (s2740 h) (by decide) (by decide)

structure Transfer where
  scores : Scores
  lo : Low
  hi : High
  retire : List Record
  copy : List Record

def Transfer.Valid (r : Transfer) (D : Setup S) (t : S.Thread) (i : Nat) : Prop :=
  r.scores.Valid D t i ∧ r.lo.Valid D t i r.scores.p.y r.scores.p.z ∧
  r.hi.Valid D t i r.scores.p.z r.lo.a.s ∧ r.retire.length = (returned D t).length ∧
  r.copy.length = (send t).length

def Transfer.records (r : Transfer) (t : S.Thread) (i m : Nat) (l : List Record) :=
  let b := m+2+delayed i+7
  let u := r.lo.records t b (r.scores.records t i m l)
  let w := r.hi.records t i (b+4) r.lo.a.s u
  r.copy.reverse ++ ((stores t 132096 (other t r.lo.a.s r.hi.a.s)).reverse ++
    (r.retire.reverse ++ w))

def nextSlot (m i : Nat) := m+2+delayed i+19

theorem step (h : Active D t) (hi : i < work D t)
    (cont : ∀ r : Transfer, r.Valid D t i →
      (script t done).Walk t (round 2) n 2733 (nextSlot m i) (rest D t i)
        f (r.records t i m log)) :
    (script t done).Walk t (round 2) (n+1032) 1701 m (frame D t i)
      (iteration D t i ++ f) log := by
  simp only [iteration,List.append_assoc]
  refine scoreStep (n:=n+379) h hi ?_
  intro r hr
  refine lowStep (n:=n+252) h ?_
  intro a ha
  refine highStep (n:=n+59) h ?_
  intro b hb
  refine Piece.run (n:=n+48) (returning h) ?_
  intro l hl _
  refine s2708 (n:=n+21) h ?_
  refine Piece.run (n:=n) (sending h) ?_
  intro c hc _
  exact cont ⟨r,a,b,l,c⟩ ⟨hr,ha,hb,hl,hc⟩

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.step
