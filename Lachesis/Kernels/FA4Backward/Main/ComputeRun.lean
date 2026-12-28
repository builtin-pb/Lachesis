import Kernels.FA4Backward.Main.ComputeTurn
import Kernels.FA4Backward.Main.ComputeNext
import Kernels.FA4Backward.Main.FinalRun

/-! # All eight compute warps through the final dK reduction

A complete log retains exactly one transfer per processed tile, in
order, and the four epilogue bursts. The last transfer has the same
shape as earlier transfers. It branches to the epilogue without a
further dS-empty announcement. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {i n m k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}
set_option maxRecDepth 24576
set_option maxHeartbeats 2400000


def iterations (D : Setup S) (t : S.Thread) (i k : Nat) :=
  (List.range' i k).flatMap (iteration D t)

def program (D : Setup S) (t : S.Thread) :=
  before t ++ (iterations D t 0 (work D t) ++ Final.program D t)

inductive Collected (D : Setup S) (t : S.Thread) : Nat → Nat → List Record → Prop
  | initial (l : List Record) : Collected D t 0 (roleSlot t+1+3) l
  | more {i m : Nat} {l : List Record} (prev : Collected D t i m l)
      (r : Transfer) (v : r.Valid D t i) :
      Collected D t (i+1) (nextSlot m i) (r.records t i m l)

def finish (D : Setup S) (t : S.Thread) (rs : List Record) :=
  ∃ m log tail, Collected D t (work D t) m log ∧ Final.Trace D t m tail ∧
    rs = exitRecord :: (tail.reverse ++ log)

theorem loop (h : Active D t) (hw : 4 ≤ warp t) (len : i+k+1 = work D t)
    (prev : Collected D t i m log) :
    (script t (finish D t)).Walk t (round 2) (139+1041*(k+1)) 1701 m (frame D t i)
      (iterations D t i (k+1) ++ Final.program D t) log := by
  induction k using Nat.strong_induction_on generalizing i m log with
  | ind k ih =>
    have iter : iterations D t i (k+1) = iteration D t i ++ iterations D t (i+1) k := by
      simp only [iterations,List.range'_succ,List.flatMap_cons]
    rw [iter,List.append_assoc,show 139+1041*(k+1) = 139+1041*k+9+1032 by omega]
    refine step h (by omega) ?_
    intro r hr
    have passed := Collected.more prev r hr
    refine back h len ?_ ?_
    · intro ne
      obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ne
      exact ih q (by omega) (i:=i+1) (by omega) passed
    intro eq
    subst k
    rw [show i+1 = work D t by omega] at passed
    refine Final.walk h hw ?_
    intro tail tr
    exact ⟨_,_,_,passed,tr,rfl⟩

theorem walk (h : Active D t) (hw : 4 ≤ warp t) :
    Body D t (139+1041*work D t+87) 1614 (program D t) (finish D t) := by
  intro l
  unfold program
  refine Span.run (n:=139+1041*work D t) (enter h) ?_
  intro l'
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h.tiles.1.ne'
  rw [hk]
  exact loop h hw (i:=0) (k:=k) (by omega) (.initial l')

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.walk
