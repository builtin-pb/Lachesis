import Kernels.SparseAttention.HangWindow

/-! # Rank bounds for the producer warps -/

namespace Lachesis.SparseAttention.Progress
open Front
namespace Window

variable {k : KLaunch} {t : Thread k} {z : Job} {lane i j I p : Nat}
  {f : Nat → List Point}

theorem room (k : KLaunch) (z : Job) : time z.I + 100 ≤ time (z.endTile k) := by
  have := two_le_tiles k z.r
  unfold time Job.endTile
  omega

theorem responds :
    Window (time (z.endTile k)) (time (z.endTile k)+42) (reply k lane z) := by
  simp [reply,Window,wait,give]

theorem producer (step : ∀ j, Window (time (z.I+j)+100) (time (z.I+j)+250) (f j)) :
    Window (time z.I+42) (time (z.endTile k)+42)
      ((List.range (tiles k z.r)).flatMap f ++ reply k lane z) := by
  have gap := room k z
  apply join _ responds (by omega) (by omega)
  exact (tiled (I := z.I) (n := tiles k z.r) step).widen (by omega) le_rfl

theorem maskJob : Window (time z.I+42) (time (z.endTile k)+42) (masks k lane z) := by
  apply producer
  intro l
  simp [mask,Window,wait,give]

theorem rotaryJob : Window (time z.I+42) (time (z.endTile k)+42) (rotaries k lane z) := by
  apply producer
  intro l
  unfold rotary
  split <;> simp [Window,wait,give]

theorem schedulerJob : Window (time z.I+42) (time (z.endTile k)+42) (scheduler k z) := by
  have := room k z
  apply join _ responds (by omega) (by omega)
  simp [Window,wait,give] <;> omega

theorem electedJob : Window (time z.I+100) (time (z.endTile k)+12) (electedGather k lane z) := by
  have h := tiled (n := tiles k z.r) (I := z.I)
    (f := fun j => gather k lane z.r z.p (z.I+j) j) (fun _ => gathering)
  have := room k z
  unfold electedGather
  rw [List.append_assoc]
  apply h.join _ this (by unfold Job.endTile; omega)
  split <;> simp [Window,wait,give,Job.endTile]

theorem gatherJob : Window (time z.I+42) (time (z.endTile k)+42) (gathers t z) := by
  have := room k z
  let a := call (time z.I+76)
  have start : Window (time z.I+42) (time z.I+100) [a] := by simp [a,Window,call]
  have mid : Window (time z.I+100) (time (z.endTile k)+12)
      (if elected t then electedGather k (wp t-4) z else []) := by
    split
    · exact electedJob
    · simp [Window]
  have last : Window (time (z.endTile k)+12) (time (z.endTile k)+42)
      (call (time (z.endTile k)+12) :: reply k t.2 z) := by
    simp [Window,reply,call,wait,give]
  exact start.join (mid.join last (by omega) (by omega)) (by omega) (by omega)

private theorem atQuery : Window (time I+42) (time I+100) (query p I) := by
  let a := time I
  have h := series (f := fun j => give (a+82+j) 229400 p (1+j)) (a := a+82) (n := 8)
    (fun _ => rfl)
  unfold query
  apply join _ _ (b := a+82+8) (by dsimp [a]; omega) (by dsimp [a]; omega)
  · apply join _ h (by dsimp [a]; omega) (by omega)
    simp [Window,a,give]
  · simp [Window,a,give,wait]

private theorem atTurn : Window (time i+100) (time i+250) (turn p i j) := by
  unfold turn score
  split <;> simp [Window,product,wait,give]

theorem issueJob : Window (time z.I+42) (time (z.endTile k)+42) (issuer k z) := by
  have := room k z
  unfold issuer
  rw [List.append_assoc]
  apply join _ _ (b := time (z.endTile k)) (by omega) (by omega)
  · exact atQuery.join (tiled (I := z.I) (n := tiles k z.r) (fun _ => atTurn)) (by omega) this
  · simp [Window,product,reply,give,wait] <;> omega

end Window
end Lachesis.SparseAttention.Progress
#print axioms Lachesis.SparseAttention.Progress.Window.issueJob
