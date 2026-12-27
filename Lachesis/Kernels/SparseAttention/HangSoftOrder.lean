import Kernels.SparseAttention.HangProducerOrder

/-! # Optional rescaling and output transfers fit between the same barriers -/

namespace Lachesis.SparseAttention.Progress.Window
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k} {z : Job}
  {m i j n I w : Nat} {moving live : Bool}

private theorem scales : Window (time i+212) (time i+244) (scale i j moving) := by
  unfold scale
  split
  · refine blocks (g := fun u => time i+212+4*u) (by intro u; omega) ?_
    intro u
    simp [strip,Window,call] <;> omega
  · simp [Window]

theorem atTile : Window (time i+100) (time i+250) (tile H t i j m) := by
  unfold tile
  apply join _ _ (b := time i+244) (by omega) (by omega)
  · apply join _ scales (by omega) (by omega)
    unfold beforeScale
    split <;> simp [Window,bar,wait,give,call]
  · simp [Window,afterScale,give]

private theorem atLoop :
    Window (time (I+j)+100) (time (I+j+n)) (loop H t I (List.range' j n) m) := by
  induction n generalizing j m with
  | zero => simp [loop,Window]
  | succ n ih =>
    rw [List.range'_succ,loop]
    apply join atTile _ (by omega) (by unfold time; omega)
    exact (ih (j := j+1)).widen (by unfold time; omega) (by unfold time; omega)

private theorem outputs :
    Window (time i+19) (time i+35) ((List.range 4).flatMap (batch w i live)) := by
  refine blocks (g := fun u => time i+19+4*u) (by intro u; omega) ?_
  intro u
  unfold batch
  split_ifs <;> simp [Window,call,bar] <;> omega

theorem atFinish :
    Window (time (z.endTile k)) (time (z.endTile k)+42) (finish H t z m) := by
  unfold finish
  apply join _ _ (b := time (z.endTile k)+35) (by omega) (by omega)
  · apply join _ outputs (by omega) (by omega)
    simp [Window,wait,bar,call]
  · simp [Window,reply,wait,give]

theorem softRow :
    Window (time z.I+42) (time (z.endTile k)+42) (softJob H t z m) := by
  have gap := room k z
  unfold softJob
  rw [← List.singleton_append]
  apply join _ _ (b := time z.I+100) (by omega) (by omega)
  · simp [Window,give]
  · apply join _ atFinish gap (by omega)
    rw [List.range_eq_range']
    exact atLoop (j := 0)

end Lachesis.SparseAttention.Progress.Window
#print axioms Lachesis.SparseAttention.Progress.Window.softRow
