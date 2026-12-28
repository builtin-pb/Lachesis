import Kernels.FA4Backward.Main.LoadReadTag

/-! # Marking the individual loader instructions -/

namespace Lachesis.Backward.Main.Load
open Front Setup

set_option maxHeartbeats 1200000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread} {z : Feed}
  {pc i j k n x : Nat} {f : Tile.Plane}

abbrev Labeled (D : Setup S) (t : S.Thread) :=
  Tagged offsets t (Label D t)

theorem label_wait (h : Active D t) (role : warp t = 13)
    (z : Feed) (hi : i ≤ work D t) (ne : z ≠ .kt)
    (eq : Phase.odd .parity x = (i%2 == 0))
    (idx : n = z.pollAt true D t i) :
    Label D t n (wait t (z.ready+8) z.scope x) := by
  rw [idx,wait,eq]
  exact .poll (z:=z) (b:=true) (i:=i) h role ⟨hi,fun e => (ne e).elim⟩

theorem label_probe (h : Active D t) (role : warp t = 13)
    (z : Feed) (ok : z.Probe (work D t) i)
    (eq : Phase.odd .parity x = (i%2 == 0))
    (idx : n = z.probeAt D t i) :
    Label D t n (wait t z.ready .cluster x) := by
  rw [idx,wait,eq]
  exact .probe h role ok

theorem label_arm (h : Active D t) (role : warp t = 13)
    (z : Feed) (hi : i < work D t) (first : z = .kt → i = 0)
    (idx : n+1 = z.sendAt true D t i 0) :
    Labeled D t n (expect D t pc z.ready (parts z.ready i).sum) := by
  apply Tagged.chosen
  intro elect
  rw [idx]
  exact .arm (Feed.arm_ticket h role elect hi first)

theorem label_tile (h : Active D t) (role : warp t = 13)
    (i : Nat) (hi : i < work D t) (hj : j < 2)
    (idx : lane t = leader D t → n+1 =
      (Feed.channel f).sendAt true D t (Feed.tileNo f i)
      (copySeat f (Feed.tileNo f i) (Feed.splitNo f j) (block t%2))) :
    Labeled D t n (tensor D t pc f (firstTile D t+i) j) := by
  apply Tagged.chosen
  intro elect
  rw [idx elect]
  exact .plane f h role elect hi hj

theorem label_log (h : Active D t) (role : warp t = 13) (hi : i < work D t)
    (idx : lane t = leader D t → n+1 = Feed.log.sendAt true D t i 1) :
    Labeled D t n (stats D t pc .log₂ (firstTile D t+i) 214016 32) := by
  apply Tagged.chosen
  intro elect
  rw [idx elect]
  exact .lse (Feed.stat_ticket h role elect hi rfl)

theorem label_dot (h : Active D t) (role : warp t = 13) (hi : i < work D t)
    (idx : lane t = leader D t → n+1 = Feed.dot.sendAt true D t i 1) :
    Labeled D t n (stats D t pc .dot (firstTile D t+i) 214528 48) := by
  apply Tagged.chosen
  intro elect
  rw [idx elect]
  exact .dot (Feed.stat_ticket h role elect hi rfl)

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.label_tile
