import Kernels.FA4Backward.Main.LoadReadUnit
import Kernels.FA4Backward.Main.LoadReadFull
import Kernels.FA4Backward.Main.LoadReadFloor

/-! # The object action of each data-bearing unit -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec

set_option maxHeartbeats 1100000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread} {H : History S}
  {pos : S.Thread → Nat → Nat} {e : H.E} {i j p : Nat} {u : Told}
  {z : Feed} {x : Buffer}

theorem plane_receipt (f : Tile.Plane) (h : Active D t) (hw : warp t = 13)
    (elect : lane t = leader D t) (turn : i < work D t) (hj : j < 2)
    {n : Nat} (atN : n = (Feed.channel f).sendAt true D t (Feed.tileNo f i)
      (copySeat f (Feed.tileNo f i) (Feed.splitNo f j) (block t%2)))
    (later : (Cluster.pair D pos t 0).wait < pos t n)
    (hr : (H.runs t)[pos t n]? = some
      (Tile.record D t (f.load D t (firstTile D t+i) j) (f.start j) f.barrier u))
    (ev : AtIssue H t (pos t n) e) (obj : H.X.obj e ∨ H.X.blocks e) :
    Receipt D H pos t n e (block t) f.barrier (Arr D H pos) (Wait D H pos) := by
  let g := f.load D t (firstTile D t+i) j
  refine Receipt.tile (ls:=Tile.sources D g) (ld:=Tile.copied D.c t g (f.start j))
    (lf:=Tile.filled D.c t g (f.start j)) (v:=u.unit 0 1) (y:=u.unit 0 2)
    (k:=128*f.rows) h rfl later hr ev obj ?_
  intro o own signal
  exact ⟨_,_,Feed.tile_arrival h hw elect turn hj f (congrArg (pos t) atN) hr own signal⟩

theorem stats_receipt (tick : z.Ticket true D t (block t) i 1)
    (bytes : (parts z.ready i)[0]? = some 512)
    (later : (Cluster.pair D pos t 0).wait < pos t (z.sendAt true D t i 1))
    (hr : (H.runs t)[pos t (z.sendAt true D t i 1)]? =
      some (record D t x (firstTile D t+i) p z.ready u))
    (ev : AtIssue H t (pos t (z.sendAt true D t i 1)) e)
    (obj : H.X.obj e ∨ H.X.blocks e) :
    Receipt D H pos t (z.sendAt true D t i 1) e (block t) z.ready (Arr D H pos) (Wait D H pos) := by
  let ls := D.localBytes t (source D t x (firstTile D t+i)) 512
  let ld := sharedBytes (block t) p 512
  refine Receipt.tile (ls:=ls) (ld:=ld) (lf:=[]) (v:=u.unit 0 1) (y:=u.unit 0 2)
    (k:=512) tick.active rfl later hr ev obj ?_
  intro o own signal
  have localEq : z.localWord = true := by
    cases z <;> cases i <;> first | rfl | cases bytes
  have width : nFull (block t) z.ready + 0 = 1 := by
    rw [Feed.nFull_eq,ite_eq_left localEq]
  refine ⟨i,1,?_⟩
  rw [← width] at tick ⊢
  exact tick.completion (ls:=ls) (ld:=ld) (lf:=[]) (r:=u.unit 0 1) (s:=u.unit 0 2)
    (k:=0) (b:=512) (by rw [width]) bytes hr own signal

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.plane_receipt
#print axioms Lachesis.Backward.Main.Load.stats_receipt
