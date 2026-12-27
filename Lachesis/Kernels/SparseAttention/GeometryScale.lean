import Kernels.SparseAttention.SoftTraceSite
import Kernels.SparseAttention.GeometryFeed

/-! # Source cells for the eight rescaling strips -/

namespace Lachesis.SparseAttention.Scale
open Front

variable {k : KLaunch} {d : KDecoded} {E : Type}
  {X : Exec (ids (Thread k) Nat Nat Loc) E} {runs : Thread k → List Rec}
  {t : Thread k} {pc m u e a old : Nat} {item : Tree.Item}

theorem origin (exe : (k.prog d).Executes runs X) (ha : X.Admitted)
    (obs : Soft.Observed m (Tree.tcRead t pc a (cells t u) (fun _ _ => True)) item)
    (owner : e/128%2 = t.2.val/64) (strip : (128*(e/256)+e%128)/32 = u)
    (supply : Layout.Feed X runs t item (e%32) (.cell t.1 t.2 (128*(e/256)+e%128))
      (Layout.dst t.1 (128*(e/256)) 256) (256*(t.2.val%64)+e%256) old) :
    Soft.tensorWord item.told item.pick (e%32) = old := by
  refine supply.word exe ha obs.effect ?_ (Layout.pv_source owner rfl)
  rw [cells,List.getElem?_map,List.getElem?_range (by omega : e%32 < 32),Option.map_some]
  congr 2; omega

end Lachesis.SparseAttention.Scale
