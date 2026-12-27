import Kernels.SparseAttention.OutputTraceSite
import Kernels.SparseAttention.GeometryFeed

/-! # The normalized vectors use the final PV accumulator cells -/

namespace Lachesis.SparseAttention.Output
open Front Lachesis.SparseAttention.Tree

variable {k : KLaunch} {d : KDecoded} {E : Type}
  {X : Exec (ids (Thread k) Nat Nat Loc) E} {runs : Thread k → List Rec}
  {t : Thread k} {r s j a m off : Nat} {live : Bool}
  {xs : List Tree.Item} {acc vs : Nat → Nat}

theorem Batch.normalized (b : Batch t r s j a m off live xs acc vs)
    (exe : (k.prog d).Executes runs X) (ha : X.Admitted)
    (hl : t.2.val < 128) (hj : j < 4) (finalAcc : Nat → Nat)
    (supply : live = true → ∀ item, xs[off]? = some item → ∀ z < 64,
      let e := 64*Output.strip (t.2.val/64) j+z
      Layout.Feed X runs t item z (.cell t.1 t.2 (64*j+z))
        (Layout.dst t.1 (128*(e/256)) 256) (256*(t.2.val%64)+e%256) (finalAcc e)) :
    ∀ v < 8, Words (fun z => if live then
        finalAcc (64*Output.strip (t.2.val/64) j+(8*v+z)) else 0)
      (factor live a) (vs v) := by
  have val (z : Nat) (hz : z < 64) : acc z =
      if live then finalAcc (64*Output.strip (t.2.val/64) j+z) else 0 := by
    cases live
    · rw [b.zero rfl]; rfl
    · obtain ⟨x,hi,hx,eq⟩ := b.load rfl
      change Soft.Observed m (tcRead t (loadPC j) (Output.tc t j) (cells t j)
        (fun _ _ => True)) x at hx
      obtain ⟨_,own,pos⟩ := feature hl hj hz
      rw [eq]
      refine (supply rfl x hi z hz).word exe ha hx.effect ?_ (Layout.pv_source own pos)
      rw [cells,List.getElem?_map,List.getElem?_range hz]
      rfl
  intro v hv
  refine ⟨(b.words v hv).1,?_⟩
  intro z hz
  have hw := (b.words v hv).2 z hz
  dsimp only at hw
  rwa [val _ (by omega)] at hw

end Lachesis.SparseAttention.Output
