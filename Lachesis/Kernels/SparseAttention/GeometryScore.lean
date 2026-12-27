import Kernels.SparseAttention.SoftTraceSite
import Kernels.SparseAttention.GeometryFeed

/-! # The two score blocks read by a softmax warp -/

namespace Lachesis.SparseAttention.Soft
open Front Lachesis.SparseAttention.Tree

variable {k : KLaunch} {d : KDecoded} {E : Type}
  {X : Exec (ids (Thread k) Nat Nat Loc) E} {runs : Thread k → List Rec}
  {t : Thread k} {pc m off u : Nat}
  {xs : List Tree.Item} {own sent score block : Nat → Nat}

private theorem readBlock (exe : (k.prog d).Executes runs X) (ha : X.Admitted)
    (hl : t.2.val < 128) (hu : u < 2)
    (site : Site xs off m (scoreRead t pc (400+32*u) (fun _ => .done))
      (fun x => tensorWord x.told x.pick = block))
    (supply : ∀ item, xs[off]? = some item → ∀ z < 32,
      let col := 32*u+z
      Layout.Feed X runs t item z (.cell t.1 t.2 (400+col))
        (Layout.dst t.1 400 128) (128*(t.2.val%64)+(col+64*(t.2.val/64))) (score col)) :
    ∀ z < 32, block z = score (32*u+z) := by
  obtain ⟨x,hx,hv,hb⟩ := site
  change Observed m (tcRead t pc (tmemAt (2097152*wp t+(400+32*u)) 0 0)
    ((List.range 32).map fun z => Loc.cell t.1 t.2 (400+32*u+z)) (fun _ _ => True)) x at hv
  intro z hz
  rw [← hb]
  refine (supply x hx z hz).word exe ha hv.effect ?_ (Layout.qk_source hl (by omega))
  rw [List.getElem?_map,List.getElem?_range hz,Option.map_some,Nat.add_assoc]

theorem Fetched.partialScores (f : Fetched t m xs own sent)
    (exe : (k.prog d).Executes runs X) (ha : X.Admitted) (hw : wp t < 4)
    (supply : ∀ u < 2, ∀ item, xs[4+u]? = some item → ∀ z < 32,
      let col := 32*u+z
      Layout.Feed X runs t item z (.cell t.1 t.2 (400+col))
        (Layout.dst t.1 400 128) (128*(t.2.val%64)+(col+64*(t.2.val/64))) (score col)) :
    ∀ col < 64,
      (if col/32 = t.2.val/64 then own (col%32) else sent (col%32)) = score col := by
  have hl : t.2.val < 128 := by unfold wp at hw; omega
  have lo := readBlock (u := 0) exe ha hl (by decide) f.lo (supply 0 (by decide))
  have hi := readBlock (u := 1) exe ha hl (by decide) f.hi (supply 1 (by decide))
  intro col hc
  have pair : (if wp t < 2 then own else sent) (col%32) = score (32*0+col%32) ∧
      (if wp t < 2 then sent else own) (col%32) = score (32*1+col%32) :=
    ⟨lo _ (by omega),hi _ (by omega)⟩
  by_cases small : wp t < 2
  · simp only [ite_eq_left small] at pair
    unfold wp at small
    split
    · exact pair.1.trans (congrArg score (by omega))
    · exact pair.2.trans (congrArg score (by omega))
  · simp only [ite_eq_right small] at pair
    unfold wp at small
    split
    · exact pair.2.trans (congrArg score (by omega))
    · exact pair.1.trans (congrArg score (by omega))

end Lachesis.SparseAttention.Soft
