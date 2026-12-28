import Kernels.FA4SplitContext.SoftReadCell
import Kernels.FA4SplitContext.SoftOrderRange

/-! # Inverting a competing write
The column selects the row group, the row selects the thread within
it, and the lower bits of the column select the store unit's word. -/
namespace Lachesis.FA4SplitContext.Soft.Order.Book
open Front Flow Prepare Tile Exec Tile.Matrix
open Corr.Fix (Block)
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {x u j i m k d : Nat} {t s : S.Thread}
  {A : Book H B x u} {h : Link.Lane x u t} {w z r : H.E}
  {b : Access Location H.E .unit}


theorem classified (A : Book H B x u) (hm : m<64)
    (writer : Writer H x true w)
    (hit : H.X.In w (some 1,.cell x d (64*u+m))) :
    ∃ t : S.Thread, ∃ h : Link.Lane x u t, d=t.2.2.val%128 ∧
      ∃ j<size B, ∃ k<32, m=32+k ∧ A.Store h j k w := by
  obtain ⟨t,i,z,b,ht,tx,small,ev,unit⟩ := writer
  obtain ⟨j,hj,k,hk,eq,rfl⟩ := store_origin A.units tx (A.run t ht tx small) ev unit
  rw [In,fp_unit unit,List.map_singleton,List.mem_singleton] at hit
  change (some 1,Loc.cell x d (64*u+m)) = (some 1,Loc.cell x
    (t.2.2.val%128) (64*(t.2.2.val/128)+(32+k))) at hit
  simp only [Prod.mk.injEq,Loc.cell.injEq] at hit
  have group : t.2.2.val/128=u := by omega
  rw [group] at unit
  subst i
  exact ⟨t,⟨ht,tx,group⟩,by omega,j,hj,k,hk,by omega,z,ev,unit⟩

theorem same_row (hl : Link.Lane x u s) (hr : Link.Lane x u t)
    (same : s.2.2.val%128=t.2.2.val%128) : s=t := by
  have := hl.group
  have := hr.group
  exact AllReduce.thread_ext (hl.launch.trans hr.launch.symm) (hl.cta.trans hr.cta.symm)
    (by omega)

end Lachesis.FA4SplitContext.Soft.Order.Book
