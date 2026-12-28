import Kernels.FA4SplitContext.SoftAdvance
import Kernels.FA4SplitContext.SoftData

/-! # A score read and a packed probability write in every visited strip

The data events are the actual Tensor Memory units attached to the
issues in the visible prefix. No completion assumption is necessary. -/
namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare Tile
open Dispatch (Location Record)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c}
  {j i m u d n : Nat} {r : Record} {z : State}

theorem Prefix.read_cells
    (pre : Prefix H t (trace p f t B (actual H t B)) d) (U : H.Units)
    (hj : j < size B) (hu : u < 2)
    (prior : atBlock p f t B j + sourceIndex j u < d) :
    ∃ n z, ∃ P : Combine.Path H t (trace p f t B (actual H t B)) z n, ∃ i q,
      Combine.Point P i (atBlock p f t B j + sourceIndex j u) ∧
      H.X.ev q = .own t (t,i) 0 (.issue .tcLd) ∧
      ∀ k < 32, ∃ y v, H.X.ev y = .unit q ⟨[(some 1,Loc.cell t.2.1.val (t.2.2.val%128)
          (stripe t.2.2.val (32*u)+k))],.read .weak (.feed .tmem) v⟩ ∧
        ∀ x, v = .num x → x < 2^32 → (actual H t B).raw j (32*u+k) = x := by
  obtain ⟨n,z,P,i,r,pt,hr,hs,_,vis⟩ := pre.entry prior (loaded hj hu)
  have issued : (r.own[0]?).bind (·[0]?) = some (.issue .tcLd) := by
    obtain ⟨_,_,rfl,_⟩ := read_cell_shape hs
    rfl
  obtain ⟨q,hq⟩ := vis issued
  exact ⟨_,_,P,i,q,pt,hq,fun _ hk => read_event U hj hu pt hr hs hq hk⟩

theorem Prefix.write_cells
    (pre : Prefix H t (trace p f t B (actual H t B)) d) (U : H.Units)
    (hj : j < size B) (hu : u < 2)
    (prior : atBlock p f t B j + storeIndex u < d) :
    ∃ n z, ∃ P : Combine.Path H t (trace p f t B (actual H t B)) z n, ∃ i q,
      Combine.Point P i (atBlock p f t B j + storeIndex u) ∧
      H.X.ev q = .own t (t,i) 0 (.issue .tcSt) ∧
      ∀ k < 16, ∃ y, H.X.ev y = .unit q ⟨[(some 1,Loc.cell t.2.1.val (t.2.2.val%128)
          (stripe t.2.2.val (32+16*u)+k))],.write .weak ((actual H t B).cell j (16*u+k))⟩ ∧
        (actual H t B).cell j (16*u+k) < 2^32 := by
  obtain ⟨n,z,P,i,r,pt,hr,hs,_,vis⟩ := pre.entry prior (written hj hu)
  have issued : (r.own[0]?).bind (·[0]?) = some (.issue .tcSt) := by
    obtain ⟨vs,len,shape⟩ := hs
    obtain ⟨_,_,rfl,_⟩ := write_cell_shape shape (by simpa [rowCells] using len)
    rfl
  obtain ⟨q,hq⟩ := vis issued
  exact ⟨_,_,P,i,q,pt,hq,fun _ hk => write_event U hj hu pt hr hs hq hk⟩

end Lachesis.FA4SplitContext.Soft
#print axioms Lachesis.FA4SplitContext.Soft.Prefix.write_cells
