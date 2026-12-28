import Kernels.FA4SplitContext.CorrChainNumeric
import Kernels.FA4SplitContext.SoftReadOrder
import Kernels.FA4SplitContext.SoftOrderIn
import Kernels.FA4SplitContext.SoftOrderOut

/-! # The two ways to replace a score cell
A noninitial unit write is a QK result or the probability store of
exactly the row that owns this cell. The allocator is ordered around
both uses by the tensor allocation and free proof. -/
namespace Lachesis.FA4SplitContext.Soft.Order.Book
open Front Flow Prepare Tile Exec Tile.Matrix
open Corr.Fix (Block)
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {x u row m : Nat}
  {w r : H.E} {g : Groups H}

theorem selected (A : Book H B x u) (M : Recorded H B x u g) (W : Sources H B x u g)
    (hr : row<128) (hm : m<64)
    (wc : UnitCell H x row (64*u+m) w) (rc : UnitCell H x row (64*u+m) r)
    (wr : H.X.Writes w) (rd : H.X.Reads r) (pure : ¬H.X.Writes r)
    (first : H.X.BaseCause w r)
    (lane : ∀ (s : S.Thread) (h : Link.Lane x u s), row=s.2.2.val%128 →
      ∀ j<size B, ∀ k<32, m=32+k → ∀ z, A.Store h j k z → z≠w →
        H.X.BaseCause z w ∨ H.X.BaseCause r z)
    (matrix : ∀ j<size B, ∀ i<12, (g.qk j i).write ≠ w →
      H.X.BaseCause (g.qk j i).write w ∨ H.X.BaseCause r (g.qk j i).write ∨
        H.X.SameUnit (g.qk j i).write r) :
    H.X.rf w (some 1,.cell x row (64*u+m)) r := by
  refine wc.read_from rc A.alive wr rd pure (wc.cause rc first ?_) ?_
  · rintro rfl; exact pure wr
  intro z write hit ni nt ne
  have nr : r≠z := by rintro rfl; exact pure write
  rcases W.scores hm write hit with init|body|transfer|⟨j,hj,i,hi,rfl⟩
  · contradiction
  · contradiction
  · obtain ⟨s,h,eq,j,hj,k,hk,col,st⟩ := A.classified hm transfer hit
    obtain ⟨_,unit⟩ := st.unit
    have cell : UnitCell H x row (64*u+m) z := by rw [eq,col]; exact .write unit
    exact (lane s h eq j hj k hk col z st ne).elim
      (fun p => .inl (cell.cause wc p ne)) (fun p => .inr (.inl (rc.cause cell p nr)))
  have cell := (M.score j hj i hi).written hr hm
  exact (matrix j hj i hi ne).imp (fun p => cell.cause wc p ne)
    (Or.imp_left fun p => rc.cause cell p nr)

end Lachesis.FA4SplitContext.Soft.Order.Book
#print axioms Lachesis.FA4SplitContext.Soft.Order.Book.selected
