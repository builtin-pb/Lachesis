import Kernels.FA4SplitContext.SoftReadSource

/-! # Each QK accumulator reads its entire predecessor
The order against the current instruction's own write is dependency.
Other scores use the MMA pipeline, other probabilities the two
directions through the barriers. -/
namespace Lachesis.FA4SplitContext.Soft.Order.Book
open Front Flow Prepare Tile Exec Tile.Matrix
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {x u row m j d col n : Nat}
  {g : Groups H} {P Q : ProductEvents H}

private theorem whole (pa : ProductAt H x col n P)
    (acc : Accumulated H x col n Q)
    (source : ∀ row<128, ∀ m<n, H.X.rf P.write (some 1,.cell x row (col+m)) Q.acc) :
    H.X.rv Q.acc=.num P.packed := by
  have width : (H.X.fp Q.acc).length=128*n := by
    rw [fp_unit acc]
    simp only [Matrix.cells,rectangle,List.length_flatMap,Function.comp_def,List.length_map,
      List.length_range,List.map_const',List.sum_replicate_nat]
  refine (H.ok.rv_eq acc.reads ?_ ?_
    (.inr ⟨_,32,pa.output,?_,by rw [width]; exact pa.fits⟩)).trans pa.output
  · intro l hl
    obtain ⟨r,hr,d,hd,rfl⟩ := coordinates acc hl
    exact source r hr d hd
  · rw [fp_unit pa.stored,fp_unit acc]
  intro l hl
  obtain ⟨r,hr,d,hd,rfl⟩ := coordinates acc hl
  rw [cell_space] <;> rfl

theorem running (A : Book H B x u) (M : Recorded H B x u g) (W : Sources H B x u g)
    (hj : j<size B) (hd : d<11) :
    H.X.rv (g.qk j (d+1)).acc=.num (g.qk j d).packed := by
  have pa := M.score j hj d (by omega)
  have pb := M.score j hj (d+1) (by omega)
  have acc := M.runningScore j hj (d+1) (by omega) (by omega)
  have po := M.scoreOrder j hj d (by omega) j hj (d+1) (by omega) (by omega)
  apply whole pa acc
  intro row hr m hm
  refine A.selected M W hr hm (pa.written hr hm) (acc.read hr hm) pa.writes acc.reads
    acc.pure (pa.write_read pb acc po).reach ?_ ?_
  · intro s h _ k hk i hi _ z st _
    rcases lt_or_ge k j with lt|ge
    · exact .inl (st.before_score M hk hi hj lt (by omega))
    exact .inr (st.at_site.score hk (by unfold storeIndex; split <;> omega) (.inr rfl)
      M ge (by omega : d+1<12) acc.issue_read)
  intro k hk i hi ne
  have other := M.score k hk i hi
  by_cases lt : 12*k+i < 12*j+d
  · exact .inl (other.write_write pa
      (M.scoreOrder k hk i hi j hj d (by omega) lt)).reach
  by_cases gt : 12*j+(d+1) < 12*k+i
  · exact .inr (.inl (pb.read_write other acc
      (M.scoreOrder j hj (d+1) (by omega) k hk i hi gt)).reach)
  have same : k=j := by omega
  subst k
  rcases (show i=d ∨ i=d+1 by omega) with rfl|rfl
  · contradiction
  exact .inr (.inr (pb.same acc))

end Lachesis.FA4SplitContext.Soft.Order.Book
#print axioms Lachesis.FA4SplitContext.Soft.Order.Book.running
