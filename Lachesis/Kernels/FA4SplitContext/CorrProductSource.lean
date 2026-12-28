import Kernels.FA4SplitContext.CorrProductOrder

/-! # Sources for adjacent positions and for a bypass
Consecutive positions suffice except when the warp skipped a rescale.
In that case the preceding tile's fourth result remains the last writer. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Matrix Exec
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t : S.Thread} {g : Groups H}
  {i j d u : Nat} {w r : H.E} {L : Lane H B t}

theorem AtCell.source (A : AtCell L u d g i true w) (Z : AtCell L u d g j false r)
    (C : Chain L u g) (hd : d<128) (lt : i<j)
    (gap : ∀ k z, AtCell L u d g k true z → k ≤ i ∨ j≤k) :
    H.X.rf w (cell t u d) r := by
  obtain ⟨rd,pure⟩ := Z.reads C
  have wr := A.writes C
  have ne : w≠r := by rintro rfl; exact pure wr
  apply (A.unit C hd).read_from (Z.unit C hd) C.life wr rd pure
    (A.cause Z C hd lt (.inl rfl) ne)
  intro z write hit fresh body different
  obtain ⟨k,atZ⟩ := C.writer hd write hit fresh body
  rcases gap k z atZ with left|right
  · rcases left.eq_or_lt with same|earlier
    · exact (different (atZ.unique A C hd same)).elim
    exact .inl (atZ.cause A C hd earlier (.inl rfl) different)
  rcases right.eq_or_lt with same|later
  · exact .inr (Z.paired atZ C hd same)
  have nr : r≠z := by rintro rfl;exact pure write
  exact .inr (.inl (Z.cause atZ C hd later (.inr rfl) nr))

theorem AtCell.next (A : AtCell L u d g i true w) (Z : AtCell L u d g j false r)
    (C : Chain L u g) (hd : d<128) (succ : i+1=j) :
    H.X.rf w (cell t u d) r :=
  A.source Z C hd (by omega) (fun _ _ _ => by omega)

theorem Chain.bypass (C : Chain L u g) (hd : d<128)
    (hj : j+1<Soft.size B) (skip : ¬sweeping H B t u j) :
    H.X.rf (g.pv j 3).write (cell t u d) (g.pv (j+1) 0).acc := by
  refine AtCell.source (.product (j:=j) (i:=3) (by omega) (by decide))
    (.input (j:=j+1) (i:=0) hj (by decide) (by omega)) C hd (by omega) ?_
  intro k z atZ
  cases atZ with
  | product _ _ => omega
  | @lane m _ _ T =>
    by_cases same : m=j
    · subst m; exact (skip (T.bound.2 rfl).2).elim
    omega

end Lachesis.FA4SplitContext.Corr.Fix.Block
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.AtCell.source
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.Chain.bypass
