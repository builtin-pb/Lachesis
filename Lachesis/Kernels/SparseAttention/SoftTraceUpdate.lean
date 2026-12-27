import Kernels.SparseAttention.SoftTraceSite

/-! # Recovering the lane update from local arithmetic

The sources still to be identified are the two halves of the score,
the mask, the shared maximum and the warp decision. Neither the content of
unwritten memory nor the result of another warp's vote is assumed. -/

namespace Lachesis.SparseAttention.Soft
open Front
variable {k : KLaunch} {d : KDecoded} {t : Thread k}

/-- A peer reads each 16-byte score packet as two 8-byte words. -/
theorem component_peer {sent recv : Nat → Nat}
    (pair : ∀ l < 8, ∀ u < 2, recv (2*l+u) = bits (quad sent l) (64*u) 64)
    {i : Nat} (hi : i < 32) (word : sent i < 2^32) : component recv i = sent i := by
  have eq := pair (i/4) (by omega) (i/2%2) (by omega)
  rw [show 2*(i/4)+i/2%2 = i/2 by omega] at eq
  rw [component,eq]
  have small (x y : Nat) : cat 32 x y < 2^64 := by unfold cat; omega
  rw [quad,bits_cat (by omega) (small _ _) (small _ _)]
  split
  · rcases Nat.mod_two_eq_zero_or_one i with e|e
    · rw [e,show 4*(i/4) = i by omega]; unfold bits cat; omega
    · rw [e,show 4*(i/4)+1 = i by omega]; unfold bits cat; omega
  · rcases Nat.mod_two_eq_zero_or_one i with e|e
    · rw [e,show 4*(i/4)+2 = i by omega]; unfold bits cat; omega
    · rw [e,show 4*(i/4)+3 = i by omega]; unfold bits cat; omega

structure Tile.Facts (a : Tile) (k : KLaunch) (top total center : Nat) : Prop where
  score : ∀ l < 32, a.own l < 2^32 → G .add
    [if a.mask.testBit l then a.own l else negInf,component a.recv l] (a.lane.score l)
  peak : Peak a.lane.score (scale2 k) a.lane.peak
  both : G high [a.lane.peak,a.otherPeak] a.lane.both
  top : G high [top,a.lane.both] a.lane.top
  delta : G .sub [a.lane.both,center] a.lane.change
  move : if a.moves then G high [a.lane.both,center] a.lane.center ∧
      ∃ x, G .sub [center,a.lane.center] x ∧ Float.Holds .ex2 false [x] a.lane.factor
    else a.lane.center = center ∧ a.lane.factor = one
  power : ∃ z, G .neg [a.lane.center] z ∧ ∀ l < 32, ∃ x,
    G .fma [a.lane.score l,scale2 k,z] x ∧ Float.Holds .ex2 false [x] (a.lane.power l) ∧
    Half (a.lane.power l) (a.lane.rounded l)
  sum : Total a.lane.power total a.lane.factor a.lane.total
  pairs : a.lane.rounded = rounded a.q
  width : ∀ i < 16, a.q i < 2^32

theorem Tile.Facts.update {w : Row} {a : Tile} {r j b g h top total center : Nat} {logical : Bool}
    (facts : a.Facts k top total center) (mask : a.mask = maskWord k r (64*j+32*b))
    (self : w.lane j b h = a.lane)
    (start : top = if j = 0 then negInf else (w.lane (j-1) b h).top)
    (prior : total = if j = 0 then 0 else (w.lane (j-1) b h).total)
    (old : center = if j = 0 then 0xf149f2ca else (w.lane (j-1) b h).center)
    (dots : ∀ l < 32,
      let q := query k d r (32*g+h)
      let v := operand k d logical r j (32*b+l)
      Chain 18 (q ∘ feature b) (v ∘ feature b) 0 (a.own l) ∧
      Chain 18 (q ∘ feature (1-b)) (v ∘ feature (1-b)) 0 (component a.recv l))
    (peer : (w.lane j (1-b) h).peak = a.otherPeak) (moves : w.moves j b = a.moves) :
    Update k d r g logical w j b h := by
  dsimp only [Update]
  rw [self,← start,← prior,← old,peer,moves]
  refine ⟨?_,facts.peak,facts.both,facts.top,facts.delta,facts.move,facts.power,facts.sum⟩
  intro l hl
  obtain ⟨hu,hv⟩ := dots l hl
  have bound : a.own l < 2^32 := by
    obtain ⟨s,_,hs,h⟩ := hu
    rw [← hs]
    exact (h 17 (by decide)).1
  refine ⟨_,_,hu,hv,?_⟩
  simpa only [mask,MaskUse.bit hl,Nat.add_assoc] using facts.score l hl bound

end Lachesis.SparseAttention.Soft
