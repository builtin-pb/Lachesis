import Kernels.MegaMhc.SumNums

/-! # What the warps of a split reckon together

`SplitRun.numbers`: the eight warps of Post, warp 3 and warps 12 to 15, for the 64 rows of a tile and the 256 positions of a split. `tile_numbers`: the twenty splits, as `Computes` says. -/

namespace Lachesis.MegaMhc
open Front Flow
open Lachesis.Float (Arith)

/-- The legs of warp `p` of group `g` of Post. -/
noncomputable abbrev warpLeg (q : Nat) (last : Bool) (el : Nat → Nat → Nat → Nat → Bool) (g p : Nat) : Nat → Nat → Log := postLeg g q last (el g p)

/-- The warps over split `s` of row tile `tile`, `q` its number among its block's by its last two bits: `ρ g p` are the numbers of warp `p` of group `g` of Post, `ρc` of warp 3 and `ρd p` of warp `12 + p`.
The rows' new residuals `b` and X1 `x1` are what Post stores, and what it leaves in shared memory is what the others load. `sq` and `sx` are the sums stored of the residuals' squares and of X1's, and `prod` the products in Tensor Memory. -/
structure SplitRun (q s tile rows : Nat) (last : Bool) (a : Nat → RowInput) (b : Nat → RowOutput) (x1 : Nat → Nat → Nat) (sq sx : Nat → Nat) (prod : Nat → Nat → Nat)
    (el : Nat → Nat → Nat → Nat → Bool) (ρ : Nat → Nat → Nat → Nat → Valuation) (elc : Nat → Bool) (ρc : Nat → Valuation) (eld : Nat → Nat → Bool) (ρd : Nat → Nat → Valuation) : Prop where
  post : ∀ g < 2, ∀ p < 4, PostRun g q s last (el g p) (fun i => a (16 * p + i)) (ρ g p)
  coef : CoefRun q last elc (fun g i => postSum (warpLeg q last el g (i / 16)) (ρ g (i / 16)) 1 (i % 16)) ρc
  drain : ∀ p < 4, DrainRun p q tile rows last (eld p) (fun g i => postSum (warpLeg q last el g p) (ρ g p) 0 i) (fun i => prod (16 * p + i)) (ρd p)
  stored : ∀ g < 2, ∀ p < 4, ∀ i < 16, ∀ h < 256, h / 8 % 2 = g →
    (∀ r < 4, (b (16 * p + i)).residual r (256 * s + h) = postOut (warpLeg q last el g p) (ρ g p) r i h) ∧ x1 (16 * p + i) (256 * s + h) = postOut (warpLeg q last el g p) (ρ g p) 4 i h
  squares : ∀ p < 4, ∀ i < 16, sq (16 * p + i) = drainOut (drainLeg p q last (eld p)) (ρd p) i
  x1Squares : ∀ i < 64, sx i = coefOut (coefLeg q last elc) ρc i

variable {q s tile rows : Nat} {last : Bool} {a : Nat → RowInput} {b : Nat → RowOutput} {x1 : Nat → Nat → Nat} {sq sx : Nat → Nat} {prod : Nat → Nat → Nat}
  {el : Nat → Nat → Nat → Nat → Bool} {ρ : Nat → Nat → Nat → Nat → Valuation} {elc : Nat → Bool} {ρc : Nat → Valuation} {eld : Nat → Nat → Bool} {ρd : Nat → Nat → Valuation}

/-- **What a split's warps reckon for a row of the tile.** -/
theorem SplitRun.numbers (H : SplitRun q s tile rows last a b x1 sq sx prod el ρ elc ρc eld ρd) {i : Nat} (hi : i < 64) :
    (∀ h < 256, PostAt (a i) (b i) (x1 i) (256 * s + h)) ∧
    SplitSquares s 4 (fun h r c d => FP .fma [wide ((b i).residual r h), wide ((b i).residual r h), c] d) (sq i) ∧
    SplitSquares s 1 (fun h _ => AddSquare (x1 i h)) (sx i) := by
  obtain ⟨p, k, hp, hk, rfl⟩ : ∃ p k, p < 4 ∧ k < 16 ∧ i = 16 * p + k := ⟨i / 16, i % 16, by omega, by omega, by omega⟩
  have N := fun g hg => (H.post g hg p hp).numbers (b := fun i => b (16 * p + i)) (x1 := fun i => x1 (16 * p + i)) (H.stored g hg p hp) hk
  refine ⟨fun h hh => ((N (h / 8 % 2) (by omega)).1 h hh rfl).1, ⟨_, H.squares p hp k hk ▸ (H.drain p hp).squares hk, fun g hg => (N g hg).2.1⟩, ⟨_, H.x1Squares _ hi ▸ H.coef.numbers hi, fun g hg => ?_⟩⟩
  beta_reduce
  rw [show (16 * p + k) / 16 = p by omega, show (16 * p + k) % 16 = k by omega]
  exact (N g hg).2.2

/-- The halves that Post puts in Tensor Memory for the products: operand `1 + 4 r + 2 (i / 8) + h % 2` of its store in turn `h / 16 % 4` of hidden block `h / 64`, in lane `4 (i % 8) + h / 2 % 4` of warp `p` of group `h / 8 % 2`. -/
theorem SplitRun.cells (H : SplitRun q s tile rows last a b x1 sq sx prod el ρ elc ρc eld ρd) {p i r h : Nat} (hp : p < 4) (hi : i < 16) (hr : r < 4) (hh : h < 256) :
    postCell (warpLeg q last el (h / 8 % 2) p) (ρ (h / 8 % 2) p) r i h = wide ((b (16 * p + i)).residual r (256 * s + h)) :=
  (((H.post _ (by omega) p hp).numbers (b := fun i => b (16 * p + i)) (x1 := fun i => x1 (16 * p + i)) (H.stored _ (by omega) p hp) hi).1 h hh rfl).2 r hr

/-- **The twenty splits of a tile**: `Post`, and the sums that Mix and Norm take. -/
theorem tile_numbers {a : Nat → RowInput} {b : Nat → RowOutput} {x1 sq sx : Nat → Nat → Nat}
    (H : ∀ s < 20, ∃ q last prod el ρ elc ρc eld ρd, SplitRun q s tile rows last a b x1 (sq · s) (sx · s) prod el ρ elc ρc eld ρd) {i : Nat} (hi : i < 64) :
    Post (a i) (b i) (x1 i) ∧
    (∀ s < 20, SplitSquares s 4 (fun h r c d => FP .fma [wide ((b i).residual r h), wide ((b i).residual r h), c] d) (sq i s)) ∧
    ∀ s < 20, SplitSquares s 1 (fun h _ => AddSquare (x1 i h)) (sx i s) := by
  have N : ∀ s < 20, (∀ h < 256, PostAt (a i) (b i) (x1 i) (256 * s + h)) ∧ SplitSquares s 4 (residualSquare (b i)) (sq i s) ∧ SplitSquares s 1 (x1Square (x1 i)) (sx i s) := fun s hs => by
    obtain ⟨_, _, _, _, _, _, _, _, _, h⟩ := H s hs
    exact h.numbers hi
  refine ⟨fun h hh => ?_, fun s hs => (N s hs).2.1, fun s hs => (N s hs).2.2⟩
  have := (N (h / 256) (by omega)).1 (h % 256) (by omega)
  rwa [Nat.div_add_mod] at this

#print axioms SplitRun.numbers
#print axioms SplitRun.cells
#print axioms tile_numbers
end Lachesis.MegaMhc
