import Proofs.Snapshot.Fp8Gemm.Result.Given

/-! # A visit's cluster, by its block

The corner of a visit's cluster is the corner of the block that the scheduler gave the cluster. -/
namespace Lachesis.Gemm.Result
open Front Project Flow Defined.Tile
open Lachesis.Gemm.Output (spot Corner tile)

variable {ℓ : KLaunch}

/-- The block whose cluster has that corner is the half tile each of its CTAs works on. -/
theorem cluster_block {C x y : Nat} (at_ : Corner ℓ C x y) (u : Nat) :
    clusterOf ℓ (128*(mine ℓ u x y).1) (128*(mine ℓ u x y).2) = C := by
  have even := at_.even
  rw [at_.index]
  have s : (spot ℓ u).1 < 2 ∧ (spot ℓ u).2 < 2 := ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩
  unfold clusterOf mine tile Defined.Tile.swaps
  generalize spot ℓ u = o at s
  cases alongN (M ℓ) (N ℓ) <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> congr 1 <;> simp only [Prod.mk.injEq,and_true] <;>
    constructor <;> omega

end Lachesis.Gemm.Result
