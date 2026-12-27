import Kernels.DeepSeekRouter.Cluster.Values
import Proofs.Kit.Flow.Arith

/-! # From a count to a tile count

The host chooses one of the five powers of two. On the loose path the
rounding addition and the signed shift are retained exactly. -/

namespace Lachesis.Router.Cluster
open Front Flow

variable {g : Gate} {A B : Launched}

def rounded (k : KLaunch) (x : Nat) : Nat :=
  ofInt 32 (toInt 32 ((x + (tile k - 1)) % 2^32) / tile k)

theorem tactic_bounds (c : Call g A B) : 8 ≤ tile A.ℓ ∧ tile A.ℓ ≤ 128 := by
  obtain ⟨lo,hi,eq⟩ := c.tactic
  rw [eq]
  exact ⟨Nat.pow_le_pow_right (by decide : 2 > 0) lo,Nat.pow_le_pow_right (by decide : 2 > 0) hi⟩

theorem room (c : Call g A B) : capacity A.ℓ ≤ 512 := by
  have ht := (tactic_bounds c).1
  have n := c.tokens
  unfold capacity
  dsimp only
  have h : (8 * rows A.ℓ - min (8 * rows A.ℓ) 256) / tile A.ℓ < 257 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
  omega

theorem shift (c : Call g A B) {x : Nat} :
    AluOp.apply (.shl 32) [x,field A.ℓ 104 4] = x * tile A.ℓ % 2^32 := by
  obtain ⟨lo,hi,eq⟩ := c.tactic
  apply a_shl
  rw [Nat.mod_eq_of_lt (by omega),show Nat.min (field A.ℓ 104 4) 32 = field A.ℓ 104 4 from Nat.min_eq_left (by omega),eq]

theorem mask (c : Call g A B) :
    AluOp.apply (.not 32) [0xffffffff * tile A.ℓ % 2^32] = tile A.ℓ - 1 := by
  have := tactic_bounds c
  rw [a_not]
  omega

theorem signed_shift (c : Call g A B) {x : Nat} :
    AluOp.apply (.shr 32 true) [x,field A.ℓ 104 4] = ofInt 32 (toInt 32 x / tile A.ℓ) := by
  obtain ⟨lo,hi,eq⟩ := c.tactic
  change ofInt 32 (toInt 32 x / 2 ^ Nat.min (field A.ℓ 104 4 % 2^32) 32) = _
  rw [Nat.mod_eq_of_lt (by omega), show Nat.min (field A.ℓ 104 4) 32 = field A.ℓ 104 4 from Nat.min_eq_left (by omega),eq]
  push_cast
  rfl

theorem rounded_exact (c : Call g A B) (V : Values A.ℓ) (e : Nat) :
    rounded A.ℓ (count A.ℓ V.expert e) = tilesOf A.ℓ V.expert e := by
  have h1 := tactic_bounds c
  have h2 := c.tokens
  have h3 := V.count_bound e
  let x := count A.ℓ V.expert e
  have bound : x + tile A.ℓ - 1 < 2^31 := by unfold x; omega
  unfold rounded tilesOf
  rw [show (count A.ℓ V.expert e + (tile A.ℓ - 1)) % 2^32 = x + tile A.ℓ - 1 by unfold x; omega,
      toInt_small bound, ← Int.natCast_ediv]
  exact ofInt_nat ((Nat.div_le_self _ _).trans_lt (by omega))

end Lachesis.Router.Cluster
