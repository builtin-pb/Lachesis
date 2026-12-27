import Kernels.AllReduce.CountNorm

/-! # Connecting the two butterflies in each norm block

For the register family of a block, each warp exchanges values with its
butterfly partners. The second butterfly starts with the shared partials
and a zero on each of the four remaining lanes. -/

namespace Lachesis.AllReduce.History
open Front
variable {S : Launches} {C : Calls} {H : History S C} {P : ∀ t, H.Prefix t}

def NormPlans.Linked (N : NormPlans P) : Prop :=
  ∀ (j n row r : ℕ), C.rows[j]? = some n → row < n → r < 8 → ∀ U : ℕ → ℕ → ℕ,
    (∀ i < 896, ∃ (t : S.Thread) (hn : 8 ≤ t.1.val%16),
      t.1.val = norm j r ∧ t.2.1.val = row ∧ t.2.2.val = i ∧ U i = (N t hn).R) →
    (∀ q < 28, Replies (fun i => U (32*q+i)) 95 280) ∧
    (∀ q < 28, Replies (fun i => U (32*q+i)) 301 305) ∧
    (∀ i < 896, U i 301 = if i%32 < 28 then U (32*(i%32)) 294 else 0)

end Lachesis.AllReduce.History
