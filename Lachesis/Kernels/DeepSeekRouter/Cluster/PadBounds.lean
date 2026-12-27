import Kernels.DeepSeekRouter.Cluster.TileFacts

/-! # Exact sizes for one tile's padding loop -/

namespace Lachesis.Router.Cluster
open Front Flow

variable {g : Gate} {A B : Launched}

theorem padLimit (c : Call g A B) : capacity A.ℓ * tile A.ℓ ≤ 65536 :=
  Nat.mul_le_mul (room c) (tactic_bounds c).2

theorem batchSafe (c : Call g A B) {z : Nat} (hz : z < capacity A.ℓ) :
    z < 2^31 ∧ z+1 < 2^31 ∧ (z+1)*tile A.ℓ ≤ capacity A.ℓ*tile A.ℓ := by
  have := room c
  exact ⟨by omega,by omega,Nat.mul_le_mul_right _ hz⟩

theorem allSafe (c : Call g A B) {z n : Nat}
    (hz : z ≤ capacity A.ℓ) (hn : n ≤ 2048) :
    z * tile A.ℓ + n < 2^31 := by
  have := (Nat.mul_le_mul_right (tile A.ℓ) hz).trans (padLimit c)
  omega

theorem padLt {a b : Nat} (ha : a < 2^31) (hb : b < 2^31) :
    AluOp.apply (.setp .lt 32 true) [a,b] = ind (a < b) := by
  rw [a_lts,toInt_small ha,toInt_small hb]
  simp [ind]

theorem padGe {a b : Nat} (ha : a < 2^31) (hb : b < 2^31) :
    AluOp.apply (.setp .ge 32 true) [a,b] = ind (b ≤ a) := by
  rw [a_ges,toInt_small ha,toInt_small hb]
  simp [ind]

theorem padGt {a b : Nat} (ha : a < 2^31) (hb : b < 2^31) :
    AluOp.apply (.setp .gt 32 true) [a,b] = ind (b < a) := by
  rw [a_gts,toInt_small ha,toInt_small hb]
  simp [ind]

theorem padNe {a b : Nat} (ha : a < 2^31) (hb : b < 2^31) :
    AluOp.apply (.setp .ne 32 true) [a,b] = ind (a ≠ b) := by
  simp [AluOp.apply,Cmp.on,Cmp.test,toInt_small ha,toInt_small hb,ind]

theorem padEq64 {a : Nat} (ha : a < 16) :
    AluOp.apply (.setp .eq 64 true) [a,0] = ind (a = 0) := by
  interval_cases a <;> decide

theorem residual {p hi : Nat} (lo : p < hi) (short : hi-p < 4) :
    AluOp.apply (.setp .gt 32 false) [ofInt 32 (↑p-hi),4294967280] = 1 := by
  rw [a_gtu]
  unfold ofInt
  exact ind_one (by omega)

end Lachesis.Router.Cluster
