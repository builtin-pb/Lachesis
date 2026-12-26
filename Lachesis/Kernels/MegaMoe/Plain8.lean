import Kernels.MegaMoe.PlainT2

/-! # Tables: where lines update barriers, and of what kinds lines are -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

theorem mbs1 : ((List.range' 0 1600).all mbOk) = true := by decide +kernel
theorem mbs2 : ((List.range' 1600 200).all mbOk) = true := by decide +kernel
theorem mbs3 : ((List.range' 1800 200).all mbOk) = true := by decide +kernel
theorem mbs4 : ((List.range' 2000 310).all mbOk) = true := by decide +kernel
theorem mbs5 : ((List.range' 2310 200).all mbOk) = true := by decide +kernel
theorem mbs6 : ((List.range' 2510 170).all mbOk) = true := by decide +kernel
theorem mbs7 : ((List.range' 2680 40).all mbOk) = true := by decide +kernel
theorem mbs8 : ((List.range' 2720 2780).all mbOk) = true := by decide +kernel
theorem mbs_ok {p : Nat} (hp : p < len) : mbOk p = true := by
  unfold len at hp
  have at_ : ∀ {a b : Nat}, ((List.range' a b).all mbOk) = true → a ≤ p → p < a + b → mbOk p = true := fun h h1 h2 => List.all_eq_true.1 h p (List.mem_range'_1.2 ⟨h1, h2⟩)
  by_cases h1 : p < 1600; · exact at_ mbs1 (Nat.zero_le _) h1
  by_cases h2 : p < 1800; · exact at_ mbs2 (by omega) h2
  by_cases h3 : p < 2000; · exact at_ mbs3 (by omega) h3
  by_cases h4 : p < 2310; · exact at_ mbs4 (by omega) h4
  by_cases h5 : p < 2510; · exact at_ mbs5 (by omega) h5
  by_cases h6 : p < 2680; · exact at_ mbs6 (by omega) h6
  by_cases h7 : p < 2720; · exact at_ mbs7 (by omega) h7
  by_cases h8 : p < 5500; · exact at_ mbs8 (by omega) h8
  by_cases h9 : p < 5560; · exact at_ mbs9 (by omega) h9
  exact at_ mbs10 (by omega) (by omega)
theorem mbs_free : ([2983, 4623, 4950, 5340].all fun p => freeL.any fun (q, _, _, x) => Nat.beq p q && (mbOps p).all fun a => decide (a = .disp x 32 0)) = true := by decide +kernel
end Lachesis.MegaMoe
