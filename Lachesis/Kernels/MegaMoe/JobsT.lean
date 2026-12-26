import Kernels.MegaMoe.JobsT1
import Kernels.MegaMoe.JobsT2
import Kernels.MegaMoe.JobsT3
import Kernels.MegaMoe.JobsT4
import Kernels.MegaMoe.JobsT5
import Kernels.MegaMoe.JobsT6
import Kernels.MegaMoe.JobsT7
import Kernels.MegaMoe.JobsT8

/-! # Which lines use the tasks' words and their barriers, all together -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem taskUse_ok : ∀ p < len, p ∈ taskUse ∨ shutL clearN [] p = true := by
  intro p hp
  have h : shutL clearN taskUse p = true := by
    have key : ∀ {n a}, ((List.range n).all fun j => shutL clearN taskUse (a + j)) = true → a ≤ p → p < a + n → shutL clearN taskUse p = true := fun {n a} h h1 h2 => by
      have := List.all_eq_true.1 h (p - a) (List.mem_range.2 (by omega))
      rwa [show a + (p - a) = p by omega] at this
    have hl : len = 5930 := rfl
    by_cases h0 : p < 125
    · exact key clrN0 (by omega) (by omega)
    by_cases h1 : p < 250
    · exact key clrN1 (by omega) (by omega)
    by_cases h2 : p < 375
    · exact key clrN2 (by omega) (by omega)
    by_cases h3 : p < 500
    · exact key clrN3 (by omega) (by omega)
    by_cases h4 : p < 625
    · exact key clrN4 (by omega) (by omega)
    by_cases h5 : p < 750
    · exact key clrN5 (by omega) (by omega)
    by_cases h6 : p < 875
    · exact key clrN6 (by omega) (by omega)
    by_cases h7 : p < 1000
    · exact key clrN7 (by omega) (by omega)
    by_cases h8 : p < 1125
    · exact key clrN8 (by omega) (by omega)
    by_cases h9 : p < 1250
    · exact key clrN9 (by omega) (by omega)
    by_cases h10 : p < 1375
    · exact key clrN10 (by omega) (by omega)
    by_cases h11 : p < 1500
    · exact key clrN11 (by omega) (by omega)
    by_cases h12 : p < 1625
    · exact key clrN12 (by omega) (by omega)
    by_cases h13 : p < 1750
    · exact key clrN13 (by omega) (by omega)
    by_cases h14 : p < 1875
    · exact key clrN14 (by omega) (by omega)
    by_cases h15 : p < 2000
    · exact key clrN15 (by omega) (by omega)
    by_cases h16 : p < 2125
    · exact key clrN16 (by omega) (by omega)
    by_cases h17 : p < 2250
    · exact key clrN17 (by omega) (by omega)
    by_cases h18 : p < 2375
    · exact key clrN18 (by omega) (by omega)
    by_cases h19 : p < 2400
    · exact key clrN19 (by omega) (by omega)
    by_cases h20 : p < 2425
    · exact key clrN20 (by omega) (by omega)
    by_cases h21 : p < 2450
    · exact key clrN21 (by omega) (by omega)
    by_cases h22 : p < 2475
    · exact key clrN22 (by omega) (by omega)
    by_cases h23 : p < 2500
    · exact key clrN23 (by omega) (by omega)
    by_cases h24 : p < 2525
    · exact key clrN24 (by omega) (by omega)
    by_cases h25 : p < 2550
    · exact key clrN25 (by omega) (by omega)
    by_cases h26 : p < 2575
    · exact key clrN26 (by omega) (by omega)
    by_cases h27 : p < 2600
    · exact key clrN27 (by omega) (by omega)
    by_cases h28 : p < 2625
    · exact key clrN28 (by omega) (by omega)
    by_cases h29 : p < 2650
    · exact key clrN29 (by omega) (by omega)
    by_cases h30 : p < 2675
    · exact key clrN30 (by omega) (by omega)
    by_cases h31 : p < 2700
    · exact key clrN31 (by omega) (by omega)
    by_cases h32 : p < 2725
    · exact key clrN32 (by omega) (by omega)
    by_cases h33 : p < 2750
    · exact key clrN33 (by omega) (by omega)
    by_cases h34 : p < 2875
    · exact key clrN34 (by omega) (by omega)
    by_cases h35 : p < 3000
    · exact key clrN35 (by omega) (by omega)
    by_cases h36 : p < 3125
    · exact key clrN36 (by omega) (by omega)
    by_cases h37 : p < 3250
    · exact key clrN37 (by omega) (by omega)
    by_cases h38 : p < 3375
    · exact key clrN38 (by omega) (by omega)
    by_cases h39 : p < 3500
    · exact key clrN39 (by omega) (by omega)
    by_cases h40 : p < 3625
    · exact key clrN40 (by omega) (by omega)
    by_cases h41 : p < 3750
    · exact key clrN41 (by omega) (by omega)
    by_cases h42 : p < 3875
    · exact key clrN42 (by omega) (by omega)
    by_cases h43 : p < 4000
    · exact key clrN43 (by omega) (by omega)
    by_cases h44 : p < 4125
    · exact key clrN44 (by omega) (by omega)
    by_cases h45 : p < 4250
    · exact key clrN45 (by omega) (by omega)
    by_cases h46 : p < 4375
    · exact key clrN46 (by omega) (by omega)
    by_cases h47 : p < 4400
    · exact key clrN47 (by omega) (by omega)
    by_cases h48 : p < 4425
    · exact key clrN48 (by omega) (by omega)
    by_cases h49 : p < 4450
    · exact key clrN49 (by omega) (by omega)
    by_cases h50 : p < 4475
    · exact key clrN50 (by omega) (by omega)
    by_cases h51 : p < 4500
    · exact key clrN51 (by omega) (by omega)
    by_cases h52 : p < 4625
    · exact key clrN52 (by omega) (by omega)
    by_cases h53 : p < 4750
    · exact key clrN53 (by omega) (by omega)
    by_cases h54 : p < 4875
    · exact key clrN54 (by omega) (by omega)
    by_cases h55 : p < 5000
    · exact key clrN55 (by omega) (by omega)
    by_cases h56 : p < 5125
    · exact key clrN56 (by omega) (by omega)
    by_cases h57 : p < 5250
    · exact key clrN57 (by omega) (by omega)
    by_cases h58 : p < 5375
    · exact key clrN58 (by omega) (by omega)
    by_cases h59 : p < 5500
    · exact key clrN59 (by omega) (by omega)
    by_cases h60 : p < 5525
    · exact key clrN60 (by omega) (by omega)
    by_cases h61 : p < 5550
    · exact key clrN61 (by omega) (by omega)
    by_cases h62 : p < 5575
    · exact key clrN62 (by omega) (by omega)
    by_cases h63 : p < 5600
    · exact key clrN63 (by omega) (by omega)
    by_cases h64 : p < 5625
    · exact key clrN64 (by omega) (by omega)
    by_cases h65 : p < 5650
    · exact key clrN65 (by omega) (by omega)
    by_cases h66 : p < 5675
    · exact key clrN66 (by omega) (by omega)
    by_cases h67 : p < 5700
    · exact key clrN67 (by omega) (by omega)
    by_cases h68 : p < 5705
    · exact key clrN68 (by omega) (by omega)
    by_cases h69 : p < 5710
    · exact key clrN69 (by omega) (by omega)
    by_cases h70 : p < 5715
    · exact key clrN70 (by omega) (by omega)
    by_cases h71 : p < 5720
    · exact key clrN71 (by omega) (by omega)
    by_cases h72 : p < 5725
    · exact key clrN72 (by omega) (by omega)
    by_cases h73 : p < 5730
    · exact key clrN73 (by omega) (by omega)
    by_cases h74 : p < 5735
    · exact key clrN74 (by omega) (by omega)
    by_cases h75 : p < 5740
    · exact key clrN75 (by omega) (by omega)
    by_cases h76 : p < 5745
    · exact key clrN76 (by omega) (by omega)
    by_cases h77 : p < 5750
    · exact key clrN77 (by omega) (by omega)
    by_cases h78 : p < 5755
    · exact key clrN78 (by omega) (by omega)
    by_cases h79 : p < 5760
    · exact key clrN79 (by omega) (by omega)
    by_cases h80 : p < 5765
    · exact key clrN80 (by omega) (by omega)
    by_cases h81 : p < 5770
    · exact key clrN81 (by omega) (by omega)
    by_cases h82 : p < 5775
    · exact key clrN82 (by omega) (by omega)
    by_cases h83 : p < 5780
    · exact key clrN83 (by omega) (by omega)
    by_cases h84 : p < 5785
    · exact key clrN84 (by omega) (by omega)
    by_cases h85 : p < 5790
    · exact key clrN85 (by omega) (by omega)
    by_cases h86 : p < 5795
    · exact key clrN86 (by omega) (by omega)
    by_cases h87 : p < 5800
    · exact key clrN87 (by omega) (by omega)
    by_cases h88 : p < 5825
    · exact key clrN88 (by omega) (by omega)
    by_cases h89 : p < 5850
    · exact key clrN89 (by omega) (by omega)
    by_cases h90 : p < 5875
    · exact key clrN90 (by omega) (by omega)
    by_cases h91 : p < 5900
    · exact key clrN91 (by omega) (by omega)
    by_cases h92 : p < 5925
    · exact key clrN92 (by omega) (by omega)
    exact key clrN93 (by omega) (by omega)
  unfold shutL at h ⊢
  by_cases h0 : p ∈ taskUse
  · exact .inl h0
  · right
    have : taskUse.any (Nat.beq p) = false := by
      rw [Bool.eq_false_iff]; intro h1
      obtain ⟨x, h2, h3⟩ := List.any_eq_true.1 h1
      rw [Nat.beq_eq] at h3; exact h0 (h3 ▸ h2)
    rw [this] at h; exact h
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.taskUse_ok
