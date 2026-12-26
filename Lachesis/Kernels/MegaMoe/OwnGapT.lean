import Kernels.MegaMoe.OwnGapA
import Kernels.MegaMoe.OwnGapB
import Kernels.MegaMoe.OwnGapC
import Kernels.MegaMoe.OwnGapD
import Kernels.MegaMoe.OwnGapE

/-! # Bytes 64 to 1,023 of a block's array are only the last copy's: tables -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

theorem gapL : ∀ p < len, p ∈ lastUse ∨ ∃ Z : Nat → Nat → Bool, (∀ n v, Z n v = true → clearB 64 1024 n v = true) ∧ shutL Z [] p = true := fun p hp => by
  have get : ∀ {a n : Nat}, ((List.range n).all fun j => shutL (clearB 64 1024) lastUse (a + j)) = true → a ≤ p → p < a + n → shutL (clearB 64 1024) lastUse p = true := fun {a n} h h1 h2 => by
    have := List.all_eq_true.1 h (p - a) (List.mem_range.2 (by omega))
    rwa [show a + (p - a) = p by omega] at this
  have hp : p < 5930 := hp
  refine (shutL_iff.1 (?_ : shutL (clearB 64 1024) lastUse p = true)).imp id fun h => ⟨_, fun _ _ h => h, h⟩
  by_cases h0 : p < 1000
  · exact get gap0 (by omega) (by omega)
  by_cases h1 : p < 1500
  · exact get gap1 (by omega) (by omega)
  by_cases h2 : p < 1750
  · exact get gap2 (by omega) (by omega)
  by_cases h3 : p < 2000
  · exact get gap3 (by omega) (by omega)
  by_cases h4 : p < 2250
  · exact get gap4 (by omega) (by omega)
  by_cases h5 : p < 2500
  · exact get gap5 (by omega) (by omega)
  by_cases h6 : p < 2600
  · exact get gap6 (by omega) (by omega)
  by_cases h7 : p < 2700
  · exact get gap7 (by omega) (by omega)
  by_cases h8 : p < 2800
  · exact get gap8 (by omega) (by omega)
  by_cases h9 : p < 2900
  · exact get gap9 (by omega) (by omega)
  by_cases h10 : p < 3000
  · exact get gap10 (by omega) (by omega)
  by_cases h11 : p < 3100
  · exact get gap11 (by omega) (by omega)
  by_cases h12 : p < 3200
  · exact get gap12 (by omega) (by omega)
  by_cases h13 : p < 3300
  · exact get gap13 (by omega) (by omega)
  by_cases h14 : p < 3400
  · exact get gap14 (by omega) (by omega)
  by_cases h15 : p < 3500
  · exact get gap15 (by omega) (by omega)
  by_cases h16 : p < 3600
  · exact get gap16 (by omega) (by omega)
  by_cases h17 : p < 3700
  · exact get gap17 (by omega) (by omega)
  by_cases h18 : p < 3800
  · exact get gap18 (by omega) (by omega)
  by_cases h19 : p < 3900
  · exact get gap19 (by omega) (by omega)
  by_cases h20 : p < 4000
  · exact get gap20 (by omega) (by omega)
  by_cases h21 : p < 4100
  · exact get gap21 (by omega) (by omega)
  by_cases h22 : p < 4200
  · exact get gap22 (by omega) (by omega)
  by_cases h23 : p < 4300
  · exact get gap23 (by omega) (by omega)
  by_cases h24 : p < 4400
  · exact get gap24 (by omega) (by omega)
  by_cases h25 : p < 4500
  · exact get gap25 (by omega) (by omega)
  by_cases h26 : p < 4600
  · exact get gap26 (by omega) (by omega)
  by_cases h27 : p < 4700
  · exact get gap27 (by omega) (by omega)
  by_cases h28 : p < 4800
  · exact get gap28 (by omega) (by omega)
  by_cases h29 : p < 4900
  · exact get gap29 (by omega) (by omega)
  by_cases h30 : p < 5000
  · exact get gap30 (by omega) (by omega)
  by_cases h31 : p < 5100
  · exact get gap31 (by omega) (by omega)
  by_cases h32 : p < 5200
  · exact get gap32 (by omega) (by omega)
  by_cases h33 : p < 5300
  · exact get gap33 (by omega) (by omega)
  by_cases h34 : p < 5400
  · exact get gap34 (by omega) (by omega)
  by_cases h35 : p < 5500
  · exact get gap35 (by omega) (by omega)
  exact get gap36 (by omega) (by omega)
end Lachesis.MegaMoe
