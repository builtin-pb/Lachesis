import Kernels.MegaMoe.CellsT1
import Kernels.MegaMoe.CellsT2
import Kernels.MegaMoe.CellsT3
import Kernels.MegaMoe.CellsT4
import Kernels.MegaMoe.CellsT5
import Kernels.MegaMoe.CellsT6
import Kernels.MegaMoe.CellsT7

/-! # The word that says where the column is: which lines use it -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

theorem col_lines {p : Nat} (hp : p < len) : shutL (clearB 205936 205940) [146, 2735] p = true := by
  have get : ∀ {a n : Nat}, ((List.range n).all fun j => shutL (clearB 205936 205940) [146, 2735] (a + j)) = true → a ≤ p → p < a + n → shutL (clearB 205936 205940) [146, 2735] p = true := fun {a n} h h1 h2 => by
    have := List.all_eq_true.1 h (p - a) (List.mem_range.2 (by omega))
    rwa [show a + (p - a) = p by omega] at this
  have hp : p < 5930 := hp
  by_cases h0 : p < 2000
  · exact get col0 (by omega) (by omega)
  by_cases h1 : p < 2100
  · exact get col1 (by omega) (by omega)
  by_cases h2 : p < 2200
  · exact get col2 (by omega) (by omega)
  by_cases h3 : p < 2300
  · exact get col3 (by omega) (by omega)
  by_cases h4a : p < 2325
  · exact get col4a (by omega) (by omega)
  by_cases h4b : p < 2350
  · exact get col4b (by omega) (by omega)
  by_cases h4c : p < 2375
  · exact get col4c (by omega) (by omega)
  by_cases h4d : p < 2400
  · exact get col4d (by omega) (by omega)
  by_cases h5 : p < 2500
  · exact get col5 (by omega) (by omega)
  by_cases h6 : p < 2600
  · exact get col6 (by omega) (by omega)
  by_cases h7 : p < 2700
  · exact get col7 (by omega) (by omega)
  by_cases h8 : p < 2800
  · exact get col8 (by omega) (by omega)
  by_cases h9 : p < 2900
  · exact get col9 (by omega) (by omega)
  by_cases h10 : p < 3000
  · exact get col10 (by omega) (by omega)
  by_cases h11 : p < 3100
  · exact get col11 (by omega) (by omega)
  by_cases h12 : p < 3200
  · exact get col12 (by omega) (by omega)
  by_cases h13 : p < 3300
  · exact get col13 (by omega) (by omega)
  by_cases h14 : p < 3400
  · exact get col14 (by omega) (by omega)
  by_cases h15 : p < 3500
  · exact get col15 (by omega) (by omega)
  by_cases h16 : p < 3600
  · exact get col16 (by omega) (by omega)
  by_cases h17 : p < 3700
  · exact get col17 (by omega) (by omega)
  by_cases h18 : p < 3800
  · exact get col18 (by omega) (by omega)
  by_cases h19 : p < 3900
  · exact get col19 (by omega) (by omega)
  by_cases h20 : p < 4000
  · exact get col20 (by omega) (by omega)
  by_cases h21 : p < 4100
  · exact get col21 (by omega) (by omega)
  by_cases h22 : p < 4200
  · exact get col22 (by omega) (by omega)
  by_cases h23 : p < 4300
  · exact get col23 (by omega) (by omega)
  by_cases h24 : p < 4400
  · exact get col24 (by omega) (by omega)
  by_cases h25 : p < 4500
  · exact get col25 (by omega) (by omega)
  by_cases h26 : p < 4600
  · exact get col26 (by omega) (by omega)
  by_cases h27 : p < 4700
  · exact get col27 (by omega) (by omega)
  by_cases h28 : p < 4800
  · exact get col28 (by omega) (by omega)
  by_cases h29 : p < 4900
  · exact get col29 (by omega) (by omega)
  by_cases h30 : p < 5000
  · exact get col30 (by omega) (by omega)
  by_cases h31 : p < 5100
  · exact get col31 (by omega) (by omega)
  by_cases h32 : p < 5200
  · exact get col32 (by omega) (by omega)
  by_cases h33 : p < 5300
  · exact get col33 (by omega) (by omega)
  by_cases h34 : p < 5400
  · exact get col34 (by omega) (by omega)
  by_cases h35 : p < 5500
  · exact get col35 (by omega) (by omega)
  by_cases h36 : p < 5600
  · exact get col36 (by omega) (by omega)
  by_cases h37 : p < 5700
  · exact get col37 (by omega) (by omega)
  by_cases h38 : p < 5800
  · exact get col38 (by omega) (by omega)
  by_cases h39 : p < 5900
  · exact get col39 (by omega) (by omega)
  exact get col40 (by omega) (by omega)
end Lachesis.MegaMoe
