import Kernels.MegaMoeEightGpus.LoadT2
import Kernels.MegaMoeEightGpus.LoadT3
import Kernels.MegaMoeEightGpus.LoadT4

/-! # Which lines touch the stages -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem off_all {p : Nat} (hp : p < tlen) : shutL clearL (loadLs ++ lastUse) p = true := by
  have hp : p < 6503 := hp
  by_cases h0 : p < 1192
  · exact shutFrom_at off0 (by omega) (by omega)
  by_cases h1 : p < 1283
  · exact shutFrom_at off1 (by omega) (by omega)
  by_cases h2 : p < 1486
  · exact shutFrom_at off2 (by omega) (by omega)
  by_cases h3 : p < 1603
  · exact shutFrom_at off3 (by omega) (by omega)
  by_cases h4 : p < 1646
  · exact shutFrom_at off4 (by omega) (by omega)
  by_cases h5 : p < 1796
  · exact shutFrom_at off5 (by omega) (by omega)
  by_cases h6 : p < 1859
  · exact shutFrom_at off6 (by omega) (by omega)
  by_cases h7 : p < 2099
  · exact shutFrom_at off7 (by omega) (by omega)
  by_cases h8 : p < 2474
  · exact shutFrom_at off8 (by omega) (by omega)
  by_cases h9 : p < 2666
  · exact shutFrom_at off9 (by omega) (by omega)
  by_cases h10 : p < 3107
  · exact shutFrom_at off10 (by omega) (by omega)
  by_cases h11 : p < 3207
  · exact shutFrom_at off11 (by omega) (by omega)
  by_cases h12 : p < 3447
  · exact shutFrom_at off12 (by omega) (by omega)
  by_cases h13 : p < 3929
  · exact shutFrom_at off13 (by omega) (by omega)
  by_cases h14 : p < 4023
  · exact shutFrom_at off14 (by omega) (by omega)
  by_cases h15 : p < 4355
  · exact shutFrom_at off15 (by omega) (by omega)
  by_cases h16 : p < 4481
  · exact shutFrom_at off16 (by omega) (by omega)
  by_cases h17 : p < 4540
  · exact shutFrom_at off17 (by omega) (by omega)
  by_cases h18 : p < 4582
  · exact shutFrom_at off18 (by omega) (by omega)
  by_cases h19 : p < 4903
  · exact shutFrom_at off19 (by omega) (by omega)
  by_cases h20 : p < 5033
  · exact shutFrom_at off20 (by omega) (by omega)
  by_cases h21 : p < 5090
  · exact shutFrom_at off21 (by omega) (by omega)
  by_cases h22 : p < 5122
  · exact shutFrom_at off22 (by omega) (by omega)
  by_cases h23 : p < 5285
  · exact shutFrom_at off23 (by omega) (by omega)
  by_cases h24 : p < 5386
  · exact shutFrom_at off24 (by omega) (by omega)
  by_cases h25 : p < 5532
  · exact shutFrom_at off25 (by omega) (by omega)
  by_cases h26 : p < 5700
  · exact shutFrom_at off26 (by omega) (by omega)
  exact shutFrom_at off27 (by omega) (by omega)
end Lachesis.MegaMoeEightGpus
