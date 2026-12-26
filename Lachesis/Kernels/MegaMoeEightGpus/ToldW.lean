import Kernels.MegaMoeEightGpus.ToldV

/-! # The counters: nobody else uses them -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- **Every other line of the text is clear of a block's 384 counters**, but for the last part's, which uses the bytes again. -/
theorem cntShut : ∀ p < tlen, p ∈ cntUse ++ lastUse ∨ ∃ Z : Nat → Nat → Bool, (∀ n v, Z n v = true → clearB 0 1536 n v = true) ∧ shutL Z [] p = true := fun p hp => by
  have hp : p < 6503 := hp
  have key : shutL (clearB 0 1536) (cntUse ++ lastUse) p = true := by
    by_cases h0 : p < 1192
    · exact shutFrom_at cnt0 (by omega) (by omega)
    by_cases h1 : p < 1283
    · exact shutFrom_at cntA1 (by omega) (by omega)
    by_cases h2 : p < 1486
    · exact shutFrom_at cnt2 (by omega) (by omega)
    by_cases h3 : p < 1603
    · exact shutFrom_at cnt3 (by omega) (by omega)
    by_cases h4 : p < 1646
    · exact shutFrom_at cnt4 (by omega) (by omega)
    by_cases h5 : p < 1796
    · exact shutFrom_at cnt5 (by omega) (by omega)
    by_cases h6 : p < 1859
    · exact shutFrom_at cnt6 (by omega) (by omega)
    by_cases h7 : p < 2099
    · exact shutFrom_at cnt7 (by omega) (by omega)
    by_cases h8 : p < 2474
    · exact shutFrom_at cnt8 (by omega) (by omega)
    by_cases h9 : p < 2666
    · exact shutFrom_at cnt9 (by omega) (by omega)
    by_cases h10 : p < 3107
    · exact shutFrom_at cnt10 (by omega) (by omega)
    by_cases h11 : p < 3207
    · exact shutFrom_at cnt11 (by omega) (by omega)
    by_cases h12 : p < 3447
    · exact shutFrom_at cnt12 (by omega) (by omega)
    by_cases h13 : p < 3929
    · exact shutFrom_at cnt13 (by omega) (by omega)
    by_cases h14 : p < 4023
    · exact shutFrom_at cnt14 (by omega) (by omega)
    by_cases h15 : p < 4355
    · exact shutFrom_at cnt15 (by omega) (by omega)
    by_cases h16 : p < 4481
    · exact shutFrom_at cnt16 (by omega) (by omega)
    by_cases h17 : p < 4540
    · exact shutFrom_at cnt17 (by omega) (by omega)
    by_cases h18 : p < 4582
    · exact shutFrom_at cnt18 (by omega) (by omega)
    by_cases h19 : p < 4903
    · exact shutFrom_at cnt19 (by omega) (by omega)
    by_cases h20 : p < 5033
    · exact shutFrom_at cnt20 (by omega) (by omega)
    by_cases h21 : p < 5090
    · exact shutFrom_at cnt21 (by omega) (by omega)
    by_cases h22 : p < 5122
    · exact shutFrom_at cnt22 (by omega) (by omega)
    by_cases h23 : p < 5285
    · exact shutFrom_at cnt23 (by omega) (by omega)
    by_cases h24 : p < 5386
    · exact shutFrom_at cnt24 (by omega) (by omega)
    by_cases h25 : p < 5532
    · exact shutFrom_at cnt25 (by omega) (by omega)
    by_cases h26 : p < 5700
    · exact shutFrom_at cnt26 (by omega) (by omega)
    by_cases h27 : p < 6060
    · exact shutFrom_at cnt27 (by omega) (by omega)
    by_cases h28 : p < 6170
    · exact shutFrom_at cnt28 (by omega) (by omega)
    by_cases h29 : p < 6280
    · exact shutFrom_at cnt29 (by omega) (by omega)
    exact shutFrom_at cnt30 (by omega) (by omega)
  exact (shutL_iff.1 key).imp_right fun h => ⟨_, fun _ _ h => h, h⟩
end Lachesis.MegaMoeEightGpus
