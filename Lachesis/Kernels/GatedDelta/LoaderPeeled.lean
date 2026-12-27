import Kernels.GatedDelta.LoaderCopy

/-! # Copies with the token coordinate hoisted -/

namespace Lachesis.GatedDelta.Loader
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

set_option maxHeartbeats 1600000 in
set_option pp.maxSteps 96 in
theorem operandPeeled (s : Setup k d) (p : Piece) (l : Port) (u : Fin 2)
    (hp : p = .single ∨ p = .pad) :
    Operand k d t p l u := by
  intro a f h j z n m b q hh hr _ low saved cont
  have ht := s.ofText t
  have hp' : a+64*j < 2^31 := by omega
  have dest := destDisp l z u u.isLt
  have hl : (inputs k t.1 p l a h j z ++ b).all (fun y => y.1 < (sites p l).reg u) = true := by
    rw [List.all_append,low,Bool.and_true]
    cases p <;> cases l <;> fin_cases u <;> rfl
  refine focused saved cont ?_
  intro post
  cases l
  case key =>
    rcases hp with rfl | rfl
    · fin_cases u
      all_goals
        refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Go.alu ht rfl rfl rfl rfl rfl (stage (x := .key) z) ?_
        refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Go.alu ht rfl rfl rfl rfl rfl (slot (x := .key) z) ?_
        iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Walk.policy s rfl rfl rfl ?_
        refine issue s .key hh hp' (by decide) rfl rfl
          (congrArg some dest) rfl
          (congrArg some (arriveDisp .key z)) rfl ?_
        exact dropHigh 6 _ post hl rfl rfl
    · fin_cases u
      all_goals
        refine Go.alu ht rfl rfl rfl rfl rfl (s.stepWork t (j := 1) (by decide)) ?_
        refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Go.alu ht rfl rfl rfl rfl rfl (stage (x := .key) z) ?_
        iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Walk.policy s rfl rfl rfl ?_
        refine issue s .key hh hp' (by decide) rfl rfl
          (congrArg some dest) rfl
          (congrArg some (arriveDisp .key z)) rfl ?_
        exact dropHigh 5 _ post hl rfl rfl
  case query =>
    rcases hp with rfl | rfl <;> fin_cases u
    all_goals
      refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
      refine Go.alu ht rfl rfl rfl rfl rfl (stage (x := .query) z) ?_
      refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
      refine Go.alu ht rfl rfl rfl rfl rfl (slot (x := .query) z) ?_
      iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
      refine Walk.policy s rfl rfl rfl ?_
      refine issue s .query hh hp' (by decide) rfl rfl
        (congrArg some dest) rfl
        (congrArg some (arriveDisp .query z)) rfl ?_
      exact dropHigh 6 _ post hl rfl rfl
  case value =>
    rcases hp with rfl | rfl
    · fin_cases u
      all_goals
        refine Go.alu ht rfl rfl rfl rfl rfl (s.stepWork t (j := 2) (by decide)) ?_
        iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Walk.policy s rfl rfl rfl ?_
        refine issue s .value hh hp' (by decide) rfl rfl
          (congrArg some dest) rfl
          (congrArg some (zeroDisp .value z)) rfl ?_
        exact dropHigh 3 _ post hl rfl rfl
    · fin_cases u
      all_goals
        refine Go.alu ht rfl rfl rfl rfl rfl (s.stepWork t (j := 2) (by decide)) ?_
        refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Go.alu ht rfl rfl rfl rfl rfl (stage (x := .value) z) ?_
        refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Go.alu ht rfl rfl rfl rfl rfl (slot (x := .value) z) ?_
        iterate 2 refine Go.alu ht rfl rfl rfl rfl rfl rfl ?_
        refine Walk.policy s rfl rfl rfl ?_
        refine issue s .value hh hp' (by decide) rfl rfl
          (congrArg some dest) rfl
          (congrArg some (arriveDisp .value z)) rfl ?_
        exact dropHigh 7 _ post hl rfl rfl

end Lachesis.GatedDelta.Loader
