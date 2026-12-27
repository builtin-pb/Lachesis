import Kernels.AllReduce.Poll.Code

/-! # Instances of the polling layout at the two sites -/

namespace Lachesis.AllReduce.Poll

local macro "group_lines" : tactic => `(tactic| (
  constructor
  · decide
  · decide
  · rfl
  · decide
  · constructor <;> rfl
  · constructor
    · first | exact .inl ⟨rfl,rfl⟩ | exact .inr ⟨rfl,rfl,rfl⟩
    · rfl
    · rfl
  · intro i hi
    interval_cases i <;> constructor <;> rfl
  · intro i hi
    norm_num [pushLayout,normLayout] at hi <;>
    first | subst i; rfl | interval_cases i <;> rfl))

set_option maxHeartbeats 1200000 in
theorem push_code : Code text.line Site.pushEnd pushLayout := by
  refine ⟨rfl,by decide,?_,?_,?_⟩
  · intro q hq
    change q < 8 at hq
    interval_cases q <;> decide
  · intro q hq
    change q < 8 at hq
    interval_cases q <;> rfl
  · intro q hq
    change q < 8 at hq
    interval_cases q <;> group_lines

theorem norm_code : Code normText.line Site.normEnd normLayout := by
  refine ⟨rfl,by decide,fun _ _ => by change 67 < 68; decide,?_,?_⟩
  · intro q hq
    change q < 1 at hq
    interval_cases q; rfl
  · intro q hq
    change q < 1 at hq
    interval_cases q; group_lines

end Lachesis.AllReduce.Poll
