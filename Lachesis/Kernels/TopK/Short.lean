import Kernels.TopK.Low

/-! # Where a block's copies go -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- Where a block's copies go: the mbarriers and the staged scores. -/
def Staged (c : Nat) (l : Loc) : Prop := ∃ o, (o < 32 ∨ 17024 ≤ o ∧ o < 148096) ∧ l = sr c o

end Lachesis.TopK
