import Kernels.SpeculativeTree.Text
import Kernels.SpeculativeTree.Prefix
import Kernels.SpeculativeTree.Exist

/-! # Facts checked on all three decoded bodies -/

namespace Lachesis.SpeculativeTree
open Front

set_option maxRecDepth 100000
set_option maxHeartbeats 4800000

theorem checked : Checked programs := by
  constructor <;> intro d hd <;>
    simp only [programs, List.mem_cons, List.not_mem_nil, or_false] at hd <;>
    rcases hd with rfl | rfl | rfl <;> decide +kernel

theorem bodies (d : KDecoded) (hd : d ∈ programs) : checks d ∧
    d.body.all (fun p => match p.2 with | .cpBulk .. => false | _ => true) = true := by
  simp only [programs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> decide +kernel

end Lachesis.SpeculativeTree
