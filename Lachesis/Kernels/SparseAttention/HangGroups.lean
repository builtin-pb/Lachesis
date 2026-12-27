import Kernels.SparseAttention.ShieldEdge

/-! # This decoded text contains no setmaxnreg instruction -/

namespace Lachesis.SparseAttention.Shield
open Front Flow

private def noGroup : Test := fun _ _ l _ _ =>
  match l.2 with
  | .setmaxnreg => false
  | _ => true

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private theorem early : (List.range 126).all (fun p => edges noGroup p (line p)) = true :=
  by decide +kernel
private theorem group0 : thousand noGroup 0 = true := by decide +kernel
private theorem group1 : thousand noGroup 1000 = true := by decide +kernel
private theorem group2 : thousand noGroup 2000 = true := by decide +kernel
private theorem group3 : thousand noGroup 3000 = true := by decide +kernel

theorem no_setmaxnreg {p : Nat} (hp : p < 3212) : (line p).2 ≠ .setmaxnreg := by
  have test : edges noGroup p (line p) = true := by
    rcases lt_or_ge p 126 with lt|le
    · exact List.all_eq_true.mp early p (List.mem_range.mpr lt)
    · exact tested group0 group1 group2 group3 le hp
  intro eq
  simp only [edges,noGroup,eq] at test
  contradiction

end Lachesis.SparseAttention.Shield
#print axioms Lachesis.SparseAttention.Shield.no_setmaxnreg
