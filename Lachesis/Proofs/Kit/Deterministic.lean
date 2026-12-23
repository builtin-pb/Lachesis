import Model.Syntax

/-! # Operations that determine one value for all operand words -/

namespace Lachesis

def detOp : AluOp → Bool
  | .div .. | .rem .. | .flt .. | .fcvt .. | .rs .. | .any .. | .fns => false
  | .bfe w _ => w != 64
  | .bfi w => w != 64
  | .neg w => w != 16
  | _ => true

theorem detOp_unspec {o : AluOp} (h : detOp o = true) (xs : List Nat) : o.unspec xs = none := by
  cases o
  case neg w =>
    simp only [detOp, bne_iff_ne, ne_eq] at h
    unfold AluOp.unspec; split <;> simp_all [AluOp.lanes]
  all_goals simp_all [detOp, AluOp.unspec, AluOp.lanes]

end Lachesis
