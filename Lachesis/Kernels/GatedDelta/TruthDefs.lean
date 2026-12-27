import Kernels.GatedDelta.TruthText

/-! # A line named as writing a register does -/

namespace Lachesis.GatedDelta
open Front Flow Warp

set_option maxRecDepth 100000

noncomputable def defOk (r : Nat) : Bool := (defsOf r).all fun p => (Instr.dsts (line p).2).contains r

theorem defs0 : (List.range' 0 1700).all defOk = true := by decide +kernel
theorem defs1 : (List.range' 1700 1700).all defOk = true := by decide +kernel
theorem defs2 : (List.range' 3400 1700).all defOk = true := by decide +kernel
theorem defs3 : (List.range' 5100 1700).all defOk = true := by decide +kernel
theorem defs4 : (List.range' 6800 1670).all defOk = true := by decide +kernel

theorem defs_iff {p r : Nat} (hp : p < Site.length) (hr : r < regs) : p ∈ defsOf r ↔ r ∈ Instr.dsts (line p).2 := by
  refine ⟨fun h => ?_, (line_is hp).writes r⟩
  have : defOk r = true := by
    refine pieces (n := 1700) (k := 5) (m := regs) (by decide) (fun j hj => ?_) (by decide) hr
    interval_cases j
    exacts [defs0, defs1, defs2, defs3, defs4]
  simpa using List.all_eq_true.1 this p h

end Lachesis.GatedDelta
