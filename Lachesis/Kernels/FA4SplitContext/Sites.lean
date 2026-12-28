import Kernels.FA4SplitContext.Text

/-! # Decoded sites in the Q handoff -/

namespace Lachesis.FA4SplitContext

theorem forward_at {i : Nat} (hi : i < 5309) :
    forward.program.body[i]? = some (forward.line i) := by
  rw [forward.body, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- The only ordinary CTA release in the text is F2568, PC 2062. -/
theorem F2568 : forward.program.body[2062]? = some (none, .fence (.thread .release .cta)) := by
  rw [forward_at (by decide)]
  rfl

def waitSite (i : Guard Front.Reg × Instr Front.Reg) : Bool :=
  i matches (none, .waitLoop .acquire .cta ..)

def commitSite (i : Guard Front.Reg × Instr Front.Reg) : Bool :=
  i matches (none, .commit _ none)

theorem q_waits : waitSite (forward.line 1608) ∧ waitSite (forward.line 1702) := by decide +kernel

theorem a_commits : commitSite (forward.line 2110) ∧ commitSite (forward.line 2140) := by decide +kernel


theorem a_waits : waitSite (forward.line 4044) ∧ waitSite (forward.line 4653) := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 65536 in
theorem only_release : (List.range 5309).filter (fun i =>
    match forward.line i with
    | (_, .fence (.thread .release .cta)) => true
    | _ => false) = [2062] := by decide +kernel

end Lachesis.FA4SplitContext
#print axioms Lachesis.FA4SplitContext.only_release
