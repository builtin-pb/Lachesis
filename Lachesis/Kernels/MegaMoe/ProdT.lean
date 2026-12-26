import Kernels.MegaMoe.CellsX

/-! # The multiplies' operands, line by line -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The products of a turn: the line, which of the turn's two steps, and which quarter of the step's 128 columns. -/
def mulL : List (Nat × Nat × Nat) := [(2177, 0, 0), (2184, 0, 1), (2190, 0, 2), (2196, 0, 3), (2275, 1, 0), (2281, 1, 1), (2287, 1, 2), (2293, 1, 3)]
theorem mul_lines : (∀ x ∈ mulL, x.1 ∈ mmaLs ∧ (x.1, x.2.1) ∈ takeL ∧ x.2.1 < 2 ∧ x.2.2 < 4) ∧ ∀ p ∈ mmaLs, ∃ δ j, (p, δ, j) ∈ mulL := by
  refine ⟨by decide, ?_⟩
  have key : ∀ p ∈ mmaLs, ∃ x ∈ mulL, x.1 = p := by decide
  intro p hp
  obtain ⟨⟨_, δ, j⟩, h, rfl⟩ := key p hp
  exact ⟨δ, j, h⟩
/-- Its rows are of the step's stages, from byte `32 j` of each; its scales are byte `j` of their words; and it adds to what is there but in a round's first product. -/
def mulOk (x : Nat × Nat × Nat) : Bool := match line x.1 with
  | (none, .mma _ _ _ y _ b i _ _ en) => isAt x.1 y [132000] (fun _ _ _ σ => rowV (114688 + 16384 * ((σ 132000 + x.2.1) % 5)) x.2.2) && isAt x.1 b [132000] (fun _ _ _ σ => rowV (37888 + 15360 * ((σ 132000 + x.2.1) % 5)) x.2.2) &&
      ((rd (bankAt x.1) i).any fun t => only 16708 t && (List.range 240).all fun h => (IDesc.scaled (t.eval fun _ => h + 1)).any fun z => Nat.beq z.2.2.1 x.2.2 && Nat.beq z.2.2.2 x.2.2) &&
      (rd (bankAt x.1) en).any fun t => bif Nat.beq x.1 2177 then sameT (strip t) (.binary (.setp .ne 32 false) (.ternary .selp (.lit 1) (.lit 0) (.binary (.setp .ne 32 false) (.var 132002) (.lit 0))) (.lit 0)) else tryAt x.1 t fun _ _ _ _ v => !Nat.beq v 0
  | _ => false
theorem muls_ok : (mulL.all mulOk) = true := by decide +kernel
/-- The scales' cells, by their places in the lists. -/
theorem scA_list : scA.map (fun a => (a / 2 ^ 16, a % 2 ^ 16)) = (List.range 128).map fun r => (r, 488 + r / 32) := by decide +kernel
theorem scB_cell : ∀ p < 4, ∀ j < 240, tmemAt 480 (32 * p + j % 32) (j / 32) / 2 ^ 16 = 32 * p + j % 32 ∧ tmemAt 480 (32 * p + j % 32) (j / 32) % 2 ^ 16 = 480 + j / 32 := by decide +kernel
end Lachesis.MegaMoe
