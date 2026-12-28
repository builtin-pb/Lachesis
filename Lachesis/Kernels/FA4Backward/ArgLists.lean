import Kernels.FA4Backward.Fields

/-! # Literal argument fetches in the four instruction streams

For each list, columns give the parameter number, byte offset, element
width in bytes, first register, then an optional second register. The
main kernel loads the scale in its compute warps. -/

namespace Lachesis.Backward.Fields
open Front Flow

def checksAt (ps : List Load) (d : KDecoded) (line : Nat → Flow.Line) (pc : Nat) :=
  ps.zipIdx.all fun (p,j) => p.matchesAt d && decide (line (pc+j) = p.line)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def preLoads : List Load :=
  [⟨0, 48, 8, 4, none⟩,
   ⟨0, 40, 8, 5, none⟩,
   ⟨0, 32, 8, 6, none⟩,
   ⟨0, 24, 8, 7, none⟩,
   ⟨0, 0, 8, 8, none⟩,
   ⟨0, 8, 4, 9, some 10⟩,
   ⟨1, 48, 8, 11, none⟩,
   ⟨1, 40, 8, 12, none⟩,
   ⟨1, 32, 8, 13, none⟩,
   ⟨1, 24, 8, 14, none⟩,
   ⟨1, 0, 8, 15, none⟩,
   ⟨2, 32, 8, 16, none⟩,
   ⟨2, 24, 8, 17, none⟩,
   ⟨2, 0, 8, 18, none⟩,
   ⟨3, 32, 8, 19, none⟩,
   ⟨3, 24, 8, 20, none⟩,
   ⟨3, 16, 8, 21, none⟩,
   ⟨3, 0, 8, 22, none⟩,
   ⟨4, 32, 8, 23, none⟩,
   ⟨4, 24, 8, 24, none⟩,
   ⟨4, 0, 8, 25, none⟩,
   ⟨5, 32, 8, 26, none⟩,
   ⟨5, 24, 8, 27, none⟩,
   ⟨5, 0, 8, 28, none⟩]

theorem preChecked : checksAt preLoads prepare.program prepare.line 0 := by decide +kernel

def mainLoads : List Load :=
  [⟨0, 0, 4, 7, none⟩,
   ⟨2, 0, 4, 8, none⟩,
   ⟨5, 32, 8, 9, none⟩,
   ⟨5, 24, 8, 10, none⟩,
   ⟨5, 0, 8, 11, none⟩,
   ⟨6, 32, 8, 12, none⟩,
   ⟨6, 24, 8, 13, none⟩,
   ⟨6, 0, 8, 14, none⟩,
   ⟨11, 32, 8, 15, none⟩,
   ⟨11, 24, 8, 16, none⟩,
   ⟨11, 0, 8, 17, none⟩,
   ⟨12, 32, 8, 18, none⟩,
   ⟨12, 24, 8, 19, none⟩,
   ⟨12, 0, 8, 20, none⟩,
   ⟨13, 32, 8, 21, none⟩,
   ⟨13, 24, 8, 22, none⟩,
   ⟨13, 0, 8, 23, none⟩]

theorem mainChecked : checksAt mainLoads backward.program backward.line 0 := by decide +kernel

def scaleLoads : List Load :=
  [⟨27, 0, 4, 1279, none⟩]

theorem scaleChecked : checksAt scaleLoads backward.program backward.line 1697 := by decide +kernel

def dqLoads : List Load :=
  [⟨0, 0, 8, 4, none⟩,
   ⟨0, 24, 8, 5, none⟩,
   ⟨0, 32, 8, 6, none⟩,
   ⟨1, 40, 8, 7, none⟩,
   ⟨1, 16, 4, 8, some 9⟩,
   ⟨1, 0, 8, 10, none⟩,
   ⟨1, 32, 8, 11, none⟩,
   ⟨1, 24, 8, 12, none⟩,
   ⟨1, 48, 8, 13, none⟩,
   ⟨1, 8, 4, 14, some 15⟩,
   ⟨2, 0, 4, 16, none⟩]

theorem dqChecked : checksAt dqLoads finishQ.program finishQ.line 0 := by decide +kernel

def kvLoads : List Load :=
  [⟨0, 0, 8, 4, none⟩,
   ⟨0, 24, 8, 5, none⟩,
   ⟨0, 32, 8, 6, none⟩,
   ⟨1, 32, 8, 7, none⟩,
   ⟨1, 16, 4, 8, some 9⟩,
   ⟨1, 0, 8, 10, none⟩,
   ⟨1, 24, 8, 11, none⟩,
   ⟨1, 40, 8, 12, none⟩,
   ⟨1, 8, 4, 13, some 14⟩,
   ⟨2, 0, 4, 15, none⟩]

theorem kvChecked : checksAt kvLoads finishKV.program finishKV.line 0 := by decide +kernel

end Lachesis.Backward.Fields

#print axioms Lachesis.Backward.Fields.mainChecked
