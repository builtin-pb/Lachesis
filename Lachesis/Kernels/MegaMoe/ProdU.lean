import Kernels.MegaMoe.LoadF
import Kernels.MegaMoe.FillT

/-! # The descriptors' rows are the tiles' -/

namespace Lachesis.MegaMoe
open Front

set_option maxRecDepth 100000

/-- Byte `q` of a descriptor's row is where the tile's map has put it. -/
def rowIs (lo m : Nat) : Bool := (List.range 4).all fun j => (Desc.of (rowV lo j)).any fun dc => (List.range m).all fun r => (List.range 32).all fun q => Nat.beq (dc.address false 1 r q) (1024 + (lo + swung r (32 * j + q)))
theorem rows_a : ((List.range 5).all fun s => rowIs (114688 + 16384 * s) 128) = true := by decide +kernel
theorem rows_b : ((List.range 5).all fun s => rowIs (37888 + 15360 * s) 120) = true := by decide +kernel
/-- The words that a copy of scales takes, by the number of the 512 bytes. -/
theorem words_at : ((List.range 15).all fun i => (Desc.of (cpV i)).any fun dc => (List.range 32).all fun r => (List.range 4).all fun j => Nat.beq (dc.address false 4 r j) (1024 + (196608 + 512 * i + 4 * (4 * r + j)))) = true := by decide +kernel
end Lachesis.MegaMoe
