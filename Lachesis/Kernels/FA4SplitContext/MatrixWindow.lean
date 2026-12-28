import Kernels.FA4SplitContext.MatrixShared

/-! # Matrix reads stay inside the acquired buffer -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Exec
open Dispatch (Location)
open Corr.Fix
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x u k i j m d off n : Nat}
  {e z : H.E} {v : Val} {ofs : Nat → Nat → Nat → Nat}
open FA4Causal (spot_low)

variable {tag : Nat} {dims : Nat × Nat} {ws : Bool}
  (issue : H.X.ev z=.own t (t,i) 0 (.issue (.mma tag dims ws)))

include issue

theorem query_fetch (hd : d<12)
    (unit : H.X.ev e=.unit z ⟨qBytes x u d,.read .weak (.feed .src) v⟩) :
    Fetch H x (queries u) 49152 e := by
  refine fetch issue unit (by decide) ?_
  intro r hr k hk y hy
  obtain ⟨eq,lo⟩ := spot_low (r:=r) (Nat.mod_lt (16*d+k) (by decide : 0<64)) hy
  rw [atByte,eq]
  omega

theorem key_fetch (hd : d<12)
    (unit : H.X.ev e=.unit z ⟨kBytes x u d,.read .weak (.feed .src) v⟩) :
    Fetch H x (buffer u) 24576 e := by
  refine fetch issue unit (by decide) ?_
  intro r hr k hk y hy
  obtain ⟨eq,lo⟩ := spot_low (r:=r) (Nat.mod_lt (16*d+k) (by decide : 0<64)) hy
  rw [atByte,eq]
  omega

theorem value_fetch (hd : d<4)
    (unit : H.X.ev e=.unit z ⟨vBytes x u d,.read .weak (.feed .src) v⟩) :
    Fetch H x (buffer u) 24576 e := by
  refine fetch issue unit (by decide) ?_
  intro r hr k hk y hy
  obtain ⟨eq,lo⟩ := spot_low (r:=16*d+k) (Nat.mod_lt r (by decide : 0<64)) hy
  rw [atByte,eq]
  omega

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.value_fetch
