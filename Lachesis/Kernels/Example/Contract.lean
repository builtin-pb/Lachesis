import Kernels.Example.Text
import Proofs.Kit.Host
import Proofs.Kit.Sample

/-! # What the host must do, and one launch that does it -/

namespace Lachesis.Example

open Front

/-- The host's side of `increment(a, n)`: launches of any grid and block of one dimension. -/
structure Contract (ℓ : KLaunch) : Prop where
  grid : ℓ.grid.2 = (1, 1)
  block : ℓ.block.2 = (1, 1)
  cluster : ℓ.cluster = (1, 1, 1)
  maps : ℓ.maps = []
  /-- A thread's number is computed in 32 bits. Past `2^32` threads two would share an element. -/
  threads : ℓ.grid.1 * ℓ.block.1 ≤ 2^32
  /-- `a` is aligned and names `n` words that the host has written. -/
  aligned : ℓ.arg 0 % 4 = 0
  array : ℓ.Written (ℓ.arg 0) (4 * ℓ.arg 1)

/-- Two CTAs of 32 threads over 50 words, all zero: the last 14 threads have no element. -/
def sample : KLaunch where
  grid := (2, 1, 1)
  block := (32, 1, 1)
  dyn := 0
  arch := Env.b300
  args := [2^32, 50]
  allocs := [⟨2^32, 200, fun _ => some 0⟩]
  leader := fun _ _ _ => 0
  policy := fun _ => false

theorem sample_admits : sample.Admits text.program :=
  KLaunch.admits_of_check (by decide +kernel)

theorem sample_contract : Contract sample where
  grid := rfl
  block := rfl
  cluster := rfl
  maps := rfl
  threads := by decide
  aligned := by decide
  array := ⟨_, List.mem_singleton_self _, by decide, by decide, fun _ _ => rfl⟩

end Lachesis.Example
