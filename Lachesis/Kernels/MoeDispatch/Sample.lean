import Kernels.MoeDispatch.Contract
import Proofs.Kit.Sample

namespace Lachesis.Dispatch
open Front

/-- One prefill with a smaller batch on rank one. -/
def sample : Calls where
  count := 1
  before := 0
  capacity := 16384
  slots := fun _ => 512
  rows := fun _ r => if r = 1 then 1 else 512
  direct := fun _ _ => true
  base := fun r => 0x7f0000000000 + 2^35 * r
  stride := fun _ => 3 * 2^30
  tensor := fun _ _ p => 0x7e0000000000 + 2^31 * p
  data := fun m b =>
    if m < 8 then if 40 ≤ b ∧ b < 104 then 255 else 0
    else
      let lane := b / 4 % 8
      let word := match (m - 8) % 7 with
        | 1 => 0x3f800000  -- scale 1
        | 2 => 32 * (lane / 2) + lane % 2
        | 3 => 0x3ea00000  -- weight 0.3125
        | _ => 0
      Fin.ofNat 256 (bits word (8 * (b % 4)) 8)

theorem sample_valid : sample.Valid := by
  refine ⟨by decide, by decide, fun j _ => ⟨by change 256 < 512; decide, by change 512 ≤ 16384; decide, fun r _ => ?_, 0, by decide, rfl⟩,
    fun r _ => ⟨?_, by change 128 ∣ 3 * 2^30; decide⟩, fun j _ r _ p _ => ?_⟩
  · simp [sample]; split <;> decide
  · simp [sample]; omega
  · simp [sample]; omega

end Lachesis.Dispatch
