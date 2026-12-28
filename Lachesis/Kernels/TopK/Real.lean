import Kernels.TopK.Claim

/-! # The recorded launch, where a driver puts it: the sample's call with its four tensors from `0x7fe93d200000` on (the address that T1550 printed), `2 ^ 22` bytes apart -/

namespace Lachesis.TopK
open Front

def real : KLaunch :=
  let at_ (i : Nat) := 0x7fe93d200000 + i * 2 ^ 22
  { sample with
    args := [at_ 0 + at_ 1 * 256 ^ 8 + at_ 2 * 256 ^ 16 + at_ 3 * 256 ^ 24 + 8 * 256 ^ 32 + 164352 * 256 ^ 36]
    allocs := sample.allocs.zipIdx.map fun (A, i) => { A with base := at_ i } }

theorem real_contract : Contract real where
  grid := by decide +kernel
  block := rfl
  cluster := rfl
  dyn := rfl
  maps := rfl
  rows_ := by decide +kernel
  stride_ := by decide +kernel
  arrays x := by
    refine ⟨by cases x <;> decide +kernel, ?_⟩
    unfold KLaunch.Buffer
    cases x <;> decide +kernel
  apart x y := by cases x <;> cases y <;> unfold Apart <;> decide +kernel
  lengths := ⟨_, .tail _ (.tail _ (.head _)), by decide +kernel, by decide +kernel, fun _ _ => rfl⟩
  scores r hr _ := by
    have hr : r < 8 := lt_of_lt_of_eq hr (by decide +kernel)
    have len : length real r = 100001 := by revert r; decide +kernel
    have s : stride real = 164352 := by decide +kernel
    have a : Arr.scores.addr real = 0x7fe93d200000 + 0 * 2 ^ 22 := by decide +kernel
    rw [len, s, a]
    refine ⟨by omega, by omega, _, .head _, Nat.le_add_right .., ?_, fun j hj => ?_⟩
    · show 0x7fe93d200000 + 0 * 2 ^ 22 + r * (2 * 164352) + 2 * 100001 ≤ 0x7fe93d200000 + 0 * 2 ^ 22 + 8 * 328704; omega
    · show (if (0x7fe93d200000 + 0 * 2 ^ 22 + r * (2 * 164352) - (0x7fe93d200000 + 0 * 2 ^ 22) + j) % 328704 < 200002 then _ else none).isSome
      rw [ite_eq_left (by omega)]; rfl

/-- **The contract admits the host's call.** -/
theorem real_is : ∃ d, decodeKernelText text = .ok d ∧ real.Admits d ∧ Contract real :=
  ⟨_, text.decoded, KLaunch.admits_of_check (by decide +kernel), real_contract⟩

end Lachesis.TopK
#print axioms Lachesis.TopK.real_is
