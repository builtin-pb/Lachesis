import Kernels.Llama4Routing.Claim

/-! # The recorded launch, where a driver puts it: the sample's call with its ten tensors from `0x7fe93d200000` on (the address that T1550 printed), `2 ^ 20` bytes apart -/

namespace Lachesis.Llama4Routing
open Front

def real : KLaunch :=
  let at_ (i : Nat) := 0x7fe93d200000 + i * 2 ^ 20
  { sample with
    args := [1 + 256 + at_ 1 * 256 ^ 8 + at_ 2 * 256 ^ 16 + at_ 3 * 256 ^ 24 + at_ 4 * 256 ^ 40 + at_ 5 * 256 ^ 48 + at_ 6 * 256 ^ 56 + at_ 7 * 256 ^ 64 + at_ 8 * 256 ^ 72 + at_ 9 * 256 ^ 88 + 8192 * 256 ^ 96 + 16 * 256 ^ 100 + 6 * 256 ^ 104 + 64 * 256 ^ 108 + 16 * 256 ^ 120 + at_ 0 * 256 ^ 168 + 256 ^ 176]
    allocs := sample.allocs.zipIdx.map fun (A, i) => { A with base := at_ i } }

theorem real_id {i : Nat} (hi : i < 8192) : id_ real i = i % 16 := by
  have p : Arr.packed.addr real = 0x7fe93d200000 + 0 * 2 ^ 20 := by decide +kernel
  have e (t : Nat) (ht : t < 4) : (4 * i + t) % 4 = t ∧ (4 * i + t) / 4 = i := by omega
  rw [id_, word_head (k := real) rfl (congrArg (· + 4 * i) p) (show 4 * i + 4 ≤ 4 * 8192 by omega)]
  simp [sample, List.range, List.range.loop, e]
  omega

theorem real_tokensOf {e : Nat} (he : e < 16) : tokensOf real e = 512 := by
  have t : tokens real = 8192 := by decide +kernel
  rw [tokensOf, ite_eq_left (by rw [show start real = 0 by decide +kernel, show locals real = 16 by decide +kernel]; omega), t]
  rw [Nat.count_eq_card_filter_range, Finset.filter_congr (q := (· ≡ e [MOD 16])) fun i hi => by
    rw [real_id (Finset.mem_range.1 hi), Nat.ModEq, Nat.mod_eq_of_lt he], ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ (by decide)]
  simp

theorem real_contract : Contract real where
  grid := by decide +kernel
  block := rfl
  cluster := rfl
  maps := rfl
  tokens_ := by decide +kernel
  experts_ := by decide +kernel
  locals_ := by decide +kernel
  stride := by decide +kernel
  each := by decide +kernel
  tile_ := by decide +kernel
  places_ := by decide +kernel
  ids := by decide +kernel
  given x := by cases x <;> decide +kernel
  arrays x := by
    cases x
    case indexAt => exact fun h => absurd (by decide +kernel) h
    all_goals refine fun _ => ⟨by decide +kernel, ?_⟩
    all_goals unfold KLaunch.Buffer
    all_goals decide +kernel
  apart x y := by cases x <;> cases y <;> unfold Apart <;> decide +kernel
  packed := ⟨_, .head _, by decide +kernel, by decide +kernel, fun _ _ => rfl⟩
  counts e he := by
    have he : e < 16 := lt_of_lt_of_eq he (by decide +kernel)
    rw [real_tokensOf he]
    unfold KLaunch.Holds
    revert e; decide +kernel

/-- **The contract admits the host's call.** -/
theorem real_is : ∃ d, decodeKernelText text = .ok d ∧ real.Admits d ∧ Contract real :=
  ⟨_, text.decoded, KLaunch.admits_of_check (by decide +kernel), real_contract⟩

end Lachesis.Llama4Routing
#print axioms Lachesis.Llama4Routing.real_is
