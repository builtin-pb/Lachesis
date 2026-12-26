import Kernels.Llama4Routing.Contract

/-! # A call without the flag -/

namespace Lachesis.Llama4Routing
open Front

/-- **A step with NVFP4 weights**: the same call, but for tiles of 192, for which the host gives no logarithm. -/
def sample192 : KLaunch :=
  let at_ (i : Nat) := 2 ^ 34 + i * 2 ^ 20
  { sample with
    args := [1 + at_ 1 * 256 ^ 8 + at_ 2 * 256 ^ 16 + at_ 3 * 256 ^ 24 + at_ 4 * 256 ^ 40 + at_ 5 * 256 ^ 48 + at_ 6 * 256 ^ 56 + at_ 7 * 256 ^ 64 + at_ 8 * 256 ^ 72 + at_ 9 * 256 ^ 88 + 8192 * 256 ^ 96 + 16 * 256 ^ 100 + (2 ^ 32 - 1) * 256 ^ 104 + 192 * 256 ^ 108 + 16 * 256 ^ 120 + at_ 0 * 256 ^ 168 + 256 ^ 176]
    allocs := sample.allocs.set 4 ⟨at_ 4, 4 * 11137, fun _ => none⟩ }

theorem sample192_word (i : Nat) (hi : i < 8192) : id_ sample192 i = id_ sample i := by
  have p : Arr.packed.addr sample = 2 ^ 34 + 0 * 2 ^ 20 := by decide +kernel
  have p' : Arr.packed.addr sample192 = 2 ^ 34 + 0 * 2 ^ 20 := by decide +kernel
  rw [id_, id_, word_head (k := sample) rfl (congrArg (· + 4 * i) p) (show 4 * i + 4 ≤ 4 * 8192 by omega), word_head (k := sample192) rfl (congrArg (· + 4 * i) p') (show 4 * i + 4 ≤ 4 * 8192 by omega)]

theorem sample192_tokensOf (e : Nat) : tokensOf sample192 e = tokensOf sample e := by
  have key : ∀ N ≤ 8192, Nat.count (id_ sample192 · = e) N = Nat.count (id_ sample · = e) N := by
    intro N
    induction N with
    | zero => intro _; rfl
    | succ N ih => intro h; rw [Nat.count_succ, Nat.count_succ, ih (by omega), sample192_word N (by omega)]
  have t : tokens sample = 8192 := by decide +kernel
  have t' : tokens sample192 = 8192 := by decide +kernel
  rw [tokensOf, tokensOf, t, t', show start sample192 = start sample by decide +kernel, show locals sample192 = locals sample by decide +kernel]
  exact if_congr Iff.rfl (key 8192 le_rfl) rfl

theorem sample192_contract : Contract sample192 ∧ tile sample192 = 192 where
  right := by decide +kernel
  left := {
    grid := by decide +kernel
    block := rfl
    cluster := rfl
    maps := rfl
    tokens_ := by decide +kernel
    experts_ := by decide +kernel
    locals_ := by decide +kernel
    stride := by decide +kernel
    each := by decide +kernel
    tile_ := ⟨by decide +kernel, .inr ⟨by decide +kernel, by decide +kernel⟩⟩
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
      rw [sample192_tokensOf, sample_tokensOf he]
      unfold KLaunch.Holds
      revert e; decide +kernel }

theorem sample192_admits : ∃ d, decodeKernelText text = .ok d ∧ sample192.Admits d :=
  ⟨_, text.decoded, KLaunch.admits_of_check (by decide +kernel)⟩
#print axioms sample192_contract
end Lachesis.Llama4Routing
