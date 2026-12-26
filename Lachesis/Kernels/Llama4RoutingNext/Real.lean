import Kernels.Llama4RoutingNext.Claim

/-! # The recorded launch, where a driver puts it: the calls of `Claim.lean` with their tensors from `0x7fe93d200000` on (the address that T1550 printed), `2 ^ 20` bytes apart -/

namespace Lachesis.Llama4RoutingNext
open Front

/-- With a count on the device; and without. -/
def real : KLaunch := call 0x7fe93d200000 true
def realNull : KLaunch := call 0x7fe93d200000 false

/-- **The contract admits the host's call**, with a count and without. -/
theorem admitted (live : Bool) : ∃ d, decodeKernelText text = .ok d ∧ Contract (call 0x7fe93d200000 live) ∧ (call 0x7fe93d200000 live).Admits d :=
  ⟨_, text.decoded, call_contract (.inr rfl) live, KLaunch.admits_of_check (by cases live <;> decide +kernel)⟩

theorem real_is : ∃ d, decodeKernelText text = .ok d ∧ Contract real ∧ real.Admits d := admitted true
theorem realNull_is : ∃ d, decodeKernelText text = .ok d ∧ Contract realNull ∧ realNull.Admits d := admitted false

end Lachesis.Llama4RoutingNext
