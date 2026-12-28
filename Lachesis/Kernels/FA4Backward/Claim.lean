import Kernels.FA4Backward.Sample
import Kernels.FA4Backward.Results
import Kernels.FA4Backward.Text
import Kernels.FA4Backward.Fit
import Kernels.FA4Backward.Numbers
import Kernels.FA4Backward.Sum
import Kernels.FA4Backward.Stream
import Kernels.FA4Backward.Main.Verified

/-! # FlashAttention-4 backward, B300, four texts in one stream

Query lengths are positive multiples of 32. Key tails are allowed. At the end of the
main text the last dK source is drained at lines 3631–35. Each converter
waits for the preceding launch, including all global updates. Descriptor.lean checks the guard for the paired dQ multiply.
See ordering.md for the handoffs proved in Main/Verified.lean.

A dK or dV word can depend on later rows across all eight query heads, and
on each row's visible prefix. One large V or O can affect many guarantees.
The dV test needs neither. In one Gaussian simulation the median bounds for
dQ, dK and dV were 5%, 10%, 10% of each gradient’s RMS at 1,024 tokens and
9%, 17%, 18% at 4,096. A saved log error of 0.17 can raise these above RMS.

At 8,192 tokens a separate Gaussian sample with rounded O and L gave 11%,
24%, 27%. It sampled dQ rows of one head and 96 keys across eight query
heads for dK and dV. The bound exceeded the word’s magnitude for 15%, 41%,
46% of the respective samples, leaving the sign of nearly half of dV open.
These are simulation results, with no guarantee of relative accuracy. -/

namespace Lachesis.Backward
open Front

set_option maxHeartbeats 4000000 in
theorem real_is : ∃ S, S.Admits programs ∧ Contract S programs := by
  apply example_call <;> decide +kernel

/-- Safety and existence of a complete admitted execution at every launch size. -/
theorem claim : LaunchesClaim texts Contract := by
  refine ⟨programs, decoded, marked, real_is, ?_⟩
  intro S ha hc
  suffices hs : S.prog.Safe from ⟨hs, realizes ha hc hs⟩
  obtain ⟨D⟩ := setup ha hc
  exact Main.safe D

/-- Each gradient word meets its own error bound on the caller’s inputs. -/
theorem results : Results texts := by
  apply Accounted.results
  exact Main.accounted

end Lachesis.Backward
#print axioms Lachesis.Backward.real_is
#print axioms Lachesis.Backward.claim
#print axioms Lachesis.Backward.results
