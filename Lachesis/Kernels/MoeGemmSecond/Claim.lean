import Kernels.MoeGemmSecond.Contract
import Kernels.MoeGemmSecond.Exists

/-!
# The second product of a layer's experts: the claim, proved

`Contract.lean` has the text, the contract and one call, as they were given. The proof follows the text once for a thread whose reads return anything (`Follows`), shows that what threads tell each other is what the plan says (`Truth`), that the ring of barriers keeps its phases in any execution, whole or stopped (`Laws`), and that each place is used in order (`Right`). So no thread comes to a line without a step (`defined`), every admitted execution is right (`admitted`), none stops for good (`no_hang`), and a safe launch has a complete run (`Proofs/Exist`).
-/

namespace Lachesis.MoeGemmSecond
open Front

/-- **Every launch that the contract admits is safe, and some run of it comes to its end.** -/
theorem claim : KernelClaim text fun k _ => Contract k := by
  obtain ⟨d, hd, hs⟩ := sample_admits
  have dec := Decoded.of hd
  exact ⟨d, hd, dec.unfused, ⟨sample, hs, sample_contract⟩, fun k ha hc => ⟨safe ⟨hc, ha, dec⟩, realizable ⟨hc, ha, dec⟩ hd⟩⟩

#print axioms claim

end Lachesis.MoeGemmSecond
