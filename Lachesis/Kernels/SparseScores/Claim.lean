import Kernels.SparseScores.Exists

/-! # DeepGEMM's scores for DeepSeek-V3.2's sparse attention: the claim, proved -/

namespace Lachesis.SparseScores
open Front

/-- **Every launch that the contract admits is safe, and some run of it comes to its end.** -/
theorem claim : KernelClaim text fun k _ => Contract k := by
  obtain ⟨d, hd, hs⟩ := sample_admits
  have dec := Pf.Decoded.of hd
  exact ⟨d, hd, dec.unfused, ⟨sample, hs, sample_contract⟩, fun k ha hc => ⟨Pf.safe ⟨hc, ha, dec⟩, Pf.realizable ⟨hc, ha, dec⟩ hd⟩⟩

#print axioms claim

end Lachesis.SparseScores
