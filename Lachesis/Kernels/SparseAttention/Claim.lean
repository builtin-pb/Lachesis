import Kernels.SparseAttention.Real
import Kernels.SparseAttention.Safe
import Kernels.SparseAttention.Exists
import Kernels.SparseAttention.SafetyResult

/-! # Sparse prefill on a B300

The edited text on every launch that Contract admits, with weight-stationary MMA.
See model.md for the supported layouts and Real.lean for the sample admission check.
-/

namespace Lachesis.SparseAttention
open Front

theorem sample_gpu : sample.arch = Env.b300 := rfl

/-- The contract has a witness, every launch it admits is safe and realizable,
and every completed execution computes the sparse result. -/
theorem prefill : (KernelClaim text fun k _ => Contract k) ∧ Results text := by
  obtain ⟨d,dec,ha,hc⟩ := real_is
  refine ⟨⟨d,dec,?_,⟨real,ha,hc⟩,?_⟩,completed⟩
  · obtain rfl := Except.ok.inj (text.decoded.symm.trans dec)
    exact ⟨rfl,rfl⟩
  intro k admitted host
  have hs := safe (k := k) (d := d) ⟨host,admitted,dec⟩
  exact ⟨hs,realizable_of host admitted dec hs⟩

theorem claim : KernelClaim text fun k _ => Contract k := prefill.1
theorem results : Results text := prefill.2

end Lachesis.SparseAttention

#print axioms Lachesis.SparseAttention.prefill
#print axioms Lachesis.SparseAttention.claim
#print axioms Lachesis.SparseAttention.results
