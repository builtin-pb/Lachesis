import Proofs.Snapshot.Shared.Slice.Observe
import Proofs.Snapshot.Fp8Gemm.Traffic.Invariant

/-! # Operands of all selected memory operations -/

namespace Lachesis.Gemm.Traffic

open Front Flow Project

set_option maxRecDepth 48000 in
set_option maxHeartbeats 4000000 in
theorem available : table.observes program.body inspect = true := by by_reduction

variable {ℓ : KLaunch} {a b c u : Nat} {t : Fin ℓ.nthreads}
  {j : Nat} {rs : List (StepOut Loc)} {l : Flow.Line}

theorem observed (h : Host ℓ program a b c) (x : Trace (ℓ.env program u t) rs)
    (start : x.st 0 = (ℓ.env program u t).start) (le : j ≤ rs.length)
    (site : program.body[(x.st j).pc]? = some l) :
    ∃ ρ, Slice.Bounded cap ρ ∧ ρ 0 = ℓ.clusters.rank u ∧ ρ 1 = t.val ∧
      (inspect (x.st j).pc l).mapM ((x.st j).val (ℓ.env program u t)) =
        some (((inspect (x.st j).pc l).map table.src).map (Term.eval ρ)) := by
  obtain ⟨ρ,fix,_,hs⟩ := atState h x start le
  have w : ρ 0 * PTX.ctaSharedWindow = ℓ.clusters.rank u * PTX.ctaSharedWindow := fix.localBase
  refine ⟨ρ,fix.bounded,?_,fix.thread,Slice.Table.observes.reads available site hs fix (config h)⟩
  unfold PTX.ctaSharedWindow at w
  omega

end Lachesis.Gemm.Traffic
