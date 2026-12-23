import Proofs.Snapshot.Fp8Gemm.Traffic.Profile

/-! # The decoded operands satisfy the physical layout -/

namespace Lachesis.Gemm.Traffic

open Flow Front Project

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
theorem checkedProfile : table.proves program.body inspect inRange = true := by by_reduction

theorem placed {ℓ : KLaunch} {a b c u j : Nat} {t : Fin ℓ.nthreads} {rs : List (StepOut Loc)}
    {l : Flow.Line} (h : Host ℓ program a b c) (x : Trace (ℓ.env program u t) rs)
    (start : x.st 0 = (ℓ.env program u t).start) (le : j ≤ rs.length)
    (site : program.body[(x.st j).pc]? = some l) (ne : inspect (x.st j).pc l ≠ []) :
    ∃ ns, (inspect (x.st j).pc l).mapM ((x.st j).val (ℓ.env program u t)) = some ns ∧
      profile (x.st j).pc (ℓ.clusters.rank u) l ns := by
  obtain ⟨ρ,b,r,_,vals⟩ := observed h x start le site
  refine ⟨_,vals,?_⟩
  rw [← r]
  exact inRange.holds b (Slice.Table.proves.holds checkedProfile site) (by simpa using ne)

end Lachesis.Gemm.Traffic
