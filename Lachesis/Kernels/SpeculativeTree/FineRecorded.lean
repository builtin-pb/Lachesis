import Kernels.SpeculativeTree.FinePrior
import Kernels.SpeculativeTree.FineOrderPhase

/-! # A reader sees all the proposals of a completed minimum phase -/

namespace Lachesis.SpeculativeTree.History
open Front Exec
open FinalShared (dynName)
open CoarseStage (crossing)
variable {S : Launches} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} {t : S.Thread} {x : Batch} {e : H.E}
  {i j c k : Nat} {d : Fine.Trace} {y : Ev (Option Nat × Loc)}

theorem reset_written (he : H.X.ev e = .own t (t,i) k y)
    (hi : i = d.coarse.second) (ht : t.2.2.val = 0)
    (fit : d.Fits x t)
    (records : ∀ j r, j < i → (j,r) ∈ (d.plan x t).events → (H.runs t)[j]? = some r)
    (hv : x.vocab ≤ 2097152) :
    ∃ z, H.X.ev z = .own t (t,d.coarse.second-4) 0
      (.acc ⟨FinalShared.bytes t dynName 2048,.write .weak x.vocab⟩) := by
  have lt : d.coarse.second-4 < i := by have := fit.coarse.order;omega
  have hr := records _ _ lt (d.reset_mem x ht)
  have hm : x.vocab % 2^(8*4) = x.vocab := Nat.mod_eq_of_lt (by omega)
  apply H.earlier he (.inl lt) (j:=0)
  rw [ownAt,hr]
  change some (Ev.acc ⟨FinalShared.bytes t dynName 2048,
    .write .weak (x.vocab % 2^(8*4))⟩) = _
  rw [hm]

theorem proposal_written (he : H.X.ev e = .own t (t,i) k y)
    (hi : i = (d.detail.beforeMin (Fine.coarsePlan d.coarse x t) x t c d.y).count +
      Fine.minSteps x t c - 1)
    (records : ∀ j r, j < i → (j,r) ∈ (d.plan x t).events → (H.runs t)[j]? = some r)
    (hc : crossing x t.2.1.val = some c) (ht : t.2.2.val < 1024)
    {l : Nat} (hl : l < 4) (h : Fine.changeAt x t.2.1.val c (Chunk.base c t.2.2.val+l)) :
    ∃ a, H.MinAction t a (Chunk.base c t.2.2.val+l) := by
  obtain ⟨j,lt,mem⟩ := d.proposes hc ht hl h
  rw [←hi] at lt
  have hr := records _ _ lt mem
  have ha : ownAt H.runs t j 0 0 = some (.acc ⟨FinalShared.bytes t dynName 2048,
    .rmw (.strong (.relaxed,.relaxed) .gpu)
      (.atom (.alu (.min 32 true)) [Chunk.base c t.2.2.val+l] 4)
      (some .ret) (d.detail.proposals.old l)⟩) := by
    rw [ownAt,hr]; rfl
  obtain ⟨a,ea⟩ := H.earlier he (.inl lt) ha
  exact ⟨a,t,(t,j),0,d.detail.proposals.old l,ea⟩

end Lachesis.SpeculativeTree.History
