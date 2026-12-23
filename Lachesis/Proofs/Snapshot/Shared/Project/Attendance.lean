import Proofs.Snapshot.Shared.Project.Gather
import Proofs.Snapshot.Shared.Project.Pending

/-! # Every lane in the launch's physical cluster has arrived -/
namespace Lachesis.Project.Stall
open Front Warp Flow

variable {ℓ : KLaunch} {d : KDecoded} (c : Stall (ℓ.prog d))
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {m i : Nat} {w : Val}

/-- Each member has paid once. We need no upper bound here, nor
injectivity of arrivals as a function of the contributing lane. -/
theorem cluster (admits : ℓ.Admits d)
    (paid : ∀ s : Fin ℓ.nctas × Fin ℓ.nthreads,
      ℓ.clusters.clu s.1 = ℓ.clusters.clu t.1 →
        ∃ a, c.D a ∧ c.X.Arrival (((ℓ.prog d).env t).round m) a ∧ c.X.thOf a = some s)
    {b : c.E} (pause : c.X.WaitsAt c.D b)
    (read : c.X.ev b = .own t (t,i) 2 (.acc ⟨[((ℓ.prog d).env t).round m],
      .read (.strong .acquire .cluster) (.wait (.reached ((ℓ.prog d).env t).cluSize)) w⟩)) :
    False := by
  classical
  let P := ℓ.prog d
  let group := Finset.univ.filter fun s => P.clu (P.cta s) = P.clu (P.cta t)
  let l := (P.env t).round m
  let A := (Exec.Counted.finite c.events.upTo l).toFinset.filter c.D
  have hA : ∀ a, a ∈ A ↔ c.X.Arrival l a ∧ c.D a := by simp [A]
  have bound : (P.env t).cluSize ≤ A.card := by
    have size : (P.env t).cluSize = group.card := (ℓ.prog_launch d admits t).2.1
    let name (s : Fin ℓ.nctas × Fin ℓ.nthreads) := some s
    have sub : group.image name ⊆ A.image c.X.thOf := by
      intro a ha
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨e,done,atL,thread⟩ := paid s (Finset.mem_filter.mp hs).2
      exact Finset.mem_image.mpr ⟨e,(hA _).mpr ⟨atL,done⟩,thread⟩
    rw [size,← Finset.card_image_of_injective group (show Function.Injective name from fun _ _ => Option.some.inj)]
    exact (Finset.card_le_card sub).trans Finset.card_image_le
  obtain ⟨z,hz⟩ := c.events.initial l
  have init : c.X.IsInit z := ⟨_,_,hz⟩
  have count : c.X.Counted l := Cluster.counted c.run.later c.events.upTo _ _
  have answer := count.enough c.restricted c.admitted init (by simp [Exec.In,Exec.fp,hz])
    (c.stuck.1 _ init) hA read bound
  exact answer.not_blocked (c.denied b pause)

end Lachesis.Project.Stall
