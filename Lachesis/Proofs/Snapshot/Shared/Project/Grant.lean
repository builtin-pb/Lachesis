import Proofs.Kit.Matrix.Grant
import Proofs.Exist.Cluster.Cells

/-!
# Tensor Memory cells that a paired grant can address

The same placement theorem used for realizability also discharges
the allocator's local precondition, independent of the returned base.
-/
namespace Lachesis.Project
open Front Flow Exist.Cluster

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads}

theorem windowRank (tiles : ℓ.clusters.Tiles) (size : PTX.vol ℓ.cluster ≤ 32)
    (u k : Nat) :
    (ℓ.env d u k).rank (ℓ.env d u k).window = some (ℓ.clusters.rank u) := by
  let r := ℓ.clusters.rank u
  have hr : r < PTX.vol ℓ.cluster := Clusters.rank_lt tiles u
  let ok := fun i => mapaOf (PTX.vol ℓ.cluster) (r * PTX.ctaSharedWindow) i ==
    some (r * PTX.ctaSharedWindow)
  change (List.range 32).find? ok = some r
  have atRank (i : Nat) : ok i = true ↔ i = r := by
    unfold ok mapaOf PTX.ctaSharedWindow
    rw [beq_iff_eq]
    split
    · rw [Option.some.injEq]
      omega
    rename_i h
    have ne : i ≠ r := by omega
    simp [ne]
  cases eq : (List.range 32).find? ok with
  | none => exact False.elim ((List.find?_eq_none.mp eq r (List.mem_range.mpr (by omega)))
      ((atRank r).mpr rfl))
  | some j => exact congrArg some ((atRank j).mp (List.find?_some eq))

theorem sides (geo : Frame ℓ d) (size : PTX.vol ℓ.cluster ≤ 32) :
    ∃ ss, ((ℓ.prog d).env t).sides = some ss ∧
      ∀ b ∈ ss, (b.tm (.alloc t.1)).isSome ∧ ∀ r c, (b.tm (.cell t.1 r c)).isSome := by
  have found : (ℓ.env d t.1 t.2).sides.isSome := by
    unfold Env.sides
    split
    · rfl
    simp [windowRank geo.tiles size]
  obtain ⟨ss,eq⟩ := Option.isSome_iff_exists.mp found
  refine ⟨ss,eq,?_⟩
  intro b mem
  obtain ⟨_,side⟩ := geo.members t.1.isLt eq b mem
  exact ⟨Option.isSome_iff_exists.mpr ⟨_,side.word⟩,fun r c =>
    Option.isSome_iff_exists.mpr ⟨_,side.cells r c⟩⟩

end Lachesis.Project
