import Proofs.Snapshot.Fp8Gemm.View
import Proofs.Snapshot.Fp8Gemm.Traffic.Peers
import Proofs.Snapshot.Shared.Project.Commit

/-! # A commit returns a slot to its own CTA and to both followers -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat}
  {u : Fin ℓ.nctas} {t : Thread ℓ} {r : Fin 4}
  {i j : Nat}

variable {off : Nat}

/-- The ranks a commit returns a slot to: the committing CTA and both followers. -/
def returned (r : Nat) : List Nat := (List.range 4).filter fun q => q%2 == 1 || q == r

def mask (r : Nat) : Nat := (2^r ||| 10) &&& 15

def recipients (ℓ : KLaunch) (u off : Nat) :=
  (returned (ℓ.clusters.rank u)).map fun i => bytes (ℓ.clusters.cta u i) off 8

private theorem names : ∀ r < 4, (List.range ((mask r).log2+1)).filter (mask r).testBit = returned r := by decide +kernel

private theorem targets {e : Env Nat Loc} {src m : Nat} {qs : List Nat} {target : Nat → List Loc}
    (named : (List.range (m.log2+1)).filter m.testBit = qs)
    (good : ∀ i ∈ qs, ((Traffic.Input.A 0).routeTo e i src).bind (e.mbar .cluster) = some (target i)) :
    (e.dests .cluster (some m)).mapM (Project.commitTarget e src) = some (qs.map target) := by
  subst named
  exact (List.mapM_map ..).trans (Front.mapM_some good)

theorem returned_inj {r i j q : Nat} (a : (returned r)[i]? = some q) (b : (returned r)[j]? = some q) : i = j := by
  obtain ⟨hi,ei⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨hj,ej⟩ := List.getElem?_eq_some_iff.mp b
  exact (List.Nodup.getElem_inj_iff (List.nodup_range.filter _)).mp (ei.trans ej.symm)

theorem allRanks {u j : Nat} (h : Host ℓ program a b c)
    (room : off+8 ≤ 230400) (al : off % 8 = 0) :
    ((ℓ.env program u j).dests .cluster (some (mask (ℓ.clusters.rank u)))).mapM
      (Project.commitTarget (ℓ.env program u j) (base (ℓ.clusters.rank u) off)) =
      some (recipients ℓ u off) := by
  refine targets (names _ (h.rank_lt u)) fun i mem => ?_
  have lt : i < 4 := List.mem_range.mp (List.mem_filter.mp mem).1
  rw [Traffic.Input.redirected (u:=u) (t:=j) (d:=.A 0) (off:=off) h (h.rank_lt _) lt (by omega),Option.bind_some]
  exact h.barrier (t:=j) (u:=u) layout (.there i lt) room al

end Lachesis.Gemm.Iterations
