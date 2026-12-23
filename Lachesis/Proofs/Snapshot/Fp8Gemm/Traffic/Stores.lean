import Proofs.Snapshot.Fp8Gemm.Traffic.Epilogue
import Proofs.Snapshot.Fp8Gemm.Traffic.Values

/-! # Recovering the strip, row and column of each actual store -/

namespace Lachesis.Gemm.Traffic

open Project Front Flow

variable {ℓ : KLaunch} {a b c u j : Nat} {t : Fin ℓ.nthreads} {rs : List (StepOut Loc)}
    {g : Guard Nat} {k : Nat} {w : Win} {q : Strength Wr} {dst : Src Nat} {xs : List (Src Nat)}

def StoreAt (t pc off n : Nat) : Prop :=
    (pc = 1347 ∧ n = 1 ∧ off = scalar t) ∨
    n = 4 ∧ ∃ i < 4, ∃ j < 4, pc = storePC i + j ∧ off = vector t i j

theorem row_spec {t pc r n v : Nat} (h : row pc r t n v) :
    ∃ off, v = base r off ∧ StoreAt t pc off n := by
  unfold row at h
  split at h
  · rename_i he
    simp only [beq_iff_eq,Bool.and_eq_true] at h he
    exact ⟨_,h.2,.inl ⟨he,h.1,rfl⟩⟩
  simp only [beq_iff_eq,Bool.and_eq_true,List.any_eq_true,List.mem_range] at h
  obtain ⟨hn,i,hi,j,hj,hpc,hv⟩ := h
  exact ⟨_,hv,.inr ⟨hn,i,hi,j,hj,hpc,rfl⟩⟩

theorem cell_bound {t i : Nat} (hi : i < 4) : cell t i < 4 :=
  Nat.xor_lt_two_pow (show i < 2^2 from hi) (Nat.mod_lt _ (by decide))

theorem StoreAt.bounds {t pc off n : Nat} (h : StoreAt t pc off n) :
    512 ≤ off ∧ off + n*4 ≤ 33792 := by
  rcases h with ⟨_,rfl,rfl⟩ | ⟨rfl,i,hi,j,hj,_,rfl⟩
  · unfold scalar; omega
  · have bound := cell_bound (t := t) hj
    unfold vector; omega

theorem store (h : Host ℓ program a b c) (x : Trace (ℓ.env program u t) rs)
    (start : x.st 0 = (ℓ.env program u t).start) (le : j ≤ rs.length)
    (site : program.body[(x.st j).pc]? = some (g,.st q w k dst xs)) :
    w = .sp .shared ∧ k = 4 ∧ ∃ off,
      (x.st j).val (ℓ.env program u t) dst = some (base (ℓ.clusters.rank u) off) ∧
      StoreAt t.val (x.st j).pc off xs.length := by
  have good := Slice.Table.proves.holds checkedStores site
  obtain ⟨ρ,b,hr,ht,hv⟩ := observed h x start le site
  unfold checkStore at good
  dsimp only at good
  split at good <;> try contradiction
  swap
  · rename_i bad
    exact (bad _ _ _ _ _ rfl).elim
  rename_i he
  cases he
  have find : inspect (x.st j).pc (g,.st q (.sp .shared) 4 dst xs) = [dst] := by cases g <;> rfl
  have valid := Slice.test.holds good b
  rw [find] at valid
  change row (x.st j).pc (ρ 0) (ρ 1) xs.length ((table.src dst).eval ρ) = true at valid
  rw [hr,ht] at valid
  obtain ⟨off,ptr,spec⟩ := row_spec valid
  refine ⟨rfl,rfl,off,?_,spec⟩
  rw [← ptr]
  exact value hv dst (by rw [find]; exact List.mem_cons_self)

end Lachesis.Gemm.Traffic
