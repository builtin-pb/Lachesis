import Proofs.Snapshot.Fp8Gemm.Reader.Roster

/-!
# Coordinates within a cluster

Use the physical launch for execution records and finite local
coordinates for the members of a batch. Changing the reference CTA
within one cluster changes none of the records.
-/
namespace Lachesis.Gemm
open Front

abbrev Thread (ℓ : KLaunch) := Fin ℓ.nctas × Fin ℓ.nthreads
abbrev Actor := (Fin 4 × Fin 8) × Fin 32

def task (x : Actor) := job x.1.1 x.1.2
def manager (l : Fin 32) : Actor := ((0,1),l)
def loader (r : Fin 4) (l : Fin 32) : Actor := ((r,2),l)

def InCluster (ℓ : KLaunch) (u : Fin ℓ.nctas) (t : Thread ℓ) :=
  ℓ.clusters.clu t.1 = ℓ.clusters.clu u

variable {ℓ : KLaunch} {a b c : Nat}
  {u v : Fin ℓ.nctas} {t : Thread ℓ} {x y : Actor} {r : Fin 4}
  (h : Host ℓ program a b c)

def place (u : Fin ℓ.nctas) (x : Actor) : Thread ℓ :=
  (⟨ℓ.clusters.cta u x.1.1,(h.member u.isLt x.1.1.isLt).1⟩,
   ⟨32*x.1.2.val+x.2.val,by rw [Scheduler.threads h]; omega⟩)

theorem place_rank (u : Fin ℓ.nctas) (x : Actor) :
    ℓ.clusters.rank (place h u x).1 = x.1.1 := (h.member u.isLt x.1.1.isLt).2.1

theorem place_warp (u : Fin ℓ.nctas) (x : Actor) :
    (place h u x).2.val/32 = x.1.2 := by simp only [place]; omega

theorem place_lane (u : Fin ℓ.nctas) (x : Actor) :
    (place h u x).2.val%32 = x.2 := by simp only [place]; omega

theorem place_job (u : Fin ℓ.nctas) (x : Actor) :
    job (ℓ.clusters.rank (place h u x).1) ((place h u x).2.val/32) = task x := by
  rw [place_rank,place_warp]
  rfl

theorem local_to (u : Fin ℓ.nctas) (x : Actor) : InCluster ℓ u (place h u x) :=
  (h.member u.isLt x.1.1.isLt).2.2

theorem place_inj (u : Fin ℓ.nctas) : Function.Injective (place h u) := by
  intro x y eq
  exact Prod.ext (Prod.ext (Fin.ext (by rw [← place_rank h u x,eq,place_rank]))
    (Fin.ext (by rw [← place_warp h u x,eq,place_warp])))
    (Fin.ext (by rw [← place_lane h u x,eq,place_lane]))

include h in
theorem region_eq (same : ℓ.clusters.clu v = ℓ.clusters.clu u) {i : Nat} (hi : i < 4) :
    ℓ.clusters.cta v i = ℓ.clusters.cta u i := by
  have facts := h.member v.isLt hi
  have eq := Clusters.cta_rank h.admits.tiles u.isLt facts.1 (facts.2.2.trans same)
  rw [facts.2.1] at eq
  exact eq.symm

theorem place_home (u : Fin ℓ.nctas) (x : Actor) {i : Nat} (hi : i < 4) :
    ℓ.clusters.cta (place h u x).1 i = ℓ.clusters.cta u i :=
  region_eq h (local_to h u x) hi

theorem place_covers (mem : InCluster ℓ u t) : ∃ x, place h u x = t := by
  have hr := h.rank_lt t.1
  have hw : t.2.val < 256 := Nat.lt_of_lt_of_eq t.2.isLt (Scheduler.threads h)
  refine ⟨((⟨_,hr⟩,⟨t.2.val/32,by omega⟩),⟨t.2.val%32,by omega⟩),?_⟩
  exact Prod.ext (Fin.ext (Clusters.cta_rank h.admits.tiles u.isLt t.1.isLt mem))
    (Fin.ext (by simp only [place]; omega))

theorem scheduler_iff (x : Actor) : task x = .schedule ↔ x = manager x.2 := by
  constructor
  · intro eq
    have both := Job.root eq
    exact Prod.ext (Prod.ext (Fin.ext both.1) (Fin.ext both.2)) rfl
  rintro h'
  exact h'.symm ▸ (show task (manager x.2) = .schedule by rfl)

def readers : Finset Actor :=
  (Finset.univ.filter fun p : Fin 4 × Fin 8 => job p.1 p.2 ≠ .idle) ×ˢ Finset.univ

theorem reader_iff : x ∈ readers ↔ task x ≠ .idle := by
  simp [readers,task]

theorem count : readers.card = 800 := by
  have warps : (Finset.univ.filter fun p : Fin 4 × Fin 8 =>
      job p.1 p.2 ≠ .idle).card = 25 := by decide +kernel
  simp only [readers,Finset.card_product,warps,Finset.card_univ,Fintype.card_fin]

end Lachesis.Gemm
