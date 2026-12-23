import Proofs.Snapshot.Fp8Gemm.Reader.Gate

/-! # Every effect after the cluster rendezvous belongs to the selected role -/
namespace Lachesis.Gemm.Job
open Front Project Flow Scheduler

variable {ℓ : KLaunch} {b u i j p : Nat} {rs : List (StepOut Loc)} {t : Fin ℓ.nthreads}
  (x : Trace (ℓ.env program u t) rs)
  (start : x.st 0 = (ℓ.env program u t).start)

namespace Selected
variable {x} {z : Job} (s : Selected (u := u) (t := t) (ℓ := ℓ) (rs := rs) x z p i)
include s

theorem entered (high : 372 < (x.st j).pc) {r} (someR : rs[j]? = some r)
    (ne : r ≠ ⟨[],[]⟩) : i ≤ j := by
  obtain ⟨len,_⟩ := List.getElem?_eq_some_iff.mp someR
  by_cases early : j < p
  · have := (s.head.inside (Nat.zero_le j) early len.le).2
    omega
  by_contra! mid
  have idx := s.index
  have quietAt : (laws (ℓ.env program u t) (.done z.delay))[j-p]? = some (Project.quiet (ℓ.env program u t)) := by
    simp [laws,Project.Word.expand,show j-p < z.delay by omega]
  obtain ⟨_,run⟩ := s.dispatch quietAt (by omega)
  rw [show p + (j-p) = j by omega] at run
  exact ne (run r someR).1

theorem range (high : 372 < (x.st j).pc) (small : (x.st j).pc < 1853)
    {r} (someR : rs[j]? = some r) (ne : r ≠ ⟨[],[]⟩) :
    i ≤ j ∧ z.beginAt ≤ (x.st j).pc ∧ (x.st j).pc ≤ z.finish := by
  have bound := s.entered high someR ne
  have lt := (List.getElem?_eq_some_iff.mp someR).choose
  obtain ⟨b,band,q,hq,step,last,pc⟩ := s.body
  have endBound := last.limit
  have inside : j ≤ b := by
    by_contra! later
    have eq : j = q := by omega
    have := pc (by omega)
    rw [eq] at small
    omega
  refine ⟨bound,?_⟩
  rcases inside.eq_or_lt with rfl | earlier
  · rw [band.endAt lt.le]
    exact ⟨band.ordered,le_rfl⟩
  have := band.inside bound earlier lt.le
  exact ⟨this.1,this.2.le⟩

set_option maxRecDepth 64000 in
theorem active (done : Exited (ℓ.env program u t) (x.st rs.length)) : i ≤ rs.length := by
  have high : program.body.length ≤ (x.st rs.length).pc := List.getElem?_eq_none_iff.mp done
  have size : 372 < program.body.length := by decide +kernel
  by_contra! later
  by_cases early : rs.length < p
  · have := (s.head.inside (Nat.zero_le _) early le_rfl).2
    omega
  have width : (laws (ℓ.env program u t) (.done z.delay)).length = z.delay :=
    by simp [laws,Project.Word.expand]
  have := s.index
  obtain ⟨_,_,v⟩ := s.dispatch.ready (j := rs.length) (by omega) (by omega) le_rfl
  unfold Valid at v
  rw [show (ℓ.env program u t).code[(x.st rs.length).pc]? = none from done] at v
  contradiction

end Selected
end Lachesis.Gemm.Job
