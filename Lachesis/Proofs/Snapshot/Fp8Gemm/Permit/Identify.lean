import Proofs.Snapshot.Fp8Gemm.Permit.Visits

/-! # Locate every request on the loader's actual tape -/
namespace Lachesis.Gemm.Permit
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch} {a b c : Nat} {E : Type}
  {runs : Thread ℓ → List (StepOut Loc)}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {l : Fin 32}
  {x : Actor} {i j k : Nat}

variable {h : Host ℓ program a b c} (v : View h runs G)
local notation "X" => v.run t
local notation "A" => v.head t
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))

variable {out : StepOut Loc} {p : Loc}

theorem at_offer (zero : R = 0) (role : View.assigned t .loader)
    (lo : v.entry t ≤ k) (site : ((X).st k).pc = 419) (row : (runs t)[k]? = some out)
    (hit : Touch out p true) :
    ∃ i ≤ (v.book t).last, k = A i+9 := by
  have live := (List.getElem?_eq_some_iff.mp row).choose.le
  obtain ⟨i,hi,beg,last⟩ := v.segment t role lo live (by rw [site]; decide) (by rw [site]; decide)
  obtain ⟨trace,atEnd⟩ := offers v zero role hi
  have early : k < A i+15 := by
    obtain ⟨q,eq,_,_,before⟩ := v.boundary t role hi (lo.trans live)
    by_contra! late
    have bad := (intact.carry (x := X) untouched (i := A i+15) (j := k)
      (fun ok => (atEnd ok).ge)
      (fun j b l ok => before j (by omega) (by omega) ok) late live).1
    omega
  have mem := trace.position beg early row hit.not_empty hit.changes
  exact ⟨i,hi,List.mem_singleton.mp (show k ∈ [A i+9] from mem)⟩

theorem identify (site : ((X).st k).pc = 419 ∨ ((X).st k).pc = 736 ∨ ((X).st k).pc = 752)
    (row : (runs t)[k]? = some out) (hit : Touch out p true) :
    v.entry t ≤ k ∧ ((View.assigned t .loader ∧ R = 0 ∧ ((X).st k).pc = 419) ∨
      job R (t.2.val/32) = .schedule) := by
  obtain ⟨_,sel⟩ := (v.log t).chose
  obtain ⟨pos,a,b⟩ := sel.range (by omega) (by omega) row hit.not_empty
  refine ⟨pos,?_⟩
  let z := job R (t.2.val/32)
  have force : z = .work .loader ∧ ((X).st k).pc = 419 ∨ z = .schedule := by
    change z.beginAt ≤ _ at a
    change _ ≤ z.finish at b
    revert a b
    cases z <;> intro a b
    case idle => exact False.elim (show False by change 1853 ≤ _ at a; omega)
    case schedule => exact Or.inr rfl
    case work d =>
      cases d <;> simp [Job.beginAt,Job.finish,Reader.sites] at a b ⊢ <;> omega
  rcases force with ⟨role,pc⟩|hs
  · exact .inl ⟨role,whereRank v (List.getElem?_eq_some_iff.mp row).choose.le
      (by omega) (by omega),pc⟩
  exact .inr hs

end Lachesis.Gemm.Permit
