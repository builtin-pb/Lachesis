import Proofs.Snapshot.Fp8Gemm.Accum.Windows

/-! # Nothing leaks -/
namespace Lachesis.Gemm
open Front Project Flow

variable {ℓ : KLaunch} {a b c : Nat} (h : Host ℓ program a b c) {runs : Thread ℓ → List (StepOut Loc)}
  (hr : (ℓ.prog program).Runs runs) {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  (hx : (ℓ.prog program).Executes runs G) (ad : G.Admitted)
include h hr hx ad

/-- **Nothing leaks**, given that only an allocator's state is ever owed: every cluster that ran has run to its end. -/
theorem no_leak (done : (ℓ.prog program).Complete runs) (owed : ∀ w, (G.wv w).owed = true → ∃ u, G.In w (.alloc u)) : ¬G.Leak := by
  rintro ⟨w,own,last⟩
  obtain ⟨u,at_⟩ := owed w own
  choose S run fate using done
  obtain ⟨v,win,F,ends⟩ := full_at h hr hx ad run
  obtain ⟨w',co⟩ := Cells.emptied F (Exec.writes_of_owed own) at_ (fun t _ _ ⟨t',ran,same⟩ => by
    rw [ends]
    exact (fate t).resolve_right fun ⟨_,_,cancel⟩ => ran ((hr.2.2.2.2 _ _ _ cancel).2 t' same)) own
  exact last w' co

end Lachesis.Gemm
