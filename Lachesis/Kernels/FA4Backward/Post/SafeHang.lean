import Kernels.FA4Backward.Pre.SafeProgress
import Kernels.FA4Backward.Post.SafeProgress

/-! # Only the paired launch can be first to stall

The stream has no overlap. Advance from the end of the preprocess
through all three converters, using progress in the paired kernel
just at the point where its prerequisite has completed. -/

namespace Lachesis.Backward.Stall
open Front Exec
variable {S : Launches}

theorem no_hangs (D : Setup S)
    (main : ∀ σ : Stall S, σ.Earlier 1 → ∀ t : S.Thread, t.1.val = 1 → σ.Done t ∧ σ.Finished t) :
    ¬S.prog.Hangs := by
  intro hangs
  obtain ⟨σ⟩ := of_hangs D hangs
  have next (k : Nat) (before : σ.Earlier k)
      (step : ∀ t : S.Thread, t.1.val = k → σ.Done t ∧ σ.Finished t) : σ.Earlier (k+1) := by
    intro u hu
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with lt|eq
    · exact before u lt
    exact step u eq
  have pre : σ.Earlier 1 := fun t ht => Pre.progress D σ t (by omega)
  have paired := next 1 pre (main σ pre)
  have q := next 2 paired (Post.progress D .q σ paired)
  have k := next 3 q (Post.progress D .k σ q)
  have v := next 4 k (Post.progress D .v σ k)
  obtain ⟨e,⟨t,_,_,_,ev⟩,nd⟩ := σ.hang.2.2.2.1
  exact nd ((v t (D.jobs t)).1 e (by simp [thOf,ev]))

end Lachesis.Backward.Stall
#print axioms Lachesis.Backward.Stall.no_hangs
