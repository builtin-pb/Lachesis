import Proofs.Kit.Facts

/-!
# From observation to synchronization

`Plan.Reached` says only that a wait observes the arrivals it counts. Where the arrival itself releases and the wait itself acquires, `Exec.Sync.of_obs` turns that into `Sync`. Where one of them is relaxed, a fence of its thread stands in for it: that case is here.
-/

namespace Lachesis.GemmListener.Ring

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} {a q f g : E}

/-- `f` is the arrival or a release fence before it, `g` the wait or an acquire fence after it. -/
theorem sync_of_obs (h : G.Obs a q) (rel : G.rel f) (hf : f = a ∨ ¬G.Writes f ∧ G.po f a)
    (acq : G.acq g) (hg : g = q ∨ ¬G.Reads g ∧ G.po q g) (sa : G.strong a) (sq : G.strong q)
    (head : G.HeadsAcquire q) (ms : G.MorallyStrong f g) (ne : f ≠ g) : G.Sync f g :=
  ⟨.inr ⟨a, q, ⟨rel, hf.imp id fun x => ⟨sa, .inl ⟨x.2, .inl x.1⟩⟩⟩, h,
    ⟨head, acq, hg.imp Eq.symm fun x => ⟨sq, x.2, .inl x.1⟩⟩⟩, ms, ne⟩

end Lachesis.GemmListener.Ring
