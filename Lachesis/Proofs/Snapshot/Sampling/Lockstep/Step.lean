import Proofs.Snapshot.Sampling.Lockstep.Rounds

/-! # Two steps of one state touch the same bytes in the same way -/
namespace Lachesis.Lockstep
open Front Project

variable {ℓ : KLaunch} {d : KDecoded} {c t : Nat} {s z z' : TState Reg} {r r' : StepOut Loc} {fp fp' : List Loc} {k k' : Kind}

/-- What a step accesses is told by the state it runs from: its line, its guard and its operands' numbers. -/
theorem acc_told (plain : Plain d) (h : Valid (ℓ.env d c t) s r z) : ∃ g i, d.body[s.pc]? = some (g, i) ∧
    ∀ fp k, Acc r fp k ↔ g.eval (ℓ.env d c t) s = some true ∧ touches (ℓ.env d c t) (fun a => (s.val (ℓ.env d c t) a).getD 0) i fp k := by
  obtain ⟨g, i, site⟩ := stands h
  refine ⟨g, i, site, fun fp k => ?_⟩
  rcases ran site h with ⟨on, h⟩ | ⟨off, rfl, -⟩
  · rw [acc_val (v := fun a => (s.val (ℓ.env d c t) a).getD 0) (fun a n h => by simp [h]) (plain.at_ site) h, and_iff_right on]
  · simp [acc_empty, off]

theorem acc_same (plain : Plain d) (h : Valid (ℓ.env d c t) s r z) (h' : Valid (ℓ.env d c t) s r' z') (a : Acc r fp k) : Acc r' fp k := by
  obtain ⟨g, i, site, iff⟩ := acc_told plain h
  obtain ⟨g', i', site', iff'⟩ := acc_told plain h'
  cases site.symm.trans site'
  exact (iff' fp k).mpr ((iff fp k).mp a)

/-- A step that reads writes nothing. -/
theorem acc_read (plain : Plain d) (h : Valid (ℓ.env d c t) s r z) (a : Acc r fp .read) (a' : Acc r fp' k') : k' = .read := by
  obtain ⟨g, i, -, iff⟩ := acc_told plain h
  have := ((iff fp _).mp a).2
  have := ((iff fp' _).mp a').2
  cases i <;> simp_all [touches]

end Lachesis.Lockstep
