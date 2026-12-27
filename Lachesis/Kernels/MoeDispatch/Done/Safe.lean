import Kernels.MoeDispatch.Done.Order

/-! # Conflicts on the rank-local counters

All same-call increments are morally strong with one another. Only
a weak final load needs an independent path from every increment.
-/

namespace Lachesis.Dispatch.CounterWord
open Front Exec
variable {S : Launches} {C : Calls} {H : History S C}
    {b r o : Nat} {w : Wr} (B : CounterWord H r o w)
include B

theorem safe (hb : b < 4)
    (reads : ∀ ⦃e⦄, H.X.Reads e → ¬H.X.Writes e → H.X.In e (byte r (o+b)) →
      ∃ j, LocalOp H j r 1 e ∧ ∀ a, Increment H j r o w a → H.X.Cause a e) :
    ¬H.X.RaceAt (byte r (o+b)) := by
  rintro ⟨x,y,wx,my,nx,ny,hx,hy,hu,weak,xy,yx,_⟩
  have ne := ne_of_conflict wx nx hu weak
  have same {i j s t} (a : LocalOp H i r s x) (c : LocalOp H j r t y)
      (hs : s ≤ 1) (ht : t ≤ 1) : i = j ∧ s = t := by
    rcases lt_trichotomy (2*i+s) (2*j+t) with lt|eq|gt
    · exact (xy (a.earlier c B.rank hs ht lt).2).elim
    · omega
    exact (yx (c.earlier a B.rank ht hs gt).2).elim
  by_cases wy : H.X.Writes y
  · rcases B.writes hb wx nx hx with ⟨i,a⟩|⟨i,a⟩ <;>
      rcases B.writes hb wy ny hy with ⟨j,c⟩|⟨j,c⟩ <;>
      obtain ⟨rfl,h⟩ := same a.localOp c.localOp (by decide) (by decide)
    · exact ne (B.once a c)
    · cases h
    · cases h
    exact weak (.inl (a.strong c))
  obtain ⟨j,c,final⟩ := reads (my.resolve_right wy) wy hy
  rcases B.writes hb wx nx hx with ⟨i,a⟩|⟨i,a⟩
  · exact Nat.zero_ne_one (same a.localOp c (by decide) le_rfl).2
  obtain ⟨rfl,_⟩ := same a.localOp c le_rfl le_rfl
  exact xy (final x a)

end Lachesis.Dispatch.CounterWord
#print axioms Lachesis.Dispatch.CounterWord.safe
