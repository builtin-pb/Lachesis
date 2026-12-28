import Kernels.FA4SplitContext.FVisits

/-! # From the two observed instruction shapes to the lane protocol -/
namespace Lachesis.FA4SplitContext.Tile.Visit
open Front Exec W15
open Dispatch (Location Record)
variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j : Nat} {e w : H.E} {b d : Bool}

structure Lane (H : History c S p f a) (t : S.Thread) : Prop where
  listen : ∀ {i b e}, Hearing H t i b e → Prior H t i 0 ∧ b = ((ord H t i + 1)%2 == 0) ∧
      ∃ l y, (H.runs t)[i]? = some ⟨[l,[y]],[]⟩
  send : ∀ {i e}, Giving H t i e → Prior H t i 2 ∧
      ∃ y, (H.runs t)[i]? = some ⟨[[y]],[]⟩

theorem Lane.distinct (L : Lane H t) (a : Hearing H t i b e) (b' : Hearing H t j d w)
    (lt : i < j) : ord H t i < ord H t j :=
  ((L.listen b').1.fresh _ lt _ _ a).resolve_right (by decide)

theorem Lane.consumer (L : Lane H t) : Consumer H t (ord H t) := by
  constructor
  · exact fun h => (L.listen h).2.1
  · exact fun h eq => (L.listen h).1.earlier _ eq
  · intro i j b d e w a b' eq
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact (L.distinct a b' lt).ne eq |>.elim
    · obtain ⟨_,_,at_⟩ := (L.listen a).2.2
      obtain ⟨_,ev⟩ := a
      obtain ⟨_,ev'⟩ := b'
      exact Check.one_at at_ ev ev'
    exact (L.distinct b' a gt).ne eq.symm |>.elim
  · intro i e h
    obtain ⟨j,hj,rest⟩ := (L.send h).1.heard (by decide)
    exact ⟨j,hj,rest⟩
  · intro i j e w a b' eq
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact ((L.send b').1.returned _ lt _ a).ne eq |>.elim
    · obtain ⟨_,at_⟩ := (L.send a).2
      obtain ⟨_,ev⟩ := a
      obtain ⟨_,ev'⟩ := b'
      exact H.singleton at_ ev ev'
    exact ((L.send a).1.returned _ gt _ b').ne eq.symm |>.elim

end Lachesis.FA4SplitContext.Tile.Visit
