import Kernels.SparseAttention.Required

/-! # Ordering visits by the row and tile clocks -/

namespace Lachesis.SparseAttention
open Front

variable {k : KLaunch} {s q L r r' p p' I I' i j j' : Nat} {xs : List Nat}
    {runs : Thread k → List Rec} {c : Fin k.nctas}

theorem Visit.bounds (h : Visit k s q L xs r p I) : q ≤ p ∧ L ≤ I := by
  induction h with
  | here => exact ⟨le_rfl,le_rfl⟩
  | later _ _ ih => omega

theorem Visit.compare (a : Visit k s q L xs r p I) (b : Visit k s q L xs r' p' I') :
    (p = p' ∧ r = r' ∧ I = I') ∨
    (p < p' ∧ I+tiles k r ≤ I') ∨ (p' < p ∧ I'+tiles k r' ≤ I) := by
  induction a with
  | here =>
    cases b with
    | here => exact .inl ⟨rfl,rfl,rfl⟩
    | later _ h => exact .inr (.inl h.bounds)
  | later ans h ih =>
    cases b with
    | here => exact .inr (.inr h.bounds)
    | later ans' h' =>
      cases ans.symm.trans ans'
      exact ih h'

theorem AtTile.unique (a : AtTile k runs c i r j) (b : AtTile k runs c i r' j') :
    r = r' ∧ j = j' := by
  obtain ⟨_,_,v,hj,e⟩ := a
  obtain ⟨_,_,v',hj',e'⟩ := b
  rcases v.compare v' with ⟨_,rfl,eq⟩|before|after
  · exact ⟨rfl,by omega⟩
  · omega
  · omega

theorem Visit.priorTile (v : Visit k s q L xs r p I)
    (lo : L ≤ i) (hi : i < I+tiles k r) :
    ∃ r' p' I' j, Visit k s q L xs r' p' I' ∧ j < tiles k r' ∧ I'+j = i := by
  induction v with
  | @here r p I _ _ => exact ⟨_,_,_,i-I,.here,by omega,Nat.add_sub_of_le lo⟩
  | @later s q L raw j r p I xs ans next ih =>
    by_cases before : i < L+tiles k s
    · exact ⟨_,_,_,i-L,.here,by omega,Nat.add_sub_of_le lo⟩
    obtain ⟨a,b,c,u,h,hj,eq⟩ := ih (by omega) hi
    exact ⟨a,b,c,u,.later ans h,hj,eq⟩

end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.AtTile.unique
