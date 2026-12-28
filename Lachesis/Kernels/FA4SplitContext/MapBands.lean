import Kernels.FA4SplitContext.MapItinerary

/-! # Positions in the loader's list of actions -/
namespace Lachesis.FA4SplitContext.Tile.Loader
open Front Flow Prepare
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {b x i j : Nat} {y : Entry Location} {l r m : List (Entry Location)}

structure Bands (c : FA4SplitContext.Call) (p f : Launched) (t : S.Thread) (b i j : Nat) : Prop where
  gap : i+12 ≤ j
  copy : ∀ ⦃k y⦄, (seeds c p f t)[k]? = some y → (active c p f t b)[i+k]? = some y
  adjust : ∀ ⦃k y⦄, (updates c p f t.2.1.val b)[k]? = some y →
    (active c p f t b)[j+k]? = some y
  publish : (active c p f t b)[j+11]? = some (fenceAt 1013 (.tmapRelease none))
  only : ∀ ⦃a y⦄, (active c p f t b)[a]? = some y → ¬Blank y →
    (∃ k, (seeds c p f t)[k]? = some y ∧ a=i+k) ∨
    (∃ k, (updates c p f t.2.1.val b)[k]? = some y ∧ a=j+k)

private theorem middle_at {k} (hit : m[k]? = some y) :
    (l ++ m ++ r)[l.length+k]? = some y := by
  have := (List.getElem?_eq_some_iff.mp hit).1
  rwa [List.getElem?_append_left (by simp; omega),List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left]

private theorem part (hit : (l ++ r)[i]? = some y) :
    l[i]? = some y ∨ ∃ k, r[k]? = some y ∧ i = l.length+k := by
  by_cases h : i < l.length
  · exact .inl (by rwa [List.getElem?_append_left h] at hit)
  rw [List.getElem?_append_right (by omega)] at hit
  exact .inr ⟨_,hit,by omega⟩

theorem bands (win : Editor S f t.2.1.val t) (ne : b ≠ 4294967295) :
    ∃ i j, Bands c p f t b i j := by
  obtain ⟨l,m,r,hl,hm,hr,eq⟩ := itinerary (c:=c) (p:=p) (f:=f) (t:=t) ne
  have yes : Fin.ofNat 32 (f.ℓ.leader t.2.1.val (t.2.2.val/32) full) = (S.prog.env t).lane := by
    rw [win.2.2.1]
    exact win.2.2.2
  rw [if_pos yes,if_pos yes] at eq
  let ys := l ++ seeds c p f t ++ m
  have len : (seeds c p f t).length = 12 := rfl
  have len' : (updates c p f t.2.1.val b).length = 10 := rfl
  refine ⟨l.length,ys.length,?_,?_,?_,?_,?_⟩
  · simp [ys,len]
  · intro k y hk
    rw [eq,List.append_assoc _ _ r,List.append_assoc,List.append_assoc]
    exact middle_at hk
  · intro k y hk
    rw [eq,List.append_assoc _ _ r]
    exact middle_at hk
  · let us := updates c p f t.2.1.val b
    rw [eq,show ys.length+11 = (ys ++ us).length+1 by simp only [us,List.length_append,len']]
    exact middle_at (k:=1) (by rfl)
  · intro a y hit noisy
    rw [eq] at hit
    rcases part hit with h|⟨_,e,_⟩
    · rcases part h with h|⟨_,e,_⟩
      · rcases part h with h|⟨_,e,eq⟩
        · rcases part h with h|⟨_,e,_⟩
          · rcases part h with h|⟨_,e,eq⟩
            · exact (noisy (hl _ (List.mem_of_getElem? h))).elim
            exact .inl ⟨_,e,eq⟩
          exact (noisy (hm _ (List.mem_of_getElem? e))).elim
        exact .inr ⟨_,e,eq⟩
      have mem := List.mem_of_getElem? e
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl
      · exact (noisy Blank.sync).elim
      exact (noisy Blank.fence).elim
    exact (noisy (hr _ (List.mem_of_getElem? e))).elim

end Lachesis.FA4SplitContext.Tile.Loader
#print axioms Lachesis.FA4SplitContext.Tile.Loader.bands
