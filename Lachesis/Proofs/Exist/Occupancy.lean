import Proofs.Exist.Fit

/-!
# A grant cannot make room

A stopped leader may have taken its units before waiting to pass on
the address. The grant preserves every previous nonempty allocation.
-/

namespace Lachesis.Exist

namespace Occupancy

private theorem one {s : TmemState} {b k j n : Nat} (hk : 0 < k) (fit : s.fits b k)
    (hj : (⟨s.sizes.set b k,k⟩ : TmemState).fits j n) : s.fits j n := by
  simp only [TmemState.fits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at fit hj ⊢
  refine ⟨hj.1, ?_⟩
  rintro ⟨size, base⟩ hmem
  by_cases he : b = base
  · subst base
    have hsep := fit.2 (size, b) hmem
    simp only [max_self, min_le_iff] at hsep
    have hz : size = 0 := by omega
    simp [hz]
  · apply hj.2 (size, base)
    apply List.mem_zipIdx_iff_getElem?.mpr
    rw [List.getElem?_set_ne he]
    exact List.mem_zipIdx_iff_getElem?.mp hmem

/-- Every later fit was available before this allocation, including
when the update is undefined and the memory retains the old value. -/
theorem take {s : List TmemState} {b k : Nat} (hk : 0 < k) (fit : (Val.tmem s).fits b k) :
    ∃ t, ((Upd.alloc b k).eval (.tmem s)).getD (.tmem s) = .tmem t ∧
      ∀ j n, (Val.tmem t).fits j n → (Val.tmem s).fits j n := by
  simp only [Upd.eval]
  split
  · refine ⟨_, rfl, fun j n hj => ?_⟩
    simp only [Val.fits, List.all_map, List.all_eq_true] at fit hj ⊢
    exact fun t ht => one hk (fit t ht) (hj t ht)
  · exact ⟨s, rfl, fun _ _ h => h⟩

end Occupancy

end Lachesis.Exist
