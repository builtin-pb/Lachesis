import Kernels.AllReduce.CountPaths

/-! # Values returned to the two instruction walks

The thread need only have advanced past the control loads. This matters for a stall, where some later records may already have been issued but not performed. -/

namespace Lachesis.AllReduce.History.Control
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} (A : H.Control)
    {t : S.Thread} {y : H.E} {p k : Nat} {e : Ev Location}

private theorem actual {i : Nat}
    (ok : (t.1.val % 16 < 8 ∧ i < 6) ∨ (8 ≤ t.1.val % 16 ∧ i < 4))
    (ev : H.X.ev y = .own t (t,p) k e) (lt : atRead (S := S) C t i < p) :
    (A.reader t i).get (i%4) = (words (C.prior (t.1.val/16))).getD i 0 % 2^32 := by
  have rank : t.1.val % 8 < 8 := by omega
  exact A.prior_value rank (fun _ _ h => (A.turns _ rank).value h)
    (by unfold AllReduce.push AllReduce.norm; omega) ev lt

theorem push_values (ht : t.1.val % 16 < 8) (ev : H.X.ev y = .own t (t,p) k e)
    (lt : pushRead (S := S) C t + 1 < p) :
    (∀ i < 4, (A.first t).get i = (words (C.prior (t.1.val/16))).getD i 0 % 2^32) ∧
    (∀ i < 2, (A.lengths t).get i = (words (C.prior (t.1.val/16))).getD (4+i) 0 % 2^32) := by
  constructor
  · intro i hi
    have h := A.actual (i := i) (.inl ⟨ht,by omega⟩) ev
      (by rw [atRead,ite_eq_left ht,ite_eq_left hi]; omega)
    rwa [reader,ite_eq_left hi,Nat.mod_eq_of_lt hi] at h
  · intro i hi
    have h := A.actual (i := 4+i) (.inl ⟨ht,by omega⟩) ev
      (by rw [atRead,ite_eq_left ht,ite_eq_right (by omega)]; exact lt)
    rwa [reader,ite_eq_right (by omega),show (4+i)%4 = i by omega] at h

theorem norm_values (ht : 8 ≤ t.1.val % 16) (ev : H.X.ev y = .own t (t,p) k e)
    (lt : entry t.1.val + 20 < p) :
    ∀ i < 4, (A.first t).get i = (words (C.prior (t.1.val/16))).getD i 0 % 2^32 := by
  intro i hi
  have h := A.actual (i := i) (.inr ⟨ht,hi⟩) ev
    (by rw [atRead,ite_eq_right (Nat.not_lt.mpr ht)]; exact lt)
  rwa [reader,ite_eq_left hi,Nat.mod_eq_of_lt hi] at h

end Lachesis.AllReduce.History.Control
#print axioms Lachesis.AllReduce.History.Control.push_values
#print axioms Lachesis.AllReduce.History.Control.norm_values
#print axioms Lachesis.AllReduce.History.Control.coverage
