import Kernels.TopkMask.Sites
import Kernels.TopkMask.RadixTagged
import Kernels.TopkMask.LaneOrdinal

/-! # Number of CTA phases within a row

Only slots 105 through 109 of the radix path are warp operations
without block barriers. Subtract just the slots already passed.
The same formula covers a copied row and the final rendezvous. -/

namespace Lachesis.TopkMask.Sites
open Front Lane
variable {n : Nat} {l : KLaunch} {g i : Nat}

theorem select_bar (hn : n < 111) :
    IsBar (selectPC n) ↔ n < 105 ∨ 110 ≤ n := by
  by_cases first : n < 4
  · refine iff_of_true ?_ (.inl (by omega))
    interval_cases n <;> rfl
  by_cases digit : n < 104
  · refine iff_of_true ?_ (.inl (by omega))
    rw [selectPC,ite_eq_right first,ite_eq_left digit]
    exact Radix.bar_line (Nat.mod_lt _ (by decide))
  by_cases init : n = 104
  · subst n
    exact iff_of_true rfl (by decide)
  by_cases shfl : n < 110
  · have lt : n-105 < 5 := by omega
    refine iff_of_false ?_ (by omega)
    have eq : selectPC n = Site.shuffle (n-105) := by
      have h := shuffle_pc (n-105) lt
      rwa [show 104 + 1 + (n-105) = n by omega] at h
    unfold IsBar
    rw [eq,(Lane.lines _ lt).1]
    intro h
    cases h
  obtain rfl : n = 110 := by omega
  exact iff_of_true rfl (by decide)

theorem is_bar (hn : n < width l g i) :
    IsBar (site l g (base l g i + n)) ↔ n < 105 ∨ 110 ≤ n := by
  rw [at_turn l g i n hn]
  unfold width at hn
  unfold localPC
  split
  · rename_i valid
    rw [ite_eq_left valid] at hn
    split
    · rename_i act
      rw [ite_eq_left act] at hn
      exact select_bar hn
    · rename_i copy
      rw [ite_eq_right copy] at hn
      refine iff_of_true ?_ (by omega)
      interval_cases n <;> rfl
  · rename_i done
    rw [ite_eq_right done] at hn
    refine iff_of_true ?_ (by omega)
    interval_cases n <;> rfl

def elapsed (j : Nat) := j - min 5 (j-105)

noncomputable def start (l : KLaunch) (g i : Nat) :=
  barriersBefore (site l g) (base l g i)

theorem within (hn : n ≤ width l g i) :
    barriersBefore (site l g) (base l g i + n) = start l g i + elapsed n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [←Nat.add_assoc,barriersBefore,ih (by omega)]
    unfold elapsed
    split
    · rename_i h
      have := (is_bar hn).mp h
      omega
    · rename_i h
      have := mt (is_bar hn).mpr h
      omega

theorem start_next (l : KLaunch) (g i : Nat) :
    start l g (i+1) = start l g i + elapsed (width l g i) := by
  unfold start
  rw [base]
  exact within le_rfl

theorem start_strict (l : KLaunch) (g : Nat) : StrictMono (start l g) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [start_next]
  unfold elapsed width
  split_ifs <;> omega

end Lachesis.TopkMask.Sites
#print axioms Lachesis.TopkMask.Sites.within
