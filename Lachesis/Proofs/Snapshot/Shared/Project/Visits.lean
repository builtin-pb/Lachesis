import Proofs.Snapshot.Shared.Project.Passage

/-!
# Extracting nonuniform visits from one prefix

A record position grows on each turn. Extend the schedule past the
prefix with an inactive turn if necessary. The last turn is determined
by an actual decision or by the end of the witness. Nothing here
identifies last turns across threads.
-/

namespace Lachesis.Project

/-- A turn enters at `start`, crosses a distinguished site at `site`
and either repeats or returns. All positions are record numbers. -/
structure Visits (base n : Nat) (start site : Nat → Nat) (keep : Nat → Bool)
    (Turn : Nat → Nat → Nat → Nat → Prop) (Done : Nat → Prop) : Prop where
  first : start 0 = base
  grows : StrictMono start
  order : ∀ m, start m ≤ site m ∧ site m < start (m+1)
  run : ∀ m ≤ n, Turn m (start m) (site m) (start (m+1))
  earlier : ∀ m < n, keep (site m)
  last : keep (site n) = false
  exit : Done (start (n+1))

theorem recover {base bound : Nat} {Good : Nat → Nat → Prop} {keep : Nat → Bool}
    {Turn : Nat → Nat → Nat → Nat → Prop} {Done : Nat → Prop}
    (enter : Good 0 base) (finite : ∀ m, keep m → m < bound)
    (step : ∀ n i, Good n i → ∃ j k, i ≤ j ∧ j < k ∧ Turn n i j k ∧
      if keep j then Good (n+1) k else Done k) :
    ∃ n start site, Visits base n start site keep Turn Done := by
  classical
  have extend (n i : Nat) : ∃ j k, i ≤ j ∧ j < k ∧
      (Good n i → Turn n i j k ∧ if keep j then Good (n+1) k else Done k) := by
    by_cases ok : Good n i
    · obtain ⟨j,k,h₁,h₂,turn⟩ := step n i ok
      exact ⟨j,k,h₁,h₂,fun _ => turn⟩
    exact ⟨i,i+1,le_rfl,by omega,fun g => (ok g).elim⟩
  choose cross next h using extend
  let start (n : Nat) := Nat.rec (motive := fun _ => Nat) base next n
  let site (n : Nat) := cross n (start n)
  have facts (n) : start n ≤ site n ∧ site n < start (n+1) ∧
      (Good n (start n) → Turn n (start n) (site n) (start (n+1)) ∧
        if keep (site n) then Good (n+1) (start (n+1)) else Done (start (n+1))) :=
    h n (start n)
  have inc : StrictMono start := strictMono_nat_of_lt_succ fun i => (facts i).1.trans_lt (facts i).2.1
  have limit : ∃ n, keep (site n) = false := by
    refine ⟨bound, Bool.eq_false_iff.mpr ?_⟩
    exact fun more => ((inc.id_le _).trans (facts bound).1).not_gt (finite _ more)
  let n := Nat.find limit
  have live (m) (lt : m < n) : keep (site m) :=
    Bool.eq_true_of_not_eq_false (Nat.find_min limit lt)
  have last : keep (site n) = false := Nat.find_spec limit
  have inv (m) (le : m ≤ n) : Good m (start m) := by
    induction m with
    | zero => exact enter
    | succ m ih =>
      have next' := ((facts m).2.2 (ih (by omega))).2
      rwa [ite_eq_left (live m le)] at next'
  refine ⟨n,start,site,rfl,inc,fun i => ⟨(facts i).1,(facts i).2.1⟩,
    fun i hi => ((facts i).2.2 (inv i hi)).1,live,last,?_⟩
  have done := ((facts n).2.2 (inv n le_rfl)).2
  simpa [last] using done

namespace Visits
variable {base n : Nat} {start site : Nat → Nat} {keep : Nat → Bool}
  {Turn : Nat → Nat → Nat → Nat → Prop} {Done : Nat → Prop}
  (v : Visits base n start site keep Turn Done)
include v

theorem locate {p : Nat} (lo : base ≤ p) (hi : p < start (n+1)) :
    ∃ m ≤ n, start m ≤ p ∧ p < start (m+1) := by
  have h : ∃ m, p < start (m+1) := ⟨n,hi⟩
  refine ⟨Nat.find h,Nat.find_min' h hi,?_,Nat.find_spec h⟩
  cases eq : Nat.find h with
  | zero => rwa [v.first]
  | succ m =>
    exact le_of_not_gt (Nat.find_min h (show m < Nat.find h by omega))

end Visits
end Lachesis.Project
