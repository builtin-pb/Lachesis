import Proofs.Snapshot.Shared.Project.Observe

/-!
# Placing a counted loop inside a larger passage

A loop may be absent. For either case, expose exactly two consequences:
any visit has the indicated state, and every observed PC of this loop
is inside one of the visits. No alignment of record positions across
the lanes or between different loops is required.
-/
namespace Lachesis.Project.Trace
open Flow

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)}
  {x : Trace e rs} {i j k a b c d n m r s : Nat} {inv : Nat → Values} {p : Nat → Nat}

structure Window (x : Trace e rs) (i j a b n : Nat) (inv : Nat → Values) (p : Nat → Nat) : Prop where
  grows : StrictMono p
  visit : ∀ m < n, i ≤ p m ∧ p (m+1) ≤ j ∧
    x.reach (p m) a (inv m) ∧ x.Passage (p m) (p (m+1)-1) a b
  locate : ∀ ⦃k⦄, i ≤ k → k < j → k ≤ rs.length →
    a ≤ (x.st k).pc → (x.st k).pc ≤ b → ∃ m < n, p m ≤ k ∧ k < p (m+1)

theorem Series.enclose (z : x.Series r s a b n inv p)
    (lo : x.Passage i r c a) (hi : x.Passage s j (b+1) d) :
    x.Window i j a b n inv p := by
  refine ⟨z.grows,?_,?_⟩
  · intro m hm
    obtain ⟨l,_,h⟩ := z.within hm
    exact ⟨lo.le.trans l,h.trans hi.le,z.visit m hm⟩
  intro k l h le lower upper
  exact z.locate (le_of_not_gt fun before => lower.not_gt (lo.inside l before le).2)
    (lt_of_not_ge fun after => upper.not_gt (hi.inside after h le).1)

theorem Window.empty (skip : ∀ ⦃k⦄, i ≤ k → k < j → k ≤ rs.length →
    (x.st k).pc < a ∨ b < (x.st k).pc) (zero : n = 0) :
    x.Window i j a b n inv id := by
  subst n
  refine ⟨strictMono_id,by intros; omega,?_⟩
  intro k l h le lower upper
  have := skip l h le
  omega

end Lachesis.Project.Trace
