import Kernels.FA4SplitContext.MatrixProgressClear
import Kernels.FA4SplitContext.MatrixProgressStep
import Kernels.FA4SplitContext.MatrixProgressConsumers

/-! # Joint induction on the multiply, softmax and correction loops

At the start of round j the score for j has already been published.
The correction lanes have passed the two acknowledgements for each
earlier round. They and the softmax lanes can now supply both halves
of the current probabilities. This lets the matrix warp advance through
the next two scores, or both final accumulator posts on the last pass. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Corr.Fix (Block turns)
open Soft.Feed (MatrixLane UnitAt Commit Port)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {σ : Stall c S p f a} {t u l : S.Thread} {B : Block c}
  {j : Nat}
open Soft.Link (Lane)

def Through (σ : Stall c S p f a) (t : S.Thread) (B : Block c) (j : Nat) :=
  Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H) (fun v => B.cursor σ.H (2*j) v) ∧
    Ready σ.H t.2.1.val B (cursor j) ∧ ∀ h < 2, Scores σ.H t.2.1.val h (j+1)

namespace Drive
variable (A : Drive σ B t)
include A

theorem publish (hj : j<Soft.size B) (ready : Ready σ.H t.2.1.val B (cursor j)) :
    ∀ h < 2, Scores σ.H t.2.1.val h (j+1) :=
  A.scores hj (A.awake (A.clear ready) (by unfold cursor;omega))

theorem extend (hj : j<Soft.size B) (cut : Through σ t B j) :
    Ready σ.H t.2.1.val B (cursor (j+1)) := by
  intro k hk le h hh w hw
  have upper : k≤j := by unfold cursor at le;omega
  rcases upper.eq_or_lt with rfl|lt
  · exact A.bank.ready hh hj hw (cut.2.2 h hh) cut.1
  exact cut.2.1 k hk (by unfold cursor;omega) h hh w hw

theorem rounds (hj : j<Soft.size B) : Through σ t B j := by
  induction j with
  | zero =>
    have start : Ready σ.H t.2.1.val B (cursor 0) := by
      intro k _ lt
      unfold cursor at lt
      omega
    have posted := A.publish hj start
    exact ⟨A.bank.start posted,start,posted⟩
  | succ j ih =>
    have low : j<Soft.size B := by omega
    have first := ih low
    have paid := A.extend low first
    have posted := A.publish hj paid
    have len := A.bank.size
    exact ⟨A.bank.pair (by omega) posted first.1,paid,posted⟩

theorem finished :
    Ready σ.H t.2.1.val B (cursor (Soft.size B-1)+12) ∧
    (∀ k<2*Soft.size B, ∃ e, A.main.Gave k e) ∧
    ∀ u : S.Thread, u.1.val=1 → u.2.1.val=t.2.1.val → u.2.2.val<384 → σ.Finished u := by
  have len := A.bank.size
  have bound : turns c B.b B.s<Soft.size B := by omega
  have through_ := A.rounds bound
  have ready : Ready σ.H t.2.1.val B (cursor (Soft.size B-1)+12) := by
    intro k hk low
    exact A.extend bound through_ k hk (by unfold cursor;omega)
  have done := A.awake (A.clear ready) le_rfl
  refine ⟨ready,?_,A.bank.consumers ?_ (A.paid done) through_.1⟩
  · intro k hk
    exact A.returned hk done (by unfold releaseRank cursor;split_ifs <;> omega)
  intro h hh
  rw [←len]
  exact through_.2.2 h hh

end Drive
end Lachesis.FA4SplitContext.Tile.Matrix.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Progress.Drive.finished
