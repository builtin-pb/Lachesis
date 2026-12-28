import Kernels.FA4SplitContext.MatrixProgressReplies

/-! # Taking the earliest unanswered poll makes every prior release available

The threshold counts meetings in the matrix warp. At a blocked KV
poll, return of the previous occupant requires only strictly earlier
meetings. Probability polls in the same slice can all use the same
readiness fact. The final mailbox poll is independent of this count. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Corr.Fix (Block turns)
open Soft.Feed (MatrixLane UnitAt Commit Port)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {σ : Stall c S p f a} {t u l : S.Thread} {B : Block c}
  {m : Nat}

def Ready (H : History c S p f a) (x : Nat) (B : Block c) (m : Nat) :=
  ∀ j < Soft.size B, cursor j < m → ∀ h < 2, ∀ w : Soft.Feed.Port, w≠.score →
    (Soft.Feed.plan H x h).Filled w j

namespace Drive
variable (A : Drive σ B t)
include A

theorem clear (ready : Ready σ.H t.2.1.val B m) : Clear σ t B m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u i pc fp odd lane pend get
    by_contra! early_
    rcases observed σ.frame A.main.domains A.main.receipt lane.1 lane.2.2
        (A.bank.owner.trans lane.2.1.symm) get with ⟨rfl,rfl⟩|⟨d,eq,lim,probe⟩
    · obtain ⟨_,_,_,_,_,wait,_,test⟩ := pend.test get
      exact A.mailbox lane wait test
    have lt : d< m := by omega
    cases probe with
    | query hh _ =>
      obtain ⟨_,_,_,_,_,wait,_,test⟩ := pend.test get
      exact A.feed.query A.main lane.1 lane.2.1 lane.2.2 hh wait test
    | ring hk high prior =>
      have pre := ih d lt (fun k b low => ready k b (low.trans lt))
      exact A.ring lane pend get hk (by omega) (A.awake pre lim.le) prior
    | prob hh hj hw low _ high =>
      have size := A.main.length
      refine A.probability lane pend get hh hw ?_
        (ready _ (by omega) (low.trans_lt lt) _ hh _ hw)
      intro hj'
      exact eq.trans_lt (Nat.add_lt_add_left (high hj') _)

theorem quiet (ready : Ready σ.H t.2.1.val B (cursor (Soft.size B-1)+12))
    (lane : MatrixLane t.2.1.val u) :
    ¬ Finish.Parity σ u (working c p f u B.b) := by
  rintro ⟨_,_,P,i,j,pc,fp,odd,b,get,pt,_,wait,test⟩
  rcases observed σ.frame A.main.domains A.main.receipt lane.1 lane.2.2
      (A.bank.owner.trans lane.2.1.symm) get with ⟨rfl,rfl⟩|⟨d,eq,lim,probe⟩
  · exact A.mailbox lane wait test
  obtain ⟨_,_,ev,_⟩ := test
  have pend := held A.bank.round lane.1 wait ev pt
  have le := A.clear ready lane pend get
  omega

end Drive
end Lachesis.FA4SplitContext.Tile.Matrix.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Progress.Drive.clear
