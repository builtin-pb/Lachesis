import Kernels.FA4SplitContext.MatrixProgressOutputs
import Kernels.FA4SplitContext.SoftFeedHalt

/-! # Probability phases cannot be reused before the waiting lane joins the next election -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block turns)
open Soft.Feed (MatrixLane UnitAt Commit Port)
open Index (giveKV)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {σ : Stall c S p f a} {t u l : S.Thread} {B : Block c}
  {k m i pc h j : Nat} {b : σ.E}

namespace Drive
variable (A : Drive σ B t)
include A

theorem returned (hk : k<2*Soft.size B) (awake : Awake σ t B m)
    (le : releaseRank (Soft.size B-1) k ≤ m) :
    ∃ z, A.main.Gave k z := by
  have site : Picking B t (releaseRank (Soft.size B-1) k) (giveKV (Soft.size B-1) k) (emptyOff k) :=
    Election.ring _ _ (by have := A.main.length;omega)
  obtain ⟨done,_,_,z,post⟩ := A.visible site awake le
  exact ⟨z,done,_,_,post⟩

theorem ring
    (lane : MatrixLane t.2.1.val u) (pend : Pending σ u (working c p f u B.b) i)
    (get : (working c p f u B.b)[i]?=some (Tile.observe pc (shared u.2.1.val (fullOff k) 8)
      (Phase.odd .parity (consumer k))))
    (hk : k<2*(Soft.size B-1+1))
    (early : meetings ((working c p f u B.b).take i) <
      shift c B.b + releaseRank (Soft.size B-1) k)
    (awake : Awake σ t B m) (prior : 4≤k → releaseRank (Soft.size B-1) (k-4) ≤ m) :
    False := by
  have site : Picking B t (releaseRank (Soft.size B-1) k) (giveKV (Soft.size B-1) k) (emptyOff k) :=
    Election.ring _ _ hk
  obtain ⟨_,_,_,_,_,wait,_,test⟩ := pend.test get
  have len := A.main.length
  apply A.feed.kv A.main lane.1 lane.2.1 lane.2.2 (k:=k) (by omega)
    (fun four => A.returned (by omega) awake (prior four)) _ wait test
  rintro ⟨e,done,v,q,post⟩
  exact A.prevents lane pend get site early done post

theorem probability {w : Soft.Feed.Port}
    (lane : MatrixLane t.2.1.val u) (pend : Pending σ u (working c p f u B.b) i)
    (get : (working c p f u B.b)[i]?=some (Tile.observe pc (w.fp u.2.1.val h)
      (Phase.odd .parity (j%2)))) (hh : h<2) (hw : w≠.score)
    (early : j<Soft.size B-1 → meetings ((working c p f u B.b).take i) <
      shift c B.b + scoreRank h (j+1))
    (ready : (Soft.Feed.plan σ.H t.2.1.val h).Filled w j) : False := by
  have D := A.main.domains
  have G := A.main.setup
  have R := A.main.receipt
  have C := A.bank.soft
  have K := A.bank.corr
  have M := Soft.Feed.driver (x:=t.2.1.val) (Soft.Feed.schedule σ.frame D G R hh)
  have P := Soft.Feed.producers (x:=t.2.1.val) σ.frame D G R K hh
  have law := Soft.Feed.rules σ.frame C hh P M
    (Soft.Feed.recycled σ.frame C K hh M (Soft.Feed.terminal σ.frame D G R hh))
  obtain ⟨_,_,_,_,_,wait,_,v,y,ev,raw⟩ := pend.test get
  rw [lane.2.1,Soft.wake_parity] at ev raw
  rcases Soft.Feed.matrix_halt C hh hw P law wait.1
      (A.bank.round.blocked _ lane.1 _ wait) (j:=j) ev raw with lack|late
  · exact lack ready
  exact A.no_score lane pend get hh (j:=j+1) (fun _ => early (by omega)) late

theorem mailbox
    (lane : MatrixLane t.2.1.val u) (wait : σ.Waiting u b)
    (test : Soft.Testing σ u b i (shared u.2.1.val 2368 8) false) : False := by
  obtain ⟨_,_,ev,raw⟩ := test
  exact W15.full_answer A.main.domains A.main.setup lane.1
    (A.bank.round.blocked _ lane.1 _ wait) wait.1 ev raw
    (Soft.published A.main.domains A.main.setup A.bank.mailbox A.bank.round lane.1
      (Soft.live_of_owner σ.H (A.bank.owner.trans lane.2.1.symm)))

end Drive
end Lachesis.FA4SplitContext.Tile.Matrix.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Progress.Drive.probability
