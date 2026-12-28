import Kernels.FA4SplitContext.MatrixProgressCreditCross
import Kernels.FA4SplitContext.MatrixProgressRender

/-! # Finishing the correction path through the log, credit and mailbox -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Soft (Pulse Prefix Missing)
open Soft.Link (Lane)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u : S.Thread}
  {xs : List (Entry Location)} {xs' : S.Thread → List (Entry Location)} {group : S.Thread → Prop}
  {i j k m n x d : Nat} {lo hi : S.Thread → Nat} {y : Entry Location}
open Corr.Fix (Block turns)
open Soft.Link
variable {B : Block c} {h : Nat}
open Credit (prior_split)
open Corr.Fix

theorem Bank.logged (A : Bank σ t B)
    (R : Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H) (fun v => B.lastAt σ.H v 1)) :
    Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H) (fun v => (Credit.prior σ.H B v).length) := by
  let ys (v : S.Thread) := B.logs p.ℓ v.2.2.val v.2.1.val (B.finals σ.H v)
  refine R.plain A.active (ys:=ys) (fun _ l => A.quotas l) ?_
    (fun _ _ => Credit.prior_size) (fun _ _ => logging)
  intro v _
  rw [prior_split,Credit.prior,List.append_assoc]
  let xs := B.earlyActions p f v (B.factors σ.H v) ++
    B.stageOut p.ℓ v 0 (B.finals σ.H v 0) (B.packed σ.H v 0) ++
    B.stageOut p.ℓ v 1 (B.finals σ.H v 1) (B.packed σ.H v 1)
  have eq : B.lastAt σ.H v 1=xs.length := by
    simp only [xs,List.length_append];rfl
  rw [eq,List.drop_left]
  exact ⟨_,rfl⟩

private def send (f : Launched) (t : S.Thread) :=
  exchange (S.prog.env t) 5292 (fun _ => 0) ::
    (if Soft.lead f t=(S.prog.env t).lane then [Tile.release 5296 (shared t.2.1.val 256 8)] else [])

private def endSteps (c : FA4SplitContext.Call) (t : S.Thread) :=
  let r := shared t.2.1.val
  read4 5300 (r 2384 4) (r 2388 4) (r 2392 4) (r 2396 4) 0 0 c.batch 0 ::
    Tile.release 5303 (r 2376 8) :: closing (S.prog.env t)

private theorem skip : (B.itinerary H u).drop ((Credit.prior H B u).length+1) =
    send f u ++ Tile.observe 5299 (shared u.2.1.val 2368 8) false :: endSteps c u := by
  rw [prior_split,←List.drop_drop,List.drop_left]
  rfl

theorem Bank.correction (A : Bank σ t B)
    (R : Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H) (fun v => B.lastAt σ.H v 1)) :
    ∀ ⦃u⦄, Lane t.2.1.val 2 u → σ.Finished u := by
  obtain ⟨G,D,rest⟩ := W15.inputs σ.frame (W15.election_stall σ)
  let lo (v : S.Thread) := (Credit.prior σ.H B v).length+1
  let pos (v : S.Thread) := lo v+(send f v).length
  have sent : Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H) pos := by
    refine (A.passage (A.logged R)).chunk A.active (ys:=send f)
      (fun _ l => A.quotas l) (fun _ _ => ⟨_,skip.symm⟩) (by intros;rfl) ?_ ?_
    · intro v u _ _ _ _
      unfold send
      split_ifs <;> rfl
    intro v _
    unfold send
    split_ifs <;> simp [Local.meeting,Local.arrive]
  have seen (v : S.Thread) : (B.itinerary σ.H v).drop (pos v) =
      Tile.observe 5299 (shared v.2.1.val 2368 8) false :: endSteps c v := by
    unfold pos lo
    rw [←List.drop_drop,skip,List.drop_left]
  have poll : Reached σ (Lane t.2.1.val 2) (B.itinerary σ.H) (fun v => pos v+1) := by
    refine sent.observe (pc:=5299) (o:=2368) (odd:=false) ?_ ?_
    · intro v _
      rw [←Nat.add_zero (pos v),←List.getElem?_drop,seen];rfl
    rintro v lane i b wait ⟨_,_,ev,raw⟩
    exact W15.full_answer D G lane.launch (A.round.blocked _ lane.launch _ wait) wait.1 ev raw
      (Soft.published D G A.mailbox A.round lane.launch
        (Soft.live_of_owner σ.H (A.owner.trans lane.cta.symm)))
  intro u L
  refine A.active.finished L (poll.chunk A.active (ys:=endSteps c)
    (fun _ l => A.quotas l) ?_ ?_ (by intros;rfl) ?_)
  · intro v _
    rw [←List.drop_drop,seen]
    exact List.prefix_rfl
  · intro v lane
    have le := poll.bound lane
    have len := congrArg List.length (seen v)
    rw [List.length_drop,List.length_cons] at len
    omega
  intro v _
  simp only [endSteps,closing,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    Local.bar,Local.endStep,Local.quad,Local.arrive,and_true]

end Lachesis.FA4SplitContext.Tile.Matrix.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Progress.Bank.correction
