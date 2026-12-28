import Kernels.FA4SplitContext.SoftFeedLast
import Kernels.FA4SplitContext.MatrixReadback

/-! # Every W12 prefix satisfies both receive schedules -/
namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Prepare Tile Tile.Matrix
open Dispatch (Location)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x u l b : Nat} {w : Port} {d : Count}

private theorem open_track :
    Track t.2.1.val u l w d (Matrix.opening c p t) d := by
  have init {pc} : Uncounted t.2.1.val u w (Tile.initFence pc) := by
    rintro _ _ rfl; exact ⟨rfl,fun _ => rfl⟩
  apply Uncounted.track
  simp only [Matrix.opening,arguments,prologue,acquire,List.forall_mem_cons,List.forall_mem_append,
    List.not_mem_nil,false_implies,implies_true,true_and,and_true,Uncounted.load,
    Uncounted.start,Uncounted.twin,Uncounted.meeting,Uncounted.collective,
    Uncounted.bar,Uncounted.barrier,Uncounted.adjust,init]
  unfold Matrix.scan Matrix.inputs fetch countRead
  split_ifs <;> simp only [Tile.rounds,List.forall_mem_cons,List.forall_mem_append,
    List.not_mem_nil,false_implies,implies_true,true_and,and_true,Uncounted.load,Uncounted.meeting]

private theorem close_track :
    Track t.2.1.val u l w d (Matrix.close (S.prog.env t) t.2.1.val) d := by
  exact .cons Uncounted.collective.step (.cons Uncounted.bar.step
    (.cons Uncounted.collective.step (.cons Uncounted.leave.step .nil)))

theorem rest_track : Track t.2.1.val u l w d (Matrix.resting c p t) d :=
  open_track.append (.cons Uncounted.load.step close_track)

theorem live_counts (hu : u<2) (hw : w≠.score) :
    let last := iterations c t.2.1.val b+1
    Track t.2.1.val u last w (0,0) (Matrix.working c p f t b)
      (last,sent (S.prog.env t) (lead f t) last) := by
  have choice : ∀ {d l}, Track t.2.1.val u l w d (Matrix.choices (S.prog.env t) c (params t) b) d := by
    intro d l
    apply Uncounted.track
    unfold Matrix.choices Matrix.prior
    split <;> simp only [List.forall_mem_cons,List.forall_mem_append,List.not_mem_nil,
      false_implies,implies_true,true_and,and_true,Uncounted.load,Uncounted.meeting]
  unfold Matrix.working
  refine ((((open_track.append choice).append ?_).append (Feed.visit hu hw)).append
    ?_).append close_track
  · exact .cons Uncounted.load.step (.cons Uncounted.load.step .nil)
  exact .cons (Uncounted.wait (by cases w <;> simp only [Port.base] <;> omega)).step
    (.cons Uncounted.twin.step (.cons Uncounted.arrive.step .nil))

theorem live_track (hu : u<2) (hw : w≠.score) :
    ∃ g, Track t.2.1.val u (iterations c t.2.1.val b+1) w (0,0) (Matrix.working c p f t b) g := ⟨_,live_counts hu hw⟩

theorem schedule (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val = 1 → Corr.Receipt H t) (hu : u<2)
    (w : Port) (hw : w≠.score) : Schedule H x u w := by
  rintro t ⟨ht,rfl,warp⟩ e i k y ev m le r hr ne
  obtain ⟨xs,z,n,P,ok,path⟩ := Matrix.visible F D G R ht warp (Matrix.handles F _)
  obtain ⟨j,b,pt,hb,shape⟩ := Combine.at_point P (le.trans (ok.checked.seen ev)) hr ne
  rcases path with ⟨idle,rfl⟩|⟨b',bound,lo,hi,rfl⟩
  · refine ⟨0,rest_track.timely pt hb shape,?_⟩
    intro B owner
    have live := (H.contract.decode_owner B.hb B.hm B.hh B.hs).2.1.trans_le
      (c.tickets_mono B.hb)
    rw [owner] at live
    exact (idle.not_gt live).elim
  obtain ⟨_,A⟩ := live_track (p:=p) (f:=f) (t:=t) (b:=b') (c:=c) hu hw
  refine ⟨_,A.timely pt hb shape,?_⟩
  intro B owner
  have ticket := H.contract.decode_owner B.hb B.hm B.hh B.hs
  dsimp only at ticket
  rw [owner] at ticket
  have same := (Call.request_of_ticket (hi.trans_le (c.tickets_mono bound))).unique
    (show b'<c.batch ∧ _ from ⟨bound,lo,hi⟩)
    (show B.b<c.batch ∧ _ from ⟨B.hb,ticket.1,ticket.2.1⟩)
  rw [iterations,same,ticket.2.2.2.2]

end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.schedule
