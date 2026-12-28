import Kernels.FA4SplitContext.MatrixProgressBank
import Kernels.FA4SplitContext.RelayReceipt
import Kernels.FA4SplitContext.MapItinerary
import Kernels.FA4SplitContext.MatrixExact
import Kernels.FA4SplitContext.MatrixPublication
import Kernels.FA4SplitContext.W15Reached
import Kernels.FA4SplitContext.SoftRegion
import Kernels.FA4SplitContext.FVisitLane

/-! # Each consumer returns the single mailbox packet at most once

The scheduler posts at most one packet. The hardware word ties each
successful receive to the tag of a post, so two gives by one lane have
equal tags. The consumer protocol already gives uniqueness at one tag.
Existence on exit follows by locating a release in each active script. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Progress
open Front Flow Prepare Exec
open Dispatch (Location Record)
open Corr.Fix (Block turns)
open Soft.Feed (MatrixLane UnitAt Commit Port)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {σ : Stall c S p f a} {t u l : S.Thread} {B : Block c}
  {i j k m n x d h a' pc off : Nat} {y : Entry Location}
  {xs ys : List (Entry Location)} {e : Env Reg Location} {winner : Fin 32}
  {r : Record} {b : σ.E}

open W15 (Giving Return)
open Classical

private theorem single (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (E : W15.Election H) (ht : t.1.val=1)
    {v w : H.E} (one : Giving H t i v) (two : Giving H t j w) : v=w := by
  have A := W15.classified F E
  obtain ⟨ord,C⟩ := W15.Cycle.tag_of_consumers
    (W15.consumers A (fun _ hu hw => ⟨_,(Visit.lane F hu hw).consumer⟩))
  have T := C t ht
  apply T.single one two
  obtain ⟨k,_,b,q,hq,tag⟩ := T.wait one
  obtain ⟨m,_,d,r,hr,tog⟩ := T.wait two
  obtain ⟨a,ha⟩ := W15.Cycle.release G ht T hq
  obtain ⟨u,_,_,hu,hx,pick,_⟩ := W15.mem_arrivals.mp ha
  have win : W15.Chosen S f u.2.1.val u := ⟨hu,rfl,by rw [hx];exact pick rfl⟩
  obtain ⟨seq,turn,P⟩ := W15.producers A u win
  rw [←hx] at ha
  obtain ⟨_,_,ring⟩ := W15.Cycle.ring G win C P ha
  obtain ⟨y,hy,_,ty⟩ := ring.arrived_full H.ok
    (show W15.Cycle.waiting H u.2.1.val ord (W15.Cycle.lane t) (ord t i) q from
      ⟨t,k,b,ht,hx.symm,rfl,tag,hq⟩) () le_rfl
  obtain ⟨z,hz,_,tz⟩ := ring.arrived_full H.ok
    (show W15.Cycle.waiting H u.2.1.val ord (W15.Cycle.lane t) (ord t j) r from
      ⟨t,m,d,ht,hx.symm,rfl,tog,hr⟩) () le_rfl
  obtain rfl := Finset.card_le_one.mp (W15.full_count F D G _) _ hy _ hz
  exact ty.symm.trans tz

private theorem post (run : Corr.Fix.FitsRun H t xs n)
    (exit : ∃ q k e, H.X.ev e = .own t q k .exit)
    (mem : Tile.release pc (shared t.2.1.val 2376 8) ∈ xs) :
    ∃ w, Return H t w := by
  obtain ⟨j,eq⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,_,_,i,r,_,hr,⟨v,rfl⟩,_,vis⟩ :=
    (Soft.finished_prefix run exit).entry (List.getElem?_eq_some_iff.mp eq).1 eq
  obtain ⟨e,ev⟩ := vis (k:=0) (j:=0) rfl
  exact ⟨e,i,v,ev⟩

theorem returns (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (E : W15.Election H) (C : Soft.Certified H) (K : Corr.Fix.Certified H) :
    W15.Returns H := by
  constructor
  · rintro t ht _ e w ⟨i,r1⟩ ⟨j,r2⟩
    exact single F D G E ht (i:=i) (j:=j) r1 r2
  intro t ht hw live exit
  have tid := (limits H ht).2
  obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket live
  by_cases loader : t.2.2.val/32=14
  · apply post (pc:=1306) (Loader.live_path F D G R ht loader hb lo hi) exit
    simp only [Loader.active,Loader.loadTile,Loader.segment,Loader.finish]
    exact List.mem_append_right _ (.tail _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (.tail _ (.tail _ (.head _)))))))
  by_cases relay : t.2.2.val/32=13
  · obtain ⟨_,run⟩ := H.issued.1 t
    obtain ⟨P⟩ := segment (Relay.active_warp H ht relay hb lo hi) run
    have ok : W15.Exact P := W15.Relay.live F D G ht relay hb lo hi P
    apply post (pc:=362) (xs:=Relay.active c p f t b) (n:=199) ⟨_,P,ok.checked⟩ exit
    unfold Relay.active Relay.stop
    exact List.mem_append_right _ (List.mem_append_right _ (.tail _ (.tail _ (.head _))))
  by_cases matrix : t.2.2.val/32=12
  · obtain ⟨xs,z,n,P,ok,⟨late,rfl⟩|⟨d,_,_,_,rfl⟩⟩ :=
      Matrix.visible F D G R ht matrix (Matrix.handles F _)
    · exact (live.not_ge late).elim
    apply post (pc:=2156) (xs:=Matrix.working c p f t d) (n:=n) ⟨_,P,ok.checked⟩ exit
    unfold Matrix.working Matrix.pickup
    exact List.mem_append_left _ (List.mem_append_right _ (.tail _ (.tail _ (.head _))))
  obtain ⟨B,owner⟩ := Soft.live_block H live
  rcases lt_or_ge t.2.2.val 256 with soft|fix
  · apply post (pc:=3312) (C.active ht soft B owner) exit
    unfold Soft.trace Soft.pickup
    exact List.mem_append_right _ (.tail _ (.tail _ (.head _)))
  apply post (pc:=5303) (K.active ht (by omega) B owner) exit
  unfold Block.itinerary Block.trace Block.script Block.ending Corr.Fix.handoff Corr.Fix.pickup
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_right _ (.tail _ (.tail _
      (List.mem_append_right _ (.tail _ (.tail _ (.head _))))))))))

end Lachesis.FA4SplitContext.Tile.Matrix.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Progress.returns
