import Kernels.FA4SplitContext.MatrixCloseValues

/-! # The allocator of a CTA is well used on every prefix -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Exec Tensor.Seat Room
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {done : Prop} {x : Nat}

theorem protect_allocator (F : Frame H) (E : W15.Election H)
    (exit : done → ∀ t : S.Thread, t.1.val=1 → t.2.2.val=384 →
      (∃ q k e, H.X.ev e=.own t q k .exit)) (x : Nat) :
    H.X.Protected (Room.word x) done := by
  have hs : H.X.space (Room.word x) = .res := by
    simp only [Room.word,H.graph.space,Launches.prog,Option.bind_some,H.launches]
    rfl
  by_cases used : ∃ e, ¬H.X.IsInit e ∧ H.X.In e (Room.word x)
  swap
  · exact .resource hs
      (fun _ hi hl => (used ⟨_,hi,hl⟩).elim)
      (fun _ _ hi _ hl _ => (used ⟨_,hi,hl⟩).elim)
      (fun hi hl => (used ⟨_,hi,hl⟩).elim)
      (fun _ _ _ hi hl => (used ⟨_,hi,hl⟩).elim)
  obtain ⟨_,hi,hl⟩ := used
  obtain ⟨t,_,_,_,ht,rfl,tid,_⟩ := holder F hi hl
  obtain ⟨B⟩ := book F E ht (by omega)
  refine .resource hs ?_ ?_ ?_ ?_
  · intro e _ hi hl
    obtain ⟨_,post⟩ := postings F B tid hi hl
    exact ⟨post.info.2.1,post.info.2.2.2.1⟩
  · intro a b _ _ hi hj hl hk
    obtain ⟨_,left⟩ := postings F B tid hi hl
    obtain ⟨_,right⟩ := postings F B tid hj hk
    exact .inr ⟨left.info.2.2.2.1,right.info.2.2.2.1,fun l => by simp [In,left.info.1,right.info.1]⟩
  · intro e hi hl
    obtain ⟨_,post⟩ := postings F B tid hi hl
    exact (Posting.value F tid post).2
  intro finished e wr hi hl last
  obtain ⟨n,post⟩ := postings F B tid hi hl
  rcases post.limit.eq_or_lt with rfl|lt
  · rw [(Posting.value F tid post).1]
    rfl
  obtain ⟨w,freed⟩ := Tensor.Seat.release B tid (exit finished _ ht tid)
  obtain ⟨ca,ne⟩ := post.before freed lt
  exact (last w (H.ok.co_of_cause wr freed.info.2.2.1 ⟨_,hl,freed.contains⟩ ne ca)).elim

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.protect_allocator
