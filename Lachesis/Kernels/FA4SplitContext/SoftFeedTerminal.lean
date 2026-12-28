import Kernels.FA4SplitContext.SoftFeedSchedule
import Kernels.FA4SplitContext.CorrFeedTerminal
import Kernels.FA4SplitContext.CorrOverlayComplete

/-! # Last accumulator release precedes the final correction return

The final word has one contributor in its only phase. Counting at
that contributor's issue gives the exact ordinal of the last matrix
receive, including when the interval has a single key tile. -/
namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Tile Exec Corr.Fix
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x u : Nat}

theorem terminal (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (hu : u<2) :
    Terminal H x u := by
  classical
  intro B t i v q owner _ st
  have live := (H.contract.decode_owner B.hb B.hm B.hh B.hs).2.1.trans_le
    (c.tickets_mono B.hb)
  rw [owner] at live
  obtain ⟨A,y,word⟩ := Overlay.occupied F D G R live hu
    ⟨q,W15.shared_fp st.event,by rw [Exec.Reads,acc?,st.event]; rfl,
      by rw [obj,acc?,st.event]; rfl⟩
  obtain ⟨fp,e,he,j,raw,post,sig⟩ := word.witness st.event
  have obs := (commit_phase H.ok word.1 word.2.2.1 st.event fp).2 e he
  have edge : H.X.Before e q := by
    rcases obs with h|⟨h,_⟩ <;>
      exact Relation.TransGen.mono (fun _ _ he => .inr (.inr he.1.1)) _ _ h
  obtain ⟨s,k,b,ι,hs,rfl,ev,sched,warp,_,_,P,_,pt⟩ := post
  obtain ⟨r,hr,_⟩ := Overlay.stamp ev sig
  have entry : (Overlay.sites s.2.1.val)[5+u]? =
      some (Matrix.signal (2110+30*u) s.2.1.val (160+8*u)) := by
    interval_cases u <;> rfl
  obtain ⟨_,rfl⟩ := pt.shape (sched.2 _ _ entry) hr
  have A := schedule (x:=s.2.1.val) F D G R hu .lower (by intro h; cases h)
  have lane : MatrixLane s.2.1.val s := ⟨hs,rfl,warp⟩
  obtain ⟨l,timely,size⟩ := A lane ev le_rfl hr (by simp)
  have count := (timely.terminal (by simp [commits,Access.signal])).trans (size B owner)
  obtain ⟨d,got,_,before⟩ := A.received lane ev (j:=Corr.Fix.turns c B.b B.s)
    (by exact le_of_eq count.symm)
  exact ⟨d,got,before.trans (.head (.inl (.inr (.inl (by rw [issueOf,sig])))) edge)⟩

end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.terminal
