import Kernels.FA4SplitContext.CorrChainSeed
import Kernels.FA4SplitContext.CorrTimeline

/-! # The first product is already present at a correction
For a sweep the next score commit requires an upper wait. For the final
read the terminal commit requires all upper waits, at least one. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Guard
open Front Flow Exec Prepare Tile Matrix
open Dispatch (Location Record)
open Soft.Feed (MatrixLane Commit)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c}
  {x j u : Nat} {w r : H.E}
  (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
  (owner : c.owner B.b (256*B.m) B.h B.s=x) (hu : u<2)

include F D G R U owner hu

theorem next_score (post : Commit H x u (j+1) w) (path : H.X.BasePath w r) :
    ∃ P : ProductEvents H, ProductAt H x (128+128*u) 128 P ∧ H.X.BaseCause P.write r := by
  obtain ⟨t,i,v,q,⟨ht,rfl,warp⟩,won,num,step⟩ := post
  have live := (H.contract.decode_owner B.hb B.hm B.hh B.hs).2.1.trans_le (c.tickets_mono B.hb)
  rw [owner] at live
  obtain ⟨_,_,_,Q,ok⟩ := Overlay.active_matrix F D G R ht warp live
  have lane : MatrixLane t.2.1.val t := ⟨ht,rfl,warp⟩
  have law := Soft.Feed.schedule (x:=t.2.1.val) F D G R hu .upper (by nofun)
  have rank := (law lane step.issuer le_rfl step.source (by simp)).choose_spec.1.commit
    (by simp [Soft.Feed.commits,Soft.Feed.Port.fp,Soft.Feed.Port.base,Access.signal])
  change Soft.Feed.number H t (shared t.2.1.val (96+8*u) 8) i ≤
    Soft.Link.sequence H t 1 (shared t.2.1.val (128+8*u) 8) i at rank
  rw [num] at rank
  obtain ⟨P,prod,po⟩ := before_commit U hu lane won ok step.issuer step.source (by simp)
    (lt_of_lt_of_le (by omega : 0<j+1) rank)
  have sent : Commit H t.2.1.val u (j+1) w := ⟨t,i,v,q,lane,won,num,step⟩
  exact ⟨P,prod,(prod.reported prod.issue_write sent (by rw [issueOf,step.event]) po).reach.path path⟩

theorem ending (post : Overlay.Posted H x u w)
    (after : ∀ ⦃e a op⦄, H.X.Issued e a op → H.X.obj e=false → op.committed=true →
      H.X.po a w → H.X.BaseCause e r) :
    ∃ P : ProductEvents H, ProductAt H x (128+128*u) 128 P ∧ H.X.BaseCause P.write r := by
  obtain ⟨t,i,b,ι,ht,rfl,ev,sched,warp,_,_,Q,ok,pos⟩ := post
  have entry : (Overlay.sites t.2.1.val)[5+u]? =
      some (Matrix.signal (2110+30*u) t.2.1.val (160+8*u)) := by
    rcases show u=0 ∨ u=1 by omega with rfl|rfl <;> rfl
  obtain ⟨_,_,eq,raw⟩ := H.own ev
  cases eq
  obtain ⟨s,hr,_⟩ := Option.bind_eq_some_iff.mp raw
  have get := sched.2 _ _ entry
  have shape := pos.shape get hr
  obtain ⟨v,rfl⟩ := shape
  have won := Overlay.winner get (r:=⟨[[.issue .commit]],[[.signal (shared t.2.1.val (160+8*u) 8) (.mb 1 0) v]]⟩) (m:=0) ⟨v,rfl⟩ (by simp)
  have lane : MatrixLane t.2.1.val t := ⟨ht,rfl,warp⟩
  have law := Soft.Feed.schedule (x:=t.2.1.val) F D G R hu .upper (by nofun)
  obtain ⟨l,timely,bound⟩ := law lane ev le_rfl hr (by simp)
  have rank := timely.terminal (by simp [Soft.Feed.commits,Access.signal])
  rw [bound B owner] at rank
  obtain ⟨P,prod,po⟩ := before_commit U hu lane won ok ev hr (by simp)
    (lt_of_lt_of_eq (by omega : 0<turns c B.b B.s+1) rank.symm)
  exact ⟨P,prod,after ⟨prod.issue_write.2,prod.async⟩ prod.issue_write.1 rfl po⟩

end Lachesis.FA4SplitContext.Corr.Fix.Guard
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Guard.next_score
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Guard.ending
