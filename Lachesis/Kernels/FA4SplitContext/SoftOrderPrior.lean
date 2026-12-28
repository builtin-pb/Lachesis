import Kernels.FA4SplitContext.SoftOrderAhead
import Kernels.FA4SplitContext.SoftOrderSeparate

/-! # A preceding write in the score columns at any cut

The first product of a half writes all 128 × 64 cells. Its write is
before every accumulator read, and before score commits. Those commits
precede lane transfers and return to W12 by the lower wait before PV. -/
namespace Lachesis.FA4SplitContext.Soft.Order
open Front Flow Exec Prepare Tile Matrix
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {x u row col j : Nat} {e q z : H.E}
  {o : Access Location H.E .unit}

private theorem via_commit
    (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (U : H.Units) (hu : u<2) (post : Feed.Commit H x u j q) (path : H.X.BasePath q e) :
    ∃ P, ProductAt H x (64*u) 64 P ∧ H.X.BaseCause P.write e := by
  obtain ⟨P,prod,done⟩ := Route.before_commit F D G R U hu post
  exact ⟨P,prod,done.reach.path path⟩

theorem prior_write (C : Corr.Fix.Certified H)
    (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (U : H.Units) (K : Soft.Certified H) (N : Numeric H) (hcol : col<128)
    (ev1 : H.X.ev e=.unit z o) (hit1 : H.X.In e (some 1,.cell x row col))
    (read : H.X.Reads e) :
    ∃ h, (∃ d b, H.X.ev h=.unit d b) ∧ H.X.Writes h ∧
      H.X.In h (some 1,.cell x row col) ∧ h≠e ∧ H.X.Cause h e := by
  have hu : col/64<2 := by omega
  have law := Feed.protocol (x:=x) F D G R K C hu
  obtain ⟨uc,shape⟩ := identify C F D G R U K N hcol ev1 hit1 law
  obtain ⟨hr,_⟩ := Tensor.Seat.source F ev1 hit1
  obtain ⟨P,prod,path⟩ : ∃ P, ProductAt H x (64*(col/64)) 64 P ∧ H.X.BaseCause P.write e := by
    rcases shape with ⟨_,qk|pv⟩|⟨_,slice⟩
    · obtain ⟨t,i,Q,lane,_,issued,_,pa,_,kind,_⟩ := qk
      rcases kind with rfl|⟨rfl,acc⟩
      · rw [Exec.Reads,acc?,pa.stored] at read
        contradiction
      obtain ⟨P,prod,po⟩ := Route.before_acc F D G R U lane hu issued acc
      exact ⟨P,prod,(prod.write_read pa acc po).reach⟩
    · obtain ⟨t,i,Q,_,⟨ht,hx,hw⟩,_,_,load,_,seen,_⟩ := pv
      subst x
      obtain ⟨q,got,send⟩ := seen.take ⟨ht,rfl,hw⟩
      obtain ⟨s,post,first⟩ := Route.returned F K hu law got
      have edge : H.X.IssueEdge Q.issue e := ⟨by rw [obj,acc?,load] <;> rfl,by rw [issueOf,load]⟩
      exact via_commit F D G R U hu post (first.trans (send.trans edge.base))
    obtain ⟨_,_,_,_,post,first,_⟩ := slice
    exact via_commit F D G R U hu post first
  have cell := prod.written hr (show col%64<64 by omega)
  rw [Nat.div_add_mod] at cell
  have ne : P.write≠e := by
    intro eq
    rw [←eq,Exec.Reads,acc?,prod.stored] at read
    contradiction
  exact ⟨P.write,cell.unit,prod.writes,cell.hit,ne,cell.cause uc path ne⟩

end Lachesis.FA4SplitContext.Soft.Order
#print axioms Lachesis.FA4SplitContext.Soft.Order.prior_write
