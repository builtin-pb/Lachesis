import Kernels.FA4SplitContext.MatrixLeaderNumber
import Kernels.FA4SplitContext.SoftMarkers
import Kernels.FA4SplitContext.Units

/-! # The score announcement and the two probability waits

Each wait has a corresponding after-fence. The order to a product uses
both sides of that fence. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Exec Prepare
open Dispatch (Location Record)
open Corr.Fix (Block)
open Soft.Feed (MatrixLane Commit Received Port)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c} {x u j k i d : Nat}

namespace Leader
variable (L : Leader H B t) (pt : H.Present t)
include pt

theorem posted (U : H.Units) (hu : u<2) (hj : j<Soft.size B) :
    ∃ e q, Commit H t.2.1.val u j e ∧ H.X.issueOf e=some q ∧
      H.X.ev q=.own t (t,L.pos (Index.post u j)) 0 (.issue .commit) := by
  obtain ⟨pc,get⟩ := Index.post_at (S.prog.env t) t.2.1.val hu (L.fits hj)
  obtain ⟨_,_,hr,v,rfl⟩ := L.step get
  obtain ⟨q,ev⟩ := pt (i:=L.pos (Index.post u j)) (k:=0) (j:=0) (x:=.issue .commit)
    (by rw [ownAt,hr]; rfl)
  obtain ⟨ix,unit,_⟩ := U hr ev
  have sig : H.X.ev (ix 0)=.unit q (.signal (shared t.2.1.val (96+8*u) 8) (.mb 1 0) v) :=
    unit 0 _ rfl
  exact ⟨_,_,⟨t,_,v,q,L.lane,L.won,L.post_number hu hj,ev,sig,hr⟩,by rw [issueOf,sig],ev⟩

theorem received (hu : u<2) (hj : j<Soft.size B) (h : Bool) :
    ∃ q, Soft.Feed.Received H t.2.1.val u (port h) j q ∧
      ∀ {d : H.E} {col cols i : Nat}, Index.after (iterations c t.2.1.val B.b) u j h < i →
        H.X.ev d = .own t (t,L.pos i) 0 (.issue (.mma col (128,cols) false)) →
        H.X.BasePath q d := by
  let n := iterations c t.2.1.val B.b
  obtain ⟨pc,get⟩ := Index.wait_at (S.prog.env t) t.2.1.val hu (L.fits hj) h
  obtain ⟨_,_,hr,v,w,rfl⟩ := L.step get
  have eq : (if h then 128 else 112)=(port h).base := by cases h <;> rfl
  rw [eq,Soft.wake_parity] at hr
  obtain ⟨q,ev⟩ := pt (i:=L.pos (Index.wait n u j h)) (k:=1) (j:=0)
    (x:=.acc ⟨(port h).fp t.2.1.val u,Soft.Link.listen (j+1) w⟩) (by rw [ownAt,hr]; rfl)
  obtain ⟨_,fg⟩ := Index.after_at (S.prog.env t) t.2.1.val hu (L.fits hj) h
  obtain ⟨_,_,hf,rfl⟩ := L.step fg
  obtain ⟨z,fz⟩ := pt (i:=L.pos (Index.after n u j h)) (k:=0) (j:=0)
    (x:=.fence .tcAfter) (by rw [ownAt,hf]; rfl)
  refine ⟨q,⟨_,_,_,L.lane,L.wait_number hu hj h,ev,by rw [hr]; rfl⟩,?_⟩
  intro d col cols i lt e
  exact path_after fz (H.po ev fz (.inl (L.strict (Index.wait_after hu h))))
    (H.po fz e (.inl (L.strict lt))) (by rw [tcgen05,e]; rfl) (by rw [Exec.allocator,tcgen05,ev]; rfl)

end Leader
end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Leader.received
