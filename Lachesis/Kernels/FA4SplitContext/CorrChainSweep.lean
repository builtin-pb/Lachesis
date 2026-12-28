import Kernels.FA4SplitContext.CorrChainHigh
import Kernels.FA4SplitContext.CorrCellOrder
import Kernels.FA4SplitContext.CorrTimeline
import Kernels.FA4SplitContext.SoftOrderRange

/-! # Position of a visible correction transfer relative to the matrix warp -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Guard
open Front Flow Exec Prepare Tile Matrix
open Dispatch (Location)
open Soft.Feed (Received Commit)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread}
  {i j x u row col : Nat} {e r z : H.E}
  {o : Access Location H.E .unit} {y : Ev Location}

def Window (H : History c S p f a) (x u : Nat) (e : H.E) :=
  (∃ j w, Commit H x u (j+1) w ∧ H.X.BasePath w e ∧
    ∀ ⦃k q⦄, j<k → Received H x u .lower k q → H.X.BaseCause e q) ∨
  Block.FinishedProducts H x u e

def Row (H : History c S p f a) (x row : Nat) (e : H.E) :=
  ∃ t : S.Thread, ∃ i z o y,
    t.1.val=1 ∧ t.2.1.val=x ∧ t.2.2.val/128=2 ∧ t.2.2.val%128=row ∧
    H.X.ev z=.own t (t,i) 0 y ∧ H.X.ev e=.unit z o

theorem Update.compare (product : Update H x u e) (lane : Window H x u r) :
    H.X.BaseCause e r ∨ H.X.BaseCause r e := by
  obtain ⟨t,i,P,⟨ht,hx,hw⟩,_,issue,_,at_,edge,_,cross⟩ := product
  rcases lane with ⟨j,w,post,path,after⟩|last
  · rcases cross post with ⟨q,who,po⟩|⟨k,q,lt,take,send⟩
    · exact .inl ((at_.reported edge post who po).reach.path path)
    exact .inr ((after lt take).path (send.trans edge.base))
  obtain ⟨b,event⟩ := unitOf_some edge.2
  exact .inl (last ht hx hw issue event (by
    have h := edge.1
    rw [obj,acc?,event] at h
    exact h))

theorem transfer (C : Certified H)
    (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (U : H.Units) (K : Soft.Certified H)
    (ht : t.1.val=1) (hw : t.2.2.val/128=2)
    (issue : H.X.ev z=.own t (t,i) 0 y) (unit : H.X.ev e=.unit z o)
    (hit : H.X.In e (some 1,.cell t.2.1.val row col)) :
    UnitCell H t.2.1.val row col e ∧ Row H t.2.1.val row e ∧
      Window H t.2.1.val (col/128-1) e := by
  obtain ⟨fp,op⟩ := o
  obtain ⟨B,_,u,hu,d,hd,shape,stage⟩ := C.timeline F U D G R K ht hw issue unit
  change fp=[Block.cell t u d] at shape
  subst fp
  obtain ⟨rowEq,colEq⟩ : row=t.2.2.val%128 ∧ col=128+128*u+d := by
    exact (Loc.cell.inj (Prod.mk.inj (List.mem_singleton.mp (raw_cell unit hit))).2).2
  subst row col
  rw [show (128+128*u+d)/128-1=u by omega]
  refine ⟨?_,⟨t,i,z,_,y,ht,rfl,hw,rfl,issue,unit⟩,?_⟩
  · rcases stage with ⟨_,_,_,(⟨_,_,read⟩|⟨_,write⟩),_⟩|⟨_,⟨_,read⟩,_⟩
    · change op=_ at read
      subst op
      exact .read unit
    · change op=_ at write
      subst op
      exact .write unit
    change op=_ at read
    subst op
    exact .read unit
  rcases stage with ⟨j,_,_,_,⟨w,post,path⟩,after⟩|⟨_,_,done⟩
  · exact .inl ⟨j,w,post,path,after⟩
  exact .inr done

theorem identify (C : Certified H)
    (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (U : H.Units) (K : Soft.Certified H) (hcol : 128≤col)
    (unit : H.X.ev e=.unit z o) (hit : H.X.In e (some 1,.cell x row col)) :
    UnitCell H x row col e ∧
      (Update H x (col/128-1) e ∨ Row H x row e ∧ Window H x (col/128-1) e) := by
  obtain ⟨hr,_,_,t,i,ht,rfl,(⟨lim,store,issue,_⟩|⟨warp,_,_,_,issue⟩)⟩ :=
    Tensor.Seat.source F unit hit
  · by_cases low : t.2.2.val<256
    · exact (hcol.not_gt (Soft.Order.lane_range K U ht low issue unit hit)).elim
    exact (transfer C F D G R U K ht (by omega) issue unit hit).imp_right Or.inr
  exact (matrix F D G R U ht warp issue unit hcol hit hr).imp_right Or.inl

end Lachesis.FA4SplitContext.Corr.Fix.Guard
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Guard.identify
