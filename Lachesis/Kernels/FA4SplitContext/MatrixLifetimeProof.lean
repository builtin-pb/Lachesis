import Kernels.FA4SplitContext.MatrixLifetimeEntry
import Kernels.FA4SplitContext.MatrixLifetimeOrders
import Kernels.FA4SplitContext.MatrixLifetimeLane

/-! # Each visible asynchronous tensor access is inside the allocation's lifetime

The final arrival of lane 256 has a predecessor waiting for the
second accumulator. That wait carries completion of every earlier
matrix instruction, including the products for the first half. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {e w d : H.E} {y : Ev Location}

namespace Seat
open Corr.Fix.Overlay
variable {product : Nat} {pair : Nat × Nat} {ws : Bool} {op : Access Location H.E .unit}

theorem matrix_report (F : Frame H) (E : W15.Election H) (U : H.Units)
    (C : Corr.Fix.Certified H) (ht : t.1.val=1) (warp : t.2.2.val/32=12)
    (issue : H.X.ev d=.own t (t,i) 0 (.issue (.mma product pair ws)))
    (ev : H.X.ev e=.unit d op) (plain : op.op.obj=false)
    (released : DropAt H t.2.1.val w) : H.X.BaseCause e w := by
  classical
  obtain ⟨live,order⟩ := ordered F E ht warp issue ev
  obtain ⟨G,D,R⟩ := W15.inputs F E
  obtain ⟨u,hu,ux,id⟩ := W15.at_lane H ht (l:=256) (by decide)
  apply released.after F E hu ux (by omega)
  intro j b v site arr
  rw [←ux] at live site arr
  obtain ⟨q,_,_,read,po⟩ := release_wait F D G R U C hu id live site arr
  have rd : H.X.Reads q := by rw [Exec.Reads,acc?,read];rfl
  obtain ⟨A,y,last⟩ := occupied F D G R live (u:=1) (by decide)
    ⟨q,W15.shared_fp read,rd,by rw [obj,acc?,read];rfl⟩
  obtain ⟨fp,s,hs,j,raw,post,sig⟩ := last.witness read
  have strong := last.1.strong s hs q rd fp (not_init_own read)
  have seen := (commit_phase H.ok last.1 last.2.2.1 read fp).2 s hs
  have writes := (last.1.arr s hs).2.1
  have sync := LemSync.handoff_sync writes (by rw [rel,acc?,sig];rfl) read
    (by rw [acq,acc?,read];rfl) seen strong
  have path := (sync.base (LemSync.not_restrictedFence_of_writes writes)
    (not_restrictedFence_acc read)).trans (CausalPo.ordinary po
      (by rw [tcgen05,read]) (by rw [tcgen05,arr];rfl)).base
  rw [ux] at post
  have lt := order post
  obtain ⟨_,_,_,_,_,_,commit,_⟩ := post
  have sent : H.X.Issued e d (.mma product pair ws) :=
    ⟨by rw [issueOf,ev],by rw [asyncOp,issue]⟩
  exact ⟨s,commit_reports sent (by rw [obj,acc?,ev];exact plain) rfl lt
    (by rw [asyncOp,commit]) sig,path⟩

theorem DropAt.above (released : DropAt H x w)
    (F : Frame H) (E : W15.Election H) (U : H.Units) (C : Corr.Fix.Certified H)
    (ev : H.X.ev e=.unit d op) (mem : H.X.In e (some 1,.cell x row col)) :
    H.X.BaseCause e w := by
  obtain ⟨t,i,r,y,ht,issue,hr,raw,_⟩ := recover ev mem
  obtain ⟨s,z,pos,next⟩ := Gate.standing F ht issue hr raw.noisy
  obtain ⟨⟨cta,_,_⟩,⟨_,what⟩,plain⟩ := raw.action H ht pos.body next
  subst x
  rcases what with ⟨rfl,_,open_,other⟩|⟨a,p,ws,rfl,reg⟩
  · have lane := lane_role open_ other pos.ok
    rw [plain] at raw
    apply released.after F E ht rfl (by omega)
    intro j b v site arr
    exact lane_report F E U ht lane issue hr raw ev plain site arr
  have ok := pos.ok
  rw [reg] at ok
  exact matrix_report F E U C ht (Nat.beq_eq.mp ok) issue ev plain released

end Seat

theorem lifetime (F : Frame H) (E : W15.Election H) (U : H.Units)
    (C : Corr.Fix.Certified H) : Lifetime H := by
  intro x row col w t q k y ev mem
  rcases Seat.cell_cases F E ev mem with gift|drop
  · refine .inl ⟨?_,fun h m => gift.before F E U h m⟩
    obtain ⟨_,_,_,_,_,_,_,h⟩ := gift
    cases ev.symm.trans h
    exact ⟨_,_,rfl⟩
  refine .inr ⟨?_,fun h m => drop.above F E U C h m⟩
  obtain ⟨_,_,_,_,_,_,h⟩ := drop
  cases ev.symm.trans h
  exact ⟨_,rfl⟩

end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.lifetime
