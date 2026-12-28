import Kernels.FA4SplitContext.CorrChainEarly
import Kernels.FA4SplitContext.CorrChainOrder
import Kernels.FA4SplitContext.MatrixLifetimeSource
import Kernels.FA4SplitContext.MatrixLifetimeOwn

/-! # Which matrix accesses touch an accumulator cell?
The shared operands never touch Tensor Memory. All score and probability
columns are below 128, leaving only the fourth operand and destination of
the value products. The instruction may be the last visible one. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Guard
open Front Flow Exec Prepare Tile Matrix
open Dispatch (Location)
open Soft.Feed (Received Commit MatrixLane)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread}
  {i j k x u d m n row col : Nat} {e z : H.E}
  {o : Access Location H.E .unit} {P : ProductEvents H}

def Update (H : History c S p f a) (x u : Nat) (e : H.E) :=
  ∃ (t : S.Thread) (i : Nat) (P : ProductEvents H),
    MatrixLane x t ∧ Soft.lead f t=(S.prog.env t).lane ∧
    H.X.ev P.issue=.own t (t,i) 0 (.issue (.mma (128+128*u) (128,128) false)) ∧
    ((H.runs t)[i]?).bind (·.own[0]?) = some [.issue (.mma (128+128*u) (128,128) false)] ∧
    ProductAt H x (128+128*u) 128 P ∧ H.X.IssueEdge P.issue e ∧
    (e=P.write ∨ (e=P.acc ∧ Accumulated H x (128+128*u) 128 P)) ∧
    ∀ ⦃m w⦄, Commit H x u m w →
      (∃ q, H.X.issueOf w=some q ∧ H.X.po P.issue q) ∨
      ∃ k q, m≤k ∧ Received H x u .lower k q ∧ H.X.BasePath q P.issue

theorem raw_cell (unit : H.X.ev e=.unit z o)
    (hit : H.X.In e (some 1,.cell x row col)) : (some 1,Loc.cell x row col) ∈ o.fp := by
  rw [In,fp_unit unit] at hit
  have lone : (Lachesis.ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone
      (some 1,.cell x row col) := inferInstance
  exact lone.mem.mp hit

theorem bytes_only {fp : Nat → Nat → Nat → Nat} :
    (some 1,Loc.cell x row col) ∉ Matrix.operand u n fp := by
  intro mem
  obtain ⟨_,_,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,_,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,_,bad⟩ := List.mem_map.mp mem
  cases (Prod.mk.inj bad).2

theorem result {tm ac : Bool} {A K : List Location}
    (prod : Product H t i tm ac m n A K P)
    (left : (some 1,Loc.cell t.2.1.val row col) ∉ A)
    (right : (some 1,Loc.cell t.2.1.val row col) ∉ K)
    (unit : H.X.ev e=.unit P.issue o)
    (hit : H.X.In e (some 1,.cell t.2.1.val row col)) :
    (m≤col ∧ col < m+n) ∧ H.X.IssueEdge P.issue e ∧
    (e=P.write ∨ (e=P.acc ∧ Accumulated H t.2.1.val m n P)) := by
  rcases prod.cover e o unit with rfl|rfl|⟨enabled,rfl⟩|rfl
  · exact (left (raw_cell prod.left hit)).elim
  · exact (right (raw_cell prod.right hit)).elim
  · have acc := prod.acc enabled
    exact ⟨(Tensor.Seat.seat_mem (raw_cell acc hit)).2.2,
      acc.issue_read,.inr ⟨rfl,acc⟩⟩
  exact ⟨(Tensor.Seat.seat_mem (raw_cell prod.atCell.stored hit)).2.2,
    prod.atCell.issue_write,.inl rfl⟩

theorem matrix
    (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (U : H.Units) (ht : t.1.val=1) (warp : t.2.2.val/32=12)
    {c0 dims ws} (ev : H.X.ev z=.own t (t,i) 0 (.issue (.mma c0 dims ws)))
    (unit : H.X.ev e=.unit z o) (hcol : 128≤col)
    (hit : H.X.In e (some 1,.cell t.2.1.val row col)) (hr : row<128) :
    UnitCell H t.2.1.val row col e ∧ Update H t.2.1.val (col/128-1) e := by
  obtain ⟨won,_,_,_,Q,ok,j,pt,P,hp,
    ⟨_,u,_,_,hu,_,prod⟩|⟨_,u,k,d,ac,hu,hd,_,prod,watch⟩⟩ := origin F D G R U ht warp ev unit
  · rw [← hp] at unit
    obtain ⟨⟨_,hi⟩,_⟩ := result prod bytes_only bytes_only unit hit
    omega
  rw [← hp] at unit
  have left : (some 1,Loc.cell t.2.1.val row col) ∉ cells t.2.1.val (32+64*u+8*d) 8 := by
    intro mem
    have hi := (Tensor.Seat.seat_mem mem).2.2.2
    omega
  obtain ⟨⟨lo,hi⟩,edge,kind⟩ := result prod left bytes_only unit hit
  rw [show col/128-1=u by omega]
  have lane : MatrixLane t.2.1.val t := ⟨ht,rfl,warp⟩
  refine ⟨?_,t,i,P,lane,won,prod.issue,prod.single,prod.atCell,edge,kind,?_⟩
  · let d' := col-(128+128*u)
    have bound : d'<128 := by unfold d';omega
    rw [show col=128+128*u+d' by unfold d';omega]
    rcases kind with rfl|⟨rfl,acc⟩
    · exact prod.atCell.written hr bound
    exact acc.read hr bound
  intro m w post
  exact early (Soft.Feed.schedule F D G R hu .lower (by nofun)) lane won ok pt prod.issue watch post

end Lachesis.FA4SplitContext.Corr.Fix.Guard
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Guard.matrix
