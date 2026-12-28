import Kernels.FA4SplitContext.SoftOrderReturn
import Kernels.FA4SplitContext.CorrChainHigh

/-! # Which parts of a product can touch the score columns?

QK touches them through the output and possibly the prior accumulator.
PV touches them through operand A alone. The physical column determines
which release word a conflicting store needs. -/
namespace Lachesis.FA4SplitContext.Soft.Order.Route
open Front Flow Exec Prepare Tile Feed Matrix
open Dispatch (Location Record)
open Corr.Fix.Guard (raw_cell bytes_only)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x i j m n k u b l h pc d row col : Nat} {st : State}
  {e z q : H.E} {Q : Combine.Path H t (Matrix.working c p f t b) st n}
  {P : ProductEvents H} {o : Access Location H.E .unit}

def QK (H : History c S p f a) (x u : Nat) (e : H.E) :=
  ∃ (t : S.Thread) (i : Nat) (P : ProductEvents H),
    MatrixLane x t ∧ lead f t=(S.prog.env t).lane ∧
    H.X.ev P.issue=.own t (t,i) 0 (.issue (.mma (64*u) (128,64) false)) ∧
    ((H.runs t)[i]?).bind (·.own[0]?) = some [.issue (.mma (64*u) (128,64) false)] ∧
    ProductAt H x (64*u) 64 P ∧ H.X.IssueEdge P.issue e ∧
    (e=P.write ∨ (e=P.acc ∧ Accumulated H x (64*u) 64 P)) ∧
    Cross H t u .lower i P.issue

def PV (H : History c S p f a) (x u : Nat) (e : H.E) :=
  ∃ (t : S.Thread) (i : Nat) (P : ProductEvents H), ∃ fp,
    MatrixLane x t ∧ lead f t=(S.prog.env t).lane ∧
    H.X.ev P.issue=.own t (t,i) 0 (.issue (.mma (128+128*u) (128,128) false)) ∧
    H.X.ev e=.unit P.issue ⟨fp,.read .weak (.feed .tmem) (H.X.rv e)⟩ ∧
    LastWait H t u i P.issue

def Window (H : History c S p f a) (x u col : Nat) (e : H.E) :=
  ∀ hi : Bool, (hi=true → 48≤col%64) → ∀ ⦃j s⦄, Commit H x u j s →
    H.X.CompletedBy e s ∨
      ∃ k q, j≤k ∧ Received H x u (port hi) k q ∧ H.X.BasePath q e

theorem Window.of_cross (lane : MatrixLane t.2.1.val t)
    (at_ : ProductAt H t.2.1.val m n P) (edge : H.X.IssueEdge P.issue e)
    (passed : ∀ hi : Bool, (hi=true → 48≤col%64) → Cross H t u (port hi) i P.issue) :
    Window H t.2.1.val u col e := by
  intro hi bound j s post
  rcases passed hi bound post with ⟨_,who,po⟩|⟨l,le,seen⟩
  · exact .inl (at_.reported edge post who po)
  obtain ⟨q,got,after⟩ := seen.take lane
  exact .inr ⟨_,q,le,got,after.trans edge.base⟩

private theorem left_only {ac : Bool}
    (prod : Product H t i true ac (128+128*u) 128
      (Matrix.cells t.2.1.val (32+64*u+8*d) 8) (vBytes t.2.1.val k d) P)
    (unit : H.X.ev e=.unit P.issue o) (low : col<128)
    (hit : H.X.In e (some 1,.cell t.2.1.val row col)) : e=P.left := by
  rcases prod.cover e o unit with rfl|rfl|⟨enabled,rfl⟩|rfl
  · rfl
  · exact (bytes_only (raw_cell prod.right hit)).elim
  · have := (Tensor.Seat.seat_mem (raw_cell (prod.acc enabled) hit)).2.2.1
    omega
  have := (Tensor.Seat.seat_mem (raw_cell prod.atCell.stored hit)).2.2.1
  omega

private theorem score_use {r : Record} {hi : Bool}
    (shape : (Matrix.score pc x u k d).shape m r) (noisy : r.unit≠[]) :
    Uses x u hi (Matrix.score pc x u k d) := by
  refine ⟨m,r,shape,.inl ?_,noisy⟩
  obtain ⟨_,_,_,_,rfl⟩ := shape
  rfl

private theorem value_use {r : Record} {hi ac : Bool}
    (shape : (Matrix.sum pc x u k d ac).shape m r) (noisy : r.unit≠[])
    (hd : d<4) (use : hi=true → 2≤d) :
    Uses x u hi (Matrix.sum pc x u k d ac) := by
  refine ⟨m,r,shape,.inr ?_,noisy⟩
  obtain ⟨_,_,v,_,rfl⟩ := shape
  exact ⟨rfl,d,hd,use,v 0,_,rfl⟩

private theorem ne_score (hi : Bool) : port hi ≠ .score := by
  cases hi <;> intro h <;> cases h

set_option maxHeartbeats 900000 in
theorem matrix
    (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (U : H.Units) (ht : t.1.val=1) (warp : t.2.2.val/32=12)
    {c0 dims ws} (ev : H.X.ev z=.own t (t,i) 0 (.issue (.mma c0 dims ws)))
    (unit : H.X.ev e=.unit z o) (low : col<128)
    (hit : H.X.In e (some 1,.cell t.2.1.val row col)) (hr : row<128) :
    UnitCell H t.2.1.val row col e ∧ Window H t.2.1.val (col/64) col e ∧
      (QK H t.2.1.val (col/64) e ∨ PV H t.2.1.val (col/64) e) := by
  obtain ⟨_,_,_,_,raw,busy,issued⟩ := H.issuer unit
  cases issued.symm.trans ev
  have lane : MatrixLane t.2.1.val t := ⟨ht,rfl,warp⟩
  obtain ⟨won,_,_,_,Q,ok,j,pt,P,hp,
    ⟨_,u,_,_,hu,site,prod⟩|⟨_,u,k,d,ac,hu,hd,site,prod,watch⟩⟩ :=
    Corr.Fix.Guard.origin F D G R U ht warp ev unit
  · rw [← hp] at unit
    obtain ⟨⟨lo,hi⟩,edge,kind⟩ :=
      Corr.Fix.Guard.result prod bytes_only bytes_only unit hit
    have crossed (b : Bool) : Cross H t u (port b) i P.issue :=
      Route.compare (Feed.schedule F D G R hu _ (ne_score b)) lane won ok pt prod.issue
        site (score_use (pt.shape site raw) busy)
    rw [show col/64=u by omega]
    refine ⟨?_,Window.of_cross (i:=i) lane prod.atCell edge (fun b _ => crossed b),
      .inl ⟨t,i,P,lane,won,prod.issue,prod.single,prod.atCell,edge,kind,crossed false⟩⟩
    let d' := col-64*u
    have hd' : d'<64 := by unfold d';omega
    rw [show col=64*u+d' by unfold d';omega]
    rcases kind with rfl|⟨rfl,acc⟩
    · exact prod.atCell.written hr hd'
    exact acc.read hr hd'
  rw [← hp] at unit
  obtain rfl := left_only prod unit low hit
  obtain ⟨lo,hi⟩ := (Tensor.Seat.seat_mem (raw_cell prod.left hit)).2.2
  have edge : H.X.IssueEdge P.issue P.left :=
    ⟨by rw [obj,acc?,prod.left] <;> rfl,by rw [issueOf,prod.left]⟩
  rw [show col/64=u by omega]
  refine ⟨?_,Window.of_cross (i:=i) lane prod.atCell edge ?_,.inr ⟨t,i,P,_,lane,won,prod.issue,
    prod.left,last_wait (Feed.schedule F D G R hu _ (by nofun)) lane pt prod.issue watch⟩⟩
  · let d' := col-(32+64*u+8*d)
    have hd' : d'<8 := by unfold d';omega
    rw [show col=32+64*u+8*d+d' by unfold d';omega]
    exact .load prod.left hr hd' (.inr rfl)
  intro b needed
  exact Route.compare (Feed.schedule F D G R hu _ (ne_score b)) lane won ok pt prod.issue
    site (value_use (pt.shape site raw) busy hd (by intro h; have := needed h; omega))

end Lachesis.FA4SplitContext.Soft.Order.Route
#print axioms Lachesis.FA4SplitContext.Soft.Order.Route.matrix
