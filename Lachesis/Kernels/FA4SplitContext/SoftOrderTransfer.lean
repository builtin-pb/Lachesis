import Kernels.FA4SplitContext.SoftOrderRange
import Kernels.FA4SplitContext.SoftOrderSlice
import Kernels.FA4SplitContext.CorrChainAligned

/-! # Every visible softmax tensor operation belongs to its row

The row and the 64-column group fix the lane, even when only the first
stage of the transfer is present. Within that lane each conflicting
pair follows the tensor transfer pipeline. -/
namespace Lachesis.FA4SplitContext.Soft.Order
open Front Flow Prepare Tile Exec Feed Matrix
open Corr.Fix (Block)
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {x u j i k r n row col : Nat} {t : S.Thread}
  {e q z d : H.E} {y : Ev Location} {o : Access Location H.E .unit}

def Row (H : History c S p f a) (x u row : Nat) (e : H.E) :=
  ∃ t : S.Thread, ∃ i z y, ∃ (o : Access Location H.E .unit),
    Link.Lane x u t ∧ t.2.2.val%128=row ∧ H.X.ev z=.own t (t,i) 0 y ∧ H.X.ev e=.unit z o ∧
    ((H.runs t)[i]?).bind (·.own[0]?)=some [y] ∧
    ((y=.issue .tcLd ∧ ∃ v, o.op=.read .weak (.feed .tmem) v) ∨
     (y=.issue .tcSt ∧ ∃ v, o.op=.write .weak v))

private theorem pipeline {w : Ev Location} {b : Access Location H.E .unit}
    (one : (y=.issue .tcLd ∧ ∃ v, o.op=.read .weak (.feed .tmem) v) ∨
      (y=.issue .tcSt ∧ ∃ v, o.op=.write .weak v))
    (two : (w=.issue .tcLd ∧ ∃ v, b.op=.read .weak (.feed .tmem) v) ∨
      (w=.issue .tcSt ∧ ∃ v, b.op=.write .weak v))
    (left : H.X.ev z=.own t (t,i) 0 y) (right : H.X.ev d=.own t (t,j) 0 w)
    (first : H.X.ev e=.unit z o) (last : H.X.ev q=.unit d b)
    (lt : i<j) (writes : H.X.Writes e ∨ H.X.Writes q) : H.X.BasePath e q := by
  cases o
  cases b
  rcases one with ⟨rfl,_,rfl⟩|⟨rfl,_,rfl⟩ <;>
    rcases two with ⟨rfl,_,rfl⟩|⟨rfl,_,rfl⟩
  · simp [Writes,acc?,first,last,Op.writes] at writes
  all_goals
    exact Pipe.base ⟨z,d,_,_,⟨by rw [issueOf,first],by rw [asyncOp,left]⟩,
      ⟨by rw [issueOf,last],by rw [asyncOp,right]⟩,H.po left right (.inl lt),
      by rw [Exec.operand?,Exec.operand?,acc?,acc?,first,last] <;> rfl,by intro bad; cases bad⟩

theorem Row.pair (a : Row H x u row e) (b : Row H x u row q)
    (writes : H.X.Writes e)
    (diff : H.X.SameUnit e q → (H.X.operand? q).any (· != .acc)) :
    H.X.BaseCause e q ∨ H.X.BaseCause q e := by
  obtain ⟨s,i,z,y,left,h,hr,iss,ev,single,one⟩ := a
  obtain ⟨t,j,d,w,right,g,gr,iss',ev',_,two⟩ := b
  have same := Combine.same_thread (h.launch.trans g.launch.symm) (h.cta.trans g.cta.symm)
    (by have := h.group; have := g.group;omega)
  subst s
  rcases lt_trichotomy i j with lt|eq|gt
  · exact .inl (pipeline one two iss iss' ev ev' lt (.inl writes)).reach
  · subst j
    have key := Corr.Fix.Guard.single_issue single iss iss'
    subst d
    have bad := diff ⟨z,by rw [issueOf,ev],by rw [issueOf,ev']⟩
    cases iss.symm.trans iss'
    cases left
    cases right
    rcases one with ⟨rfl,_,rfl⟩|⟨rfl,_,rfl⟩
    · simp [Writes,acc?,ev,Op.writes] at writes
    rcases two with ⟨bad',_⟩|⟨_,_,rfl⟩
    · cases bad'
    rw [Exec.operand?,acc?,ev'] at bad
    contradiction
  exact .inr (pipeline two one iss' iss ev' ev gt (.inr writes)).reach

private theorem stored {m pc v : Nat} {rec : Record} {D : Transcript}
    (hr : (H.runs t)[i]?=some rec) (ev : H.X.ev z=.own t (t,i) 0 y)
    (shape : (place t D j pc v).shape m rec) :
    y=.issue .tcSt ∧ ((H.runs t)[i]?).bind (·.own[0]?)=some [y] := by
  obtain ⟨vs,len,shape⟩ := shape
  obtain ⟨post,us,rfl,_⟩ := write_cell_shape shape (by simpa [rowCells] using len)
  obtain ⟨_,k,eq,raw⟩ := H.own ev
  cases eq
  cases k
  · have eq : y=.issue .tcSt := (Option.some.inj ((show ownAt H.runs t i 0 0 = some (.issue .tcSt)
        by rw [ownAt,hr] <;> rfl).symm.trans raw)).symm
    exact ⟨eq,by rw [eq,hr] <;> rfl⟩
  simp [ownAt,hr] at raw

set_option maxHeartbeats 900000 in
theorem transfer (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (C : Soft.Certified H) (N : Numeric H) (U : H.Units)
    (ht : t.1.val=1) (hw : t.2.2.val<256)
    (iss : H.X.ev z=.own t (t,i) 0 y) (ev : H.X.ev e=.unit z o)
    (hit : H.X.In e (some 1,.cell t.2.1.val row col))
    (law : (plan H t.2.1.val (col/64)).Rules H.X) :
    UnitCell H t.2.1.val row col e ∧ Row H t.2.1.val (col/64) row e ∧
      Slice H t.2.1.val (col/64) col e := by
  obtain ⟨_,_,rec,_,hr,noisy,given⟩ := H.issuer ev
  cases iss.symm.trans given
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
  case inr =>
    obtain ⟨_,P,ok⟩ := C.idle ht hw idle
    obtain ⟨_,_,_,get,shape⟩ := Combine.at_point P (ok.seen iss) hr (by rintro rfl; exact noisy rfl)
    exact (noisy (idle_quiet _ (List.mem_of_getElem? get) shape)).elim
  obtain ⟨B,own⟩ := live_block H live
  obtain ⟨_,P,ok⟩ := C.active ht hw B own
  obtain ⟨n,x,pt,get,shape⟩ := Combine.at_point P (ok.seen iss) hr (by rintro rfl; exact noisy rfl)
  obtain ⟨j,hj,v,hv,where_⟩ := only_site (extent B H.contract).1 get
    (fun silent => noisy (silent shape))
  rcases where_ with rfl|rfl
  · have ha := pt.shape (loaded hj hv) hr
    obtain ⟨rfl,d,hd,w,rfl⟩ := Corr.Fix.read_origin U hr iss ev ha
    obtain ⟨_,_,rfl,_⟩ := read_cell_shape ha
    have eq : row=t.2.2.val%128 ∧ col=stripe t.2.2.val (32*v)+d := by
      simpa only [List.mem_singleton,Prod.mk.injEq,Loc.cell.injEq,true_and]
        using Corr.Fix.Guard.raw_cell ev hit
    obtain ⟨rfl,rfl⟩ := eq
    have lane : Link.Lane t.2.1.val ((stripe t.2.2.val (32*v)+d)/64) t :=
      ⟨ht,rfl,by unfold stripe stage;omega⟩
    have edge : H.X.IssueEdge z e :=
      ⟨by rw [obj,acc?,ev] <;> rfl,by rw [issueOf,ev]⟩
    exact ⟨.read ev,⟨t,i,z,_,_,lane,rfl,iss,ev,by rw [hr] <;> rfl,.inl ⟨rfl,w,rfl⟩⟩,
      loaded_slice F (by have := lane.group;omega) law ok lane hj hv iss edge pt⟩
  have ha := pt.shape (written hj hv) hr
  obtain ⟨rfl,single⟩ := stored hr iss ha
  obtain ⟨d,hd,rfl⟩ := placed U hr iss ev ha
  have eq : row=t.2.2.val%128 ∧ col=stripe t.2.2.val (32+16*v)+d := by
    simpa only [List.mem_singleton,Prod.mk.injEq,Loc.cell.injEq,true_and]
      using Corr.Fix.Guard.raw_cell ev hit
  obtain ⟨rfl,rfl⟩ := eq
  have lane : Link.Lane t.2.1.val ((stripe t.2.2.val (32+16*v)+d)/64) t :=
    ⟨ht,rfl,by unfold stripe stage;omega⟩
  have edge : H.X.IssueEdge z e :=
    ⟨by rw [obj,acc?,ev] <;> rfl,by rw [issueOf,ev]⟩
  exact ⟨.write ev,⟨t,i,z,_,_,lane,rfl,iss,ev,single,.inr ⟨rfl,_,rfl⟩⟩,
    stored_slice F D G R C N U (by have := lane.group;omega) law own ok lane hj hv
      (by unfold stripe stage;omega) iss edge pt⟩

end Lachesis.FA4SplitContext.Soft.Order
#print axioms Lachesis.FA4SplitContext.Soft.Order.transfer
