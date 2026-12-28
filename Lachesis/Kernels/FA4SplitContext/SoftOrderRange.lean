import Kernels.FA4SplitContext.SoftReadSite
import Kernels.FA4SplitContext.CorrUnitShape
import Kernels.FA4SplitContext.SoftRegion

/-! # A softmax lane accesses only the first two 64-column rectangles
This bound already holds at a cut in the issuing instruction. On a
completed trace we can also recover the store's exact word and index. -/
namespace Lachesis.FA4SplitContext.Soft.Order
open Front Flow Prepare Tile Exec
open Corr.Fix (Block)
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {x i row col m j v pc : Nat} {t : S.Thread}
  {w z e : H.E} {b op : Access Location H.E .unit} {y : Ev Location}
  {D : Transcript} {r : Record}

theorem placed (U : H.Units) (hr : (H.runs t)[i]?=some r)
    (ev : H.X.ev z=.own t (t,i) 0 y) (unit : H.X.ev w=.unit z b)
    (shape : (place t D j pc v).shape m r) :
    ∃ d<16, b=⟨[(some 1,.cell t.2.1.val (t.2.2.val%128)
      (stripe t.2.2.val (32+16*v)+d))],.write .weak (writeCell r d)⟩ := by
  obtain ⟨vs,len,shape⟩ := shape
  obtain ⟨post,us,rfl,sizeEq,cells⟩ := write_cell_shape shape
    (by simpa [rowCells] using len)
  obtain rfl : y=.issue .tcSt := by
    obtain ⟨_,k,eq,raw⟩ := H.own ev
    cases eq
    cases k
    · exact (Option.some.inj ((show ownAt H.runs t i 0 0 = some (.issue .tcSt)
        by rw [ownAt,hr] <;> rfl).symm.trans raw)).symm
    simp [ownAt,hr] at raw
  obtain ⟨ix,step,all⟩ := U hr ev
  obtain ⟨d,hd,rfl⟩ := all w b unit
  have lt : d<16 := by simpa [sizeEq,rowCells] using hd
  obtain ⟨word,_,found⟩ := cells d _ (row_location lt)
  have val : writeCell ⟨[.issue .tcSt]::post,[us]⟩ d=word := writeCell_eq (by simp [found])
  refine ⟨d,lt,?_⟩
  rw [val]
  exact (Event.unit.inj (unit.symm.trans (step _ _ found))).2

theorem lane_range (C : Soft.Certified H) (U : H.Units)
    (ht : t.1.val=1) (hw : t.2.2.val<256)
    (iss : H.X.ev z=.own t (t,i) 0 y) (ev : H.X.ev e=.unit z op)
    (hit : H.X.In e (some 1,.cell t.2.1.val row col)) : col < 128 := by
  obtain ⟨_,_,r,_,hr,noisy,given⟩ := H.issuer ev
  cases iss.symm.trans given
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
  · obtain ⟨B,own⟩ := live_block H live
    obtain ⟨_,P,ok⟩ := C.active ht hw B own
    obtain ⟨n,x,pt,get,shape⟩ := Combine.at_point P (ok.seen iss) hr (by rintro rfl; exact noisy rfl)
    obtain ⟨j,hj,v,hv,where_⟩ := only_site (extent B H.contract).1 get
      (fun silent => noisy (silent shape))
    rcases where_ with rfl|rfl
    · obtain ⟨_,d,hd,w,rfl⟩ := Corr.Fix.read_origin U hr iss ev (pt.shape (loaded hj hv) hr)
      rw [In,fp_unit ev,List.map_singleton,List.mem_singleton] at hit
      change (some 1,Loc.cell t.2.1.val row col) = (some 1,Loc.cell t.2.1.val
        (t.2.2.val%128) (stripe t.2.2.val (32*v)+d)) at hit
      simp only [Prod.mk.injEq,Loc.cell.injEq,stripe,stage] at hit
      omega
    obtain ⟨d,hd,rfl⟩ := placed U hr iss ev (pt.shape (written hj hv) hr)
    rw [In,fp_unit ev,List.map_singleton,List.mem_singleton] at hit
    change (some 1,Loc.cell t.2.1.val row col) = (some 1,Loc.cell t.2.1.val
      (t.2.2.val%128) (stripe t.2.2.val (32+16*v)+d)) at hit
    simp only [Prod.mk.injEq,Loc.cell.injEq,stripe,stage] at hit
    omega
  obtain ⟨_,P,ok⟩ := C.idle ht hw idle
  obtain ⟨_,_,_,get,shape⟩ := Combine.at_point P (ok.seen iss) hr (by rintro rfl; exact noisy rfl)
  exact (noisy (idle_quiet _ (List.mem_of_getElem? get) shape)).elim

theorem store_origin (U : H.Units) (tx : t.2.1.val=x)
    (P : Along 0 (trace p f t B (actual H t B)) (H.runs t))
    (ev : H.X.ev z=.own t (t,i) 0 (.issue .tcSt)) (unit : H.X.ev w=.unit z b) :
    ∃ j<size B, ∃ k<32,
      i=P.pos (atBlock p f t B j+storeIndex (k/16)) ∧
      b=⟨[(some 1,.cell x (t.2.2.val%128) (64*(t.2.2.val/128)+(32+k)))],
        .write .weak ((actual H t B).cell j k)⟩ := by
  obtain ⟨_,_,rec,_,hr,noisy,iss⟩ := H.issuer unit
  cases ev.symm.trans iss
  obtain ⟨n,y,get,rfl⟩ := P.cover hr (by rintro rfl; exact noisy rfl)
  obtain ⟨_,hr',shape,_⟩ := P.visit get
  cases Option.some.inj (hr'.symm.trans hr)
  obtain ⟨j,hj,v,hv,where_⟩ := only_site (extent B H.contract).1 get
    (fun silent => noisy (silent shape))
  rcases where_ with rfl|rfl
  · rw [loaded hj hv] at get
    cases Option.some.inj get
    cases (Corr.Fix.read_origin U hr ev unit shape).1
  rw [written hj hv] at get
  cases Option.some.inj get
  have recAt := P.record trace_active (written hj hv) hr
  obtain ⟨d,hd,rfl⟩ := placed U hr ev unit shape
  have col : stripe t.2.2.val (32+16*v)+d = 64*(t.2.2.val/128)+(32+(16*v+d)) := by
    unfold stripe stage; omega
  refine ⟨j,hj,16*v+d,by omega,by rw [show (16*v+d)/16=v by omega],?_⟩
  simp only [actual,show (16*v+d)/16=v by omega,show (16*v+d)%16=d by omega,recAt,tx,col]

end Lachesis.FA4SplitContext.Soft.Order
#print axioms Lachesis.FA4SplitContext.Soft.Order.lane_range
