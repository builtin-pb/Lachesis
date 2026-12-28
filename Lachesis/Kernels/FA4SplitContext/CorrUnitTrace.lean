import Kernels.FA4SplitContext.CorrUnitShape
import Kernels.FA4SplitContext.CorrUnitEnd
import Kernels.FA4SplitContext.CorrCertified
import Kernels.FA4SplitContext.SoftRegion

/-! # All units of a correction lane even at an incomplete meeting
The inverse identifies the half, column, phase, issue type and, for
a store, the full packed multiply's actual result. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile Exec
open Dispatch (Location Record)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t : S.Thread} {st : State}
  {i j n : Nat} {r : Record}
  {e z : H.E} {x : Ev Location} {b : Access Location H.E .unit}

namespace Block

inductive UnitAt (P : Combine.Path H t (itinerary H B t) st n)
    (i : Nat) : Ev Location → Access Location H.E .unit → Prop where
  | load {j u d : Nat} (hj : j<turns c B.b B.s) (hu : u<2) (hd : d<128)
      (run : (factors H B t (turns c B.b B.s-(j+1)) u).mask u ≠ 0)
      (pos : Combine.Point P i (sliceAt H B t j u (d/16))) (v : Val) :
      UnitAt P i (.issue .tcLd) ⟨[cell t u d],.read .weak (.feed .tmem) v⟩
  | store {j u d : Nat} (hj : j<turns c B.b B.s) (hu : u<2) (hd : d<128)
      (run : (factors H B t (turns c B.b B.s-(j+1)) u).mask u ≠ 0)
      (pos : Combine.Point P i (sliceAt H B t j u (d/16)+1)) :
      UnitAt P i (.issue .tcSt) ⟨[cell t u d],.write .weak (written H B t j u d)⟩
  | final {u d : Nat} (hu : u<2) (hd : d<128)
      (pos : Combine.Point P i (finalAt H B t u (d/8))) (v : Val) :
      UnitAt P i (.issue .tcLd) ⟨[cell t u d],.read .weak (.feed .tmem) v⟩

variable {P : Combine.Path H t (itinerary H B t) st n}

theorem locate (U : H.Units) (warp : t.2.2.val/128=2)
    (ok : Combine.Checked P (itinerary H B t).length)
    (ev : H.X.ev z=.own t (t,i) 0 x)
    (unit : H.X.ev e=.unit z b)
    (hr : (H.runs t)[i]?=some r) (busy : r.unit ≠ []) :
    UnitAt P i x b := by
  obtain ⟨d,y,pt,get,shape⟩ := Combine.at_point P (ok.seen ev) hr
    (by rintro rfl; exact busy rfl)
  cases unit_only H B t warp get shape busy with
  | @load j u g hj hu hg run =>
    have sh := pt.shape (slice_get H B t hj hu hg run).1 hr
    obtain ⟨rfl,k,hk,v,rfl⟩ := read_origin U hr ev unit sh
    rw [show column u g+k=128+128*u+(16*g+k) by unfold column; omega]
    exact .load hj hu (d:=16*g+k) (by omega) run (by rw [show (16*g+k)/16=g by omega]; exact pt) v
  | @store j u g hj hu hg run =>
    have sh := pt.shape (slice_get H B t hj hu hg run).2 hr
    obtain ⟨rfl,k,hk,rfl⟩ := write_origin U hr ev unit sh
    have recAt := pt.record (fun _ h => trace_active warp h) get hr shape
    rw [show column u g+k=128+128*u+(16*g+k) by unfold column; omega]
    have data : writeCell r k = written H B t j u (16*g+k) := by
      rw [written,show (16*g+k)/16=g by omega,show (16*g+k)%16=k by omega,recAt]
    rw [data]
    exact .store hj hu (d:=16*g+k) (by omega) run (by rw [show (16*g+k)/16=g by omega]; exact pt)
  | @final u g hu hg =>
    have sh := pt.shape (final_get H B t hu hg) hr
    obtain ⟨rfl,k,hk,v,rfl⟩ := read_origin U hr ev unit sh
    rw [show cellStart u g+k=128+128*u+(8*g+k) by unfold cellStart; omega]
    exact .final hu (d:=8*g+k) (by omega) (by rw [show (8*g+k)/8=g by omega]; exact pt) v

end Block

theorem Certified.locate (C : Certified H) (U : H.Units)
    (ht : t.1.val=1) (hw : t.2.2.val/128=2)
    (ev : H.X.ev z=.own t (t,i) 0 x)
    (unit : H.X.ev e=.unit z b) :
    ∃ B : Block c, c.owner B.b (256*B.m) B.h B.s=t.2.1.val ∧
      ∃ st, ∃ P : Combine.Path H t (Block.itinerary H B t) st B.fuel,
      Combine.Checked P (Block.itinerary H B t).length ∧ Block.UnitAt P i x b := by
  obtain ⟨w,k,r,y,hr,noisy,issue⟩ := H.issuer unit
  cases issue.symm.trans ev
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
  · obtain ⟨B,own⟩ := Soft.live_block H live
    obtain ⟨_,P,ok⟩ := C.active ht hw B own
    exact ⟨B,own,_,P,ok,Block.locate U hw ok ev unit hr noisy⟩
  obtain ⟨_,P,ok⟩ := C.idle ht hw idle
  obtain ⟨_,_,_,get,shape⟩ := Combine.at_point P (ok.seen ev) hr (by rintro rfl; exact noisy rfl)
  exact (noisy (Unissued.idle hw _ (List.mem_of_getElem? get) shape)).elim

end Lachesis.FA4SplitContext.Corr.Fix
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Certified.locate
