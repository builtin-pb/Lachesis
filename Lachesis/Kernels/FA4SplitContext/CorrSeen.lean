import Kernels.FA4SplitContext.CorrVisible
import Kernels.FA4SplitContext.CorrActive
import Kernels.FA4SplitContext.CorrBarrierPlan
import Kernels.FA4SplitContext.CorrSlot

/-! # Barrier-one phases in correction prefixes

An arrival is already an event even when its associated wait has not
retired. The full mark distinguishes this case from a rejected meeting. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Transpose
open Front Flow Prepare Exec
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {x i j k m n : Nat}
  {B : Block c} {A : Nat → Nat → Factors} {F : Nat → Final} {z : Nat → Packed}
  {es : List (Entry Location)} {st s : State} {u : Told}
  {e e' : H.E} {v v' : Val} {event : Ev Location}

theorem scan {P : Combine.Path H t es st n} (ok : Combine.Checked P es.length)
    (ev : H.X.ev e = .own t (t,i) k event)
    (hr : (H.runs t)[i]? = some (mark (S.prog.env t) s u)) :
    ∃ (j : Nat) (y : Entry Location), es[j]? = some y ∧ Combine.Point P i j ∧
      (∃ d, y.shape d (mark (S.prog.env t) s u)) ∧ ¬NoMarker y := by
  obtain ⟨j,y,pos,hj,shape⟩ := Combine.at_point P (ok.seen ev) hr (by simp [mark,syncEvs])
  exact ⟨j,y,hj,pos,⟨_,shape⟩,fun other => other shape _ _ rfl⟩

theorem identify (ht : t.1.val=1) (warp : t.2.2.val/128=2) (same : t.2.1.val=x)
    (small : m<2) (hr : (H.runs t)[i]? = some (mark (S.prog.env t) s u))
    (shape : ∃ d, (marker t m).shape d (mark (S.prog.env t) s u)) : At H x t m i := by
  obtain ⟨_,s',v,pc,_,h|⟨bad,_⟩⟩ := shape
  · exact ⟨ht,warp,same,small,s',v,pc,hr.trans (congrArg some h)⟩
  simp [mark,syncEvs,StepOut.fail] at bad

theorem At.active (h : At H x t m i) (R : Certified H)
    (ev : H.X.ev e = .own t (t,i) 2 (inc x v)) :
    ∃ B : Block c, FitsRun H t (B.itinerary H t) B.fuel := by
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with yes|no
  · obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket yes
    obtain ⟨hm,hh,hs,own⟩ := H.contract.ticket_owner hb lo hi
    let B : Block c := ⟨b,_,_,_,hb,hm,hh,hs,(H.contract.count_bounds b).2,H.contract.splits_bounds.2⟩
    exact ⟨B,R.active h.launch h.group B own⟩
  obtain ⟨_,P,ok⟩ := R.idle h.launch h.group no
  obtain ⟨_,_,_,hr⟩ := h.record
  obtain ⟨_,_,hx,_,_,bad⟩ := scan ok ev hr
  exact (bad (standby_free h.group (List.mem_of_getElem? hx)).other).elim

theorem At.position (h : At H x t m i) {P : Combine.Path H t (B.trace p f t A F z) st n}
    (ok : Combine.Checked P (B.trace p f t A F z).length)
    (ev : H.X.ev e = .own t (t,i) 2 (inc x v)) :
    ∃ j, (B.ending p f t F z)[j]? = some (marker t m) ∧
      Combine.Point P i ((B.earlyActions p f t A).length+j) := by
  obtain ⟨_,_,_,hr⟩ := h.record
  obtain ⟨_,_,hx,pos,shape,bad⟩ := scan ok ev hr
  obtain ⟨n,hn,rfl,k,rfl,atK⟩ := Block.marker_position h.group hx bad
  obtain rfl : m=n := h.slot (identify h.launch h.group h.cta hn hr shape)
  exact ⟨k,atK,pos⟩

theorem At.once (h : At H x t m i) (other : At H x t m j) (R : Certified H)
    (ev : H.X.ev e = .own t (t,i) 2 (inc x v))
    (ev' : H.X.ev e' = .own t (t,j) 2 (inc x v')) : i=j := by
  obtain ⟨B,active⟩ := h.active R ev
  unfold Block.itinerary at active
  obtain ⟨_,P,ok⟩ := active
  obtain ⟨k,hk,p₁⟩ := h.position ok ev
  obtain ⟨l,hl,p₂⟩ := other.position ok ev'
  have order := B.ending_order (p:=p) (f:=f) t (Block.finals H B t) (Block.packed H B t)
  have lt := pc_lt order hk hl
  have gt := pc_lt order hl hk
  rw [show k=l by omega] at p₁
  exact p₁.same_index p₂

theorem prior (R : Certified H) (h : At H x t (m+1) i)
    (ev : H.X.ev e = .own t (t,i) 2 (inc x v)) : ∃ j < i, At H x t m j := by
  obtain ⟨B,active⟩ := h.active R ev
  unfold Block.itinerary at active
  obtain ⟨_,P,ok⟩ := active
  obtain ⟨k,hk,pos⟩ := h.position ok ev
  have hm := h.half
  have early : marker t m ∈ B.ending p f t (Block.finals H B t) (Block.packed H B t) :=
    Block.marker_mem (by omega)
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp early
  have lt : j<k := (pc_lt (B.ending_order t _ _) hj hk).mpr (by
    change done m+3 < done (m+1)+3
    unfold done
    omega)
  let off := (B.earlyActions p f t (Block.factors H B t)).length
  have first : (B.itinerary H t)[off+j]? = some (marker t m) := by
    rw [Block.itinerary,Block.separate,List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,hj]
  obtain ⟨bound,r,hr,shape,reply⟩ := pos.prior (Nat.add_lt_add_left lt off) first
  exact ⟨_,bound,h.launch,h.group,h.cta,by omega,
    (show Did H t _ (marker t m) from ⟨_,r,hr,shape,reply⟩).barrier⟩

end Lachesis.FA4SplitContext.Corr.Fix.Transpose

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Transpose.prior
