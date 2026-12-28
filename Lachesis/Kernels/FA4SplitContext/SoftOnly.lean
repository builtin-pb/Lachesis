import Kernels.FA4SplitContext.SoftStrip
import Kernels.FA4SplitContext.SoftMarkers
import Kernels.FA4SplitContext.SoftMarks

/-! # Exact correspondence between dynamic and script marker indices -/

namespace Lachesis.FA4SplitContext.Soft.Link
open Front Flow Prepare Tile
open Dispatch (Location Record)
open Corr.Fix (Block)

variable {c : FA4SplitContext.Call} {S : Launches} {p f : Launched}
  {t : S.Thread} {B : Block c} {D : Transcript} {x : Entry Location}
  {i j m : Nat} {r : Record} {b : Bool}

theorem closing_only {n : Nat} (h : (closing t n)[i]? = some x)
    (shape : x.shape m r) (hit : Marker r b) : i=0 ∧ b=false := by
  have hi : i < 3 := (List.getElem?_eq_some_iff.mp h).1
  interval_cases i <;> cases Option.some.inj h
  · exact ⟨rfl,opened shape hit⟩
  · exact (Unused.other (by decide : 416 ≠ 64) shape hit).elim
  exact (Unused.endStep shape hit).elim

theorem standby_only (h : (standby c p f t)[i]? = some x)
    (shape : x.shape m r) (hit : Marker r b) : i=(initialScan c p f t).length ∧ b=false := by
  rcases lt_or_ge i (initialScan c p f t).length with lt|ge
  · rw [standby,List.getElem?_append_left lt] at h
    exact (initial_unused x (List.mem_of_getElem? h) shape hit).elim
  rw [standby,List.getElem?_append_right ge] at h
  obtain ⟨eq,hb⟩ := closing_only h shape hit
  exact ⟨by omega,hb⟩

theorem pickup_only {k : Nat} (h : (pickup t c.batch 0 k)[i]? = some x)
    (shape : x.shape m r) (hit : Marker r b) : i=3 ∧ b=false := by
  rcases lt_or_ge i 3 with lt|ge
  · interval_cases i <;> cases Option.some.inj h
    · exact (Unused.far (by decide : 2368≠208) (by decide : 2368≠216) shape hit).elim
    · exact (Unused.twin shape hit).elim
    exact (Unused.arrive shape hit).elim
  have q : (closing t ((0+k)%2))[i-3]? = some x := by
    change ((pickup t c.batch 0 k).drop 3)[i-3]? = some x
    rw [List.getElem?_drop,Nat.add_sub_of_le ge]
    exact h
  obtain ⟨eq,hb⟩ := closing_only q shape hit
  exact ⟨by omega,hb⟩

theorem marker_only (hw : t.2.2.val < 256) (pos : 0 < size B)
    (h : (trace p f t B D)[i]? = some x) (shape : x.shape m r) (hit : Marker r b) :
    (b=true ∧ ∃ j < size B+1, i=gateAt p f t B j) ∨
    (b=false ∧ ∃ j < size B+2, i=wakeAt p f t B j) := by
  rcases trace_part pos h with q|⟨j,hj,d,eq,q⟩|⟨d,eq,q⟩|⟨d,eq,q⟩
  · exact (prior_unused x q shape hit).elim
  · rcases turn_only hw q shape hit with ⟨hb,rfl⟩|⟨hb,rfl,rfl⟩|⟨hb,rfl⟩
    · exact .inl ⟨hb,j,by omega,by rw [gateAt,if_neg hj.ne]; exact eq⟩
    · exact .inr ⟨hb,0,by omega,eq⟩
    exact .inr ⟨hb,j+1,by omega,by rw [wakeAt,if_neg hj.ne]; exact eq⟩
  · have lt : d < 3 := (List.getElem?_eq_some_iff.mp q).1
    interval_cases d <;> cases Option.some.inj q
    · exact (Unused.store shape hit).elim
    · exact (Unused.store shape hit).elim
    exact .inl ⟨entered shape hit,size B,by omega,by rw [gateAt,if_pos rfl]; exact eq⟩
  obtain ⟨rfl,hb⟩ := pickup_only q shape hit
  exact .inr ⟨hb,size B+1,by omega,by rw [wakeAt,if_pos rfl]; omega⟩

theorem gates (ht : t.1.val=1) (hw : t.2.2.val < 256) (pos : 0 < size B) :
    Numbers (trace p f t B D) 2 [row t.2.1.val (stage t.2.2.val) (sub t)]
      (gateAt p f t B) (size B+1) where
  sorted {i j} a b := gate_sorted a b
  placed {i} h := ⟨_,gate_get pos h,fun _ _ s a => counted ht s a⟩
  only {j x m r} h shape use := by
    obtain ⟨v,raw⟩ := bar_mark use
    rcases marker_only hw pos h shape (.named _ v raw) with q|q
    · exact q.2
    cases q.1

theorem wakes (hw : t.2.2.val < 256) (pos : 0 < size B) :
    Numbers (trace p f t B D) 1 (bell t.2.1.val (stage t.2.2.val))
      (wakeAt p f t B) (size B+2) where
  sorted {i j} a b := wake_sorted a b
  placed {i} h := by
    refine ⟨_,wake_get pos h,?_⟩
    rintro _ _ ⟨v,w,rfl⟩ _
    exact count_wake (op:=listen i w) rfl
  only {j x m r} h shape use := by
    obtain ⟨op,_,raw⟩ := marked use
    rcases marker_only hw pos h shape (.wake _ (stage t.2.2.val) op (by unfold stage; omega) raw) with q|q
    · cases q.1
    exact q.2

end Lachesis.FA4SplitContext.Soft.Link

#print axioms Lachesis.FA4SplitContext.Soft.Link.gates
#print axioms Lachesis.FA4SplitContext.Soft.Link.wakes
