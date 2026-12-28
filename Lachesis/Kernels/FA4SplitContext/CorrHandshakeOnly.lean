import Kernels.FA4SplitContext.CorrHandshakeLoop

/-! # Inverting the slot and return word of any issued record -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  (H : History c S p f a) (B : Block c) (t : S.Thread) {j u : Nat}


theorem marks_output (hu : u<2) :
    Marks H B t (outIndex H B t u) (B.stageOut p.ℓ t u (finals H B t u) (packed H B t u)) := by
  rw [stageOut,stats]
  refine .append ?_ (.quiet (List.forall_mem_append.mpr ⟨quiet_publish,quiet_distribution⟩))
  have first : Marks H B t (outIndex H B t u)
      [release (4035+606*u) (shared t.2.1.val (if u=0 then 216 else 112) 8)] := by
    interval_cases u
    · refine .send (u:=1) (j:=turns c B.b B.s) (by omega) ?_ (.quiet (by simp))
      rw [ackAt,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    · exact .quiet (by simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true]; exact .releaseOther (by decide) (by decide))
  refine Marks.append first ?_
  refine .sync (u:=u) (j:=turns c B.b B.s+1) hu (by omega) ?_
    (.skip .load (.skip .load (.send (u:=u) (j:=turns c B.b B.s+1) (by omega) ?_
      (.skip .wait (.skip .fence (.skip .fence (.quiet (by simp))))))))
  · rw [List.length_cons,List.length_nil,slotAt,if_neg (by omega),if_neg (by omega)]
  rw [ackAt,if_pos rfl]
  rfl

theorem marks_ending :
    Marks H B t (outIndex H B t 0) (B.ending p f t (finals H B t) (packed H B t)) := by
  refine .append (marks_output H B t (u:=0) (by decide)) ?_
  rw [show outIndex H B t 0 +
    (B.stageOut p.ℓ t 0 (finals H B t 0) (packed H B t 0)).length = outIndex H B t 1 from rfl]
  exact .append (marks_output H B t (u:=1) (by decide))
    (.quiet (List.forall_mem_append.mpr ⟨quiet_logs,quiet_handoff⟩))

theorem marks_itinerary (warp : t.2.2.val/128=2) :
    Marks H B t 0 (itinerary H B t) := by
  rw [itinerary,separate,earlyActions,← List.append_assoc]
  refine .append (.append (marks_begin H B t warp) ?_) ?_
  · rw [Nat.zero_add,List.length_append,← show cursor H B 0 t =
        (startup c f t (t.2.2.val/32)).length+(cue c p t B.b).length by rw [cursor]]
    have h := marks_series H B t (le_refl _)
    rw [Nat.sub_self,Nat.mul_zero] at h
    exact h
  rw [Nat.zero_add,List.append_assoc]
  exact marks_ending H B t

theorem handshake_only (warp : t.2.2.val/128=2)
    {d m : Nat} {r : Dispatch.Record} {x : Entry Location} {mode : Bool}
    (hu : u<2) (hx : (itinerary H B t)[d]? = some x)
    (shape : x.shape m r) (hit : Handshake t r u mode) :
    ∃ j < turns c B.b B.s+2, d = if mode then slotAt H B t j u else ackAt H B t j u := by
  simpa only [Nat.zero_add] using marks_itinerary H B t warp hu hx shape hit

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.handshake_only
