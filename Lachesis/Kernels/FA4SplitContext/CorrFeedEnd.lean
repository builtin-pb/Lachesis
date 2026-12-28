import Kernels.FA4SplitContext.CorrFeedLocations
import Kernels.FA4SplitContext.CorrFeedGetter
import Kernels.FA4SplitContext.SoftMarks

/-! # Exact occurrence numbers on a complete lane or a partial execution -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Feed
open Front Flow Prepare Tile Block
open Soft.Feed (Clear Contact)
open Soft.Link (Numbers count_update update_mark)
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  (H : History c S p f a) (B : Block c) (t : S.Thread) {i j u : Nat}

theorem output (hu : u<2) :
    Located (lowerAt H B t) (turns c B.b B.s+2) (outIndex H B t u)
      (B.stageOut p.ℓ t u (finals H B t u) (Block.packed H B t u)) := by
  refine .append ?_ (.clear (List.forall_mem_append.mpr ⟨publish_clear,distribution_clear⟩))
  rw [stats]
  have first : Located (lowerAt H B t) (turns c B.b B.s+2) (outIndex H B t u)
      [release (4035+606*u) (shared t.2.1.val (if u=0 then 216 else 112) 8)] := by
    interval_cases u
    · exact .skip (high (by decide)) (.clear (by simp))
    refine .emit (u:=0) (j:=turns c B.b B.s+1) (by decide) (by omega) ?_ (.clear (by simp))
    rw [lowerAt,if_neg (by omega),if_neg (by omega),lastAt,if_pos rfl]
  refine Located.append first ?_
  exact .skip .named (.skip .load (.skip .load (.skip (high (by omega))
    (.skip (.far (by omega)) (.skip .fence (.skip .fence (.clear (by simp))))))))

theorem ending :
    Located (lowerAt H B t) (turns c B.b B.s+2) (outIndex H B t 0)
      (B.ending p f t (finals H B t) (Block.packed H B t)) := by
  refine .append (output H B t (u:=0) (by decide)) ?_
  rw [show outIndex H B t 0 +
    (B.stageOut p.ℓ t 0 (finals H B t 0) (Block.packed H B t 0)).length = outIndex H B t 1 from rfl]
  refine .append (output H B t (u:=1) (by decide)) (.append ?_ (.clear handoff_clear))
  refine .emit (u:=1) (j:=turns c B.b B.s+1) (by decide) (by omega) ?_
    (.clear (List.forall_mem_append.mpr ⟨log_clear,log_clear⟩))
  rw [lowerAt,if_neg (by omega),if_neg (by omega),lastAt,if_neg (by decide)]

theorem all :
    Located (lowerAt H B t) (turns c B.b B.s+2) 0 (itinerary H B t) := by
  rw [itinerary,separate,earlyActions,← List.append_assoc]
  refine .append (.append ?_ ?_) ?_
  · rw [cue,← List.append_assoc,← List.append_assoc]
    refine .append (.append (start (fun u => by rw [lowerAt,if_pos rfl]) (by omega))
      (.clear choices_clear)) (.skip .load (.clear sizes_clear))
  · rw [Nat.zero_add,List.length_append,← show cursor H B 0 t =
        (startup c f t (t.2.2.val/32)).length+(cue c p t B.b).length by rw [cursor]]
    have h := loop H B t (le_refl _)
    rw [Nat.sub_self,Nat.mul_zero] at h
    exact h
  rw [Nat.zero_add,List.append_assoc]
  exact ending H B t

theorem numbers (hu : u<2) :
    Numbers (itinerary H B t) 0 (shared t.2.1.val (112+8*u) 8)
      (lowerAt H B t u) (turns c B.b B.s+2) where
  sorted := fun _ _ lt hj => lower_sorted H B t hu lt hj
  placed := by
    intro j hj
    obtain ⟨pc,get⟩ := lower_get H B t hj hu
    refine ⟨_,get,?_⟩
    rintro _ _ ⟨v,rfl⟩ _
    exact count_update (v:=v) rfl
  only := by
    intro j x m r get shape use
    obtain ⟨v,raw⟩ := update_mark use
    obtain ⟨u',_,k,hk,pos,eq,_⟩ := all H B t get shape
      (.signal _ _ _ _ _ (by omega) raw)
    obtain rfl : u'=u := by omega
    exact ⟨_,hk,by simpa only [Nat.zero_add] using pos⟩

theorem standby_numbers (c : FA4SplitContext.Call) (p f : Launched) (hu : u<2) :
    Numbers (standby c p f t) 0 (shared t.2.1.val (112+8*u) 8) (fun _ => firstAt c f t u) 1 where
  sorted := by intros; omega
  placed := by
    intro i _
    have get : (standby c p f t)[firstAt c f t u]? =
        some (release (3325+u) (shared t.2.1.val (112+8*u) 8)) := by
      rw [firstAt,Nat.add_assoc,standby,← List.getElem?_drop,List.drop_left]
      interval_cases u <;> rfl
    refine ⟨_,get,?_⟩
    rintro _ _ ⟨v,rfl⟩ _
    exact count_update (v:=v) rfl
  only := by
    intro j x m r get shape use
    obtain ⟨v,raw⟩ := update_mark use
    obtain ⟨u',_,k,hk,pos,eq,_⟩ := idle get shape
      (.signal _ _ _ _ _ (by omega) raw)
    obtain rfl : u'=u := by omega
    exact ⟨_,hk,by simpa only [Nat.zero_add] using pos⟩

end Lachesis.FA4SplitContext.Corr.Fix.Feed
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Feed.numbers
