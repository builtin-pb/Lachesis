import Kernels.FA4Backward.Main.LoadReadSelected
import Kernels.FA4Backward.Main.ComputeValueLabel

/-! # Product publication depends only on the identity of the selected lane -/

namespace Lachesis.Backward.Main.Issuer.Selected
open Front Setup Chunks Main.Bundle Load Pulse
open private Selected.completion from Kernels.FA4Backward.Main.LoadReadSelected
open private dq_steps from Kernels.FA4Backward.Main.ComputeValueSites

set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread} {i : Nat}
theorem score_end (h : Selected D t) (hi : i < work D t) :
    Completion D t (scoreAt i 7) 64 i := by
  cases i with
  | zero =>
    refine Selected.completion h (j:=0) (r:=16) ?_ (by omega) ?_ ?_
    · change (mmaBook D t).baseAt 0 + (4 + (a887 D t).length) = _
      simp [a887,Chunks.score,eight,picked,gate,h.elect]
    · rw [start_site]; simp only [scoreAt,site,↓reduceIte]; omega
    change (warm D t ++ _)[16]? = _
    simp only [warm,a887,Chunks.score,eight,report,picked,gate,h.elect,↓reduceIte]
    rfl
  | succ i =>
    refine Selected.completion h (j:=i+1) (r:=13) ?_ (by omega) ?_ ?_
    · change (mmaBook D t).baseAt (i+1) + (4 + (a1117 D t).length) = _
      simp [a1117,Chunks.score,eight,picked,gate,h.elect]
    · rw [page_site h.elect (by omega)]
      simp only [scoreAt,site,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
      omega
    simp only [mmaBook,Book.sandwich,ite_eq_left (show i < work D t-1 by omega),
      turn,a1114,a1117,Chunks.score,eight,report,picked,gate,h.elect,↓reduceIte]
    rfl

theorem gv_end (h : Selected D t) (hi : i < work D t) :
    Completion D t (gvAt i 7) 80 i := by
  cases i with
  | zero =>
    refine Selected.completion h (j:=0) (r:=35) ?_ (by omega) ?_ ?_
    · change (mmaBook D t).baseAt 0 + Pulse.send D t 80 0 0 = _
      simp [Pulse.send,Feed.usingTile,a887,a960,Chunks.score,eight,report,picked,gate,h.elect]
    · rw [start_site]; simp only [gvAt,site,↓reduceIte]; omega
    change (warm D t ++ _)[35]? = _
    simp only [warm,a887,a960,Chunks.score,eight,report,picked,gate,h.elect,↓reduceIte]
    rfl
  | succ i =>
    refine Selected.completion h (j:=i+1) (r:=45) ?_ (by omega) ?_ ?_
    · change (mmaBook D t).baseAt (i+1) + Pulse.send D t 80 (i+1) 0 = _
      simp [Pulse.send,a1114,a1117,aK,a1210,Chunks.score,Chunks.kv,eight,report,picked,gate,h.elect]
    · rw [page_site h.elect (by omega)]
      simp only [gvAt,site,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
      omega
    simp only [mmaBook,Book.sandwich,ite_eq_left (show i < work D t-1 by omega),
      turn,a1114,a1117,aK,a1208,a1210,Chunks.score,Chunks.kv,eight,report,picked,gate,h.elect,↓reduceIte]
    rfl

theorem query_end (h : Selected D t) (hi : i < work D t) :
    Completion D t (dqAt D t i 1 7) 144 i := by
  by_cases cont : i+1 < work D t
  · refine Selected.completion h (j:=i+1) (r:=82) ?_ (by omega) ?_ ?_
    · change (mmaBook D t).baseAt (i+1) + Pulse.send D t 144 i 0 = _
      simp [Pulse.send,cont,a1114,a1208,a1117,a1210,aK,a1280,Chunks.score,Chunks.kv,eight,
        dq_steps h.elect,report,picked,gate,h.elect,List.length_flatMap]
    · rw [page_site h.elect hi]
      unfold dqAt more site
      split <;> omega
    simp only [mmaBook,Book.sandwich,ite_eq_left (show i < work D t-1 by omega),
      turn,a1114,a1208,a1117,a1210,aK,a1280,Chunks.score,Chunks.kv,eight,
      dq_steps h.elect,report,picked,gate,h.elect,↓reduceIte]
    rfl
  refine Selected.completion h (j:=i+1) (r:=58) ?_ (by omega) ?_ ?_
  · change (mmaBook D t).baseAt (i+1) + Pulse.send D t 144 i 0 = _
    simp [Pulse.send,cont,a1446,aK,a1507,Chunks.kv,eight,
      dq_steps h.elect,report,picked,gate,h.elect,List.length_flatMap]
  · rw [page_site h.elect hi]
    unfold dqAt more site
    split <;> omega
  rw [show i+1 = work D t by omega,drain_at_work h.active.tiles.1]
  simp only [a1446,aK,a1507,Chunks.kv,eight,dq_steps h.elect,report,picked,gate,h.elect,↓reduceIte]
  rfl


theorem earlier {k : Nat} {p : Product t} {slot : Option Nat}
    (h : Selected D t) (a : Tensor.Kind D t k p slot) :
    site D t k < sendAt D t 144 (work D t-1) 0 := by
  have pos := h.active.tiles.1
  refine lt_of_le_of_lt ?_ (h.query_end (i:=work D t - 1) (by omega)).1
  cases a with
  | @key s i hs hi | @query s _ i hs _ hi =>
    by_cases endpt : s = work D t-1 <;> simp [site,dqAt,dkAt,more,endpt] <;> omega
  | score | gv | value =>
    simp only [site,dqAt,dvAt,scoreAt,gvAt,more,↓reduceIte] <;> split <;> omega

end Lachesis.Backward.Main.Issuer.Selected
#print axioms Lachesis.Backward.Main.Issuer.Selected.earlier
