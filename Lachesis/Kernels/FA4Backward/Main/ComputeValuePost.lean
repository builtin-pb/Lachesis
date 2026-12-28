import Kernels.FA4Backward.Main.ComputeValuePages

/-! # Last score, dP, dK and dV multiply before each publication -/

namespace Lachesis.Backward.Main.Issuer.Elected
open Front Setup Chunks Main.Bundle Load Pulse

set_option maxHeartbeats 1600000
set_option Elab.async false
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread} {i : Nat}
  {H : History S} {pos : Nat → Nat}

theorem score_end (h : Elected D H t pos) (hi : i < work D t) :
    Completion D t (scoreAt i 7) 64 i := by
  cases i with
  | zero =>
    refine h.completion (j:=0) (r:=16) ?_ (by omega) ?_ ?_
    · change (mmaBook D t).baseAt 0 + (4 + (a887 D t).length) = _
      simp [a887,Chunks.score,eight,picked,gate,h.elect]
    · rw [start_site]; simp only [scoreAt,site,↓reduceIte]; omega
    change (warm D t ++ _)[16]? = _
    simp only [warm,a887,Chunks.score,eight,report,picked,gate,h.elect,↓reduceIte]
    rfl
  | succ i =>
    refine h.completion (j:=i+1) (r:=13) ?_ (by omega) ?_ ?_
    · change (mmaBook D t).baseAt (i+1) + (4 + (a1117 D t).length) = _
      simp [a1117,Chunks.score,eight,picked,gate,h.elect]
    · rw [page_site h.elect (by omega)]
      simp only [scoreAt,site,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
      omega
    simp only [mmaBook,Book.sandwich,ite_eq_left (show i < work D t-1 by omega),
      turn,a1114,a1117,Chunks.score,eight,report,picked,gate,h.elect,↓reduceIte]
    rfl

theorem gv_end (h : Elected D H t pos) (hi : i < work D t) :
    Completion D t (gvAt i 7) 80 i := by
  cases i with
  | zero =>
    refine h.completion (j:=0) (r:=35) ?_ (by omega) ?_ ?_
    · change (mmaBook D t).baseAt 0 + Pulse.send D t 80 0 0 = _
      simp [Pulse.send,Feed.usingTile,a887,a960,Chunks.score,eight,report,picked,gate,h.elect]
    · rw [start_site]; simp only [gvAt,site,↓reduceIte]; omega
    change (warm D t ++ _)[35]? = _
    simp only [warm,a887,a960,Chunks.score,eight,report,picked,gate,h.elect,↓reduceIte]
    rfl
  | succ i =>
    refine h.completion (j:=i+1) (r:=45) ?_ (by omega) ?_ ?_
    · change (mmaBook D t).baseAt (i+1) + Pulse.send D t 80 (i+1) 0 = _
      simp [Pulse.send,a1114,a1117,aK,a1210,Chunks.score,Chunks.kv,eight,report,picked,gate,h.elect]
    · rw [page_site h.elect (by omega)]
      simp only [gvAt,site,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
      omega
    simp only [mmaBook,Book.sandwich,ite_eq_left (show i < work D t-1 by omega),
      turn,a1114,a1117,aK,a1208,a1210,Chunks.score,Chunks.kv,eight,report,picked,gate,h.elect,↓reduceIte]
    rfl

theorem key_end (h : Elected D H t pos) :
    Completion D t (dkAt D t (work D t-1) 7) 120 0 := by
  have pos := h.active.tiles.1
  refine h.completion (j:=work D t) (r:=20) ?_ le_rfl ?_ ?_
  · change (mmaBook D t).baseAt (work D t) + Pulse.send D t 120 0 0 = _
    simp [Pulse.send,aK,Chunks.kv,eight,report,picked,gate,h.elect]
  · have siteLast := page_site h.elect (show work D t - 1 < work D t by omega)
    rw [Nat.sub_add_cancel pos] at siteLast
    rw [siteLast]
    simp only [dkAt,more,site,↓reduceIte]
    omega
  rw [drain_at_work pos]
  simp only [a1446,aK,Chunks.kv,eight,report,picked,gate,h.elect,↓reduceIte]
  rfl

theorem value_end (h : Elected D H t pos) :
    Completion D t (dvAt (work D t-1) 7) 112 0 := by
  have pos := h.active.tiles.1
  refine h.completion (j:=work D t) (r:=1) rfl le_rfl ?_ ?_
  · have siteLast := page_site h.elect (show work D t - 1 < work D t by omega)
    rw [Nat.sub_add_cancel pos] at siteLast
    rw [siteLast]
    unfold dvAt site
    split <;> omega
  rw [drain_at_work pos]
  simp only [a1446,report,picked,gate,h.elect,↓reduceIte]
  rfl

end Lachesis.Backward.Main.Issuer.Elected
#print axioms Lachesis.Backward.Main.Issuer.Elected.score_end
#print axioms Lachesis.Backward.Main.Issuer.Elected.gv_end
#print axioms Lachesis.Backward.Main.Issuer.Elected.key_end
#print axioms Lachesis.Backward.Main.Issuer.Elected.value_end
