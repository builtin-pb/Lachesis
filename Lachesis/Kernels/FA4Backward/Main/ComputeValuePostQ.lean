import Kernels.FA4Backward.Main.ComputeValuePages

/-! # The two final dQ publication sites

The steady step and drain both commit to +144 before announcing
copy reuse through +336. -/

namespace Lachesis.Backward.Main.Issuer.Elected
open Front Setup Chunks Main.Bundle Load Pulse
open private dq_steps from Kernels.FA4Backward.Main.ComputeValueSites

set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread} {i : Nat}
  {H : History S} {pos : Nat → Nat}

theorem query_end (h : Elected D H t pos) (hi : i < work D t) :
    Completion D t (dqAt D t i 1 7) 144 i := by
  by_cases cont : i+1 < work D t
  · refine h.completion (j:=i+1) (r:=82) ?_ (by omega) ?_ ?_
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
  refine h.completion (j:=i+1) (r:=58) ?_ (by omega) ?_ ?_
  · change (mmaBook D t).baseAt (i+1) + Pulse.send D t 144 i 0 = _
    simp [Pulse.send,cont,a1446,aK,a1507,Chunks.kv,eight,
      dq_steps h.elect,report,picked,gate,h.elect,List.length_flatMap]
  · rw [page_site h.elect hi]
    unfold dqAt more site
    split <;> omega
  rw [show i+1 = work D t by omega,drain_at_work h.active.tiles.1]
  simp only [a1446,aK,a1507,Chunks.kv,eight,dq_steps h.elect,report,picked,gate,h.elect,↓reduceIte]
  rfl

end Lachesis.Backward.Main.Issuer.Elected
#print axioms Lachesis.Backward.Main.Issuer.Elected.query_end
