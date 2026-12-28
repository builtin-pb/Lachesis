import Kernels.FA4Backward.Main.ComputeValueMark

/-! # All dynamic positions of the MMA issues

The tests are over actions with a specified D register. The
alternating entries in the split product come from the repeated
elections, which never issue work. -/

namespace Lachesis.Backward.Main.Issuer
open Front Setup Script Chunks Main.Bundle

set_option maxHeartbeats 1600000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {d k : Nat}

theorem scan_warm (he : lane t = leader D t) :
    (warm D t).map (mark t d) =
      List.replicate 7 false ++ List.replicate 8 (decide (d=0)) ++
      List.replicate 11 false ++ List.replicate 8 (decide (d=256)) ++
      List.replicate 8 false ++ List.replicate 8 (decide (d=128)) ++
      List.replicate 2 false := by
  simp only [warm,a887,a960,a1026,List.map_append,List.map_cons,List.map_nil,
    mark_wait,mark_after,mark_commit he,mark_broadcast,mark_score he,mark_kv he]
  rfl

theorem scan_turn (he : lane t = leader D t) (s : Nat) :
    (turn D t s).map (mark t d) =
      List.replicate 4 false ++ List.replicate 8 (decide (d=0)) ++
      List.replicate 11 false ++ List.replicate 8 (decide (d=384)) ++
      List.replicate 5 false ++ List.replicate 8 (decide (d=256)) ++
      List.replicate 5 false ++ (List.replicate 16 [false,decide (d=64)]).flatten ++
      List.replicate 7 false ++ List.replicate 8 (decide (d=128)) ++
      List.replicate 2 false := by
  simp only [turn,a1114,a1208,a1398,a1117,a1210,a1404,a1280,aK,List.map_append,
    List.map_cons,List.map_nil,mark_wait,mark_after,mark_commit he,mark_broadcast,
    mark_score he,mark_kv he,mark_dq he]
  rfl

theorem scan_drain (he : lane t = leader D t) (s : Nat) :
    (a1446 D t s).map (mark t d) =
      List.replicate 9 false ++ List.replicate 8 (decide (d=384)) ++
      List.replicate 8 false ++ (List.replicate 16 [false,decide (d=64)]).flatten ++
      List.replicate 6 false := by
  simp only [a1446,a1507,aK,List.map_append,List.map_cons,List.map_nil,
    mark_wait,mark_after,mark_commit he,mark_broadcast,mark_kv he,mark_dq he]
  rfl

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.scan_turn
#print axioms Lachesis.Backward.Main.Issuer.scan_warm
#print axioms Lachesis.Backward.Main.Issuer.scan_drain
