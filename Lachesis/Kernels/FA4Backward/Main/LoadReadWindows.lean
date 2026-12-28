import Kernels.FA4Backward.Main.ComputeValuePages
import Kernels.FA4Backward.Main.LoadReadTicket
import Kernels.FA4Backward.Main.LoadReadUsePoll

/-! # Operand fences and the corresponding return commits

A return now follows its own last read. A later full poll by
the loader accounts separately for the earlier fill. -/

namespace Lachesis.Backward.Main.Issuer
open Front Setup Load Chunks Main.Bundle

set_option maxHeartbeats 375000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread} {i j k : Nat} {z : Feed}

theorem front_windows (el : lane t = leader D t) :
    (warm D t)[2]? = some after ∧
    (warm D t)[18]? = some (.commitBoth t 8) ∧
    (warm D t)[21]? = some after ∧
    (warm D t)[37]? = some after ∧
    (warm D t)[51]? = some (.commitBoth t 24) := by
  simp only [warm,a887,a960,a1026,score,kv,eight,report,picked,gate,el,↓reduceIte]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem next_windows (el : lane t = leader D t) (i : Nat) :
    (turn D t i)[2]? = some after ∧
    (turn D t i)[18]? = some after ∧
    (turn D t i)[34]? = some after ∧
    (turn D t i)[15]? = some (.commitBoth t 8) ∧
    (turn D t i)[32]? = some (.commitBoth t 312) ∧
    (turn D t i)[48]? = some after ∧
    (turn D t i)[97]? = some (.commitBoth t 24) := by
  have last : (turn D t i)[97]? = some (.commitBoth t 24) := by
    have len := (turn_sites el i).1
    have base : (a1114 D t i ++ a1208 D t i).length = 85 := by
      have tail : (a1398 D t i).length = 13 := by
        simp only [a1398,a1404,kv,eight,report,picked,gate,el,↓reduceIte]
        rfl
      rw [turn,List.length_append,tail] at len
      omega
    rw [turn,List.getElem?_append_right (by omega),base]
    simp only [a1398,a1404,kv,eight,report,picked,gate,el,↓reduceIte]
    rfl
  have front : (a1114 D t i).length = 33 := by
    simp only [a1114,a1117,aK,score,kv,eight,report,picked,gate,el,↓reduceIte]
    rfl
  have left {k : Nat} {a : Act} (hit : (a1114 D t i)[k]? = some a) :
      (turn D t i)[k]? = some a :=
    Feed.prior_get (Feed.prior_get hit)
  have right {k : Nat} {a : Act} (hit : (a1208 D t i)[k]? = some a) :
      (turn D t i)[33+k]? = some a := by
    rw [← front]
    exact Feed.prior_get (Feed.follow_get hit)
  refine ⟨left ?_,left ?_,right (k:=1) ?_,left ?_,left ?_,
    right (k:=15) ?_,last⟩
  all_goals simp only [a1114,a1208,a1117,a1210,aK,score,kv,eight,report,picked,gate,el,↓reduceIte] <;> rfl

theorem last_windows (el : lane t = leader D t) (i : Nat) :
    (a1446 D t i)[4]? = some after ∧
    (a1446 D t i)[24]? = some after := by
  simp only [a1446,aK,kv,eight,report,picked,gate,el,↓reduceIte]
  exact ⟨rfl,rfl⟩

end Lachesis.Backward.Main.Issuer
#print axioms Lachesis.Backward.Main.Issuer.next_windows
