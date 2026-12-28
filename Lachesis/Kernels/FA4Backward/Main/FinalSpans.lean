import Kernels.FA4Backward.Main.FinalGaps

/-! # Joins of the dV and dK strip transfers

Group the control steps between consecutive TMEM issues. The action list
keeps every barrier, election, arrival and local read wait. -/

namespace Lachesis.Backward.Main.Final
open Front Setup Script Lachesis.Flow

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {S : Launches} {t : S.Thread} {D : Setup S}

def opening (D : Setup S) (t : S.Thread) :=
  release D t ++ ready t 112

def v0 (D : Setup S) (t : S.Thread) :=
  syncActs t 2784 ++ issue D t 2786 .v 0 ++ syncActs t 2799

def v1 (D : Setup S) (t : S.Thread) :=
  syncActs t 2811 ++ issue D t 2813 .v 1 ++ (finishStrip t 2819 ++ ready t 120)

def k0 (D : Setup S) (t : S.Thread) :=
  syncActs t 2839 ++ issue D t 2841 .k 0 ++ syncActs t 2851

def k1 (D : Setup S) (t : S.Thread) :=
  syncActs t 2863 ++ issue D t 2865 .k 1 ++ (finishStrip t 2873 ++ [fixed before] ++ [arrive t])

theorem beginSpill (h : Active D t) : Piece t 2742 2769
    (r2764 D t) (r2790 D t) 1 (opening D t) := by
  have a : Piece _ _ _ _ _ _ _ := s2764 h
  intro n m log f done cont
  exact a.control (s2772 h) (by decide) (by decide) cont

theorem v0_step (h : Active D t) : Piece t 2782 2800
    (r2803 D t) (r2821 D t) (1+extra t+1) (v0 D t) := by
  have a : Piece _ _ _ _ _ _ _ := s2803 h
  have b : Piece _ _ _ _ _ _ _ := a.control (s2806 h) (by decide) (by decide)
  intro n m log f done cont
  exact b.control (s2814 h) (by decide) (by decide) cont

theorem v1_step (h : Active D t) : Piece t 2810 2828
    (r2821 D t) (r2851 D t) (1+extra t+2) (v1 D t) := by
  have a : Piece _ _ _ _ _ _ _ := s2832 h
  have b : Piece _ _ _ _ _ _ _ := a.control (s2834 h) (by decide) (by decide)
  intro n m log f done cont
  exact b.control (s2841 h) (by decide) (by decide) cont

theorem k0_step (h : Active D t) : Piece t 2838 2852
    (r2851 D t) (r2875 D t) (1+extra t+1) (k0 D t) := by
  have a : Piece _ _ _ _ _ _ _ := s2861 h
  have b : Piece _ _ _ _ _ _ _ := a.control (s2863 h) (by decide) (by decide)
  intro n m log f done cont
  exact b.control (s2871 h) (by decide) (by decide) cont

theorem k1_step (h : Active D t) (hw : 4 ≤ warp t) : Piece t 2862 2878
    (r2875 D t) [(2683,1)] (1+extra t+3) (k1 D t) := by
  have a : Piece _ _ _ _ _ _ _ := s2886 h
  have b : Piece _ _ _ _ _ _ _ := a.control (s2888 h) (by decide) (by decide)
  intro n m log f done cont
  exact b.control (s2895 h hw) (by decide) (by decide) cont

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.k1_step
