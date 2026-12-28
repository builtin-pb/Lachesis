import Kernels.FA4Backward.Main.FinalPrepare
import Kernels.FA4Backward.Main.FinalIssue

/-! # Ordering between the four reductions

Each pair of counted synchronizations protects reuse of one shared
array by the same 128 lanes. Even after the second strip of V, the
V and K staging regions are disjoint and the text has no extra wait.
The last CTA arrival uses barrier 5 with count 416. -/

namespace Lachesis.Backward.Main.Final
open Front Setup Script Lachesis.Flow

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {S : Launches} {t : S.Thread} {D : Setup S}

def syncActs (t : S.Thread) (pc : Nat) :=
  [fixed proxy, Act.barrier t pc (bid t) 128 true]

def finishStrip (t : S.Thread) (pc : Nat) :=
  [Act.barrier t pc (bid t) 128 true,Act.warpBarrier t (pc+1)]

def joined (t : S.Thread) (m pc : Nat) (u : Told) :=
  sync t m pc (bid t).val false u (counted t (bid t) 128 true u) (ArgOk (bid t).val u.ins)

def arrive (t : S.Thread) := Act.barrier t 2876 ⟨5,by decide⟩ 416 false

def leaveGroup (t : S.Thread) (m : Nat) (u : Told) :=
  sync t m 2876 5 false u (counted t ⟨5,by decide⟩ 416 false u) (ArgOk 5 u.ins)

theorem s2803 (h : Active D t) : Piece t 2782 2785 (r2803 D t) (r2806 D t)
    1 (syncActs t 2784) := by
  intro n m log f done cont
  have add : AluOp.apply (.add 32) [group t,1] = (bid t).val := by
    rw [a_add]
    simp only [bid,group]
    omega
  refine plain h rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl add ?_
  refine barrier h rfl rfl rfl ?_
  intro u
  exact cont [proxy,joined t m 2784 u] rfl trivial

theorem s2814 (h : Active D t) : Piece t 2793 2800 (r2806 D t) (r2821 D t)
    1 (syncActs t 2799) := by
  intro n m log f done cont
  refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (addresses h).2.1 ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (test t) ?_
  refine plain h rfl rfl ?_
  refine barrier h rfl rfl rfl ?_
  intro u
  exact Go.sel (by trivial) (cont [proxy,joined t m 2799 u] rfl trivial)

theorem s2832 (h : Active D t) : Piece t 2810 2812 (r2821 D t) (r2821 D t)
    1 (syncActs t 2811) := by
  intro n m log f done cont
  refine plain h rfl rfl ?_
  refine barrier h rfl rfl rfl ?_
  intro u
  exact cont [proxy,joined t m 2811 u] rfl trivial

theorem s2841 (h : Active D t) : Piece t 2819 2828 (r2821 D t) (r2851 D t)
    2 (finishStrip t 2819 ++ ready t 120) := by
  intro n m log f done cont
  have disp : some (ofInt 32 (((base t+120 : Nat) : Int)+0)) = some (base t+120) :=
    congrArg some (ofInt_add (by omega) (h.shared_lt (p:=120) (by decide)))
  refine barrier h rfl rfl rfl ?_
  intro u
  refine h.warpBarrier rfl rfl ?_
  intro y
  refine Go.alu h.text rfl rfl rfl rfl rfl (source h .k) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (addresses h).2.2.1 ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (test t) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=120) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine h.poll rfl rfl disp (parity:=0) rfl (h.shared_mbar (p:=120) (by decide) rfl) rfl ?_
  intro v
  refine plain h rfl rfl ?_
  exact Go.sel (by trivial) (cont [joined t m 2819 u,sync t (m+1) (2819+1) 0 true y [],
    pollRecord (sharedBytes (block t) 120 8) .cluster (Phase.odd .parity 0) v,after]
    rfl trivial)

theorem s2861 (h : Active D t) : Piece t 2838 2840 (r2851 D t) (r2851 D t)
    1 (syncActs t 2839) := by
  intro n m log f done cont
  refine plain h rfl rfl ?_
  refine barrier h rfl rfl rfl ?_
  intro u
  exact cont [proxy,joined t m 2839 u] rfl trivial

theorem s2871 (h : Active D t) : Piece t 2848 2852 (r2851 D t) (r2875 D t)
    1 (syncActs t 2851) := by
  intro n m log f done cont
  refine Go.alu h.text rfl rfl rfl rfl rfl (next t) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (test t) ?_
  refine plain h rfl rfl ?_
  refine barrier h rfl rfl rfl ?_
  intro u
  exact Go.sel (by trivial) (cont [proxy,joined t m 2851 u] rfl trivial)

theorem s2886 (h : Active D t) : Piece t 2862 2864 (r2875 D t) (r2875 D t)
    1 (syncActs t 2863) := by
  intro n m log f done cont
  refine plain h rfl rfl ?_
  refine barrier h rfl rfl rfl ?_
  intro u
  exact cont [proxy,joined t m 2863 u] rfl trivial

theorem s2895 (h : Active D t) (hw : 4 ≤ warp t) :
    Piece t 2873 2878 (r2875 D t) [(2683,1)] 3 (finishStrip t 2873 ++ [fixed before] ++ [arrive t]) := by
  intro n m log f done cont
  have upper := h.warps
  have leave : AluOp.apply (.setp .gt 32 false) [warp t,3] = 1 := by
    rw [a_gtu]
    exact ind_one (by omega)
  refine barrier h rfl rfl rfl ?_
  intro u
  refine h.warpBarrier rfl rfl ?_
  intro y
  refine plain h rfl rfl ?_
  refine barrier h rfl rfl rfl ?_
  intro v
  refine Go.alu h.text rfl rfl rfl rfl rfl leave ?_
  exact Go.sel (by trivial) (cont [joined t m 2873 u,
    sync t (m+1) (2873+1) 0 true y [],before,leaveGroup t (m+2) v] rfl trivial)

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.s2895
