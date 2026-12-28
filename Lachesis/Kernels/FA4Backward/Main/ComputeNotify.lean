import Kernels.FA4Backward.Main.ComputePublish

/-! # Notification of probability and derivative stores

The warp that signals takes its own election after the fences
that follow the warp or CTA barrier. The elected
lane may differ from the thread that returns the statistics buffer.
-/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {i n m k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}
set_option maxRecDepth 24576
set_option maxHeartbeats 2400000

open Final (Piece)
open Chunks
variable {pc l q r : Nat} {b : Regs}

def signalPair (D : Setup S) (t : S.Thread) (pc q : Nat) :=
  picked D t pc [.signal (sharedBytes (block t-block t%2) q 8) .cluster .relaxed 0]

theorem pair_step (h : Active D t) {d a g y x z : Reg}
    (live : Live l b)
    (hp : Nat.blt (pc+5) 3164 = true)
    (hc : backward.line pc = (none,.elect d a (.imm full)))
    (neg : backward.line (pc+1) = (none,.alu (.not 1) g [.reg a]))
    (br : backward.line (pc+2) = (some (g,true),.bra (pc+6)))
    (mv : backward.line (pc+3) = (none,.alu .mov y [.imm 0]))
    (one : backward.line (pc+4) = (none,.alu .mov x [.imm 1]))
    (line : backward.line (pc+5) = (none,.arrive (.strong (.relaxed,.relaxed) .cluster)
      .cluster z (.disp r 32 0) (.reg x) (.imm 0)))
    (ord : r < l ∧ l ≤ d ∧ l ≤ a ∧ l ≤ g ∧ l ≤ x ∧ l ≤ y ∧ l ≤ z)
    (addr : b.lookup r = some (1024+q))
    (room : q+8 ≤ 231424) (al : q%8 = 0) :
    Piece t pc (pc+6) b b 1 (signalPair D t pc q) := by
  intro nn mm ll ff dd cc
  have small := Nat.blt_eq.mp hp
  obtain ⟨hr,hd,ha,hg,hx,hy,hz⟩ := ord
  refine Piece.pick (f:=[.signal (sharedBytes (block t-block t%2) q 8) .cluster .relaxed 0])
    h (Nat.blt_eq.mpr (by omega)) hc neg br (by omega) (elect_keep live hg ha hd) ?_ cc
  intro n m log acts done cont
  rw [show pc+6-(pc+3)=3 by omega]
  refine Go.alu h.text (Nat.blt_eq.mpr (by omega)) mv (ns:=[0]) (w:=0) rfl rfl rfl rfl ?_
  refine Go.alu h.text (Nat.blt_eq.mpr (by omega)) one (ns:=[1]) (w:=1) rfl rfl rfl rfl ?_
  refine h.arrive hp line (addr:=1024+q) ?_ (by simp [opd]) rfl
    (h.mbar_zero room al) (by decide) ?_
  · have baseEq : ((x,1)::(y,0)::b).lookup r = some (1024+q) := by
      simp [List.lookup_cons,addr,beq_eq_false_iff_ne.mpr (show r ≠ x by omega),
        beq_eq_false_iff_ne.mpr (show r ≠ y by omega)]
    rw [opd,baseEq]
    exact congrArg some (ofInt_add (a:=1024+q) (j:=0) (by omega) (by omega))
  intro u v
  refine Go.sel (restore live (args:=[]) True.intro 3 rfl ?_) ?_
  · simp [hx,hy,hz]
  exact cont [signalRecord (sharedBytes (block t-block t%2) q 8) .cluster .relaxed 0 u] rfl trivial

def a2358 (t : S.Thread) : List Act :=
  [.tcWait t 2338 true,fixed tcBefore,.barrier t 2340 3 256 true,fixed tcAfter,fixed tcBefore]

variable {y z : State}

theorem s2358 (h : Active D t) :
    Piece t 2338 2343 (r2358 D t i y z) (r2358 D t i y z) 2 (a2358 t) := by
  intro n m log f done cont
  refine h.tcWait rfl rfl ?_
  intro u
  refine plain h rfl rfl ?_
  refine barrier h (bid:=3) (w:=true) rfl rfl rfl ?_
  intro v
  refine plain h rfl rfl ?_
  refine plain h rfl rfl ?_
  exact cont [sync t m 2338 0 false u [[.asyncWait (.tc true)]],tcBefore,
    joined t (m+1) 2340 v,tcAfter,tcBefore] rfl trivial

theorem s2362 (h : Active D t) :
    Piece t 2343 2349 (r2358 D t i y z) (r2358 D t i y z) 1 (signalPair D t 2343 72) :=
  pair_step (l:=2031) h ⟨rfl,by trivial⟩ rfl rfl rfl rfl rfl rfl rfl
    (by decide) rfl (by decide) rfl

def releaseRow (t : S.Thread) (q : Nat) :=
  gate (lane t = 0) [Act.signal (sharedBytes (block t) q 8) .cta .release 0]

theorem s2370 (h : Active D t) :
    Piece t 2349 2354 (r2358 D t i y z) (r2358 D t i y z) 0 (releaseRow t 40) := by
  intro n m log f done cont
  have low : AluOp.apply (.and 32) [tid t,31] = lane t := by
    rw [a_low (k:=5) (y:=31) rfl (by decide)]
    rfl
  have val : AluOp.apply (.setp .ne 32 false) [lane t,0] = ind (lane t ≠ 0) := by
    rw [a_ne,Nat.mod_eq_of_lt (by unfold lane; omega : lane t < 2^32)]
    rfl
  refine Go.alu h.text rfl rfl rfl rfl rfl low ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl val ?_
  unfold releaseRow gate at cont ⊢
  by_cases lead : lane t = 0
  · rw [ite_eq_left lead] at cont ⊢
    refine Go.past h.text rfl rfl (w:=ind (lane t ≠ 0)) rfl (by simp [ind,lead]) ?_
    refine Go.alu h.text rfl rfl rfl rfl rfl (w:=1) rfl ?_
    refine h.arrive rfl rfl (addr:=base t+40) (Load.tileDisp h (p:=40) (by decide)) rfl rfl
      (h.shared_mbar (p:=40) (by decide) rfl) (by decide) ?_
    intro u v
    exact Go.sel (by trivial)
      (cont [signalRecord (sharedBytes (block t) 40 8) .cta .release 0 u] rfl trivial)

  · rw [ite_eq_right lead] at cont ⊢
    refine Go.taken h.text rfl rfl (w:=ind (lane t ≠ 0)) rfl (by simp [ind,lead]) ?_
    exact Go.sel (b':=r2358 D t i y z) (by trivial) ((cont [] rfl trivial).mono (by omega))

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.s2362
#print axioms Lachesis.Backward.Main.Compute.s2370
