import Kernels.FA4Backward.Main.ComputeSpill
import Kernels.FA4Backward.Main.ComputePeer

/-! # Completion of the dS stores and handoff to the peer

The warp fence follows the tensor stores. The eight warps join
after the ordinary stores and the proxy fence. Only then may the
single sending thread issue the copy. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {i n m k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}
set_option maxRecDepth 24576
set_option maxHeartbeats 2400000


open Final (Piece)

def a2735 (t : S.Thread) : List Act :=
  [.barrier t 2712 3 256 true] ++ releaseRow t 56

def r2735 (D : Setup S) (t : S.Thread) (i : Nat) : Regs :=
  (2477,ind (lane t ≠ 0)) :: r2740 D t i

def a2697 (t : S.Thread) : List Act :=
  [.tcWait t 2674 true,fixed tcBefore,.warpBarrier t 2676,fixed tcAfter,fixed tcBefore]

variable {s w : State}

theorem s2697 (h : Active D t) :
    Piece t 2674 2679 (r2697 D t i s w) (r2697 D t i s w) 2 (a2697 t) := by
  intro n m log f done cont
  refine h.tcWait rfl rfl ?_
  intro u
  refine plain h rfl rfl ?_
  refine h.warpBarrier rfl rfl ?_
  intro v
  refine plain h rfl rfl ?_
  refine plain h rfl rfl ?_
  exact cont [sync t m 2674 0 false u [[.asyncWait (.tc true)]],tcBefore,
    sync t (m+1) 2676 0 true v [],tcAfter,tcBefore] rfl trivial

theorem s2700 (h : Active D t) :
    Piece t 2679 2685 (r2697 D t i s w) (r2697 D t i s w) 1 (signalPair D t 2679 88) :=
  pair_step (l:=2428) h ⟨rfl,by trivial⟩ rfl rfl rfl rfl rfl rfl rfl
    (by decide) rfl (by decide) rfl


open private store from Kernels.FA4Backward.Main.ComputeSpill in
theorem s2708 (h : Active D t)
    (cont : (script t done).Walk t (round 2) n 2712 m (r2735 D t i) f
      ((stores t 132096 (other t s w)).reverse ++ log)) :
    (script t done).Walk t (round 2) (n+27) 2685 m (r2697 D t i s w)
      (writes t 132096 ++ f) log := by
  have low : AluOp.apply (.and 32) [tid t,31] = lane t := by
    rw [a_low (k:=5) (y:=31) rfl (by decide)]
    rfl
  have val : AluOp.apply (.setp .ne 32 false) [lane t,0] = ind (lane t ≠ 0) := by
    rw [a_ne,Nat.mod_eq_of_lt (by unfold lane; omega : lane t < 2^32)]
    rfl
  refine Go.alu h.text rfl rfl rfl rfl rfl low ?_
  iterate 4 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (corner_eq h) ?_
  iterate 3 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl
    (swizzled (o:=132096) (j:=3) h (by decide) rfl (by decide)) ?_
  iterate 3 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl
    (swizzled (o:=132096) (j:=2) h (by decide) rfl (by decide)) ?_
  iterate 3 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl
    (swizzled (o:=132096) (j:=1) h (by decide) rfl (by decide)) ?_
  iterate 3 refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl
    (swizzled (o:=132096) (j:=0) h (by decide) rfl (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl val ?_
  refine store (p:=other t s w) (j:=0) h (by decide) rfl (by decide) rfl rfl rfl rfl rfl ?_
  refine store (p:=other t s w) (j:=1) h (by decide) rfl (by decide) rfl rfl rfl rfl rfl ?_
  refine store (p:=other t s w) (j:=2) h (by decide) rfl (by decide) rfl rfl rfl rfl rfl ?_
  refine store (p:=other t s w) (j:=3) h (by decide) rfl (by decide) rfl rfl rfl rfl rfl ?_
  exact Go.sel (by trivial) cont

theorem s2735 (h : Active D t) :
    Piece t 2712 2716 (r2735 D t i) (r2740 D t i) 1 (a2735 t) := by
  intro n m log f done cont
  unfold a2735 at cont ⊢
  rw [List.append_assoc]
  refine barrier h (bid:=3) (w:=true) rfl rfl rfl ?_
  intro v
  unfold releaseRow gate at cont ⊢
  by_cases lead : lane t = 0
  · rw [ite_eq_left lead] at cont ⊢
    refine Go.past h.text rfl rfl (w:=ind (lane t ≠ 0)) rfl (by simp [ind,lead]) ?_
    refine Go.alu h.text rfl rfl rfl rfl rfl (w:=1) rfl ?_
    refine h.arrive rfl rfl (addr:=base t+56) (Load.tileDisp h (p:=56) (by decide)) rfl rfl
      (h.shared_mbar (p:=56) (by decide) rfl) (by decide) ?_
    intro u x
    exact Go.sel (by trivial) (cont [joined t m 2712 v,
      signalRecord (sharedBytes (block t) 56 8) .cta .release 0 u] rfl trivial)
  rw [ite_eq_right lead] at cont ⊢
  refine Go.taken h.text rfl rfl (w:=ind (lane t ≠ 0)) rfl (by simp [ind,lead]) ?_
  exact Go.sel (b':=r2740 D t i) (by trivial)
    ((cont [joined t m 2712 v] rfl trivial).mono (by omega))

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.s2708
#print axioms Lachesis.Backward.Main.Compute.s2735
