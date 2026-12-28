import Kernels.FA4Backward.Main.FinalBursts
import Kernels.FA4Backward.Main.LoadRegs

/-! # The epilogue's first arrival and first wait

All eight compute warps contribute by election to offset 96 in rank
zero. Wait for both the V accumulator and local loader release
before crossing to generic stores for the first strip. -/

namespace Lachesis.Backward.Main.Final
open Front Setup Script Lachesis.Flow

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {S : Launches} {t : S.Thread} {D : Setup S}

def proxy : Record := ⟨[[.fence (.proxy (.sp .shared))]],[]⟩
def after : Record := ⟨[[.fence .tcAfter]],[]⟩

def release (D : Setup S) (t : S.Thread) :=
  picked D t 2742 [.signal (sharedBytes (block t - block t%2) 96 8) .cluster .relaxed 0]

def ready (t : S.Thread) (p : Nat) :=
  [Act.poll (sharedBytes (block t) p 8) .cluster (Phase.odd .parity 0),fixed after] ++
    gate (p=112) [Act.poll (sharedBytes (block t) 328 8) .cluster (Phase.odd .parity 0),fixed proxy]

theorem s2764 (h : Active D t) : Piece t 2742 2750
    (r2764 D t) (r2764 D t) 1 (release D t) := by
  intro n m log f done cont
  refine Piece.pick h rfl rfl rfl rfl (by decide) (by trivial) ?_ cont
  intro n m log f done cont
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=96) (by decide)) ?_
  refine h.map_zero (p:=96) rfl rfl rfl (by decide) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=1) rfl ?_
  refine h.arrive rfl rfl (addr:=1024+96) rfl rfl rfl
    (h.mbar_zero (p:=96) (by decide) rfl) (by decide) ?_
  intro u z
  exact Go.sel (by trivial)
    (cont [signalRecord (sharedBytes (block t - block t%2) 96 8) .cluster .relaxed 0 u] rfl trivial)

theorem s2772 (h : Active D t) : Piece t 2750 2769
    (r2764 D t) (r2790 D t) 0 (ready t 112) := by
  intro n m log f done cont
  obtain ⟨mask,sel,scale⟩ := select_group t
  have low : AluOp.apply (.and 32) [warp t,3] = warp t%4 := a_low (k:=2) rfl (by decide)
  have disp : some (ofInt 32 (((base t+112 : Nat) : Int)+0)) = some (base t+112) :=
    congrArg some (ofInt_add (by omega) (h.shared_lt (p:=112) (by decide)))
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=tid t) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl mask ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl sel ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl scale ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (group_base h) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (source h .v) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=shifted t) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=common t) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (addresses h).1 ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl low ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (test t) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=112) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine h.poll rfl rfl disp (parity:=0) rfl (h.shared_mbar (p:=112) (by decide) rfl) rfl ?_
  intro u
  refine plain h rfl rfl ?_
  refine h.poll rfl rfl (addr:=base t+328) (Load.localDisp h (p:=328) (by decide)) rfl
    (h.shared_mbar (p:=328) (by decide) rfl) rfl ?_
  intro v
  refine plain h rfl rfl ?_
  exact Go.sel (by trivial) (cont
    [pollRecord (sharedBytes (block t) 112 8) .cluster (Phase.odd .parity 0) u,after,
     pollRecord (sharedBytes (block t) 328 8) .cluster (Phase.odd .parity 0) v,proxy]
    rfl trivial)

end Lachesis.Backward.Main.Final
#print axioms Lachesis.Backward.Main.Final.s2772
