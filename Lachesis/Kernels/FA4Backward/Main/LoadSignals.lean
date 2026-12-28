import Kernels.FA4Backward.Main.LoadRegs
import Kernels.FA4Backward.Main.Counted

/-! # Empty waits and transaction counts in warp 13

On both ranks the role arms its own tensor and statistics barriers.
All the polls are local,
including the ones that specify cluster scope. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Script Lachesis.Flow

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {n m i k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}

def wait (t : S.Thread) (p : Nat) (sc : Scope) (bit : Nat) :=
  Act.poll (sharedBytes (block t) p 8) sc (Phase.odd .parity bit)

def expect (D : Setup S) (t : S.Thread) (pc p bytes : Nat) :=
  picked D t pc [.signal (sharedBytes (block t) p 8) .cta .release bytes]

private theorem arm (h : Active D t) {pc d a r p tx : Nat} {b : Regs}
    (hp : pc+2 ≤ 3164)
    (load : backward.line pc = (none,.alu .mov r [.imm tx]))
    (send : backward.line (pc+1) = (none,.arrive (.strong (.relaxed,.release) .cta)
      (.sp .shared) d (.disp a 32 0) (.imm 1) (.reg r)))
    (ha : ((r,tx)::b).lookup a = some (base t+p))
    (room : p+8 ≤ 231424) (al : p%8 = 0) (ht : tx < 2^32)
    (hb : ∀ v, Keeps ((d,v)::(r,tx)::b) b) :
    Span t pc (pc+2) 2 2 b b 0 [.signal (sharedBytes (block t) p 8) .cta .release tx] := by
  intro n m log f done cont
  rw [show n+(pc+2-pc) = n+2 by omega]
  refine h.arm hp load send (addr:=base t+p) ?_ (h.shared_mbar room al) ht ?_
  · simp only [opd,ha]
    exact localDisp h (by omega)
  intro u z
  exact Go.sel (hb _) (cont _)

theorem s357 (h : Active D t) : Span t 241 248 2 2
    (r357 D t) (r357 D t) 1
    (wait t 8 .cluster (1) :: expect D t 243 0 49152) := by
  intro n m log f done cont
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=1) rfl ?_
  refine h.poll rfl rfl (localDisp h (p:=8) (by decide)) (parity:=1) rfl
    (h.shared_mbar (p:=8) (by decide) rfl) rfl ?_
  intro u
  refine Span.run (n:=n) (Span.pick (j:=248) h rfl rfl rfl rfl (by decide) (by trivial) ?_) ?_
  · exact arm (p:=0) h (by decide) rfl rfl rfl (by decide) rfl (by decide) (fun _ => by trivial)
  intro l
  exact Go.sel (by trivial) (cont l)

theorem s460 (h : Active D t) : Span t 343 351 2 2
    (r413 D t) (r468 D t) 1
    (wait t 40 .cta (1) :: expect D t 345 32 512) := by
  intro n m log f done cont
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=1) rfl ?_
  refine h.poll rfl rfl (localDisp h (p:=40) (by decide)) (parity:=1) rfl
    (h.shared_mbar (p:=40) (by decide) rfl) rfl ?_
  intro u
  refine Span.run (n:=n+1) (Span.pick (j:=350) h rfl rfl rfl rfl (by decide) (by trivial) ?_) ?_
  · exact arm (p:=32) h (by decide) rfl rfl rfl (by decide) rfl (by decide) (fun _ => by trivial)
  intro l
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=214016) (by decide)) ?_
  exact Go.sel (by trivial) (cont l)

theorem s480 (h : Active D t) : Span t 363 371 2 2
    (r468 D t) (r468 D t) 1
    (wait t 24 .cluster (1) :: expect D t 366 16 65536) := by
  intro n m log f done cont
  refine Go.alu h.text rfl rfl rfl rfl rfl (rank_test t) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=1) rfl ?_
  refine h.poll rfl rfl (localDisp h (p:=24) (by decide)) (parity:=1) rfl
    (h.shared_mbar (p:=24) (by decide) rfl) rfl ?_
  intro u
  refine Span.run (n:=n) (Span.pick (j:=371) h rfl rfl rfl rfl (by decide) (by trivial) ?_) ?_
  · exact arm (p:=16) h (by decide) rfl rfl rfl (by decide) rfl (by decide) (fun _ => by trivial)
  intro l
  exact Go.sel (by trivial) (cont l)

theorem s605 (h : Active D t) : Span t 487 495 2 2
    (r468 D t) (r613 D t) 1
    (wait t 56 .cta (1) :: expect D t 489 48 512) := by
  intro n m log f done cont
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=1) rfl ?_
  refine h.poll rfl rfl (localDisp h (p:=56) (by decide)) (parity:=1) rfl
    (h.shared_mbar (p:=56) (by decide) rfl) rfl ?_
  intro u
  refine Span.run (n:=n+1) (Span.pick (j:=494) h rfl rfl rfl rfl (by decide) (by trivial) ?_) ?_
  · exact arm (p:=48) h (by decide) rfl rfl rfl (by decide) rfl (by decide) (fun _ => by trivial)
  intro l
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=214528) (by decide)) ?_
  exact Go.sel (by trivial) (cont l)

theorem s625 (h : Active D t) : Span t 507 513 2 2
    (r613 D t) (r613 D t) 1
    (expect D t 508 320 32768) := by
  intro n m log f done cont
  refine Go.alu h.text rfl rfl rfl rfl rfl (rank_test t) ?_
  refine Span.run (n:=n) (Span.pick (j:=513) h rfl rfl rfl rfl (by decide) (by trivial) ?_) ?_
  · exact arm (p:=320) h (by decide) rfl rfl rfl (by decide) rfl (by decide) (fun _ => by trivial)
  intro l
  exact Go.sel (by trivial) (cont l)

theorem s688 (h : Active D t) (i : Nat) : Span t 569 577 2 2
    (frame D t i i (i+1)) (frame D t i i (i+1)) 1
    (wait t 312 .cluster ((i+1)%2) :: wait t 304 .cluster ((i+1)%2) :: expect D t 572 304 16384) := by
  intro n m log f done cont
  refine Go.alu h.text rfl rfl rfl rfl rfl (rank_test t) ?_
  refine h.poll rfl rfl (localDisp h (p:=312) (by decide)) (parity:=(i+1)%2) rfl
    (h.shared_mbar (p:=312) (by decide) rfl) rfl ?_
  intro u
  refine h.poll rfl rfl (localDisp h (p:=304) (by decide)) (parity:=(i+1)%2) rfl
    (h.shared_mbar (p:=304) (by decide) rfl) rfl ?_
  intro v
  refine Span.run (n:=n) (Span.pick (j:=577) h rfl rfl rfl rfl (by decide) (by trivial) ?_) ?_
  · exact arm (p:=304) h (by decide) rfl rfl rfl (by decide) rfl (by decide) (fun _ => by trivial)
  intro l
  exact Go.sel (by trivial) (cont l)

theorem s709 (h : Active D t) (i : Nat) : Span t 590 599 2 2
    (frame D t i i (i+1)) (frame D t i i (i+2)) 1
    (wait t 8 .cluster (i%2) :: wait t 0 .cluster (i%2) :: expect D t 594 0 16384) := by
  intro n m log f done cont
  refine Go.alu h.text rfl rfl rfl rfl rfl (rank_test t) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (nextOdd (i+1)) ?_
  refine h.poll rfl rfl (localDisp h (p:=8) (by decide)) (parity:=i%2) rfl
    (h.shared_mbar (p:=8) (by decide) rfl) rfl ?_
  intro u
  refine h.poll rfl rfl (localDisp h (p:=0) (by decide)) (parity:=i%2) rfl
    (h.shared_mbar (p:=0) (by decide) rfl) rfl ?_
  intro v
  refine Go.sel (b':=frame D t i i (i+2)) (by trivial) ?_
  refine Span.run (n:=n) (Span.pick (j:=599) h rfl rfl rfl rfl (by decide) (by trivial) ?_) ?_
  · exact arm (p:=0) h (by decide) rfl rfl rfl (by decide) rfl (by decide) (fun _ => by trivial)
  intro l
  exact Go.sel (by trivial) (cont l)

theorem s744 (h : Active D t) (i : Nat) : Span t 625 632 2 2
    (frame D t i (i+1) (i+2)) (frame D t i (i+1) (i+2)) 1
    (wait t 40 .cta (i%2) :: fixed ⟨[[.fence (.proxy (.sp .shared))]],[]⟩ :: expect D t 627 32 512) := by
  intro n m log f done cont
  refine h.poll rfl rfl (localDisp h (p:=40) (by decide)) (parity:=i%2) rfl
    (h.shared_mbar (p:=40) (by decide) rfl) rfl ?_
  intro u
  refine plain h rfl rfl ?_
  refine Span.run (n:=n) (Span.pick (j:=632) h rfl rfl rfl rfl (by decide) (by trivial) ?_) ?_
  · exact arm (p:=32) h (by decide) rfl rfl rfl (by decide) rfl (by decide) (fun _ => by trivial)
  intro l
  exact Go.sel (by trivial) (cont l)

theorem s760 (h : Active D t) (i : Nat) : Span t 642 650 2 2
    (frame D t i (i+1) (i+2)) (frame D t i (i+1) (i+2)) 1
    (wait t 24 .cluster (i%2) :: wait t 16 .cluster (i%2) :: expect D t 645 16 32768) := by
  intro n m log f done cont
  refine Go.alu h.text rfl rfl rfl rfl rfl (rank_test t) ?_
  refine h.poll rfl rfl (localDisp h (p:=24) (by decide)) (parity:=i%2) rfl
    (h.shared_mbar (p:=24) (by decide) rfl) rfl ?_
  intro u
  refine h.poll rfl rfl (localDisp h (p:=16) (by decide)) (parity:=i%2) rfl
    (h.shared_mbar (p:=16) (by decide) rfl) rfl ?_
  intro v
  refine Span.run (n:=n) (Span.pick (j:=650) h rfl rfl rfl rfl (by decide) (by trivial) ?_) ?_
  · exact arm (p:=16) h (by decide) rfl rfl rfl (by decide) rfl (by decide) (fun _ => by trivial)
  intro l
  exact Go.sel (by trivial) (cont l)

theorem s805 (h : Active D t) (i : Nat) : Span t 687 694 2 2
    (frame D t i (i+1) (i+2)) (frame D t i (i+1) (i+2)) 1
    (wait t 56 .cta (i%2) :: fixed ⟨[[.fence (.proxy (.sp .shared))]],[]⟩ :: expect D t 689 48 512) := by
  intro n m log f done cont
  refine h.poll rfl rfl (localDisp h (p:=56) (by decide)) (parity:=i%2) rfl
    (h.shared_mbar (p:=56) (by decide) rfl) rfl ?_
  intro u
  refine plain h rfl rfl ?_
  refine Span.run (n:=n) (Span.pick (j:=694) h rfl rfl rfl rfl (by decide) (by trivial) ?_) ?_
  · exact arm (p:=48) h (by decide) rfl rfl rfl (by decide) rfl (by decide) (fun _ => by trivial)
  intro l
  exact Go.sel (by trivial) (cont l)

theorem s828 (h : Active D t) (i : Nat) : Span t 711 719 2 2
    (r828 D t i) (r828 D t i) 1
    (wait t 312 .cluster ((i+1)%2) :: wait t 304 .cluster ((i+1)%2) :: expect D t 714 304 16384) := by
  intro n m log f done cont
  refine Go.alu h.text rfl rfl rfl rfl rfl (rank_test t) ?_
  refine h.poll rfl rfl (localDisp h (p:=312) (by decide)) (parity:=(i+1)%2) rfl
    (h.shared_mbar (p:=312) (by decide) rfl) rfl ?_
  intro u
  refine h.poll rfl rfl (localDisp h (p:=304) (by decide)) (parity:=(i+1)%2) rfl
    (h.shared_mbar (p:=304) (by decide) rfl) rfl ?_
  intro v
  refine Span.run (n:=n) (Span.pick (j:=719) h rfl rfl rfl rfl (by decide) (by trivial) ?_) ?_
  · exact arm (p:=304) h (by decide) rfl rfl rfl (by decide) rfl (by decide) (fun _ => by trivial)
  intro l
  exact Go.sel (by trivial) (cont l)

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.s709
