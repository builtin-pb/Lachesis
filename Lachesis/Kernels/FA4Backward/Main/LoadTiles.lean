import Kernels.FA4Backward.Main.LoadInitial
import Kernels.FA4Backward.Main.LoadStats

/-! # Tensor issues with advancing query coordinates

Register 241 is the rank-dependent row offset for Q and Gᵗ. Register
489 is one tile ahead of the Qᵗ copy, and directly supplies G. The
drain copy at 743 uses the total tile count even when the loop was
skipped. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Script Lachesis.Flow

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {n m i k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}

theorem s411 (h : Active D t) : Span t 294 296 2 2 (r357 D t) (r413 D t) 0 [] := by
  intro n m log f done cont
  have ub := (Layout.widths D.inv.sizes).2.2.2.1
  have first := first_lt h
  have disp : AluOp.apply (.shl 32) [block t%2,4] = 16*(block t%2) := by
    rw [a_shl (P:=16) rfl]; omega
  have row : AluOp.apply (.add 32) [16*(block t%2),32*firstTile D t] =
      qrow t (firstTile D t) := by rw [a_add,qrow]; omega
  refine Go.alu h.text rfl rfl rfl rfl rfl disp ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl row ?_
  exact Go.sel (by trivial) (cont _)

theorem s718 (h : Active D t) (hi : i+1 < work D t) : Span t 599 600 2 2
    (frame D t i i (i+2)) (frame D t i (i+1) (i+2)) 0 [] := by
  intro n m log f done cont
  have ub := (Layout.widths D.inv.sizes).2.2.2.1
  have below := advance hi
  have row : AluOp.apply (.add 32) [qrow t (firstTile D t+i),32] =
      qrow t (firstTile D t+i+1) := by simp only [a_add,qrow]; omega
  refine Go.alu h.text rfl rfl rfl rfl rfl row ?_
  exact Go.sel (by trivial) (cont _)

private theorem prev (h : Active D t) {a : Nat} (hi : a < D.c.tiles) :
    AluOp.apply (.add 32) [32*(a+1),4294967264] = 32*a := by
  have ub := (Layout.widths D.inv.sizes).2.2.2.1
  rw [a_add]; omega

theorem s696 (h : Active D t) (hi : i+1 < work D t) : Span t 577 590 2 2
    (frame D t i i (i+1)) (frame D t i i (i+1)) 1
    (tensor D t 577 .qt (firstTile D t+i) 0) := by
  refine Span.pick h rfl rfl rfl rfl (by decide) (by trivial) ?_
  intro n m log f done cont
  have below : firstTile D t+i < D.c.tiles := Nat.lt_of_succ_lt (advance hi)
  refine Go.alu h.text rfl rfl rfl rfl rfl (prev h below) ?_
  refine map_address (n:=n+5) (d:=505) (j:=1) D h.launch (by decide) rfl
    (by decide) rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine policy h rfl rfl rfl ?_
  refine h.load_tile .qt below (j:=0) (by decide) rfl rfl
    (localDisp h (p:=99328) (by decide)) rfl (localDisp h (p:=304) (by decide)) rfl ?_
  intro u
  exact Go.sel (by trivial) (cont _)

theorem s719 (h : Active D t) (hi : i+1 < work D t) : Span t 600 612 2 2
    (frame D t i (i+1) (i+2)) (frame D t i (i+1) (i+2)) 1
    (tensor D t 600 .q (firstTile D t+i+1) 0) := by
  refine Span.pick h rfl rfl rfl rfl (by decide) (by trivial) ?_
  intro n m log f done cont
  refine map_address (n:=n+5) (d:=523) (j:=0) D h.launch (by decide) rfl
    (by decide) rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine policy h rfl rfl rfl ?_
  refine h.load_tile .q (advance hi) (j:=0) (by decide) rfl rfl
    (localDisp h (p:=1024) (by decide)) rfl (localDisp h (p:=0) (by decide)) rfl ?_
  intro u
  exact Go.sel (by trivial) (cont _)

theorem s731 (h : Active D t) (hi : i+1 < work D t) : Span t 612 625 2 2
    (frame D t i (i+1) (i+2)) (frame D t i (i+1) (i+2)) 1
    (tensor D t 612 .q (firstTile D t+i+1) 1) := by
  refine Span.pick h rfl rfl rfl rfl (by decide) (by trivial) ?_
  intro n m log f done cont
  refine map_address (n:=n+6) (d:=533) (j:=0) D h.launch (by decide) rfl
    (by decide) rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=64) rfl ?_
  refine policy h rfl rfl rfl ?_
  refine h.load_tile .q (advance hi) (j:=1) (by decide) rfl rfl
    (localDisp h (p:=9216) (by decide)) rfl (localDisp h (p:=0) (by decide)) rfl ?_
  intro u
  exact Go.sel (by trivial) (cont _)

theorem s768 (h : Active D t) (hi : i+1 < work D t) : Span t 650 662 2 2
    (frame D t i (i+1) (i+2)) (frame D t i (i+1) (i+2)) 1
    (tensor D t 650 .g (firstTile D t+i+1) 0) := by
  refine Span.pick h rfl rfl rfl rfl (by decide) (by trivial) ?_
  intro n m log f done cont
  refine map_address (n:=n+5) (d:=567) (j:=5) D h.launch (by decide) rfl
    (by decide) rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine policy h rfl rfl rfl ?_
  refine h.load_tile .g (advance hi) (j:=0) (by decide) rfl rfl
    (localDisp h (p:=82944) (by decide)) rfl (localDisp h (p:=16) (by decide)) rfl ?_
  intro u
  exact Go.sel (by trivial) (cont _)

theorem s780 (h : Active D t) (hi : i+1 < work D t) : Span t 662 674 2 2
    (frame D t i (i+1) (i+2)) (frame D t i (i+1) (i+2)) 1
    (tensor D t 662 .gt (firstTile D t+i+1) 0) := by
  refine Span.pick h rfl rfl rfl rfl (by decide) (by trivial) ?_
  intro n m log f done cont
  refine map_address (n:=n+5) (d:=577) (j:=6) D h.launch (by decide) rfl
    (by decide) rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine policy h rfl rfl rfl ?_
  refine h.load_tile .gt (advance hi) (j:=0) (by decide) rfl rfl
    (localDisp h (p:=115712) (by decide)) rfl (localDisp h (p:=16) (by decide)) rfl ?_
  intro u
  exact Go.sel (by trivial) (cont _)

theorem s792 (h : Active D t) (hi : i+1 < work D t) : Span t 674 687 2 2
    (frame D t i (i+1) (i+2)) (frame D t i (i+1) (i+2)) 1
    (tensor D t 674 .gt (firstTile D t+i+1) 1) := by
  refine Span.pick h rfl rfl rfl rfl (by decide) (by trivial) ?_
  intro n m log f done cont
  refine map_address (n:=n+6) (d:=587) (j:=6) D h.launch (by decide) rfl
    (by decide) rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=64) rfl ?_
  refine policy h rfl rfl rfl ?_
  refine h.load_tile .gt (advance hi) (j:=1) (by decide) rfl rfl
    (localDisp h (p:=123904) (by decide)) rfl (localDisp h (p:=16) (by decide)) rfl ?_
  intro u
  exact Go.sel (by trivial) (cont _)

theorem s836 (h : Active D t) (i : Nat) : Span t 719 744 2 2
    (r828 D t i) (r828 D t i) 1
    (tensor D t 719 .qt (D.c.tiles-1) 0) := by
  refine Span.pick h rfl rfl rfl rfl (by decide) (by trivial) ?_
  intro n m log f done cont
  refine convert (n:=n+11) (d:=622) h (by decide) (by decide) rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine map_address (n:=n+7) (d:=633) (j:=1) D h.launch (by decide) rfl
    (by decide) rfl rfl rfl rfl ?_
  have ub := (Layout.widths D.inv.sizes).2.2.2.1
  have first := first_lt h
  have below : D.c.tiles - 1 < D.c.tiles := by omega
  have row : AluOp.apply (.shl 32) [D.c.tiles,5] = 32*(D.c.tiles-1+1) := by
    rw [a_shl (P:=32) rfl]; omega
  refine Go.alu h.text rfl rfl rfl rfl rfl row ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (prev h below) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine policy h rfl rfl rfl ?_
  refine h.load_tile .qt below (j:=0) (by decide) rfl rfl
    (tileDisp h (p:=99328) (by decide)) rfl (localDisp h (p:=304) (by decide)) rfl ?_
  intro u
  exact Go.sel (by trivial) (cont _)

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.s836
