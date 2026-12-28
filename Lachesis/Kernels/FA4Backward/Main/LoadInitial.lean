import Kernels.FA4Backward.Main.LoadRegs

/-! # Elected tensor issues outside the loop

Each proof covers the election and branch, including the join reached
by the other lanes. Both the policy and the local copy are checked
at the actual converted pointer. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Script Lachesis.Flow

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {n m i k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}

def tensor (D : Setup S) (t : S.Thread) (pc : Nat) (z : Tile.Plane) (i j : Nat) :=
  picked D t pc [.tile D t (z.load D t i j) (z.start j) z.barrier]

theorem s365 (h : Active D t) : Span t 248 271 2 2
    (r357 D t) (r357 D t) 1
    (tensor D t 248 .k (firstTile D t) 0) := by
  refine Span.pick h rfl rfl rfl rfl (by decide) (by trivial) ?_
  intro n m log f done cont
  refine convert (n:=n+9) (d:=201) h (by decide) (by decide) rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine map_address (n:=n+5) (d:=212) (j:=2) D h.launch (by decide) rfl
    (by decide) rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine policy h rfl rfl rfl ?_
  refine h.load_tile .k (first_lt h) (j:=0) (by decide) rfl rfl
    (tileDisp h (p:=17408) (by decide)) rfl (localDisp h (p:=0) (by decide)) rfl ?_
  intro u
  exact Go.sel (by trivial) (cont _)

theorem s388 (h : Active D t) : Span t 271 294 2 2
    (r357 D t) (r357 D t) 1
    (tensor D t 271 .k (firstTile D t) 1) := by
  refine Span.pick h rfl rfl rfl rfl (by decide) (by trivial) ?_
  intro n m log f done cont
  refine convert (n:=n+9) (d:=222) h (by decide) (by decide) rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine map_address (n:=n+5) (d:=233) (j:=2) D h.launch (by decide) rfl
    (by decide) rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=64) rfl ?_
  refine policy h rfl rfl rfl ?_
  refine h.load_tile .k (first_lt h) (j:=1) (by decide) rfl rfl
    (tileDisp h (p:=33792) (by decide)) rfl (localDisp h (p:=0) (by decide)) rfl ?_
  intro u
  exact Go.sel (by trivial) (cont _)

theorem s413 (h : Active D t) : Span t 296 319 2 2
    (r413 D t) (r413 D t) 1
    (tensor D t 296 .q (firstTile D t) 0) := by
  refine Span.pick h rfl rfl rfl rfl (by decide) (by trivial) ?_
  intro n m log f done cont
  refine convert (n:=n+9) (d:=245) h (by decide) (by decide) rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine map_address (n:=n+5) (d:=256) (j:=0) D h.launch (by decide) rfl
    (by decide) rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine policy h rfl rfl rfl ?_
  refine h.load_tile .q (first_lt h) (j:=0) (by decide) rfl rfl
    (tileDisp h (p:=1024) (by decide)) rfl (localDisp h (p:=0) (by decide)) rfl ?_
  intro u
  exact Go.sel (by trivial) (cont _)

theorem s436 (h : Active D t) : Span t 319 343 2 2
    (r413 D t) (r413 D t) 1
    (tensor D t 319 .q (firstTile D t) 1) := by
  refine Span.pick h rfl rfl rfl rfl (by decide) (by trivial) ?_
  intro n m log f done cont
  refine convert (n:=n+10) (d:=266) h (by decide) (by decide) rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine map_address (n:=n+6) (d:=277) (j:=0) D h.launch (by decide) rfl
    (by decide) rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=64) rfl ?_
  refine policy h rfl rfl rfl ?_
  refine h.load_tile .q (first_lt h) (j:=1) (by decide) rfl rfl
    (tileDisp h (p:=9216) (by decide)) rfl (localDisp h (p:=0) (by decide)) rfl ?_
  intro u
  exact Go.sel (by trivial) (cont _)

theorem s489 (h : Active D t) : Span t 371 394 2 2
    (r468 D t) (r468 D t) 1
    (tensor D t 371 .v (firstTile D t) 0) := by
  refine Span.pick h rfl rfl rfl rfl (by decide) (by trivial) ?_
  intro n m log f done cont
  refine convert (n:=n+9) (d:=315) h (by decide) (by decide) rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine map_address (n:=n+5) (d:=326) (j:=4) D h.launch (by decide) rfl
    (by decide) rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine policy h rfl rfl rfl ?_
  refine h.load_tile .v (first_lt h) (j:=0) (by decide) rfl rfl
    (tileDisp h (p:=50176) (by decide)) rfl (localDisp h (p:=16) (by decide)) rfl ?_
  intro u
  exact Go.sel (by trivial) (cont _)

theorem s512 (h : Active D t) : Span t 394 417 2 2
    (r468 D t) (r468 D t) 1
    (tensor D t 394 .v (firstTile D t) 1) := by
  refine Span.pick h rfl rfl rfl rfl (by decide) (by trivial) ?_
  intro n m log f done cont
  refine convert (n:=n+9) (d:=336) h (by decide) (by decide) rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine map_address (n:=n+5) (d:=347) (j:=4) D h.launch (by decide) rfl
    (by decide) rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=64) rfl ?_
  refine policy h rfl rfl rfl ?_
  refine h.load_tile .v (first_lt h) (j:=1) (by decide) rfl rfl
    (tileDisp h (p:=66560) (by decide)) rfl (localDisp h (p:=16) (by decide)) rfl ?_
  intro u
  exact Go.sel (by trivial) (cont _)

theorem s535 (h : Active D t) : Span t 417 440 2 2
    (r468 D t) (r468 D t) 1
    (tensor D t 417 .g (firstTile D t) 0) := by
  refine Span.pick h rfl rfl rfl rfl (by decide) (by trivial) ?_
  intro n m log f done cont
  refine convert (n:=n+9) (d:=357) h (by decide) (by decide) rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine map_address (n:=n+5) (d:=368) (j:=5) D h.launch (by decide) rfl
    (by decide) rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine policy h rfl rfl rfl ?_
  refine h.load_tile .g (first_lt h) (j:=0) (by decide) rfl rfl
    (tileDisp h (p:=82944) (by decide)) rfl (localDisp h (p:=16) (by decide)) rfl ?_
  intro u
  exact Go.sel (by trivial) (cont _)

theorem s558 (h : Active D t) : Span t 440 463 2 2
    (r468 D t) (r468 D t) 1
    (tensor D t 440 .gt (firstTile D t) 0) := by
  refine Span.pick h rfl rfl rfl rfl (by decide) (by trivial) ?_
  intro n m log f done cont
  refine convert (n:=n+9) (d:=378) h (by decide) (by decide) rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine map_address (n:=n+5) (d:=389) (j:=6) D h.launch (by decide) rfl
    (by decide) rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine policy h rfl rfl rfl ?_
  refine h.load_tile .gt (first_lt h) (j:=0) (by decide) rfl rfl
    (tileDisp h (p:=115712) (by decide)) rfl (localDisp h (p:=16) (by decide)) rfl ?_
  intro u
  exact Go.sel (by trivial) (cont _)

theorem s581 (h : Active D t) : Span t 463 487 2 2
    (r468 D t) (r468 D t) 1
    (tensor D t 463 .gt (firstTile D t) 1) := by
  refine Span.pick h rfl rfl rfl rfl (by decide) (by trivial) ?_
  intro n m log f done cont
  refine convert (n:=n+10) (d:=399) h (by decide) (by decide) rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine map_address (n:=n+6) (d:=410) (j:=6) D h.launch (by decide) rfl
    (by decide) rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=64) rfl ?_
  refine policy h rfl rfl rfl ?_
  refine h.load_tile .gt (first_lt h) (j:=1) (by decide) rfl rfl
    (tileDisp h (p:=123904) (by decide)) rfl (localDisp h (p:=16) (by decide)) rfl ?_
  intro u
  exact Go.sel (by trivial) (cont _)

theorem s632 (h : Active D t) : Span t 513 536 2 2
    (r613 D t) (r613 D t) 1
    (tensor D t 513 .kt (firstTile D t) 0) := by
  refine Span.pick h rfl rfl rfl rfl (by decide) (by trivial) ?_
  intro n m log f done cont
  refine Go.alu h.text rfl rfl rfl rfl rfl (tile_masks t).2.2.2 ?_
  refine convert (n:=n+8) (d:=447) h (by decide) (by decide) rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine map_address (n:=n+4) (d:=458) (j:=3) D h.launch (by decide) rfl
    (by decide) rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine policy h rfl rfl rfl ?_
  refine h.load_tile .kt (first_lt h) (j:=0) (by decide) rfl rfl
    (tileDisp h (p:=148480) (by decide)) rfl (localDisp h (p:=320) (by decide)) rfl ?_
  intro u
  exact Go.sel (by trivial) (cont _)

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.s632
