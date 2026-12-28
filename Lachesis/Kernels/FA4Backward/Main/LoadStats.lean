import Kernels.FA4Backward.Main.LoadRegs

/-! # The four statistics copy sites

The prologue calculates a word displacement from the first query
tile. Both loop sites add 128 to the preceding word displacement.
The two `mapa` instructions at loop entry make the current CTA the
explicit destination. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Script Lachesis.Flow

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {n m i k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}

theorem advance (hi : i+1 < work D t) :
    firstTile D t + i + 1 < D.c.tiles := by
  unfold work at hi
  omega

theorem position (h : Active D t) (hi : i < D.c.tiles) :
    AluOp.apply (.shl 32) [i,7] = 128*i ∧
    AluOp.apply (.mulWide 32 false) [128*i,4] = 512*i := by
  have ub := (Layout.widths D.inv.sizes).2.2.2.1
  constructor
  · rw [a_shl (P:=128) rfl]; omega
  rw [a_wide (by omega) (by decide)]
  omega

private theorem ptr (h : Active D t) {x : Buffer}
    (hx : x = .dot ∨ x = .log₂) (hi : i < D.c.tiles) :
    AluOp.apply (.add 64) [origin D t x,512*i] = source D t x i :=
  Nat.mod_eq_of_lt (inside h hx hi).2.1

private theorem globalDisp (h : Active D t) {x : Buffer}
    (hx : x = .dot ∨ x = .log₂) (hi : i < D.c.tiles) :
    some (ofInt 64 ((source D t x i : Int)+0)) = some (source D t x i) :=
  congrArg some (ofInt_add (by omega) (inside h hx hi).2.1)

def stats (D : Setup S) (t : S.Thread) (pc : Nat) (x : Buffer) (i p r : Nat) :=
  picked D t pc [bulk D t x i p r]

theorem s468 (h : Active D t) : Span t 351 363 2 2
    (r468 D t) (r468 D t) 1
    (stats D t 351 .log₂ (firstTile D t) 214016 32) := by
  refine Span.pick h rfl rfl rfl rfl (by decide) (by trivial) ?_
  intro n m log f done cont
  have hv := first_lt h
  obtain ⟨off,wide⟩ := position h hv
  refine Go.alu h.text rfl rfl rfl rfl rfl off ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl wide ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (ptr h (x:=.log₂) (.inr rfl) hv) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=block t%2) rfl ?_
  refine own h (p:=214016) rfl rfl rfl rfl (by decide) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=512) rfl ?_
  refine issue h (x:=.log₂) (.inr rfl) hv (p:=214016) (r:=32) (by decide) rfl
    (by decide) rfl rfl rfl (localDisp h (p:=214016) (by decide))
    (globalDisp h (x:=.log₂) (.inr rfl) hv) (localDisp h (p:=32) (by decide)) rfl ?_
  intro u
  exact Go.sel (by trivial) (cont _)

theorem s613 (h : Active D t) : Span t 495 507 2 2
    (r613 D t) (r613 D t) 1
    (stats D t 495 .dot (firstTile D t) 214528 48) := by
  refine Span.pick h rfl rfl rfl rfl (by decide) (by trivial) ?_
  intro n m log f done cont
  have hv := first_lt h
  obtain ⟨off,wide⟩ := position h hv
  refine Go.alu h.text rfl rfl rfl rfl rfl off ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl wide ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (ptr h (x:=.dot) (.inl rfl) hv) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=block t%2) rfl ?_
  refine own h (p:=214528) rfl rfl rfl rfl (by decide) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=512) rfl ?_
  refine issue h (x:=.dot) (.inl rfl) hv (p:=214528) (r:=48) (by decide) rfl
    (by decide) rfl rfl rfl (localDisp h (p:=214528) (by decide))
    (globalDisp h (x:=.dot) (.inl rfl) hv) (localDisp h (p:=48) (by decide)) rfl ?_
  intro u
  exact Go.sel (by trivial) (cont _)

theorem s750 (h : Active D t) (hi : i+1 < work D t) : Span t 632 642 2 2
    (frame D t i (i+1) (i+2)) (frame D t i (i+1) (i+2)) 1
    (stats D t 632 .log₂ (firstTile D t + i + 1) 214016 32) := by
  refine Span.pick h rfl rfl rfl rfl (by decide) (by trivial) ?_
  intro n m log f done cont
  have hv := advance hi
  have ub := (Layout.widths D.inv.sizes).2.2.2.1
  have off : AluOp.apply (.add 32) [128*(firstTile D t+i),128] =
      128*(firstTile D t+i+1) := by rw [a_add]; omega
  have wide := (position h hv).2
  refine Go.alu h.text rfl rfl rfl rfl rfl off ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl wide ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (ptr h (x:=.log₂) (.inr rfl) hv) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=512) rfl ?_
  refine issue h (x:=.log₂) (.inr rfl) hv (p:=214016) (r:=32) (by decide) rfl
    (by decide) rfl rfl rfl (localDisp h (p:=214016) (by decide))
    (globalDisp h (x:=.log₂) (.inr rfl) hv) (localDisp h (p:=32) (by decide)) rfl ?_
  intro u
  exact Go.sel (by trivial) (cont _)

theorem s811 (h : Active D t) (hi : i+1 < work D t) : Span t 694 704 2 2
    (frame D t i (i+1) (i+2)) (frame D t i (i+1) (i+2)) 1
    (stats D t 694 .dot (firstTile D t + i + 1) 214528 48) := by
  refine Span.pick h rfl rfl rfl rfl (by decide) (by trivial) ?_
  intro n m log f done cont
  have hv := advance hi
  have ub := (Layout.widths D.inv.sizes).2.2.2.1
  have off : AluOp.apply (.add 32) [128*(firstTile D t+i),128] =
      128*(firstTile D t+i+1) := by rw [a_add]; omega
  have wide := (position h hv).2
  refine Go.alu h.text rfl rfl rfl rfl rfl off ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl wide ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (ptr h (x:=.dot) (.inl rfl) hv) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=512) rfl ?_
  refine issue h (x:=.dot) (.inl rfl) hv (p:=214528) (r:=48) (by decide) rfl
    (by decide) rfl rfl rfl (localDisp h (p:=214528) (by decide))
    (globalDisp h (x:=.dot) (.inl rfl) hv) (localDisp h (p:=48) (by decide)) rfl ?_
  intro u
  exact Go.sel (by trivial) (cont _)

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.s811
