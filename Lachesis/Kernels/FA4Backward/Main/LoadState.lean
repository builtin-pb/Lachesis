import Kernels.FA4Backward.Main.LoadStats

/-! # The back edge of the load warp

The first test (537) compares nonnegative signed words. Subsequent
iterations use the modular difference from the upper bound and run
until that difference is -1. The counter and the logical tile number
are advanced in step. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Script Lachesis.Flow

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {n m i k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}

theorem s661 (h : Active D t) : Span t 542 569 2 2
    (r613 D t) (frame D t 0 0 1) 0 [] := by
  intro n m log f done cont
  have fst := first_lt h
  have lim := (Layout.widths D.inv.sizes).2.2.2.1
  have row : AluOp.apply (.add 32) [32*firstTile D t,32] = 32*(firstTile D t+1) := by
    rw [a_add]; omega
  have sub : AluOp.apply (.sub 32) [firstTile D t,D.c.tiles] =
      2^32 + firstTile D t - D.c.tiles := by
    rw [a_sub]; unfold ofInt; omega
  have correct : AluOp.apply (.sub 32) [2^32 + firstTile D t - D.c.tiles,0] =
      2^32 + firstTile D t - D.c.tiles := by
    rw [a_sub_nat (by omega) (by omega),Nat.sub_zero]
  refine convert (d:=469) (n:=n+16) h (by decide) (by decide) rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=99328) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=1024) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=9216) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=block t%2) rfl ?_
  refine own h (p:=214016) rfl rfl rfl rfl (by decide) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=82944) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=115712) (by decide)) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (h.offset (p:=123904) (by decide)) ?_
  refine own h (p:=214528) rfl rfl rfl rfl (by decide) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl row ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl sub ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl correct ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (position h fst).1 ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=1) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  exact Go.sel (by trivial) (cont _)

/-- The branch register at 541 is true exactly when there is
no iteration between the prologue and the drain. -/
theorem s655 (h : Active D t) : Span t 536 541 2 2
    (r613 D t) ([(468,0),(467,1),(466,0),(465,ind (work D t = 1))] ++ r613 D t) 0 [] := by
  intro n m log f done cont
  have fst := first_lt h
  have lim := (Layout.widths D.inv.sizes).2.2.2.1
  have next : AluOp.apply (.add 32) [firstTile D t,1] = firstTile D t+1 :=
    Nat.mod_eq_of_lt (by omega)
  have test : AluOp.apply (.setp .ge 32 true) [firstTile D t+1,D.c.tiles] =
      ind (work D t = 1) := by
    rw [a_ges,signed_nat (by omega),signed_nat (by omega)]
    unfold ind work
    split <;> split <;> omega
  refine Go.alu h.text rfl rfl rfl rfl rfl next ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl test ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=1) rfl ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (w:=0) rfl ?_
  exact Go.sel (by trivial) (cont _)

theorem s821 (h : Active D t) (hi : i+1 < work D t) : Span t 704 710 2 2
    (frame D t i (i+1) (i+2))
    ((610,ind (i+2 ≠ work D t)) :: frame D t (i+1) (i+1) (i+2)) 0 [] := by
  intro n m log f done cont
  have ub := (Layout.widths D.inv.sizes).2.2.2.1
  have below := advance hi
  let a := firstTile D t+i
  have row : AluOp.apply (.add 32) [32*(a+1),32] = 32*(a+1+1) := by
    rw [a_add]; unfold a; omega
  have count : AluOp.apply (.add 32) [2^32+a-D.c.tiles,1] =
      2^32+(a+1)-D.c.tiles := by
    rw [a_add]; unfold a; omega
  have words : AluOp.apply (.add 32) [128*a,128] = 128*(a+1) := by
    rw [a_add]; unfold a; omega
  have test : AluOp.apply (.setp .ne 32 false) [2^32+(a+1)-D.c.tiles,4294967295] =
      ind (i+2 ≠ work D t) := by
    rw [a_ne]
    unfold ind a work
    split <;> split <;> omega
  refine Go.alu h.text rfl rfl rfl rfl rfl (nextOdd i) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl (nextOdd i) ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl row ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl count ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl words ?_
  refine Go.alu h.text rfl rfl rfl rfl rfl test ?_
  exact Go.sel (by trivial) (cont _)

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.s821
