import Kernels.FA4Backward.Main.FinalAddress
import Kernels.FA4Backward.Main.LoadRegs
import Kernels.FA4Backward.Main.Counted
import Kernels.FA4Backward.Main.Mask

/-! # Row and column ownership in the compute warps

Each warpgroup takes half of both 64-column regions. Its warps
partition the 128 keys of the rank. Since each packed tile is full,
the signed tile-count comparison always enters the loop. -/

namespace Lachesis.Backward.Main.Compute
open Front Setup Script Lachesis.Flow

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {i n m k : Nat} {f : List Act} {done : List Record → Prop} {log : List Record}
set_option maxRecDepth 24576
set_option maxHeartbeats 2400000

open Final (group group_tid)

def key (D : Setup S) (t : S.Thread) :=
  256*pairX D t + 128*(block t%2) + tid t%128

def groupBase (t : S.Thread) (p : Nat) := base t + 128*group t + p

theorem key_bounds (h : Active D t) :
    key D t < D.c.padded .k ∧ key D t / 256 = pairX D t := by
  have hp : pairX D t < D.c.pairs := (D.main_bounds t h.launch).2.1
  change _ < 256*D.c.pairs ∧ _
  unfold key
  omega

theorem group_bound (t : S.Thread) : group t < 2 := Nat.mod_lt _ Nat.two_pos

theorem group_eq (e : SameWarp t u) : group t = group u := by
  have w := e.2.2
  unfold warp at w
  rw [group_tid,group_tid]
  omega

def before (t : S.Thread) : List Act :=
  [.barrier t 1614 5 416 true,.broadcast 1616 (block t%2),.broadcast 1625 (block t%2)]

def r1653 (D : Setup S) (t : S.Thread) : Regs :=
  [(1213,Load.pack D t/2),(1212,Load.batch D t),(1210,pairX D t),(1209,1-block t%2),
   (1207,block t%2),(1205,groupBase t 214528),(1204,groupBase t 214016),
   (1200,32*group t),(1199,group t),(1197,block t%2)] ++ Init.ready D t

theorem s1636 (h : Active D t) :
    Span t 1614 1631 2 2 (Init.ready D t) (r1653 D t) 3 (before t) := by
  intro n m log f done cont
  have tx := h.text
  have g := group_bound t
  have hb : base t < 33554432 := by unfold base PTX.ctaSharedWindow; omega
  have hp := (Load.grid h).1
  have pack := D.inv.sizes.grid.2
  refine barrier h (bid:=5) (w:=true) rfl rfl rfl ?_
  intro _
  have bit : AluOp.apply (.and 32) [tid t,128] = 128*group t := by
    rw [a_bit (k:=7) (y:=128) rfl (by decide),Nat.mul_comm,group_tid]
    rfl
  refine Go.alu tx rfl rfl rfl rfl rfl bit ?_
  refine announce h rfl rfl rfl (by omega) ?_
  intro _
  have shr : AluOp.apply (.shr 32 false) [128*group t,7] = group t := by
    rw [a_shr_div (P:=128) (by decide)]; omega
  refine Go.alu tx rfl rfl rfl rfl rfl shr ?_
  have shl : AluOp.apply (.shl 32) [group t,5] = 32*group t := by
    rw [a_shl (P:=32) (by decide)]; omega
  refine Go.alu tx rfl rfl rfl rfl rfl shl ?_
  have off : AluOp.apply (.add 32) [base t,128*group t] = base t + 128*group t :=
    Nat.mod_eq_of_lt (by omega)
  refine Go.alu tx rfl rfl rfl rfl rfl off ?_
  have addr (p : Nat) (lt : p < 231424) :
      AluOp.apply (.add 32) [base t + 128*group t,p] = groupBase t p :=
    Nat.mod_eq_of_lt (by omega)
  refine Go.alu tx rfl rfl rfl rfl rfl (addr 214016 (by decide)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (addr 214528 (by decide)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=groupBase t 214016) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=groupBase t 214528) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=block t%2) rfl ?_
  refine announce h rfl rfl rfl (by omega) ?_
  intro _
  have flip : AluOp.apply (.xor 32) [block t%2,1] = 1-block t%2 := by
    rcases (show block t%2=0 ∨ block t%2=1 by omega) with z|z <;> rw [z] <;> rfl
  refine Go.alu tx rfl rfl rfl rfl rfl flip ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=pairX D t) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=Load.pack D t) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w:=Load.batch D t) rfl ?_
  have half : AluOp.apply (.shr 32 false) [Load.pack D t,1] = Load.pack D t/2 := by
    rw [a_shr_div (P:=2) (by decide)]; omega
  refine Go.alu tx rfl rfl rfl rfl rfl half ?_
  exact Go.sel (b':=r1653 D t) (by trivial) (cont _)

def r1675 (D : Setup S) (t : S.Thread) : Regs :=
  [(1235,256*pairX D t+256),(1234,work D t),(1233,firstTile D t),(1225,256*pairX D t),
    (1223,0),(1218,D.c.tiles),(1214,4*D.c.queries)] ++ r1653 D t

theorem s1653 (h : Active D t) :
    Span t 1631 1653 2 2 (r1653 D t) (r1675 D t) 0 [] := by
  intro n m log f done cont
  have hp : pairX D t < D.c.pairs := (D.main_bounds t h.launch).2.1
  have tx := h.text
  have hc := D.inv.sizes
  obtain ⟨packed,tiles,rem,limit⟩ := upper hc rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨start,first,lt⟩ := lower hc hp rfl rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨cnt,_,past,_⟩ := enter hc hp (first:=firstTile D t) rfl rfl rfl rfl
  iterate 11 refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  iterate 9 refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  rw [limit,rem,tiles,packed,first,start]
  refine Go.alu tx rfl rfl rfl rfl rfl cnt ?_
  refine Go.alu tx rfl rfl rfl rfl rfl past ?_
  exact Go.sel (b':=r1675 D t) (by trivial) (cont _)

end Lachesis.Backward.Main.Compute
#print axioms Lachesis.Backward.Main.Compute.s1653
