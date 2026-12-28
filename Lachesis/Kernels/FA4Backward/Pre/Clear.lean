import Kernels.FA4Backward.Pre.Log

/-!
# The dQ clears at PCs 524–549

Each thread clears four consecutive words in each of sixteen strips.
The vector instruction writes two 64-bit elements. Keep that grouping
in the records, in reverse order as consumed by `Script.finish`.
-/

namespace Lachesis.Backward.Pre
open Front Setup Lachesis.Flow
open AllReduce (writeVec)

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread}

/-- Both paths out of the dot stores start the clears here. -/
def clearRegs (D : Setup S) (t : S.Thread) (u x : Nat) : Regs :=
  [(617,128*tile D t),(198,pack D t),(196,batch D t)] ++ afterLog D t u x

/-- Only the log output address and row calculation remain live at PC 550. -/
def storeRegs (D : Setup S) (t : S.Thread) (x : Nat) : Regs :=
  [(617,128*tile D t),(198,pack D t),(196,batch D t),(39,x),
    (35,4*D.c.queries),(30,tile D t),(29,tid t)] ++ Entry.buf D.c .log₂ 23

def clearRecord (D : Setup S) (t : S.Thread) (j : Nat) : Record :=
  writeVec (D.vector t (clear D t j) 8 2) .weak 8 [0,0]

private theorem combine (h : Active D t) :
    AluOp.apply (.or 32) [4*tid t,16384*tile D t] = 16384*tile D t + 4*tid t := by
  have ht := h.bounds.1
  have hm := h.bounds.2.1.trans D.grid_widths.1
  have bits : 16384*tile D t ||| 4*tid t = 16384*tile D t + 4*tid t :=
    (Nat.two_pow_add_eq_or_of_lt (i := 14) (b := 4*tid t) (by omega) (tile D t)).symm
  change (4*tid t ||| 16384*tile D t) % 2^32 = _
  rw [Nat.or_comm,bits]
  omega

theorem addr_clear (h : Active D t) :
    let x := Buffer.accum .q
    let a := AluOp.apply (.madLo 64) [D.c.plane x,batch D t,16384*tile D t + 4*tid t]
    let b := AluOp.apply (.madLo 64) [D.c.stride x,pack D t,a]
    let d := AluOp.apply (.shl 64) [b,2]
    AluOp.apply (.add 64) [D.c.base x,d] = clear D t 0 := by
  dsimp only
  rw [a_add,a_shl (P := 4) (by decide),a_mad,a_mad]
  simp only [Nat.add_mod_mod,Nat.mod_mul_mod]
  conv => rhs; rw [← Nat.mod_eq_of_lt (h.clear_access (by decide : 0 < 16)).lt]
  apply congrArg (· % 2^64)
  simp only [clear]
  ring

private theorem clear_line {j : Nat} (hj : j < 16) :
    prepare.line (534+j) = (none,.st .weak (.sp .global) 8
      (.disp 659 64 ((4096*j : Nat) : Int)) [.reg 661,.reg 661]) := by
  interval_cases j <;> rfl

variable {A : Type} {p : Script A} {a : Nat → A} {f : List A} {log : List Record}
  {m n u x : Nat} {K : State → Prop}

/-- Peel the last store off the end of the action list and the front
of the accumulated log. All sixteen use the same address register. -/
private theorem clear_words (h : Active D t)
    (meet : ∀ j < 16, p.meetings (a j) = 0)
    (shape : ∀ j < 16, p.shape (a j) m (clearRecord D t j))
    (j : Nat) (hj : j ≤ 16)
    (cont : p.Walk t K n (534+j) m ((661,0)::(659,clear D t 0)::storeRegs D t x)
      f (((List.range j).map (clearRecord D t)).reverse ++ log)) :
    p.Walk t K (n+j) 534 m ((661,0)::(659,clear D t 0)::storeRegs D t x)
      ((List.range j).map a ++ f) log := by
  induction j generalizing n f with
  | zero => simpa using cont
  | succ j ih =>
    have small : j < 16 := hj
    have mem := h.clear_access small
    have off : (clear D t 0 : Int) + ((4096*j : Nat) : Int) = (clear D t j : Int) := by
      simp only [clear]; omega
    rw [List.range_succ,List.map_append,List.reverse_append,List.append_assoc] at cont
    rw [List.range_succ,List.map_append,List.append_assoc,show n+(j+1) = n+1+j by omega]
    refine ih (f := a j :: f) (n := n+1) (by omega) ?_
    refine Script.store (D.preText t h.launch) (Nat.blt_eq.mpr (by omega)) (clear_line small)
      (addr := clear D t j) (xs := [0,0]) ?_ rfl (mem.elems (w := 8) (n := 2) t (.inl rfl))
      (meet j small) (shape j small) cont
    exact congrArg some (ofInt_add off mem.lt)

theorem clears (h : Active D t)
    (meet : ∀ j < 16, p.meetings (a j) = 0)
    (shape : ∀ j < 16, p.shape (a j) m (clearRecord D t j))
    (cont : p.Walk t K n 550 m (storeRegs D t x)
      f (((List.range 16).map (clearRecord D t)).reverse ++ log)) :
    p.Walk t K (n+26) 524 m (clearRegs D t u x) ((List.range 16).map a ++ f) log := by
  have tx := D.preText t h.launch
  have ht := h.bounds.1
  have hm := h.bounds.2.1.trans D.grid_widths.1
  refine Go.alu tx rfl rfl rfl rfl rfl (w := 16384*tile D t)
    (by rw [a_shl (P := 16384) (by decide)]; omega) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w := 4*tid t)
    (by rw [a_shl (P := 4) (by decide)]; omega) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (combine h) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (wide (by omega)) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (addr_clear h) ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.alu tx rfl rfl rfl rfl rfl (w := 0) rfl ?_
  refine Go.sel (b' := (661,0)::(659,clear D t 0)::storeRegs D t x) ?_ ?_
  · repeat' first | exact True.intro | exact rfl | constructor
  refine clear_words (n := n) h meet shape 16 (by decide) ?_
  refine Go.sel ?_ cont
  repeat' first | exact True.intro | exact rfl | constructor

end Lachesis.Backward.Pre

#print axioms Lachesis.Backward.Pre.clears
