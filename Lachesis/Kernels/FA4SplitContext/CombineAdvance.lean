import Kernels.FA4SplitContext.CombineCursor

/-! # Advancing the swizzled weight cursor and the main loop

The first three advances are inside the unrolled group. The fourth
uses r33, computed even if the second copy was skipped, for the test
against the length rounded down to a multiple of four.
-/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare

theorem advance_fields : ∀ i < 9,
    let next := i%8+1
    let p := ind (next = 8)
    let carry := if next = 8 then 1 else 0
    (AluOp.add 32).apply [i%8,1] = next ∧
    (AluOp.setp .eq 32 false).apply [next,8] = p ∧
    AluOp.selp.apply [0,next,p] = (i+1)%8 ∧
    AluOp.selp.apply [1,0,p] = carry ∧
    (AluOp.add 32).apply [i/8,carry] = (i+1)/8 := by decide +kernel

def chunk (c : Call) (t sh r h visits k x y : Nat) : Regs :=
  frame c t sh r h visits 0 k x y

def remainder (c : Call) (t sh r h visits k x y : Nat) : Regs :=
  (318,x)::(323,y)::(321,k%8)::(320,k/8)::(322,k)::fixed c t sh r h visits

variable {L : Type} {e : Env Reg L} {n m W : Nat} {tail : List (Entry L)}
  {c : Call} {t sh r h visits k x y : Nat} (code : OfText e combine.line 567 W)
include code

theorem begin_chunk (hh : h < 16)
    (next : Walk e n 346 m (before c t sh r h visits 0 k x y) tail) :
    Walk e (n+1) 345 m (chunk c t sh r h visits k x y) tail := by
  refine Go.alu (ns:=[h,0]) (w:=0) code rfl rfl rfl rfl rfl ?_ next
  rw [a_lts,toInt_small (by omega),toInt_small (by decide),ind_zero (by omega)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem advance (j : Fin 5) (hj : j.val < 3) (limit : k+4 ≤ 9) (hh : h < 16)
    (next : Walk e n (site ⟨j.val+1,by omega⟩).start m
      (before c t sh r h visits ⟨j.val+1,by omega⟩ k x y) tail) :
    Walk e (n+6) ((site j).load+6) m (after c t sh r h visits j k x y) tail := by
  obtain ⟨inc,test,low,carry,high⟩ := advance_fields (k+j.val) (by omega)
  have row : (AluOp.setp .lt 32 true).apply [h,0] = 0 := by
    rw [a_lts,toInt_small (by omega),toInt_small (by decide),ind_zero (by omega)]
  fin_cases j
  all_goals
    first
    | exfalso; simpa using hj
    | refine Go.alu code rfl rfl rfl rfl rfl row ?_
    | refine Go.mono (n:=n+5) ?_ (by omega)
  all_goals
    refine Go.alu code rfl rfl rfl rfl rfl inc ?_
    refine Go.alu code rfl rfl rfl rfl rfl test ?_
    refine Go.alu code rfl rfl rfl rfl rfl low ?_
    refine Go.alu code rfl rfl rfl rfl rfl carry ?_
    refine Go.alu code rfl rfl rfl rfl rfl high ?_
    refine Go.sel ?_ next
    repeat' first | exact trivial | refine ⟨rfl,?_⟩

set_option maxHeartbeats 1400000 in
theorem advance_chunk (limit : k+4 ≤ 4*(visits/4)) (small : visits ≤ 9)
    (again : k+4 < 4*(visits/4) →
      Walk e n 345 m (chunk c t sh r h visits (k+4) x y) tail)
    (finish : k+4 = 4*(visits/4) →
      Walk e n 492 m (remainder c t sh r h visits (k+4) x y) tail) :
    Walk e (n+8) 484 m (after c t sh r h visits 3 k x y) tail := by
  obtain ⟨inc,test,low,carry,high⟩ := advance_fields (k+3) (by omega)
  refine Go.alu code rfl rfl rfl rfl rfl inc ?_
  refine Go.alu code rfl rfl rfl rfl rfl test ?_
  refine Go.alu code rfl rfl rfl rfl rfl low ?_
  refine Go.alu code rfl rfl rfl rfl rfl carry ?_
  refine Go.alu code rfl rfl rfl rfl rfl high ?_
  refine Go.alu (ns:=[k+4,4*(visits/4)]) (w:=ind (k+4 ≠ 4*(visits/4)))
    code rfl rfl rfl rfl rfl ?_ ?_
  · rw [a_ne,Nat.mod_eq_of_lt (show k+4 < 2^32 by omega),
      Nat.mod_eq_of_lt (show 4*(visits/4) < 2^32 by omega)]
  refine Go.alu (ns:=[k+4]) (w:=k+4) code rfl rfl rfl rfl rfl rfl ?_
  refine Go.bra (w:=ind (k+4 ≠ 4*(visits/4))) code rfl rfl rfl ?_ ?_
  · intro detour
    rw [ind_ne] at detour
    refine Go.sel ?_ (again (by omega))
    repeat' first | exact trivial | refine ⟨rfl,?_⟩
  · intro done
    rw [ind_eq] at done
    have terminal : 4*(visits/4) = k+4 := by omega
    refine Go.sel ?_ (finish terminal.symm)
    repeat' first | exact trivial | refine ⟨rfl,?_⟩ | refine ⟨congrArg some terminal,?_⟩

end Lachesis.FA4SplitContext.Combine
