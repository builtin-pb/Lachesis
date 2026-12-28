import Kernels.FA4SplitContext.SoftLaunch

/-! # Index of an observed event in the softmax loop

Each iteration has eighteen actions, plus the elected release. In the
first iteration the two loads follow two flags and a fence. In later
iterations one of the waits disappears and the scale store follows
the loads. Both tensor writes and both inter-warp signals keep the same
positions. -/

namespace Lachesis.FA4SplitContext.Soft
set_option maxRecDepth 16384
open Front Flow Prepare Tile
open Dispatch (Location)
open Corr.Fix (Block)

variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {B : Block c} {D : Transcript} {j k i m pc : Nat} {x : Entry Location}

def width (f : Launched) (t : S.Thread) :=
  18 + (if lead f t = (S.prog.env t).lane then 1 else 0)

def turn (f : Launched) (t : S.Thread) (D : Transcript) : Nat → List (Entry Location)
  | 0 => openBlock f t D 0 0
  | j+1 => moreBlock f t D 0 0 j

noncomputable def atBlock (p f : Launched) (t : S.Thread) (B : Block c) (j : Nat) :=
  (priorBlock p f t B).length + j*width f t

theorem width_le : 18 ≤ width f t := Nat.le_add_right _ _

theorem turn_size : (turn f t D j).length = width f t := by
  cases j <;> by_cases yes : lead f t = (S.prog.env t).lane <;>
    simp [turn,openBlock,moreBlock,ready,again,stores,give,width,yes]

theorem more_size : (more f t D 0 0 j m).length = m*width f t := by
  induction m generalizing j with
  | zero => simp [more]
  | succ m ih =>
    have len := turn_size (f:=f) (t:=t) (D:=D) (j:=j+1)
    rw [turn] at len
    rw [more,List.length_append,len,ih,Nat.succ_mul,Nat.add_comm]

theorem blocks_size (pos : 0 < size B) :
    (blocks f t B D 0 0).length = size B * width f t + 3 := by
  have len := turn_size (f:=f) (t:=t) (D:=D) (j:=0)
  rw [turn] at len
  rw [blocks,List.length_append,List.length_append,len,more_size]
  rw [Nat.add_comm (width f t),←Nat.succ_mul,show (size B-1).succ = size B by omega]
  rfl

private theorem in_more (inside : i < m)
    (here : (turn f t D (j+1+i))[k]? = some x) :
    (more f t D 0 0 j m)[i*width f t+k]? = some x := by
  induction m generalizing j i with
  | zero => omega
  | succ m ih =>
    have len := turn_size (f:=f) (t:=t) (D:=D) (j:=j+1)
    rw [turn] at len
    rw [more]
    cases i with
    | zero =>
      rw [Nat.zero_mul,Nat.zero_add k,List.getElem?_append_left]
      · exact here
      exact (List.getElem?_eq_some_iff.mp here).1
    | succ i =>
      rw [Nat.succ_mul,List.getElem?_append_right (by rw [len]; omega),len,
        show i*width f t+width f t+k-width f t=i*width f t+k by omega]
      exact ih (by omega) (by rw [show j+1+1+i=j+1+(i+1) by omega]; exact here)

theorem in_turn (bound : j < size B) (here : (turn f t D j)[k]? = some x) :
    (trace p f t B D)[atBlock p f t B j+k]? = some x := by
  have first := turn_size (f:=f) (t:=t) (D:=D) (j:=0)
  rw [turn] at first
  rw [trace,blocks,atBlock,List.append_assoc,List.getElem?_append_right (by omega),
    Nat.add_assoc,Nat.add_sub_cancel_left,List.append_assoc,List.append_assoc]
  cases j with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_add k,List.getElem?_append_left]
    · exact here
    exact (List.getElem?_eq_some_iff.mp here).1
  | succ j =>
    rw [Nat.succ_mul,List.getElem?_append_right (by rw [first]; omega),first,
      show j*width f t+width f t+k-width f t=j*width f t+k by omega]
    have got := in_more (j:=0) (m:=size B-1) (i:=j) (k:=k) (f:=f) (t:=t) (D:=D) (x:=x)
      (by omega) (by rw [show 0+1+j=j+1 by omega]; exact here)
    rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp got).1]

theorem in_report (pos : 0 < size B) (here : (report t B D)[k]? = some x) :
    (trace p f t B D)[atBlock p f t B (size B)+k]? = some x := by
  have first := turn_size (f:=f) (t:=t) (D:=D) (j:=0)
  rw [turn] at first
  have before : (openBlock f t D 0 0 ++ more f t D 0 0 0 (size B-1)).length =
      size B * width f t := by
    rw [List.length_append,first,more_size,Nat.add_comm,←Nat.succ_mul,show (size B-1).succ = size B by omega]
  rw [trace,blocks,atBlock,List.append_assoc,List.getElem?_append_right (by omega),
    Nat.add_assoc,Nat.add_sub_cancel_left,List.append_assoc,
    List.getElem?_append_right (by rw [before]; omega),before,Nat.add_sub_cancel_left]
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp here).1]

end Lachesis.FA4SplitContext.Soft
