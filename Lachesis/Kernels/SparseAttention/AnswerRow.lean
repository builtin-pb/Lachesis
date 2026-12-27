import Kernels.SparseAttention.BankRules

/-! # The scheduler part of each job in the lane's tick list -/

namespace Lachesis.SparseAttention.Progress
open Front

variable {k : KLaunch} {t : Thread k} {z : Job} {i j p u a : Nat}

def clc (x : MbOp) : Bool := decide (229624 ≤ x.offset)
def notices (ps : List Point) : List MbOp := (ops ps).filter clc

theorem notices_append (xs ys : List Point) :
    notices (xs ++ ys) = notices xs ++ notices ys := by simp [notices]

theorem notices_flat {α : Type} (xs : List α) (f : α → List Point) :
    notices (xs.flatMap f) = xs.flatMap (fun x => notices (f x)) := by
  simp only [notices,ops_flatMap,List.filter_flatMap]

theorem notices_low (ps : List Point)
    (h : ∀ x ∈ ps, ∀ op, x.kind.op = some op → op.offset < 229624) : notices ps = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro a ha
  obtain ⟨x,hx,e⟩ := List.mem_filterMap.mp ha
  simp [clc,h x hx a e]

theorem notices_before (t : Thread k) (i j : Nat) :
    notices (beforeScale t i j ++ [afterScale t i]) = [] := by
  apply notices_low
  unfold beforeScale
  split <;> simp [afterScale,bar,call,give,wait,Kind.op,MbOp.offset] <;> omega

theorem notices_credit (k : KLaunch) (u r j i h : Nat) (hh : h < 2) :
    notices (credit k u r j i h) = [] := by
  apply notices_low
  simp [credit,half,give,Kind.op,MbOp.offset]
  omega
