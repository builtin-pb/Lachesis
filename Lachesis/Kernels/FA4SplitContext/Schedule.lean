import Kernels.FA4SplitContext.Contract

/-! # Counts computed by prepare and ticket indices used by forward -/

namespace Lachesis.FA4SplitContext.Call
open Lachesis.Float (f32)
variable (c : Call)

def m (b : Nat) := (c.nq b + 127) / 128
def n (b : Nat) := (c.nk b + 63) / 64
def work := ((List.range c.batch).map fun b => c.m b * c.n b).sum

/-- Scheduler lines 137–146, including the bias in the FMA. The factors
compared at line 139 are positive floats in encoding order. -/
def quota (work : Nat) : Nat :=
  let cv := fun x => (AluOp.fcvt (.int 32 true) f32 1 1 .rn false false false).apply [x]
  let op := fun o => (AluOp.flt o f32 1 .rn false false).apply
  let sm := cv 148
  let factor := max 0x3f8ccccd (op .fma [sm, 0x3c000000, 0x3a83126f])
  let load := op .mul [op .mul [factor, cv work], 0x41800000]
  max 1 (fltInt 32 true f32 .rz false (op .div [load, sm])).toNat

def count (b : Nat) : Nat :=
  let t := quota c.work
  max 1 (min c.splits ((c.n b + t - 1) / t))

def width (b d : Nat) := (c.n b + d - 1) / d

def piece (b d s : Nat) : Finset Nat :=
  let width := 64 * c.width b d
  Finset.Ico (s * width) (min (c.nk b) ((s+1) * width))

/-- The scan counts whole pairs of 128-row stages. Row tiles vary fastest. -/
def tickets (b : Nat) :=
  ((List.range b).map fun j => 16 * c.count j * ((c.nq j + 255) / 256)).sum

def owner (b i h s : Nat) :=
  c.tickets b + (h * c.count b + s) * ((c.nq b + 255) / 256) + i / 256

end Lachesis.FA4SplitContext.Call
