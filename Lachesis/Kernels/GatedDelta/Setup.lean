import Kernels.GatedDelta.Contract
import Kernels.GatedDelta.Text

/-! # The launch and its work distribution -/

namespace Lachesis.GatedDelta
open Front

structure Setup (k : KLaunch) (d : KDecoded) : Prop where
  host : Contract k
  admits : k.Admits d
  dec : decodeKernelText text = .ok d

abbrev Thread (k : KLaunch) := Fin k.nctas × Fin k.nthreads
abbrev env (k : KLaunch) (d : KDecoded) (t : Thread k) := (k.prog d).env t
abbrev wp {k : KLaunch} (t : Thread k) : Nat := t.2.val / 32
abbrev ln {k : KLaunch} (t : Thread k) : Nat := t.2.val % 32
abbrev Rec := StepOut Loc

variable (k : KLaunch)

/-- Local task index i of block c. -/
def task (c i : Nat) := c + i * k.nctas
def tasks (c : Nat) := (B k * 32 - 1 - c) / k.nctas + 1
def seqNo (c i : Nat) := task k c i / 32
def headNo (c i : Nat) := task k c i % 32
def rows (b : Nat) := start k (b + 1) - start k b
def chunks (c i : Nat) := 2 * ((rows k (seqNo k c i) + 127) / 128)

/-- The number of 64-row chunks before task i in this block, including padding. -/
def prior (c : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => prior c i + chunks k c i

end Lachesis.GatedDelta
