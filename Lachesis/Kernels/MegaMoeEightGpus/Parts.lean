import Kernels.MegaMoeEightGpus.Rooms
import Kernels.MegaMoeEightGpus.Base
import Kernels.MegaMoeEightGpus.BarT
import Kernels.MegaMoeEightGpus.ArithPlace

/-! # What the parts of the proof tell each other

The notions in which the parts are stated, but for the tasks (`PartsJob`) and what is asked of memory (`Rooms`). Each statement stands in the file of its part. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec

variable {k : Job} {C : Calls} {W : World k C}

/-- How many rows come for the rank's expert `e` in the launch's call, from all ranks. -/
def rowsFor (k : Job) (C : Calls) (e : Nat) : Nat := ∑ s : Fin 8, C.sent k.j s k.r e
/-- The blocks of rows of the experts before expert `e`; of all, with `e = 48`. -/
def blocksTo (k : Job) (C : Calls) (e : Nat) : Nat := Arith.off (rowsFor k C) e

namespace World

/-- Event `e` is of record `i` of thread `t`: its own, or of an operation that the record started. -/
def Of (W : World k C) (e : W.E) (t : Thread k) (i : Nat) : Prop := ∃ (i0 : W.E) (j : Nat) (y : Ev Loc), W.H.ev i0 = .own t (t, i) j y ∧ (e = i0 ∨ W.H.issueOf e = some i0)

/-! ## The blocks' farewell to the tasks -/

/-- A line that a thread comes to before its block says on the buffer's second word that all its tasks are done. -/
def Fore (W : World k C) (t : Thread k) (i : Nat) : Prop :=
  if wp t < 4 then cntL (barLs 1) (W.st t) i = 0 ∧ W.pc t i ∉ barLs 1
  else if wp t < 8 then cntL (barLs 9) (W.st t) i = 0 ∧ W.pc t i ∉ barLs 9
  else cnt (W.st t) 5777 i = 0 ∧ W.pc t i ≠ 5777
/-- A line that a thread comes to after its block has heard so of all blocks: the clearing of the buffer's words, and the adding up of the results. -/
def Aft (W : World k C) (t : Thread k) (i : Nat) : Prop := wp t < 4 ∧ cntL (barLs 1) (W.st t) i = 2 ∨ 8 ≤ wp t ∧ cnt (W.st t) 5787 i = 1

/-! ## The rows of a block of rows, put together

A lane of the first part fetches a row and puts it at a place of the ring; there are 192 places to a block of rows, of which the first are used, as many as the block has rows. Then it adds to the block's word, line 776: 1, or for the last row what is missing to 192. -/

/-- The number of a row's place in the ring (630). -/
def placeT : Term := .binary (.min 32 false) (.ternary (.madLo 32) (.binary (.add 32) (.var 5100) (.var 106403)) (.lit 192) (.binary (.sub 32) (.binary (.sub 32) (.var 105889) (.var 106402)) (.binary (.mulLo 32) (.var 5100) (.var 106912)))) (.lit 840959)
/-- The place in the ring that a lane has filled when it comes to the add. -/
def place (W : World k C) (t : Thread k) (i : Nat) : Nat := placeT.eval (W.ρ t i)

end World

/-! ## Shared memory that is used twice -/

/-- A use from before the last barrier but one of the block's warps 0 to 3 and 8 to 15 (784 and 5803): the bytes below 114,688 are used again after it, to add up the results. -/
def Old (W : World k C) (e : W.E) : Prop := ∃ t i, W.Of e t i ∧ cnt (W.st t) 5803 i = 0
/-- **What is asked of a byte below 114,688 for its first use**: as `Protected`, of the uses from before that barrier, and that all of them are over for whoever is past it. -/
structure SafeOld (W : World k C) (c o : Nat) : Prop where
  /-- A use is no barrier's, writes a number, and is defined if it reads one. -/
  data : ∀ {e}, Old W e → W.H.IsMemOp e → W.H.In e (sm k c o) → Plainly W e
  order : ∀ {a b}, Old W a → Old W b → a ≠ b → W.H.Writes a → W.H.IsMemOp b → W.H.In a (sm k c o) → W.H.In b (sm k c o) → ¬W.H.SameUnit a b → W.H.AtomicWith a b ∨ W.H.Cause a b ∨ W.H.Cause b a ∨ W.H.SameWrite a b
  cover : ∀ {e}, Old W e → W.H.Reads e → W.H.In e (sm k c o) → ∃ x, Old W x ∧ W.H.Writes x ∧ ¬W.H.IsInit x ∧ W.H.In x (sm k c o) ∧ x ≠ e ∧ W.H.Cause x e
  life : k.prog.Complete W.X.all → ∀ {e}, Old W e → W.H.Remote e (sm k c o) → W.H.InLifetime (k.κ.val, c) e
  over : ∀ {a e : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc}, Old W a → W.H.IsMemOp a → W.H.In a (sm k c o) → t.1.val = c → 8 ≤ wp t → cnt (W.st t) 5803 i = 1 → W.H.ev e = .own t (t, i) j y → W.H.tcgen05 e = false → W.H.BaseCause a e

end Lachesis.MegaMoeEightGpus
