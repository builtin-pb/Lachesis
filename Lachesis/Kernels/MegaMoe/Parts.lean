import Proofs.Kit.ByLocation
import Kernels.MegaMoe.Trap
import Kernels.MegaMoe.BarX
import Kernels.MegaMoe.Ext

/-! # What the parts of the proof tell each other

The notions in which the parts are stated. Each statement stands in the file of its part. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World

/-- Event `e` is of record `i` of thread `t`: its own, or of an operation that the record started. -/
def Of (W : World k d C) (e : W.E) (t : Thread k) (i : Nat) : Prop := ∃ (i0 : W.E) (j : Nat) (y : Ev Loc), W.H.ev i0 = .own t (t, i) j y ∧ (e = i0 ∨ W.H.issueOf e = some i0)

/-! ## The blocks' farewell to the tasks -/

/-- A line that a thread comes to before its block says on the buffer's second word that all its tasks are done. -/
def Fore (W : World k d C) (t : Thread k) (i : Nat) : Prop :=
  if wp t < 4 then cntL (barLs 1) (W.st t) i = 0 ∧ W.pc t i ∉ barLs 1
  else if wp t < 8 then cntL (barLs 9) (W.st t) i = 0 ∧ W.pc t i ∉ barLs 9
  else cnt (W.st t) 5406 i = 0 ∧ W.pc t i ≠ 5406
/-- A line that a thread comes to after its block has heard so of all blocks: the clearing of the buffer's words, and the copy to the output. -/
def Aft (W : World k d C) (t : Thread k) (i : Nat) : Prop := wp t < 4 ∧ cntL (barLs 1) (W.st t) i = 2 ∨ 8 ≤ wp t ∧ cnt (W.st t) 5419 i = 1

/-! ## The tasks -/

/-- The scheduler tells block `c`, in round `n`, that word `x` of the task is `y`. The words: 0 the kind, 1 or 2 for a task of the first or the second matrix and 0 for the end; 1 the expert; 2 the block of rows, counted from the expert's first; 3 the slice of the matrix, of 16 or of 8; 4 the block of rows, counted from the first expert's; 5 its rows; 6 and 7 the numbers of a row. -/
def Posted (W : World k d C) (c n x y : Nat) : Prop := ∃ (u : Thread k) (iu : Nat), Told8 W c n x y u iu
/-- A task of kind `kd` for slice `s` of block `b` is round `n` of block `c`'s pair. -/
def Job (W : World k d C) (c n kd b s : Nat) : Prop := Posted W c n 0 kd ∧ Posted W c n 4 b ∧ Posted W c n 3 s

/-- The blocks of rows of the experts before expert `e`; of all, with `e = 16`. -/
def blocksTo (k : KLaunch) (C : Call) (e : Nat) : Nat := ((List.range e).map fun x => blk (rowsOf C (rows k) x)).sum


/-! ## The rows of a block of rows, put together

A lane of the first part fetches a row and puts it at a place of the pool; there are 240 places to a block of rows, of which the first are used, as many as the block has rows. Then it adds to the block's word, line 573 or 845: 1, or for the last row what is missing to 240. -/

/-- The place in the pool that a lane has filled when it comes to the add. -/
def place (W : World k d C) (t : Thread k) (i : Nat) : Nat := if W.pc t i = 573 then W.ρ t i 105125 else W.ρ t i 110241

end World

/-! ## Memory

Each class of places is safe by itself: `Exec.Protected` (`Proofs/Kit/ByLocation`) asks that uses of a place, one of which writes, are ordered, or write one number alike; that a read finds a number; and, of a run that ends, that uses from the pair's other block lie in the block's life. -/

/-- An event that writes is no operand's read; so of two writes that premise says that they are not one unit's. -/
theorem not_unit {a b : W.E} (h : W.H.SameUnit a b → (W.H.operand? b).any (· != .acc)) (hw : W.H.Writes b) : ¬W.H.SameUnit a b := fun hu => by
  have := h hu
  cases he : W.H.ev b with
  | init => simp [operand?, acc?, he] at this
  | own t r j y => cases y <;> simp_all [operand?, acc?, Op.operand?, Writes, Op.writes]
  | unit i x => obtain ⟨_, o⟩ := x; cases o <;> simp_all [operand?, acc?, Op.operand?, Writes, Op.writes]

/-- What is asked of place `l`. -/
abbrev Safe (W : World k d C) (l : Loc) : Prop := W.H.Protected l ((k.prog d).Complete W.runs)
/-- What is asked of the bytes from `lo` to `hi` of the buffer. -/
def SafeBuf (W : World k d C) (lo hi : Nat) : Prop := ∀ o l, lo ≤ o → o < hi → k.allocLoc 1 (bufA k + o) = some l → Safe W l
/-- And of the bytes from `lo` to `hi` of each block's shared array. -/
def SafeSm (W : World k d C) (lo hi : Nat) : Prop := ∀ c o, lo ≤ o → o < hi → Safe W (sm c o)

/-- A use from before the block's last barrier but one of its warps 0 to 3 and 8 to 15 (line 577 and 5430): the bytes below 65,536 are used again after it, for the copy to the output. -/
def Old (W : World k d C) (e : W.E) : Prop := ∃ t i, W.Of e t i ∧ cnt (W.st t) 5430 i = 0
/-- **What is asked of a byte below 65,536 for its first use**: as `Protected`, of the uses from before that barrier, and that all of them are over for whoever is past it. -/
structure SafeOld (W : World k d C) (c o : Nat) : Prop where
  /-- A use is no barrier's, writes a number, and is defined if it reads one. -/
  data : ∀ {e}, Old W e → W.H.IsMemOp e → W.H.In e (sm c o) → W.H.obj e = false ∧ (∀ op ∈ W.H.acc? e, (W.H.Reads e → ∃ n, W.H.rv e = .num n) → op.2.defined) ∧ (W.H.Writes e → (W.H.Reads e → ∃ n, W.H.rv e = .num n) → ∃ n, W.H.wv e = .num n)
  order : ∀ {a b}, Old W a → Old W b → a ≠ b → W.H.Writes a → W.H.IsMemOp b → W.H.In a (sm c o) → W.H.In b (sm c o) → (W.H.SameUnit a b → (W.H.operand? b).any (· != .acc)) → W.H.AtomicWith a b ∨ W.H.Cause a b ∨ W.H.Cause b a ∨ W.H.SameWrite a b
  cover : ∀ {e}, Old W e → W.H.Reads e → W.H.In e (sm c o) → ∃ x, Old W x ∧ W.H.Writes x ∧ ¬W.H.IsInit x ∧ W.H.In x (sm c o) ∧ x ≠ e ∧ W.H.Cause x e
  life : (k.prog d).Complete W.runs → ∀ {e}, Old W e → W.H.Remote e (sm c o) → W.H.InLifetime c e
  over : ∀ {a e : W.E} {t : Thread k} {i j : Nat} {y : Ev Loc}, Old W a → W.H.IsMemOp a → W.H.In a (sm c o) → t.1.val = c → 8 ≤ wp t → cnt (W.st t) 5430 i = 1 → W.H.ev e = .own t (t, i) j y → W.H.tcgen05 e = false → W.H.BaseCause a e

end Lachesis.MegaMoe
