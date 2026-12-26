import Kernels.MegaMoeEightGpus.World
import Kernels.MegaMoeEightGpus.OrderOpening
import Proofs.Kit.ByLocation

/-!
# Places of global memory, and what one launch shows of them

A byte of global memory is known by its memory and offset, whoever names it: memories 0 to 7 are the ranks' buffers, the others a launch's own tensors. Other launches use the buffers too. So of a buffer's byte a launch shows only that its own uses are in order (`Neat`), and what others leave there it takes as given: `Stands` says what the calls before have left. What launches do to one another is put together in `Order…` (a rank's calls), `Ranks…` (the words between ranks) and `Between…`. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Exec

/-- Byte `o` of rank `q`'s buffer, and byte `o` of the launch's own tensor `x`. -/
def bufOf (q o : Nat) : Loc := (none, .heap q o)
def tenOf (k : Job) (x : Arr) (o : Nat) : Loc := (none, .heap (MegaMoeEightGpus.own (kernel k.j k.r) x.nth) o)
/-- Byte `o` of its own rank's buffer. -/
abbrev buf (k : Job) (o : Nat) : Loc := bufOf k.r o

variable {k : Job} {C : Calls}

namespace World
/-- An event of the launch: a thread's own, or of an operation that one of its threads started. -/
def Mine (W : World k C) (e : W.E) : Prop := ∃ t : Thread k, W.H.thOf e = some (k.th t)
end World

/-- A use of a place that holds data: no barrier's, it writes a number, and is defined if it reads one. -/
def Plainly (W : World k C) (e : W.E) : Prop :=
  W.H.obj e = false ∧ (∀ op ∈ W.H.acc? e, (W.H.Reads e → ∃ n, W.H.rv e = .num n) → op.2.defined) ∧ (W.H.Writes e → (W.H.Reads e → ∃ n, W.H.rv e = .num n) → ∃ n, W.H.wv e = .num n)

/-- **The launch's own uses of a byte of global memory are in order**: each a use of data, and of two, one of which writes, one comes before the other, or both are atomic, or both write the same number. -/
structure Neat (W : World k C) (l : Loc) : Prop where
  data : ∀ {e}, W.Mine e → W.H.IsMemOp e → W.H.In e l → Plainly W e
  order : ∀ {a b}, W.Mine a → W.Mine b → a ≠ b → W.H.Writes a → W.H.IsMemOp b → W.H.In a l → W.H.In b l → ¬W.H.SameUnit a b → W.H.AtomicWith a b ∨ W.H.Cause a b ∨ W.H.Cause b a ∨ W.H.SameWrite a b

/-- Nobody but a line that is only a load, or a copy's source, touches it. -/
def Unwritten (W : World k C) (l : Loc) : Prop := ∀ {e}, W.Mine e → W.H.In e l → W.H.Data e ∧ ¬W.H.Writes e

/-- **What the launch finds in its rank's buffer**: the `n` bytes from `o` on hold the number `v` when the call begins; for each there is the write that left it (`Opening`), before all that the launch does there. -/
def Stands (W : World k C) (o n v : Nat) : Prop := ∀ b < n, ∃ z, Opening W.X k.j k.r (buf k (o + b)) (v / 256 ^ b % 256) z

/-- **The rank's private words as a call finds them**: as `after` the calls before (`Claim.lean`), but for the words that ranks write in each other's memory (128 to 192, 17152 to 20224, 33536 to 33920, 21140224 to 47682304; 20 and 24), whose rounds are told by `Ranks…`. -/
structure Opened (W : World k C) : Prop where
  grid : Stands W 0 4 (2 ^ 31 * ((C.before + k.j) % 2))
  grid' : Stands W 4 4 (2 ^ 31 * ((C.before + k.j) % 2))
  calls : Stands W 16 4 ((C.before + k.j) % 2 ^ 32)
  zeros : ∀ o : Nat, 28 ≤ o → o < 128 ∨ 768 ≤ o ∧ o < 17152 ∨ 37632 ≤ o ∧ o < 21140224 → Stands W o 1 0

end Lachesis.MegaMoeEightGpus
