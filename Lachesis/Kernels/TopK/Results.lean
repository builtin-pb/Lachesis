import Kernels.TopK.Claim
import Proofs.Kit.Value.Final

/-!
# What the kernel leaves

vLLM scores every token that a request has so far and asks this kernel for the 2,048 best of each row; the attention then reads only those (`host.md`).

`Picked` is one run's outcome: **each row of `output` holds distinct indices of the row's scores, 2,048 of them or all if there are no more, then -1, and no score left out is greater than one that is taken.** `Confined` says that the launch writes nothing in global memory but `output` and the first `rows` times 16 KiB of the workspace. So the scores and the lengths stay as they are.

**The order of scores** is the numbers' order, +0 and -0 alike, with a NaN above every number and all NaNs alike, as `torch.topk` has it. So a NaN among a row's scores is picked before any number: the kernel does not guard against a broken score.

**What the run may choose**, and a caller must not rely on:
- *Which of equal scores are taken*, where not all of them fit: often those that a thread happens to count first. Two runs on the same scores may differ, on two GPUs too, and with 16-bit scores equal ones at the margin are common. vLLM's test says of them that "any index may win" (`tests/kernels/test_top_k_per_row.py`).
- *The order of the indices in a row.* It is not the scores' order nor the tokens'. No reader needs one: each index is turned into a cache slot by itself. Some read only as many as are valid (`flashmla_sparse.py`, `topk_length`), so the -1s must come last, as `output` says.

**Not said:** anything of a launch with a row of more than 2^19 scores, which the contract keeps out; what the workspace holds at the end; and anything of the text as shipped: with the edits, NaNs are above all numbers by PTX's own words, no longer by what the assembler makes of a conversion, and each store to the output is checked against its 2,048 places (`host.md`, The text). With `claim`, which gives each launch a run that comes to its end, the statement is about something that happens.
-/

namespace Lachesis.TopK
open Front Lachesis.Float

section
variable (k : KLaunch)

/-- How many scores row `r` has: none if its length is negative. -/
def len (r : Nat) : Nat := if length k r < 2 ^ 31 then length k r else 0

/-- Score `i` of row `r`, a BF16 number's 16 bits: the low or the high half of a word. -/
def score (r i : Nat) : Nat := k.word (Arr.scores.addr k + r * (2 * stride k) + 4 * (i / 2)) / 65536 ^ (i % 2) % 65536

/-- Score `a` is no greater than `b`: less or equal as numbers, or `b` is a NaN. -/
def NoMore (a b : Nat) : Prop := (bf16.ex false a).cmp (bf16.ex false b) ∈ [some .lt, some .eq] ∨ bf16.ex false b = .nan false

variable {E : Type} (G : Exec (ids (Fin k.nctas × Fin k.nthreads) Nat Nat Loc) E)

/-- At the end, word `i` of row `r` of the output holds `v`, and no other number. -/
def Final (r i v : Nat) : Prop := ∃ ls, bytesAt k (Arr.output.addr k + 4 * (2048 * r + i)) 4 = some ls ∧ ∀ w, Ends G ls w ↔ w = v

/-- **What a run leaves**, `pick r i` being the index that it writes at place `i` of row `r`. The number `2 ^ 32 - 1` is the kernel's -1. -/
structure Picked (pick : Nat → Nat → Nat) : Prop where
  /-- As many indices as the row has scores, 2,048 at most, and -1 in the places behind. -/
  output : ∀ r < rows k, ∀ i < 2048, Final k G r i (if i < len k r then pick r i else 2 ^ 32 - 1)
  /-- They are indices of the row, no two alike. -/
  own : ∀ r < rows k, Set.MapsTo (pick r) (Set.Iio (min 2048 (len k r))) (Set.Iio (len k r))
  once : ∀ r < rows k, Set.InjOn (pick r) (Set.Iio (min 2048 (len k r)))
  /-- A score left out is no greater than any that is taken. -/
  best : ∀ r < rows k, ∀ j < len k r, (∀ i < 2048, pick r i ≠ j) → ∀ i < 2048, NoMore (score k r j) (score k r (pick r i))

/-- **Nothing else is written** in global memory, not even by a run that is stopped: each byte written is one of the output's or of the workspace's. -/
def Confined : Prop := ∀ e l, G.Writes e → ¬G.IsInit e → G.In e l → l.ByteAt none → ∃ x ∈ [Arr.output, .workspace], ∃ j < x.size k, k.allocLoc 1 (x.addr k + j) = some l

end

/-- **What the kernel computes**, on every launch that the contract admits: of whatever its threads issue, as `Prog.Safe` judges it. -/
def Results : Prop := ∀ (k : KLaunch) (d : KDecoded), decodeKernelText text = .ok d → Contract k → k.Admits d →
  ∀ runs, (k.prog d).Issued runs → ∀ (E : Type) (G : Exec _ E), (k.prog d).Executes runs G → G.Admitted →
    Confined k G ∧ ((k.prog d).Complete runs → ∃ pick, Picked k G pick)

end Lachesis.TopK
