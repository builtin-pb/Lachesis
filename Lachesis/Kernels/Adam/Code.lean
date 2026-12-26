import Kernels.Adam.Contract
import Kernels.Adam.Flow.Segment

/-!
# The L2 and AdamW paths

Between loop visits, one thread handles a prefix of four indices, 512
elements apart. Each loop loads four values and stores three per active
index. Check five prefix lengths and both outcomes of the back edge in
each loop. Only the counter changes in the live registers.

The bank tracks the integer computations, including both forms of pointer arithmetic,
and preserves the launch scalars across visits.
-/

namespace Lachesis.Adam

open Front Flow

/-- Every CTA gets one chunk, possibly short at the end of the tensor. -/
def count (ℓ : KLaunch) (b : Nat) := min (numel ℓ (slot ℓ b) - first ℓ b) (ℓ.arg 0)

/-- Symbols for the loop counter, special registers and parameter loads. -/
def values (ℓ : KLaunch) (t : Fin ℓ.nctas × Fin ℓ.nthreads) (c : Nat) : Valuation
  | 0 => c
  | 1 => t.1
  | 2 => t.2
  | 3 => ℓ.arg 0
  | 4 => slot ℓ t.1
  | 5 => chunk ℓ t.1
  | 6 => numel ℓ (slot ℓ t.1)
  | j+7 => if j < 4 then ptr ℓ (slot ℓ t.1) j else (ℓ.arg j).field 0 4

def initial : Bindings := [(0,some (.var 1)), (1,some (.lit 512)), (2,some (.var 2))]

/-! ## Entry through the mode test at PCs 37–38 and five more instructions on either arm -/

def blockRow : Term := .binary (.add 64) (.lit 786432) (.unary (.cvt 64 32 false) (.var 1))
def chunkRow : Term := .binary (.add 64) blockRow (.binary (.mulWide 32 false) (.var 1) (.lit 3))
def tensorRow : Term := .binary (.add 64) (.lit 786432) (.binary (.mulWide 32 false) (.var 4) (.lit 8))

def scalar (i : Nat) (v : Value := none) : Transfer :=
  .load (.sp .param) 4 (.lit (262144 * (i+1))) v

def fpArg (i : Nat) : Value := some (.var (i+7))

def pointer (j : Nat) : Transfer :=
  .load (.sp .param) 8 (.disp tensorRow 64 (288*j : Nat)) (some (.var (j+7)))

def params (mode : Nat) : List Transfer :=
  [scalar 0 (some (.var 3)), scalar 6 (fpArg 6), scalar 7 (fpArg 7), scalar 8 (fpArg 8), scalar 9 (fpArg 9), scalar 10 (some (.lit mode)),
   .load (.sp .param) 1 (.disp blockRow 64 1440) (some (.var 4)),
   .load (.sp .param) 4 (.disp chunkRow 64 1760) (some (.var 5)),
   .load (.sp .param) 4 (.disp tensorRow 64 1152) (some (.var 6)),
   pointer 0, pointer 1, pointer 2, pointer 3, scalar 11 (fpArg 11), scalar 5 (fpArg 5), scalar 4 (fpArg 4)]

def start32 : Term := .binary (.mulLo 32) (.var 5) (.var 3)
def start64 : Term := .unary (.cvt 64 32 true) start32
def base (j : Nat) : Term := .binary (.add 64) (.var (j+7)) (.binary (.shl 64) start64 (.lit 2))
def limit (signed : Bool) : Term :=
  .binary (.min 32 signed) (.binary (.sub 32) (.var 6) start32) (.var 3)

def enter : Rules := [(.binary (.setp .lt 32 true) (limit true) (.lit 1), .lit 0)]

/-! ## Four-way unrolled loops, PCs 44–215 (AdamW) and 221–392 (L2) -/

def loopPC (mode : Nat) := if mode = 0 then 221 else 44

/-- Each arm defines its own counter, thread index, decay, beta2 and beta1,
in that order. The other live registers precede the mode test. -/
def live (mode : Nat) : Bindings :=
  let r := if mode = 0 then 178 else 40
  [(5,fpArg 6), (6,fpArg 7), (7,fpArg 8), (8,fpArg 9), (21,some (.var 7)), (23,some start64),
   (30,some (base 1)), (33,some (base 2)), (36,some (base 3)), (37,some (.lit 512)),
   (38,some (limit false)), (r,some (.var 0)), (r+1,some (.var 2)), (r+2,fpArg 11), (r+3,fpArg 5), (r+4,fpArg 4)]

def index : Nat → Term
  | 0 => .binary (.add 32) (.var 0) (.var 2)
  | i+1 => .binary (.add 32) (index i) (.lit 512)

def nextCounter : Term := .binary (.add 32) (.var 0) (.lit 2048)

/-- L2 branches into the first store group on `lt` (%p16). All other
index guards branch over inactive loads or stores on `ge`. -/
def tests (n : Nat) (again : Bool) : Rules :=
  (.binary (.setp .lt 32 true) nextCounter (limit false), .lit again.toNat) ::
  (.binary (.setp .lt 32 true) (index 0) (limit false), .lit (decide (0 < n)).toNat) ::
  (List.range 4).map fun i =>
    (.binary (.setp .ge 32 true) (index i) (limit false), .lit (decide (n ≤ i)).toNat)

def address (i j : Nat) : Term :=
  .disp (if j = 0 then
    .binary (.add 64) (.var 7) (.binary (.shl 64)
      (.binary (.add 64) (.unary (.cvt 64 32 true) (index i)) start64) (.lit 2))
  else
    .binary (.add 64) (base j) (.binary (.mulWide 32 true) (index i) (.lit 4))) 64 0

def tensors (n : Nat) : List Transfer :=
  ((List.range n).flatMap fun i => (List.range 4).map fun j =>
    Transfer.load (.sp .global) 4 (address i j) none) ++
  ((List.range n).flatMap fun i => (List.range 3).map fun j =>
    Transfer.store (.sp .global) 4 (address i (j+1)))

def rebind (c : Term) : Nat → Term
  | 0 => c
  | i+1 => .var (i+1)

def header (mode : Nat) (c : Term) (pc : Nat) (b : Bindings) : Bool :=
  pc == loopPC mode && realizes b (rebind c) (fun _ => true) (live mode)

def finish (mode : Nat) (again : Bool) : Nat → Bindings → Bool :=
  if again then header mode nextCounter else fun pc _ => pc == 393

def entryCheck (d : KDecoded) (mode : Nat) : Bool :=
  Segment.check d.body.toArray (simplify enter) 0 (loopPC mode) (header mode (.lit 0)) 44 0 initial (params mode)

def loopCheck (d : KDecoded) (mode n : Nat) (again : Bool) : Bool :=
  Segment.check d.body.toArray (simplify (tests n again)) 0 393 (finish mode again)
    172 (loopPC mode) (live mode) (tensors n)

end Lachesis.Adam
