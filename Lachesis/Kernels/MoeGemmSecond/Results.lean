import Kernels.MoeGemmSecond.Contract
import Proofs.Kit.Value.Final

/-!
# What the kernel computes

At the end of every complete run the output holds, for each token of each expert, the token's product with the expert's 7,168 rows of weight. The product is `product`, a function of the bytes that the host gave: the tensor cores add 32 terms at a time to a running sum, each term a number of the token times a number of the row of weight times their two scales (`sum`), and the sum of all 2,048 is rounded to bf16. An addition is not exact: every term and the running sum are first cut to 25 bits below the largest exponent among them, and the result is cut to single precision (`Numerics.dot`).

**Who reads it.** DeepEP's `low_latency_combine`, called by vLLM once the experts are done (`fused_moe/prepare_finalize/deepep_ll.py`, `_finalize`): it sends back, for each token that came in, the row of its expert where the token lay, so of expert `g` the rows below `count g`, all 7,168 columns, as `(32, M, 7168)` packed bf16. The next step of the model reads the weights and their scales again. `Confined` says so of them and of the counts: nothing but the output is written, and by `Contract.apart` nothing of theirs lies there.

**The rows behind an expert's count.** The kernel works in tiles of 128 tokens, so it also computes the rows from `count g` to `tiled g`, by the same rule, from whatever the token buffer holds there: with zeros there (`host.md`, `activation.patch`) they end as zeros where the weights and the scales are finite. `Result` states them with the others. The rows from `tiled g` to `M` keep what they held before. The reader reads neither.

**What a run may choose.** Where a number that is infinite or not a number enters an element's sum, PTX does not say what the tensor cores give, and the model takes any value (D37): there `product` is `none`, and `Result` says only that the element ends as some one 16-bit value, itself perhaps a NaN. It is so for each element by itself: a NaN in a token or its scales spoils that token's row, one in a row of weight or its scales that column for all of the expert's tokens, and nothing else. Elsewhere the run chooses nothing: not the block that works a tile, nor the order of the tiles, shows in the output. A sum is cut to single precision, and is infinite only where it is past the largest number after that; at the last 32 terms that infinity is the result, before them the element is any value. A sum that single precision holds is then rounded to bf16, and ends as an infinity only where the rounded number is past the largest bf16.
-/

namespace Lachesis.MoeGemmSecond
open Front
open Lachesis.Float (e4m3 f32 bf16)

section
variable (k : KLaunch)

/-! ## The numbers that the host gave -/

/-- The byte that the host wrote at address `a`; 0 where it wrote none, which `Contract` excludes for all that is read here. -/
def byteAt (a : Nat) : Nat := (((k.allocs.find? fun A => A.base ≤ a ∧ a < A.base + A.size).bind fun A => A.init (a - A.base)).map Fin.val).getD 0

/-- The address of byte `b` of a matrix's element at a row and a column, and what the host wrote there. -/
def Mat.addr (m : Mat) (row col b : Nat) : Nat := m.base k + row * m.pitch k + m.elem * col + b
def Mat.byte (m : Mat) (row col b : Nat) : Nat := byteAt k (m.addr k row col b)

/-- Expert `g`'s token `m` and row `n` of its weight, at place `i` of 2,048: FP8 (`e4m3`). -/
def tokenAt (g m i : Nat) : Nat := Mat.tokens.byte k (g * M k + m) i 0
def weightAt (g n i : Nat) : Nat := Mat.weights.byte k (g * 7168 + n) i 0

/-- The scale of the token's, or of the row's, `j`-th 128 numbers: a power of two (`.ue8m0`), four to a word. -/
def tokenScale (g m j : Nat) : Nat := Mat.tokenScales.byte k (4 * g + j / 4) m (j % 4)
def weightScale (g n j : Nat) : Nat := Mat.weightScales.byte k (4 * g + j / 4) n (j % 4)

/-! ## The product -/

/-- The B300's `tcgen05.mma` of FP8 numbers with a scale for each 32 of them. -/
def path : Numerics.Key := { instr := .tc, a := e4m3, b := e4m3, d := f32, k := 32, arch := Env.b300, scale := some (.ue8m0, 32) }

/-- The `q`-th 32 of a row's numbers. -/
def chunk (row : Nat → Nat) (q : Nat) : { xs : List Nat // xs.length = path.k } := ⟨(List.range 32).map fun i => row (32 * q + i), Numerics.operand_length⟩

/-- **The running sum** of token `m` and row `n` over their first `32 q` numbers, in single precision: the tensor cores add 32 scaled products at a time to it, each cut to 25 bits below the largest (`Numerics.dot`, as measured), and a scale serves four times. -/
def sum (g m n : Nat) : Nat → Option Nat
  | 0 => some 0
  | q + 1 => (sum g m n q).bind (Numerics.dot path Numerics.blackwell [weightScale k g n (q / 4)] [tokenScale k g m (q / 4)] (chunk (weightAt k g n) q) (chunk (tokenAt k g m) q))

/-- **The element for token `m` and row `n`**: the sum over all 2,048 numbers, rounded to the nearest bf16, to even between two. None where a number that is not finite entered the sum. -/
def product (g m n : Nat) : Option Nat := (sum k g m n 64).bind fun s => bf16.round .rn false false (f32.ex false s)

/-! ## What a run leaves -/

variable {E : Type} (G : Exec (ids (Fin k.nctas × Fin k.nthreads) Nat Nat Loc) E)

/-- **What a complete run leaves**: each element of each expert's tiles ends as one value, the product wherever there is one. -/
def Result : Prop := ∀ g < 32, ∀ m < tiled k g, ∀ n < 7168, ∃ ls w, bytesAt k (Mat.out.addr k (g * M k + m) n 0) 2 = some ls ∧
  (∀ v, Ends G ls v ↔ v = w) ∧ ∀ v, product k g m n = some v → w = v

/-- **Nothing else is written** in global memory: not even by a run that is stopped. -/
def Confined : Prop := ∀ e l, G.Writes e → ¬G.IsInit e → G.In e l → l.ByteAt none →
  ∃ g < 32, ∃ m < tiled k g, ∃ n < 7168, ∃ b < 2, k.allocLoc 1 (Mat.out.addr k (g * M k + m) n b) = some l
end

/-- **What the kernel computes**, on every launch that the contract admits: of whatever its threads issue, as `Prog.Safe` judges it. -/
def Results : Prop := ∀ (k : KLaunch) (d : KDecoded), decodeKernelText text = .ok d → Contract k → k.Admits d →
  ∀ runs, (k.prog d).Issued runs → ∀ (E : Type) (G : Exec _ E), (k.prog d).Executes runs G → G.Admitted →
    Confined k G ∧ ((k.prog d).Complete runs → Result k G)

end Lachesis.MoeGemmSecond
