import Kernels.DeepSeekRouter.Contract
import Proofs.Kit.Value.Final

/-! # What a call leaves for the products and their gather

Every route slot has a packed record and a weight. For each real expert the slots naming
it correspond one-to-one to an initial segment of its tiles. The host receives the token
projection of the inverse and the complete forward map. Numerical conditions belong to
the choice of experts, never to the maps or to safety. The shipped rule narrows the FP32
bias to BF16 before adding it (trtllm_fused_moe_routing_deepseek.cu:160–163). The spacing
on [4,8) is 1/32, often larger than differences among the 256 biases. In DeepSeek-V3
layer 3 the 23 distinct biases become two. D charges that rounding in the margin.
Weights specifies the arithmetic without an error bound. Safety for all-negative-NaN
group sums uses the shared layout premise D-LAY. See choice.md and ordering.md. -/

namespace Lachesis.Router
open Front
open Lachesis.Float (f32)

/-! ## DeepSeek's two cuts -/

/-- The order of FP32 encodings used in the reductions, including +0 above −0. -/
def key (x : Nat) := if x < 2 ^ 31 then x + 2 ^ 31 else 2 ^ 32 - 1 - x

def Ahead (score : Nat → Nat) (i j : Nat) : Prop :=
  key (score i) > key (score j) ∨ (score i = score j ∧ i < j)

/-- Exactly the first n eligible indices in decreasing score order. Ties go to smaller indices. -/
structure Best (n : Nat) (eligible : Nat → Prop) (score : Nat → Nat) (xs : List Nat) : Prop where
  length : xs.length = n
  distinct : xs.Nodup
  valid : ∀ i ∈ xs, eligible i
  order : xs.Pairwise (Ahead score)
  cut : ∀ i ∈ xs, ∀ j, eligible j → j ∉ xs → Ahead score i j

def Plus (x y z : Nat) : Prop := (AluOp.flt .add f32 1 .rn true false).gives [x, y] z
def Times (x y z : Nat) : Prop := (AluOp.flt .mul f32 1 .rn true false).gives [x, y] z
def Narrow (x y : Nat) : Prop :=
  (AluOp.fcvt (.flt f32) Float.bf16 1 1 .rn false false false).gives [x] y

/-- The supplied logit in FP32 bits. A finite BF16 widens by appending sixteen zeros.
The second path takes the appropriate half of an aligned pair within the same row. -/
def logit (g : Gate) (k : KLaunch) (t e : Nat) : Nat :=
  let p := Arr.logits.addr k
  let i := 256 * t + e
  match g with
  | .fp32 => k.word (p + 4 * i)
  | .bf16 => (k.word (p + 4 * (i / 2))).field (2 * (i % 2)) 2 * 65536

def bias (k : KLaunch) (e : Nat) : Nat := k.word (Arr.bias.addr k + 4 * e)

/-- The sigmoid v, narrowed correction b and ranking score s on the actual input words. -/
def Score (x correction v b s : Nat) : Prop :=
  ∃ a z y, Times x 0x3f000000 a ∧ Float.Holds .tanh false [a] z ∧
    (AluOp.flt .fma f32 1 .rn true false).gives [z, 0x3f000000, 0x3f000000] v ∧
    Narrow correction b ∧
    (AluOp.fcvt (.flt Float.bf16) f32 1 1 .rn false false false).gives [b] y ∧ Plus v y s

/-- Normalization uses the unbiased sigmoids. Each lane adds its butterfly partner
at distances 16, 8, 4, 2 and 1. Division has PTX's error allowance. -/
def Weights (g : Gate) (v ids w : Nat → Nat) : Prop :=
  ∃ a : Nat → Nat → Nat,
    (∀ i < 32, a 0 i = if i < 8 then v (ids i) else 0) ∧
    (∀ j < 5, ∀ i < 32, Plus (a j i) (a j (i ^^^ (16 >>> j))) (a (j + 1) i)) ∧
    ∀ i < 8, ∃ p q r, Times (a 0 i) g.scale p ∧ Plus (a 5 i) 0x1e3ce508 q ∧
      Float.Holds (.div false) true [p, q] r ∧ Narrow r (w i)

noncomputable section

def value (x : Nat) : ℝ := ((f32.ex false x).toRat : ℝ)

def Regular (g : Gate) (k : KLaunch) (t : Nat) : Prop :=
  ∀ e < 256, (f32.ex false (logit g k t e)).fin = true ∧
    (f32.ex false (bias k e)).fin = true ∧ |value (bias k e)| ≤ 2 ^ 64

/-- The unrounded rule uses the original correction bias. -/
def exactScore (g : Gate) (k : KLaunch) (t e : Nat) : ℝ :=
  1 / (1 + Real.exp (-value (logit g k t e))) + value (bias k e)

def GroupValue (q : Nat → ℝ) (h : Nat) (v : ℝ) : Prop :=
  IsGreatest {s | ∃ i j : Nat, i / 32 = h ∧ j / 32 = h ∧ i ≠ j ∧ s = q i + q j} v

/-- D may be any bound on the change from rounding the bias, including zero for
exactly representable biases. The two cuts have different tolerances. -/
def Margin (g : Gate) (k : KLaunch) (t : Nat) (b : Nat → Nat) (groups winners : List Nat) : Prop :=
  let q := exactScore g k t
  let delta := fun i => |((Float.bf16.ex false (b i)).toRat : ℝ) - value (bias k i)|
  (∀ i < 256, |value (bias k i)| ≤ 16) →
    (∀ i < 256, delta i ≤ 1 / 32) ∧
    ∃ u : Nat → ℝ, (∀ h < 8, GroupValue q h (u h)) ∧
    ∀ D : ℝ, (∀ i < 256, delta i ≤ D) →
      let d := D + 1 / 4000
      (∀ h ∈ groups, ∀ j < 8, j ∉ groups → u j ≤ u h + 4 * d) ∧
      (∀ i ∈ winners, ∀ j < 256, j / 32 ∈ groups → j ∉ winners → q j ≤ q i + 2 * d)

/-- Four groups by the sum of their two best scores. Eight distinct experts
from their union, selected in rank order, and their corresponding weights. -/
def Chosen (g : Gate) (k : KLaunch) (t : Nat) (ids w : Nat → Nat) : Prop :=
  let winners := (List.range 8).map ids
  ∃ (v b s sums : Nat → Nat) (groups : List Nat),
    (∀ e < 256, Score (logit g k t e) (bias k e) (v e) (b e) (s e)) ∧
    (∀ h < 8, ∃ i j, Best 2 (fun e => e / 32 = h) s [i, j] ∧ Plus (s i) (s j) (sums h)) ∧
    Best 4 (· < 8) sums groups ∧ Best 8 (fun e => e / 32 ∈ groups) s winners ∧
    Weights g v ids w ∧ Margin g k t b groups winners

end

/-! ## What the cluster does with the selected IDs -/

variable (k : KLaunch) (expert : Nat → Nat)

def count (e : Nat) : Nat :=
  ((List.range (8 * rows k)).filter fun i => expert i == e).length

def tilesOf (e : Nat) := (count k expert e + tile k - 1) / tile k
def upTo (e : Nat) := ((List.range e).map (tilesOf k expert)).sum
def first (e : Nat) := upTo k expert e * tile k
def stop (e : Nat) := first k expert e + count k expert e

section
variable {Th Cta Clu E : Type} [Inhabited Cta] {host : HostProgram Clu (Option Nat × Loc)}
  (X : Exec (ids Th Cta Clu (Option Nat × Loc) host) E)

/-- The unique value at the end of coherence. Both launches map the same allocations by id. -/
def Final (x : Arr) (i v : Nat) : Prop :=
  let size := if x = .weight then 2 else 4
  ∃ ls, bytesAt k (x.addr k + size * i) size = some ls ∧
    ∀ y, Ends X (ls.map (none, ·)) y ↔ y = v

/-- The only observable global writes, with bounds in bytes. -/
def Confined (g : Gate) (n : Nat) : Prop :=
  ∀ e l, X.Writes e → ¬ X.IsInit e → X.In e l → X.space l = .global →
    ∃ x : Arr, x ≠ .logits ∧ x ≠ .bias ∧
      ∃ b < x.width g * (match x with
        | .batch | .limit => n
        | .tokenAt => n * tile k
        | _ => x.length k),
        ∃ loc, k.allocLoc 1 (x.addr k + b) = some loc ∧ l = (none, loc)

/-- Slot i is choice i mod 8 of token i / 8. The inverse on live rows is
mathematical. The tensor tokenAt stores its token component alone. -/
structure Routing (g : Gate) (weight place back : Nat → Nat) : Prop where
  selected : ∀ t < rows k, Regular g k t →
    Chosen g k t (fun j => expert (8 * t + j)) (fun j => weight (8 * t + j))
  ids : ∀ t < rows k, (∀ j < 8, expert (8 * t + j) < 256) ∨
    (∀ j < 8, expert (8 * t + j) = 256)
  records : ∀ i < 8 * rows k, weight i < 65536 ∧
    Final k X .packed i (weight i + 65536 * expert i) ∧ Final k X .weight i (weight i)
  forward : ∀ i < 8 * rows k, Final k X .placeOf i (if expert i < 256 then place i else 0xffffffff)
  once : ∀ i < 8 * rows k, expert i < 256 →
    first k expert (expert i) ≤ place i ∧ place i < stop k expert (expert i) ∧ back (place i) = i
  inverse : ∀ e < 256, ∀ p, first k expert e ≤ p → p < stop k expert e →
    back p < 8 * rows k ∧ expert (back p) = e ∧ place (back p) = p ∧ Final k X .tokenAt p (back p / 8)
  padding : ∀ e < 256, ∀ p, stop k expert e ≤ p → p < first k expert (e + 1) →
    Final k X .tokenAt p 0xffffffff
  batches : ∀ e < 256, ∀ j < tilesOf k expert e, let u := upTo k expert e + j
    Final k X .batch u e ∧ Final k X .limit u (min ((u + 1) * tile k) (stop k expert e))
  totals : upTo k expert 256 ≤ capacity k ∧ Final k X .tiles 0 (upTo k expert 256) ∧
    Final k X .padded 0 (first k expert 256)
  scratch : ∀ i < 512, Final k X .scratch i 0
  confined : Confined k X g (upTo k expert 256)

end

end Lachesis.Router
