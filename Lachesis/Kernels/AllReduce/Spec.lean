import Kernels.AllReduce.Contract
import Mathlib

/-!
# What the calls compute and how far the results lie from the exact sum and norm

For a row with the eight summands `x₀ ... x₇`, one on each rank, and on rank `r` the residual stream `ρ` and the norm's weight `γ`, a call leaves on rank `r`

    y = x₀ + ... + x₇ + ρ,    w = γ · y / √(mean(y²) + ε),   ε = 1e-6,

number by number, 7,168 numbers a row.

* **`Row`** says how both are made, instruction by instruction, from the numbers that the call finds in its tensors. The sum is made once, by one rank, in the order of the ranks, so all eight ranks go on from the same bits. It is a relation, not a function, since rounding of NaNs and the approximate instructions may leave several results. Each thread computes its own scale. If the sum of squares is nonfinite, the model leaves `div.approx` unrestricted.
* **`Close`** bounds the distance of both from the exact ones, reckoned over the reals, where the inputs are finite and moderate. The bound includes all three bf16 roundings, on the sum, on adding the residual and on the weighted output. Where the residual cancels the sum, the estimate still accounts for the sizes of the summands.
* **`Output`** counts one store per result byte in that call's norm. Another call may reuse that memory. It also specifies the final turn, every four-byte marker outside the last dirty prefixes, and the full set of permitted global destinations.
-/

namespace Lachesis.AllReduce
open Front
open Lachesis.Float (f32 bf16)

/-! ## The arithmetic, instruction by instruction

Each is a relation on bits, since PTX leaves a NaN's bits open. Sums and products of f32 numbers take a subnormal number for zero, and give zero for one (`.ftz`). -/

def Widen (x y : Nat) : Prop := (AluOp.fcvt (.flt bf16) f32 1 1 .rn false false false).gives [x] y
def Narrow (x y : Nat) : Prop := (AluOp.fcvt (.flt f32) bf16 1 1 .rn false false false).gives [x] y
def Plus (x y z : Nat) : Prop := (AluOp.flt .add f32 1 .rn true false).gives [x, y] z
def Times (x y z : Nat) : Prop := (AluOp.flt .mul f32 1 .rn true false).gives [x, y] z
/-- Two bf16 numbers added, rounded once. -/
def PlusHalf (x y z : Nat) : Prop := (AluOp.flt .add bf16 1 .rn false false).gives [x, y] z

/-- 7168, and 1e-6 rounded, as f32. -/
def width : Nat := 0x45E00000
def epsilon : Nat := 0x358637BD

/-- A number as it is sent: 0 for -0.0, which stands for an empty slot. -/
def sent (v : Nat) : Nat := if v = 2 ^ 15 then 0 else v

/-- **Numbers added in f32**, one after another, to zero. -/
inductive Added : List Nat → Nat → Prop
  | nil : Added [] 0
  | snoc {vs v s a t} : Added vs s → Widen v a → Plus a s t → Added (vs ++ [v]) t

/-- **The sum of the eight ranks' numbers**, as every rank gets it. -/
def Summed (vs : List Nat) (v : Nat) : Prop := ∃ s t a, Added (vs.map sent) s ∧ Plus s 0 t ∧ Narrow t a ∧ v = sent a

/-- The squares of numbers added, one after another, to zero: what one thread does with its eight. -/
inductive Squared : List Nat → Nat → Prop
  | nil : Squared [] 0
  | snoc {ys y s a b t} : Squared ys s → Widen y a → Times a a b → Plus s b t → Squared (ys ++ [y]) t

/-- 32 numbers added as a warp does it: each to the one 16 places on, the 16 sums each to the one 8 places on, and so on. -/
inductive Folded : List Nat → Nat → Prop
  | one {a} : Folded [a] a
  | half {as bs cs v} : as.length = bs.length → cs.length = as.length → (∀ i < as.length, Plus (as.getD i 0) (bs.getD i 0) (cs.getD i 0)) → Folded cs v → Folded (as ++ bs) v

/-- **The sum of a row's squares**: by threads, by warps, and over the 28 warps. -/
def Power (y : Nat → Nat) (s : Nat) : Prop :=
  ∃ thread warp : Nat → Nat, (∀ i < 896, Squared ((List.range 8).map fun k => y (8 * i + k)) (thread i)) ∧
    (∀ i < 28, Folded ((List.range 32).map fun k => thread (32 * i + k)) (warp i)) ∧ Folded ((List.range 32).map fun i => if i < 28 then warp i else 0) s

/-- **A normed number**, from the sum `s` of the row's squares, the number `y` and its weight `γ`: `(γ + 0) y / √(s / 7168 + ε)`. -/
def Normed (s y γ w : Nat) : Prop :=
  ∃ m e q a g b c d, Float.Holds (.div false) true [s, width] m ∧ Plus m epsilon e ∧ Float.Holds .rsqrt true [e] q ∧
    Widen γ a ∧ Plus 0 a g ∧ Widen y b ∧ Times g b c ∧ Times q c d ∧ Narrow d w

/-! ## The exact numbers, and the bound -/

/-- The numbers of one row that a rank's result depends on, as bits: the eight ranks' summands, the rank's residual and its weight. -/
structure Inputs where
  shard (q h : Nat) : Nat
  residual (h : Nat) : Nat
  gamma (h : Nat) : Nat

namespace Inputs
variable (G : Inputs)

noncomputable section
open Finset

/-- The real number that bits `v` stand for. -/
def value (f : Float.Fmt) (v : Nat) : ℝ := ((f.ex false v).toRat : ℝ)
def ε : ℝ := value f32 epsilon

/-- **Exactly**: the new residual stream, the root over the row, and the normed number. -/
def y (h : Nat) : ℝ := (∑ q ∈ range 8, value bf16 (G.shard q h)) + value bf16 (G.residual h)
def root : ℝ := √((∑ h ∈ range 7168, G.y h ^ 2) / 7168 + ε)
def w (h : Nat) : ℝ := value bf16 (G.gamma h) * G.y h / G.root

/-- The summands' total size. -/
def bulk (h : Nat) : ℝ := ∑ q ∈ range 8, |value bf16 (G.shard q h)|
/-- **How far a run may be from each of these.** The sum of the ranks' numbers, eight additions in f32 and a rounding to bf16; then the residual added and rounded. -/
def offSum (h : Nat) : ℝ := |∑ q ∈ range 8, value bf16 (G.shard q h)| / 2 ^ 8 + G.bulk h / 2 ^ 20 + 1 / 2 ^ 120
def offY (h : Nat) : ℝ := |G.y h| / 2 ^ 8 + 257 / 256 * G.offSum h + 1 / 2 ^ 134
/-- The root moves by at most the root mean square of the row's errors. -/
def offRoot : ℝ := √((∑ h ∈ range 7168, G.offY h ^ 2) / 7168)
/-- The normed number, before the norm's own arithmetic; then with it: a dozen roundings in f32, and one to bf16. -/
def offExact (h : Nat) : ℝ := |value bf16 (G.gamma h)| / max √ε (G.root - G.offRoot) * (G.offY h + |G.y h| * G.offRoot / G.root)
def offW (h : Nat) : ℝ := G.offExact h + (|G.w h| + G.offExact h) * (1 / 2 ^ 8 + 1 / 2 ^ 18) + 1 / 2 ^ 114

/-- **What the bound asks of a row**: finite numbers, none so large that a square might leave f32's range. -/
structure Moderate : Prop where
  finite : ∀ h < 7168, (∀ q < 8, (bf16.ex false (G.shard q h)).fin = true) ∧ (bf16.ex false (G.residual h)).fin = true ∧ (bf16.ex false (G.gamma h)).fin = true
  room : ∀ h < 7168, G.bulk h + |value bf16 (G.residual h)| ≤ 2 ^ 50 ∧ |value bf16 (G.gamma h)| ≤ 2 ^ 50

end
end Inputs

/-! ## What a run leaves -/

section
variable (S : Launches) (C : Calls) {Th Cta Clu E : Type} [Inhabited Cta] {host : HostProgram Clu (Option Nat × Loc)} (X : Exec (ids Th Cta Clu (Option Nat × Loc) host) E)

/-- Byte `b` of memory `m`, for every launch that maps it. -/
def byte (m b : Nat) : Option Nat × Loc := (none, .heap m b)

/-- Event `e` is a write of launch `k` to byte `l`, and what it writes there. -/
def Stores (k : Nat) (e : E) (l : Option Nat × Loc) : Prop := X.Writes e ∧ ¬X.IsInit e ∧ X.launchAt e = k ∧ X.In e l
def At (e : E) (l : Option Nat × Loc) (y : Nat) : Prop := ∃ i v, (X.fp e)[i]? = some l ∧ X.wv e = .num v ∧ bits v (8 * i) 8 = y

/-- **Launch `k` leaves the byte `y`** at `b` of memory `m`. -/
def Gives (k m b y : Nat) : Prop := ∃ e, Stores X k e (byte m b) ∧ At X e (byte m b) y

/-- Call `i` writes byte `b` of memory `m`, on rank `r`. -/
def Covers (i r m b : Nat) : Prop := ∃ n x, C.rows[i]? = some n ∧ x.Written ∧ C.tensor i r x = m ∧ b < x.size n

/-- **What call `j` finds** in byte `b` of its tensor `x` on rank `r`: what the last call before it that writes there has left, or else what was there from the start. -/
def Finds (j r : Nat) (x : Arr) (b y : Nat) : Prop :=
  (∃ i < j, Covers C i r (C.tensor j r x) b ∧ (∀ i', i < i' → i' < j → ¬Covers C i' r (C.tensor j r x) b) ∧ Gives X (norm i r) (C.tensor j r x) b y) ∨
    (∀ i < j, ¬Covers C i r (C.tensor j r x) b) ∧ (S.init (C.tensor j r x) b).map Fin.val = some y

/-- Number `q` of a tensor, two bytes, by what stands in its bytes. -/
def Number (stands : Nat → Nat → Prop) (q v : Nat) : Prop := v < 2 ^ 16 ∧ ∀ b < 2, stands (2 * q + b) (v / 256 ^ b % 256)

/-- What call `j` finds as the inputs of row `t` on rank `r`. -/
structure Reads (j r t : Nat) (G : Inputs) : Prop where
  shard : ∀ q < 8, ∀ h < 7168, Number (Finds S C X j q .shard) (7168 * t + h) (G.shard q h)
  residual : ∀ h < 7168, Number (Finds S C X j r .residual) (7168 * t + h) (G.residual h)
  gamma : ∀ h < 7168, Number (Finds S C X j r .gamma) h (G.gamma h)

/-- What it leaves in row `t` of the tensor `x` that it writes. -/
def Leaves (j r t : Nat) (x : Arr) (v : Nat → Nat) : Prop := ∀ h < 7168, Number (Gives X (norm j r) (C.tensor j r x)) (7168 * t + h) (v h)

/-- **Row `t` of call `j`, on every rank**: the sums are one for all eight ranks; from them each rank makes its new residual stream and its normed numbers. -/
def Row (j t : Nat) : Prop :=
  ∃ sum : Nat → Nat, ∀ r < 8, ∃ G y w, Reads S C X j r t G ∧ Leaves C X j r t .prenormed y ∧ Leaves C X j r t .output w ∧
    (∀ h < 7168, Summed ((List.range 8).map (G.shard · h)) (sum h) ∧ PlusHalf (sum h) (G.residual h) (y h)) ∧
    ∀ h < 7168, ∃ s, Power y s ∧ Normed s (y h) (G.gamma h) (w h)

/-- **And they are close to the exact ones.** -/
def Close (j r t : Nat) : Prop :=
  ∀ G, Reads S C X j r t G → G.Moderate → ∃ y w, Leaves C X j r t .prenormed y ∧ Leaves C X j r t .output w ∧
    ∀ h < 7168, ((bf16.ex false (y h)).fin = true ∧ |Inputs.value bf16 (y h) - G.y h| ≤ G.offY h) ∧
      (bf16.ex false (w h)).fin = true ∧ |Inputs.value bf16 (w h) - G.w h| ≤ G.offW h

/-- Write `e` is the last to byte `l`; and the `n` bytes from `off` of memory `m` end as the number `v`. -/
def Last (e : E) (l : Option Nat × Loc) : Prop := X.Writes e ∧ X.In e l ∧ ∀ e', X.In e' l → ¬X.co e e'
def Ends (m off n v : Nat) : Prop := ∀ b < n, ∃ e, Last X e (byte m (off + b)) ∧ At X e (byte m (off + b)) (v / 256 ^ b % 256)

/-- What the host knows once these calls have ended: they are now the calls before. -/
def Calls.after : Calls :=
  let n := C.rows.getLast?.getD 0
  { C with turn := (C.turn + C.rows.length) % 3, parts := 2, due := fun i => 2 * 7168 * if i = 0 then (n + 7) / 8 * 8 else n }

/-- **What the calls compute.** -/
structure Output : Prop where
  rows : ∀ j n, C.rows[j]? = some n → ∀ t < n, Row S C X j t ∧ ∀ r < 8, Close S C X j r t
  /-- Every byte of a call's two results is written, by one store of the call's norm. -/
  once : ∀ j r m b, r < 8 → Covers C j r m b → ∃! e, Stores X (norm j r) e (byte m b)
  /-- The ranks' words and buffers are as `Contract` asks them for further calls. -/
  turns : ∀ r < 8, ∀ i v, (words C.after)[i]? = some v → Ends X (8 + r) (4 * i) 4 v
  empty : ∀ r < 8, ∀ b < 3 * C.size, (∃ e y, Last X e (byte r b) ∧ At X e (byte r b) y) ∧ (b % 4 = 0 → ¬Due C.after b → Ends X r b 4 (2 ^ 31))
  /-- In global memory only the buffers, the words and the calls' results are written. -/
  only : ∀ e l, X.Writes e → ¬X.IsInit e → X.In e l → X.space l = .global →
    (∃ r < 8, (∃ b < 3 * C.size, l = byte r b) ∨ ∃ b < 36, l = byte (8 + r) b) ∨ ∃ j, ∃ r < 8, ∃ m b, Covers C j r m b ∧ l = byte m b

end

end Lachesis.AllReduce
