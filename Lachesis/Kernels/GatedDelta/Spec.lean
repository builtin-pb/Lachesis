import Kernels.GatedDelta.Contract
import Proofs.Kit.Value.Final

/-!
# Gated delta-rule prefill, in the kernel's arithmetic

A head has a state S with one row per value coordinate and one column per key coordinate. The rule for a token with query q, key k, value v, gate g, weight β and scale s is

    S ← g S
    x ← β (v − S k)
    S ← S + x kᵀ
    o ← s S q

The kernel solves for 64 corrections x together. With Gᵢ the product of the gates through i, Tᵢⱼ the product after j through i (zero for j > i), and S₀ the incoming state, the equations are

    xᵢ + ∑ⱼ<ᵢ βᵢ Tᵢⱼ (kᵢᵀ kⱼ) xⱼ = βᵢ (vᵢ − Gᵢ S₀ kᵢ)
    oᵢ = s Gᵢ S₀ qᵢ + ∑ⱼ s Tᵢⱼ (qᵢᵀ kⱼ) xⱼ
    S₁ = G₆₃ S₀ + ∑ⱼ T₆₃ⱼ xⱼ kⱼᵀ

`Recurrence` specifies the rounded form of these equations, including the scan of logarithms, the block triangular inverse and the accumulator at the start of each product. Gates enter the logarithm with the kernel's small offset. Approximate instructions can give different answers at different uses, so this is a relation on bits. One set of choices must account for the whole output and final state of a head.

`rebatch` says what happens if a prompt changes position or its neighbours change. Its own rows, incoming state and the scale suffice to specify the possible answers. This is independence of the rounded specification. Two runs can make different choices at approximate instructions, on NaNs or where a nonfinite operand leaves an MMA result open.

In FlashInfer's `gdn_kernels/blackwell/gated_delta_net_chunked.py`, `load_gate_beta_warp` computes `Scan`, `compute_group_0_pair` builds `Weights` for two chunks at a time and `compute_group_1_chunk` updates one state and produces one chunk of output. Their tensor core products are in `mma_cg0_pair` and `mma_cg1_chunk`. Indices i and j count tokens in a chunk, e counts value coordinates and d counts key coordinates, all from zero.
-/

namespace Lachesis.GatedDelta
open Front
open Lachesis.Float (f32 bf16)

abbrev Mat := Nat → Nat → Nat

/-! ## Arithmetic on words -/

/-- One scalar operation, also used for each element of a packed instruction. Arithmetic and casts round to nearest even and keep subnormals. Only lg2 and ex2 use flush to zero. -/
def Calc (f : Float.Fmt) (op : Float.Arith) (xs : List Nat) (w : Nat) : Prop :=
  (AluOp.flt op f 1 .rn false false).gives xs w

/-- Widening bf16 to f32, or rounding f32 to bf16. The model leaves a NaN's bits open. -/
def Cast (f g : Float.Fmt) (x w : Nat) : Prop :=
  (AluOp.fcvt (.flt f) g 1 1 .rn false false false).gives [x] w

/-- A bf16 dot product accumulated in f32, `n` successive MMAs of `width` terms starting at `z`. Each uses the Blackwell window with 25 fraction bits and floor −133, truncates terms toward zero and rounds the sum toward zero in f32 (D15). Each takes the preceding one's actual word, even where D37 permits any 32-bit result because a nonfinite value entered. -/
def Product (op : Numerics.Instr) (width n : Nat) (a b : Nat → Nat) (z w : Nat) : Prop :=
  let key : Numerics.Key := { instr := op, a := bf16, b := bf16, d := f32, k := width, arch := Env.b300 }
  ∃ r : Nat → Nat, r 0 = z ∧ r n = w ∧ ∀ t < n, r (t + 1) < 2 ^ 32 ∧
    ∀ v, Numerics.dot key Numerics.blackwell [] []
      ⟨(List.range width).map fun j => a (width * t + j), Numerics.operand_length⟩
      ⟨(List.range width).map fun j => b (width * t + j), Numerics.operand_length⟩ (r t) = some v → r (t + 1) = v

/-! ## The gate products -/

/-- Inclusive sums L of log₂(g + 1e−10) and their powers of two G. Two 32-lane scans, then the first half's total added to the second half. -/
def Scan (g L G : Nat → Nat) : Prop :=
  ∃ r : Mat,
    (∀ i < 64, ∃ u, Calc f32 .add [g i, 0x2edbe6ff] u ∧ Float.Holds .lg2 true [u] (r 0 i)) ∧
    (∀ p < 5, ∀ i < 64, if 2 ^ p ≤ i % 32 then Calc f32 .add [r p (i - 2 ^ p), r p i] (r (p + 1) i)
      else r (p + 1) i = r p i) ∧
    ∀ i < 64, (if i < 32 then L i = r 5 i else Calc f32 .add [r 5 31, r 5 i] (L i)) ∧ Float.Holds .ex2 true [L i] (G i)

/-! ## Inverting the unit lower triangle -/

/-- One 8 by 8 diagonal block. Set its diagonal to one and eliminate columns from the left. Pivot p negates column p below the pivot and corrects the earlier columns with a multiply and a separate subtraction. -/
def Diagonal (M U : Mat) : Prop :=
  ∃ r : Nat → Mat,
    (∀ i < 8, ∀ j < 8, if i = j then r 0 i j = 0x3f800000 else Cast bf16 f32 (M i j) (r 0 i j)) ∧
    (∀ p < 7, ∀ i < 8, ∀ j < 8,
      if p < i ∧ j ≤ p then
        if j = p then Calc f32 .neg [r p i p] (r (p + 1) i j)
        else ∃ v, Calc f32 .mul [r p i p, r p p j] v ∧ Calc f32 .sub [r p i j, v] (r (p + 1) i j)
      else r (p + 1) i j = r p i j) ∧
    ∀ i < 8, ∀ j < 8, Cast f32 bf16 (r 7 i j) (U i j)

/-- A larger block with diagonal inverses A and D and lower left block C. Its lower left inverse is (−D C) A. At size 8 the intermediate is subtracted from +0 before rounding, at sizes 16 and 32 it is negated after rounding. -/
def Correction (n : Nat) (A C D Y : Mat) : Prop :=
  let dot := Product (.sync 16) (min n 16) (n / min n 16)
  ∃ P : Mat, ∀ i < n, ∀ j < n,
    (∃ u v, dot (D i) (fun l => C l j) 0 u ∧
      if n = 8 then Calc f32 .sub [0, u] v ∧ Cast f32 bf16 v (P i j)
      else Cast f32 bf16 u v ∧ Calc bf16 .neg [v] (P i j)) ∧
    ∃ w, dot (P i) (fun l => A l j) 0 w ∧ Cast f32 bf16 w (Y i j)

/-- The eight diagonal inverses and the seven corrections joining them. The upper blocks are left as the masked products made them, including signs of zero. -/
def Inverse (M U : Mat) : Prop :=
  let block (X : Mat) (a b : Nat) : Mat := fun i j => X (a + i) (b + j)
  (∀ i < 64, ∀ j < 64, i / 8 < j / 8 → U i j = M i j) ∧
  (∀ t < 8, Diagonal (block M (8 * t) (8 * t)) (block U (8 * t) (8 * t))) ∧
  ∀ n ∈ [8, 16, 32], ∀ t < 64 / (2 * n),
    let a := 2 * n * t
    let b := a + n
    Correction n (block U a a) (block M b a) (block U b b) (block U b a)

/-! ## One chunk -/

/-- Scale a product by the decay, then by the row's weight or the output scale. -/
def Scaled (a b c w : Nat) : Prop :=
  ∃ u v, Calc f32 .mul [a, b] u ∧ Calc f32 .mul [u, c] v ∧ Cast f32 bf16 v w

/-- A applies the inverse and β to the residuals. W applies the causal query-key weights to the corrections. Both use the same approximation of T at (i,j). Above the diagonal the multiplier is +0. Both multiplications still run, so signs of zero and nonfinite operands matter. -/
def Weights (s : Nat) (Q K : Mat) (β L : Nat → Nat) (A W : Mat) : Prop :=
  ∃ M U : Mat, Inverse M U ∧
    ∀ i < 64, ∀ j < 64, ∃ t kk qk u v,
      (if j ≤ i then ∃ d, Calc f32 .sub [L i, L j] d ∧ Float.Holds .ex2 true [d] t else t = 0) ∧
      Product .tc 16 8 (K i) (K j) 0 kk ∧ Scaled kk t (β i) (M i j) ∧
      Product .tc 16 8 (Q i) (K j) 0 qk ∧ Scaled qk t s (W i j) ∧
      Cast bf16 f32 (U i j) u ∧ Calc f32 .mul [u, β j] v ∧ Cast f32 bf16 v (A i j)

/-- **64 corrections, 64 outputs and the next state.** H is the bf16 image of S shared by the key and query products. In R, both the predicted value and the subtraction round to bf16. The f32 correction gives X directly by narrowing and D by multiplying by the decay before narrowing. A lane recomputes that decay from L and reuses it for four value coordinates eight apart in its group of 32. The scaled query product and the decayed f32 state enter the first MMA of their respective updates. -/
def Chunk (s : Nat) (Q K V : Mat) (g β : Nat → Nat) (S O S' : Mat) : Prop :=
  ∃ (L G : Nat → Nat) (A W H R X D decay : Mat),
    Scan g L G ∧ Weights s Q K β L A W ∧
    (∀ e < 128, ∀ d < 128, Cast f32 bf16 (S e d) (H e d)) ∧
    (∀ i < 64, ∀ l < 32, ∃ u v, Calc f32 .neg [L i] u ∧ Calc f32 .add [L 63, u] v ∧ Float.Holds .ex2 true [v] (decay i l)) ∧
    (∀ i < 64, ∀ e < 128, ∃ k p h, Product .tc 16 8 (H e) (K i) 0 k ∧
      Calc f32 .mul [k, G i] p ∧ Cast f32 bf16 p h ∧ Calc bf16 .sub [V i e, h] (R i e)) ∧
    (∀ i < 64, ∀ e < 128, ∃ x y, Product .tc 16 4 (fun j => R j e) (A i) 0 x ∧ Cast f32 bf16 x (X i e) ∧
      Calc f32 .mul [x, decay i (8 * (e / 32) + e % 8)] y ∧ Cast f32 bf16 y (D i e)) ∧
    (∀ i < 64, ∀ e < 128, ∃ q u z w, Product .tc 16 8 (H e) (Q i) 0 q ∧
      Calc f32 .mul [q, G i] u ∧ Calc f32 .mul [u, s] z ∧
      Product .tc 16 4 (fun j => X j e) (W i) z w ∧ Cast f32 bf16 w (O i e)) ∧
    ∀ e < 128, ∀ d < 128, ∃ z, Calc f32 .mul [S e d, G 63] z ∧
      Product .tc 16 4 (fun j => D j e) (fun j => K j d) z (S' e d)

/-! ## The launch -/

section
variable (k : KLaunch)

/-- The f32 state at slot `slot`, head `h`, value coordinate `e` and key coordinate `d`. -/
def stateAt (slot h e d : Nat) : Nat := state k slot + 4 * ((128 * h + e) * 128 + d)

/-- The input state of this prompt, including the fresh case. -/
def incoming (b h e d : Nat) : Nat :=
  if readSlot k b = 2 ^ 32 - 1 then 0 else k.word (stateAt k (readSlot k b) h e d)

/-- **The recurrence for head h of sequence b.** Start from the input slot or zero. Run pairs of chunks, padding to a multiple of 128 tokens with zero rows, gate one and weight zero. Even a wholly padded chunk participates in computing the stored state. -/
def Recurrence (b h : Nat) (O S : Mat) : Prop :=
  let t := start k b
  let len := start k (b + 1) - t
  let row (x : Arr) (heads head i d : Nat) :=
    if i < len then (k.word (x.addr k + 256 * (heads * (t + i) + head) + 4 * (d / 2))).field (2 * (d % 2)) 2 else 0
  let scalar (x : Arr) (pad i : Nat) := if i < len then k.word (x.addr k + 4 * (32 * (t + i) + h)) else pad
  let n := 2 * ((len + 127) / 128)
  ∃ st : Nat → Mat,
    (∀ e < 128, ∀ d < 128, st 0 e d = incoming k b h e d) ∧
    (∀ c < n,
      let atRow := fun i => 64 * c + i
      Chunk (scale k) (fun i => row .q 16 (h / 2) (atRow i)) (fun i => row .key 16 (h / 2) (atRow i))
        (fun i => row .v 32 h (atRow i)) (fun i => scalar .gate 0x3f800000 (atRow i)) (fun i => scalar .beta 0 (atRow i))
        (st c) (fun i => O (atRow i)) (st (c + 1))) ∧
    ∀ e < 128, ∀ d < 128, S e d = st n e d

variable {E : Type} (X : Exec (ids (Fin k.nctas × Fin k.nthreads) Nat Nat Loc) E)

/-- These bytes end with word v and no other word. -/
def Final (a n v : Nat) : Prop := ∃ ls, bytesAt k a n = some ls ∧ ∀ w, Ends X ls w ↔ w = v

/-- The output rows of this head and its state in the destination slot. -/
def Stored (b h : Nat) (O S : Mat) : Prop :=
  (∀ i < start k (b + 1) - start k b, ∀ e < 128,
    Final k X (Arr.out.addr k + 2 * ((32 * (start k b + i) + h) * 128 + e)) 2 (O i e)) ∧
  ∀ e < 128, ∀ d < 128, Final k X (stateAt k (writeSlot k b) h e d) 4 (S e d)

/-- Each real token has its output and the selected slot holds the final state, both from one recurrence. -/
def Head (b h : Nat) : Prop :=
  ∃ O S : Mat, Recurrence k b h O S ∧ Stored k X b h O S

/-- No global writes outside the output, the selected state slots and the tensor map workspace. -/
def Confined : Prop := ∀ w l, X.Writes w → ¬X.IsInit w → X.In w l → X.space l = .global →
  (∃ j < Arr.out.size k, k.allocLoc 1 (Arr.out.addr k + j) = some l) ∨
  (∃ b < B k, ∃ j < 4 * 32 * 128 * 128, k.allocLoc 1 (state k (writeSlot k b) + j) = some l) ∨
  (∃ j < Arr.work.size k, k.allocLoc 1 (Arr.work.addr k + j) = some l)

end

/-- The same prompt at possibly different offsets. Compare whole input rows in 32-bit words
and the incoming state in value, key order. Slots, padding and other prompts can differ. -/
def SamePrompt (k : KLaunch) (b : Nat) (k' : KLaunch) (b' : Nat) : Prop :=
  let n := start k (b + 1) - start k b
  let rows (x : Arr) (width : Nat) := ∀ i < n, ∀ j < width,
    k.word (x.addr k + 4 * ((start k b + i) * width + j)) =
    k'.word (x.addr k' + 4 * ((start k' b' + i) * width + j))
  n = start k' (b' + 1) - start k' b' ∧ scale k = scale k' ∧
  rows .q 1024 ∧ rows .key 1024 ∧ rows .v 2048 ∧ rows .gate 32 ∧ rows .beta 32 ∧
  ∀ h < 32, ∀ e < 128, ∀ d < 128, incoming k b h e d = incoming k' b' h e d

end Lachesis.GatedDelta
